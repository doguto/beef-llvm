// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/include/llvm/IR/LLVMContext.h and llvm/lib/IR/{LLVMContextImpl,Type,Constants,Metadata}.cpp (uniquing)
using System;
using System.Collections;
using System.Diagnostics;
using BeefLLVM.ADT;

namespace BeefLLVM.IR;

/// Identity of a uniqued object, written as a sequence of numbers.
struct UniqueKey : IHashable
{
	public int* mPtr;
	public int mLength;

	public this(Span<int> values)
	{
		mPtr = values.Ptr;
		mLength = values.Length;
	}

	public int GetHashCode()
	{
		uint64 hash = 0xCBF29CE484222325 ^ (uint64)mLength;
		for (int i < mLength)
		{
			hash = (hash ^ (uint64)mPtr[i]) &* 0x9E3779B97F4A7C15;
			hash ^= hash >> 29;
		}
		return (int)hash;
	}

	public static bool operator==(UniqueKey a, UniqueKey b)
	{
		return (a.mLength == b.mLength) && (Internal.MemCmp(a.mPtr, b.mPtr, a.mLength * sizeof(int)) == 0);
	}
}

/// Fixed metadata kinds; the numbers are part of the IR's identity because attachments print in this order.
enum MDKind
{
	case Dbg, TBAA, Prof, FPMath, Range, TBAAStruct, InvariantLoad, AliasScope, NoAlias, NonTemporal, MemParallelLoopAccess, NonNull,
		Dereferenceable, DereferenceableOrNull, MakeImplicit, Unpredictable, InvariantGroup, Align, Loop, Type, SectionPrefix, AbsoluteSymbol,
		Associated, Callees, IrrLoop, AccessGroup, Callback, PreserveAccessIndex, VCallVisibility, NoUndef, Annotation, NoSanitize,
		FuncSanitize, Exclude, MemProf, CallSite, KCFIType, PCSections, DIAssignID, CoroOutsideFrame, MMRA, NoAliasAddrSpace, CalleeType,
		NoFree, Captures, AllocToken, ImplicitRef;

	public const StringView[?] cNames = .("dbg", "tbaa", "prof", "fpmath", "range", "tbaa.struct", "invariant.load", "alias.scope", "noalias",
		"nontemporal", "llvm.mem.parallel_loop_access", "nonnull", "dereferenceable", "dereferenceable_or_null", "make.implicit",
		"unpredictable", "invariant.group", "align", "llvm.loop", "type", "section_prefix", "absolute_symbol", "associated", "callees",
		"irr_loop", "llvm.access.group", "callback", "llvm.preserve.access.index", "vcall_visibility", "noundef", "annotation", "nosanitize",
		"func_sanitize", "exclude", "memprof", "callsite", "kcfi_type", "pcsections", "DIAssignID", "coro.outside.frame", "mmra",
		"noalias.addrspace", "callee_type", "nofree", "captures", "alloc_token", "implicit.ref");
}

/// Owns types, constants, metadata and modules, and keeps the uniqued ones unique. Not thread safe.
class Context
{
	/// Hear about values with mIsWatched set.
	public List<IValueWatcher> mWatchers = new .() ~ delete _;

	public void NotifyWatchers(Value value)
	{
		for (let watcher in mWatchers)
			watcher.Forget(value);
	}

	enum Tag
	{
		Function,
		LiteralStruct,
		Array,
		FixedVector,
		ScalableVector,
		TargetExt,
		Int,
		FP,
		Null,
		Undef,
		Poison,
		String,
		Aggregate,
		Splat,
		Expr,
		BlockAddress,
		GlobalWrapper,
		PtrAuth,
		Attributes,
		Node
	}

	/// Types with the same identifier are one, as in opt. llc keeps them apart.
	public bool mMergesDebugTypes = true;
	/// Composite types with an identifier become distinct when a module is read, and there is one for each identifier.
	/// (LLVMContext::enableDebugTypeODRUniquing) opt does so, but not the tools that only convert modules.
	public bool mUniquesDebugTypes;

	BumpAllocator mKeys = new .() ~ delete _;
	Dictionary<String, InlineAsm> mInlineAsm = new .() ~ DeleteDictionaryAndKeys!(_);
	Dictionary<UniqueKey, Object> mUnique = new .() ~ delete _;
	List<int> mKey = new .() ~ delete _;

	List<IRType> mTypes = new .() ~ DeleteContainerAndItems!(_);
	Dictionary<String, IRType> mNamedStructs = new .() ~ delete _;
	int mStructSuffix;
	IRType[(int)TypeKind.Integer] mSimpleTypes;
	Dictionary<uint64, IRType> mIntegers = new .() ~ delete _;
	Dictionary<uint64, IRType> mPointers = new .() ~ delete _;

	List<Value> mValues = new .() ~ DeleteContainerAndItems!(_);
	int mNextConstantId;
	Constant[2] mBools;
	List<AttributeSet> mAttributeSets = new .() ~ DeleteContainerAndItems!(_);

	List<Metadata> mMetadata = new .() ~ DeleteContainerAndItems!(_);
	Dictionary<StringView, MDString> mStrings = new .() ~ delete _;
	Dictionary<Value, ValueAsMetadata> mValueMetadata = new .() ~ delete _;
	Dictionary<Metadata, MetadataAsValue> mMetadataValues = new .() ~ delete _;
	List<String> mKindNames = new .() ~ DeleteContainerAndItems!(_);

	/// Interned text: identifiers inside uniquing keys.
	Dictionary<String, int> mTexts = new .() ~ DeleteDictionaryAndKeys!(_);

	/// The highest atomGroup of any DILocation.
	public uint64 mLastAtomGroup;

	List<Module> mModules = new .() ~ DeleteContainerAndItems!(_);

	public this()
	{
		for (int i < (int)TypeKind.Integer)
			mSimpleTypes[i] = NewType((TypeKind)i);
		for (let name in MDKind.cNames)
			mKindNames.Add(new .(name));
	}

	public int NextConstantId() => ++mNextConstantId;

	public void AddModule(Module module) => mModules.Add(module);

	int InternText(StringView text)
	{
		String key = scope .(text);
		if (mTexts.TryGetValue(key, let id))
			return id;
		mTexts[new .(text)] = mTexts.Count + 1;
		return mTexts.Count;
	}

	// Uniquing: Begin and mKey.Add write the key, then Find looks it up or Remember stores a new object under it.

	void Begin(Tag tag, int first, int second = 0)
	{
		mKey.Clear();
		mKey.Add((int)tag);
		mKey.Add(first);
		mKey.Add(second);
	}

	bool Find<T>(out T found) where T : class
	{
		if (mUnique.TryGetValue(.(mKey), let object))
		{
			found = (T)object;
			return true;
		}
		found = null;
		return false;
	}

	T Remember<T>(T object) where T : class
	{
		int* copy = (int*)mKeys.Alloc(mKey.Count * sizeof(int), alignof(int));
		mKey.CopyTo(.(copy, mKey.Count));
		UniqueKey key = .(.(copy, mKey.Count));
		mUnique[key] = object;
		if (let constant = object as Constant)
		{
			mValues.Add(constant);
			constant.mKey = key;
		}
		return object;
	}

	void AddConstantKeys(Span<Constant> constants)
	{
		for (let constant in constants)
			mKey.Add(constant.mConstantId);
	}

	/// Makes a constant unreachable through uniquing. Its memory stays until the context goes.
	public void ForgetConstant(Constant constant)
	{
		if ((constant.mKey.mPtr != null) && mUnique.TryGetValue(constant.mKey, let object) && (object == constant))
			mUnique.Remove(constant.mKey);
	}

	// Types

	IRType NewType(TypeKind kind)
	{
		let type = new IRType(this, kind, mTypes.Count);
		mTypes.Add(type);
		return type;
	}

	public IRType GetSimple(TypeKind kind) => mSimpleTypes[(int)kind];
	public IRType VoidType => mSimpleTypes[(int)TypeKind.Void];
	public IRType LabelType => mSimpleTypes[(int)TypeKind.Label];
	public IRType TokenType => mSimpleTypes[(int)TypeKind.Token];
	public IRType MetadataType => mSimpleTypes[(int)TypeKind.Metadata];
	public IRType FloatType => mSimpleTypes[(int)TypeKind.Float];
	public IRType DoubleType => mSimpleTypes[(int)TypeKind.Double];
	public IRType X86FP80Type => mSimpleTypes[(int)TypeKind.X86FP80];
	public IRType FP128Type => mSimpleTypes[(int)TypeKind.FP128];
	public IRType Int1Type => GetInt(1);
	public IRType Int8Type => GetInt(8);
	public IRType Int32Type => GetInt(32);
	public IRType Int64Type => GetInt(64);

	public const int cMaxIntWidth = 1 << 23;

	public IRType GetInt(int width)
	{
		Debug.Assert((width > 0) && (width <= cMaxIntWidth));
		if (mIntegers.TryGetValue((uint64)width, let found))
			return found;
		let type = NewType(.Integer);
		type.mNumber = (uint64)width;
		mIntegers[type.mNumber] = type;
		return type;
	}

	public IRType GetPointer(int addressSpace = 0)
	{
		if (mPointers.TryGetValue((uint64)addressSpace, let found))
			return found;
		let type = NewType(.Pointer);
		type.mNumber = (uint64)addressSpace;
		mPointers[type.mNumber] = type;
		return type;
	}

	IRType GetSequence(Tag tag, TypeKind kind, IRType element, uint64 count)
	{
		Begin(tag, element.mId, (int)count);
		if (Find<IRType>(let found))
			return found;
		let type = NewType(kind);
		type.mContained.Add(element);
		type.mNumber = count;
		return Remember(type);
	}

	public IRType GetArray(IRType element, uint64 count) => GetSequence(.Array, .Array, element, count);

	public IRType GetVector(IRType element, uint64 count, bool isScalable = false) =>
		GetSequence(isScalable ? .ScalableVector : .FixedVector, isScalable ? .ScalableVector : .FixedVector, element, count);

	IRType GetComposite(Tag tag, TypeKind kind, int flag, Span<IRType> contained)
	{
		Begin(tag, flag);
		for (let type in contained)
			mKey.Add(type.mId);
		if (Find<IRType>(let found))
			return found;
		let type = NewType(kind);
		type.mContained.AddRange(contained);
		return Remember(type);
	}

	public IRType GetFunction(IRType returnType, Span<IRType> parameters, bool isVarArg = false)
	{
		let contained = scope List<IRType>();
		contained.Add(returnType);
		contained.AddRange(parameters);
		let type = GetComposite(.Function, .Function, isVarArg ? 1 : 0, contained);
		type.mVarArg = isVarArg;
		return type;
	}

	public IRType GetStruct(Span<IRType> fields, bool isPacked = false)
	{
		let type = GetComposite(.LiteralStruct, .Struct, isPacked ? 1 : 0, fields);
		type.mLiteral = true;
		type.mPacked = isPacked;
		return type;
	}

	/// Creates an identified struct without a body. The name may be empty; a taken name gets a numeric suffix.
	public IRType CreateStruct(StringView name)
	{
		let type = NewType(.Struct);
		type.mOpaque = true;
		if (!name.IsEmpty)
		{
			let unique = new String(name);
			while (mNamedStructs.ContainsKey(unique))
			{
				unique.Set(name);
				unique.AppendF($".{mStructSuffix++}");
			}
			type.mName = unique;
			mNamedStructs[unique] = type;
		}
		return type;
	}

	public IRType GetTargetExt(StringView name, Span<IRType> types, Span<uint32> ints)
	{
		Begin(.TargetExt, InternText(name), types.Length);
		for (let type in types)
			mKey.Add(type.mId);
		for (let value in ints)
			mKey.Add(value);
		if (Find<IRType>(let found))
			return found;
		let type = NewType(.TargetExt);
		type.mName = new .(name);
		type.mContained.AddRange(types);
		type.mIntParams = new .()..AddRange(ints);
		return Remember(type);
	}

	// Constants

	/// The integer, or a vector with the integer in every lane when type is a vector.
	public Constant GetInt(IRType type, APInt value)
	{
		if (type.IsVector)
			return GetSplat(type, GetInt(type.ElementType, value));
		Debug.Assert(type.IsInteger && (value.Width == type.BitWidth));
		Begin(.Int, type.mId);
		for (int i < value.WordCount)
			mKey.Add((int)value.GetWord(i));
		if (Find<ConstantInt>(let found))
			return found;
		return Remember(new ConstantInt(type, value));
	}

	/// The value is truncated to the type's width.
	public Constant GetInt(IRType type, uint64 value, bool isSigned = false) => GetInt(type, APInt(type.ScalarType.BitWidth, value, isSigned));
	public Constant GetBool(bool value)
	{
		// Asked very often, so not looked up each time.
		ref Constant known = ref mBools[value ? 1 : 0];
		if (known == null)
			known = GetInt(Int1Type, value ? 1 : 0);
		return known;
	}

	public Constant GetFP(IRType type, APFloat value)
	{
		if (type.IsVector)
			return GetSplat(type, GetFP(type.ElementType, value));
		Debug.Assert(type.FloatKind == value.mKind);
		Begin(.FP, type.mId);
		for (int i < value.mBits.WordCount)
			mKey.Add((int)value.mBits.GetWord(i));
		if (Find<ConstantFP>(let found))
			return found;
		return Remember(new ConstantFP(type, value));
	}

	public Constant GetNull(IRType type)
	{
		switch (type.mKind)
		{
		case .Integer: return GetInt(type, APInt.Zero(type.BitWidth));
		case .Half, .BFloat, .Float, .Double, .X86FP80, .FP128, .PPCFP128: return GetFP(type, .Zero(type.FloatKind));
		default:
		}
		Begin(.Null, type.mId);
		if (Find<Constant>(let found))
			return found;
		Constant value;
		if (type.IsPointer)
			value = new ConstantPointerNull(type);
		else if (type.IsToken)
			value = new ConstantTokenNone(type);
		else
			value = new ConstantAggregateZero(type);
		return Remember(value);
	}

	public Constant GetAllOnes(IRType type)
	{
		if (type.IsFPOrFPVector)
		{
			let kind = type.ScalarType.FloatKind;
			return GetFP(type, .(kind, .AllOnes(kind.SizeInBits)));
		}
		return GetInt(type, APInt.AllOnes(type.ScalarType.BitWidth));
	}

	public Constant GetUndef(IRType type)
	{
		Begin(.Undef, type.mId);
		if (Find<Constant>(let found))
			return found;
		return Remember<Constant>(new UndefValue(type));
	}

	public Constant GetPoison(IRType type)
	{
		Begin(.Poison, type.mId);
		if (Find<Constant>(let found))
			return found;
		return Remember<Constant>(new PoisonValue(type));
	}

	/// An array of i8 holding exactly these bytes.
	public Constant GetString(StringView bytes)
	{
		let type = GetArray(Int8Type, (uint64)bytes.Length);
		bool allZero = true;
		for (let c in bytes.RawChars)
			allZero &= c == '\0';
		if (allZero)
			return GetNull(type);
		Begin(.String, InternText(bytes));
		if (Find<Constant>(let found))
			return found;
		return Remember<Constant>(new ConstantString(type, bytes));
	}

	/// An array, struct or fixed vector. All-zero, all-undef and all-poison elements give the shared simple constant.
	public Constant GetAggregate(IRType type, Span<Constant> elements)
	{
		bool allNull = true, allUndef = true, allPoison = true, allBytes = type.IsArray && type.ElementType.IsIntegerOf(8);
		for (let element in elements)
		{
			allNull &= element.IsNullValue;
			allPoison &= element is PoisonValue;
			allUndef &= (element is UndefValue) && !(element is PoisonValue);
			allBytes &= element is ConstantInt;
		}
		if (allNull)
			return GetNull(type);
		if (allPoison)
			return GetPoison(type);
		if (allUndef)
			return GetUndef(type);
		if (allBytes)
		{
			let bytes = scope String();
			for (let element in elements)
				bytes.Append((char8)((ConstantInt)element).ZExtValue);
			return GetString(bytes);
		}
		Begin(.Aggregate, type.mId);
		AddConstantKeys(elements);
		if (Find<Constant>(let found))
			return found;
		return Remember<Constant>(new ConstantAggregate(type, elements));
	}

	/// A vector with the same element in every lane.
	public Constant GetSplat(IRType type, Constant element)
	{
		if (element.IsNullValue)
			return GetNull(type);
		if (element is PoisonValue)
			return GetPoison(type);
		if (element is UndefValue)
			return GetUndef(type);
		if (!type.IsScalableVector)
		{
			let elements = scope List<Constant>();
			for (uint64 i < type.NumElements)
				elements.Add(element);
			return GetAggregate(type, elements);
		}
		Begin(.Splat, type.mId, element.mConstantId);
		if (Find<Constant>(let found))
			return found;
		return Remember<Constant>(new ConstantSplat(type, element));
	}

	/// Creates the expression as given. ConstantFolder.GetExpr simplifies it first.
	public Constant GetExpr(Opcode opcode, IRType type, Span<Constant> operands, InstFlags flags = .None, Span<int32> mask = default)
	{
		Begin(.Expr, type.mId, (int)opcode | ((int)flags << 8));
		AddConstantKeys(operands);
		for (let lane in mask)
			mKey.Add(lane);
		if (Find<Constant>(let found))
			return found;
		let expr = Remember(new ConstantExpr(opcode, type, operands));
		expr.mFlags = flags;
		if (!mask.IsEmpty)
			expr.mMask = new .()..AddRange(mask);
		return expr;
	}

	/// The result type of indexing with these operands: a vector of pointers when any operand is a vector.
	public IRType GetGEPType(Value pointer, Span<Value> operands)
	{
		if (!pointer.mType.IsVector)
		{
			for (let operand in operands)
			{
				if (operand.mType.IsVector)
					return GetVector(pointer.mType, operand.mType.NumElements, operand.mType.IsScalableVector);
			}
		}
		return pointer.mType;
	}

	public Constant GetGEPExpr(IRType sourceType, Span<Constant> operands, InstFlags flags, bool hasInRange = false, APInt low = default,
		APInt high = default)
	{
		let values = scope List<Value>();
		for (let operand in operands)
			values.Add(operand);
		let type = GetGEPType(operands[0], values);
		Begin(.Expr, type.mId, (int)Opcode.GetElementPtr | ((int)flags << 8));
		mKey.Add(sourceType.mId);
		AddConstantKeys(operands);
		if (hasInRange)
		{
			mKey.Add(-1);
			for (int i < low.WordCount)
				mKey.Add((int)low.GetWord(i));
			for (int i < high.WordCount)
				mKey.Add((int)high.GetWord(i));
		}
		if (Find<Constant>(let found))
			return found;
		let expr = Remember(new ConstantExpr(.GetElementPtr, type, operands));
		expr.mFlags = flags;
		expr.mSourceType = sourceType;
		expr.mHasInRange = hasInRange;
		expr.mInRangeLow = low;
		expr.mInRangeHigh = high;
		return expr;
	}

	/// Address of a block. Blocks have no constant id, so these are found through the block's use list.
	public Constant GetBlockAddress(IRFunction func, BasicBlock block)
	{
		for (let use in block.Uses)
		{
			if (let address = use.mUser as BlockAddress)
				return address;
		}
		let address = new BlockAddress(GetPointer(func.mType.AddressSpace), block);
		mValues.Add(address);
		return address;
	}

	public Constant GetGlobalWrapper(GlobalWrapperKind kind, GlobalValue global)
	{
		Begin(.GlobalWrapper, (int)kind, global.mConstantId);
		if (Find<Constant>(let found))
			return found;
		return Remember<Constant>(new GlobalWrapper(kind, global));
	}

	public Constant GetPtrAuth(Span<Constant> operands)
	{
		Begin(.PtrAuth, 0);
		AddConstantKeys(operands);
		if (Find<Constant>(let found))
			return found;
		return Remember<Constant>(new ConstantPtrAuth(operands[0].mType, operands));
	}

	/// Takes over new inline assembly, and returns the object that stands for all that is equal to it.
	public InlineAsm OwnInlineAsm(InlineAsm inlineAsm)
	{
		let key = new $"{inlineAsm.mSideEffect}{inlineAsm.mAlignStack}{inlineAsm.mIntelDialect}{inlineAsm.mCanThrow}{inlineAsm.mConstraints}\0{inlineAsm.mAsm}\0";
		key.Append((int)Internal.UnsafeCastToPtr(inlineAsm.mFunctionType));
		if (mInlineAsm.TryGetValue(key, let known))
		{
			delete key;
			delete inlineAsm;
			return known;
		}
		mInlineAsm[key] = inlineAsm;
		return Own(inlineAsm);
	}

	/// Takes ownership of a value that belongs to no module.
	public T Own<T>(T value) where T : Value
	{
		mValues.Add(value);
		return value;
	}

	// Attributes

	/// Takes ownership of the attributes, which must be sorted, but not of the list.
	public AttributeSet UniqueAttributes(List<IRAttribute> attrs)
	{
		Begin(.Attributes, attrs.Count);
		for (let attr in attrs)
		{
			mKey.Add((int)attr.mKind);
			mKey.Add((int)attr.mInt);
			if (attr.mType != null)
				mKey.Add(attr.mType.mId);
			if (attr.mKey != null)
			{
				mKey.Add(InternText(attr.mKey));
				mKey.Add(InternText(attr.mString));
			}
			if (attr.mBounds != null)
			{
				mKey.Add(attr.mBounds.Count);
				for (let bound in attr.mBounds)
				{
					mKey.Add(bound.Width);
					for (int i < bound.WordCount)
						mKey.Add((int)bound.GetWord(i));
				}
			}
		}
		if (Find<AttributeSet>(let found))
		{
			ClearAndDeleteItems!(attrs);
			return found;
		}
		let set = new AttributeSet(new List<IRAttribute>()..AddRange(attrs));
		mAttributeSets.Add(set);
		return Remember(set);
	}

	// Metadata

	T AddMetadata<T>(T metadata) where T : Metadata
	{
		mMetadata.Add(metadata);
		metadata.mId = mMetadata.Count;
		return metadata;
	}

	public MDString GetMDString(StringView str)
	{
		if (mStrings.TryGetValue(str, let found))
			return found;
		let result = AddMetadata(new MDString(str));
		mStrings[result.mString] = result;
		return result;
	}

	public ValueAsMetadata GetValueMetadata(Value value)
	{
		if (mValueMetadata.TryGetValue(value, let found))
			return found;
		let result = AddMetadata(new ValueAsMetadata(value));
		mValueMetadata[value] = result;
		value.mHasMetadata = true;
		return result;
	}

	/// Redirects metadata that refers to a value which is being replaced, or erased when replacement is null.
	public void ReplaceValueMetadata(Value value, Value replacement)
	{
		var replacement;
		NotifyHandles(value, replacement);
		if (!mValueMetadata.TryGetValue(value, let metadata))
			return;
		if ((value is Constant) && !(replacement is Constant))
		{
			// Only functions can refer to local values.
			ForgetInNodes(value);
			if (mMetadataValues.TryGetValue(metadata, let argument))
			{
				mMetadataValues.Remove(metadata);
				argument.mMetadata = GetTuple();
			}
			replacement = null;
		}
		mValueMetadata.Remove(value);
		value.mHasMetadata = HasHandles(value);
		let target = replacement ?? GetPoison(value.mType);
		if (mValueMetadata.TryGetValue(target, let existing))
		{
			metadata.mForward = existing;
			if (metadata.mDbgUsers != null)
			{
				let users = scope List<DbgRecord>(metadata.mDbgUsers.GetEnumerator());
				DeleteAndNullify!(metadata.mDbgUsers);
				for (let record in users)
				{
					record.ReplaceValue(metadata, existing);
					record.Track(record.mInst);
				}
			}
		}
		else
		{
			metadata.mValue = target;
			mValueMetadata[target] = metadata;
			target.mHasMetadata = true;
			if (!metadata.TracksDbgUsers)
				DeleteAndNullify!(metadata.mDbgUsers);
		}
	}

	/// Metadata that already refers to the value, or null.
	public ValueAsMetadata FindValueMetadata(Value value)
	{
		if (value.mHasMetadata && mValueMetadata.TryGetValue(value, let found))
			return found;
		return null;
	}

	public MetadataAsValue GetMetadataValue(Metadata metadata)
	{
		if (mMetadataValues.TryGetValue(metadata, let found))
			return found;
		let result = Own(new MetadataAsValue(MetadataType, metadata));
		mMetadataValues[metadata] = result;
		return result;
	}

	/// Makes arguments that are a tuple of one constant refer to the constant itself. The parser calls this once all tuples are complete.
	public void UnwrapMetadataValues()
	{
		for (let value in mMetadataValues.Values)
		{
			let tuple = value.mMetadata as MDNode;
			if ((tuple == null) || (tuple.mKind != null) || (tuple.mOperands.Count != 1))
				continue;
			let operand = tuple.mOperands[0] as ValueAsMetadata;
			if ((operand != null) && (operand.Value is Constant))
				value.mMetadata = operand;
			else if (tuple.mOperands[0] == null)
				value.mMetadata = GetTuple();
			else
				continue;
			@value.Remove();
		}
	}

	public DIArgList CreateArgList() => AddMetadata(new DIArgList());

	/// A fresh node, distinct from every other. UniqueNode turns it into a uniqued one once it is filled in.
	public MDNode CreateNode() => AddMetadata(new MDNode(this));

	/// The uniqued node equal to this one: an earlier one if there is any, otherwise node itself.
	public MDNode UniqueNode(MDNode node)
	{
		Begin(.Node, (node.mKind != null) ? InternText(node.mKind.mName) : 0, node.mOperands.Count);
		for (let operand in node.mOperands)
			mKey.Add((operand != null) ? operand.mId : 0);
		if (node.mFields != null)
		{
			for (let field in node.mFields)
			{
				mKey.Add(InternText(field.mName));
				mKey.Add((field.mText != null) ? -InternText(field.mText) : (field.mNode != null) ? field.mNode.mId : 0);
				if ((field.mName == "atomGroup") && (uint64.Parse(field.mText) case .Ok(let group)))
					mLastAtomGroup = Math.Max(mLastAtomGroup, group);
			}
		}
		if (Find<MDNode>(let found))
			return found;
		return Remember(node);
	}

	public MDNode GetTuple(params Span<Metadata> operands)
	{
		let node = CreateNode();
		node.mOperands.AddRange(operands);
		return UniqueNode(node);
	}

	public int GetMDKind(StringView name)
	{
		for (let known in mKindNames)
		{
			if (known == name)
				return @known.Index;
		}
		mKindNames.Add(new .(name));
		return mKindNames.Count - 1;
	}

	public StringView GetMDKindName(int kind) => mKindNames[kind];
	public int NumMDKinds => mKindNames.Count;
}
