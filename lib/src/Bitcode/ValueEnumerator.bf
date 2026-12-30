// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/Bitcode/Writer/ValueEnumerator.cpp
using System;
using System.Collections;
using System.Diagnostics;
using BeefLLVM.IR;

namespace BeefLLVM.Bitcode;

/// Numbers everything that records refer to. Types, module values and metadata are numbered once; what belongs to one
/// function is added by IncorporateFunction and removed by PurgeFunction.
class ValueEnumerator
{
	/// A set of attributes at a position of an attribute list.
	public struct AttributeGroup : IHashable
	{
		/// uint32.MaxValue for the function, 0 for the result, then the parameters.
		public uint32 mIndex;
		public AttributeSet mSet;

		public int GetHashCode() => (int)mIndex * 31 + (int)Internal.UnsafeCastToPtr(mSet);
	}

	/// What attribute lists are compared by: the sets of the function, the result and the parameters.
	struct ListKey : IHashable
	{
		public AttributeList mList;

		public int GetHashCode()
		{
			var hash = (int)Internal.UnsafeCastToPtr(mList.mFn) * 31 + (int)Internal.UnsafeCastToPtr(mList.mRet);
			for (let set in mList.mParams)
			{
				if (set != null)
					hash = hash &* 33 &+ (int)Internal.UnsafeCastToPtr(set) &+ @set.Index;
			}
			return hash;
		}

		public static bool operator==(Self a, Self b)
		{
			if ((a.mList.mFn != b.mList.mFn) || (a.mList.mRet != b.mList.mRet))
				return false;
			for (int i < Math.Max(a.mList.mParams.Count, b.mList.mParams.Count))
			{
				if (a.mList.GetParam(i) != b.mList.GetParam(i))
					return false;
			}
			return true;
		}
	}

	/// Which function uses a piece of metadata, as its value number plus one. 0 when the module does, or more than one function.
	struct MetadataIndex
	{
		public int mFunc;
		/// Plus one. 0 while the operands of a node are being numbered.
		public int mId;
	}

	struct MetadataRange
	{
		public int mFirst, mLast, mNumStrings;
	}

	/// The use list of a value has to be reordered after reading.
	public struct UseListOrder
	{
		public Value mValue;
		public IRFunction mFunc;
		public List<uint32> mShuffle;
	}

	Module mModule;
	Context mContext;

	public List<IRType> mTypes = new .() ~ delete _;
	/// By IRType.mId, plus one; -1 while the fields of a named struct are being numbered.
	List<int> mTypeIds = new .() ~ delete _;

	/// With the number of uses.
	public List<(Value mValue, int mUses)> mValues = new .() ~ delete _;
	Dictionary<Value, int> mValueIds = new .() ~ delete _;
	public List<BasicBlock> mBlocks = new .() ~ delete _;
	Dictionary<BasicBlock, int> mGlobalBlockIds = new .() ~ delete _;

	public List<Comdat> mComdats = new .() ~ delete _;
	Dictionary<Comdat, int> mComdatIds = new .() ~ delete _;

	List<Metadata> mMetadata = new .() ~ delete _;
	Dictionary<Metadata, MetadataIndex> mMetadataIds = new .() ~ delete _;
	List<Metadata> mFunctionMetadata = new .() ~ delete _;
	Dictionary<int, MetadataRange> mFunctionRanges = new .() ~ delete _;
	int mNumStrings;
	/// The operands upstream gives a node.
	Dictionary<MDNode, List<Metadata>> mNodeOperands = new .() ~ DeleteDictionaryAndValues!(_);
	Dictionary<String, DIArgList> mArgLists = new .() ~ DeleteDictionaryAndKeys!(_);

	Dictionary<String, InlineAsm> mInlineAsm = new .() ~ DeleteDictionaryAndKeys!(_);

	public List<AttributeGroup> mGroups = new .() ~ delete _;
	Dictionary<AttributeGroup, int> mGroupIds = new .() ~ delete _;
	public List<AttributeList> mAttributeLists = new .() ~ delete _;
	Dictionary<ListKey, int> mListIds = new .() ~ delete _;
	/// Lists made for the attributes of global variables.
	List<AttributeList> mGlobalLists = new .() ~ DeleteContainerAndItems!(_);

	Dictionary<Instruction, int> mInstructionIds = new .() ~ delete _;

	int mNumModuleValues, mNumModuleMetadata;
	/// The values of the current function from mFirstConstant to mFirstInstruction are its constants.
	public int mFirstConstant, mFirstInstruction;

	public readonly bool mPreserveUseListOrder;
	/// The last one is written first.
	public List<UseListOrder> mUseListOrders = new .() ~ { for (let order in _) delete order.mShuffle; delete _; };

	public this(Module module, bool preserveUseListOrder)
	{
		mModule = module;
		mContext = module.mContext;
		mPreserveUseListOrder = preserveUseListOrder;
		if (preserveUseListOrder)
			UseListPrediction.Run(this, module);
		EnumerateModule();
	}

	// Upstream's view of the IR

	/// Splats of scalable vectors have no constant of their own upstream, and equal pieces of inline assembly are one value.
	public Value Lower(Value value)
	{
		if (let inlineAsm = value as InlineAsm)
		{
			let key = scope $"{inlineAsm.mFunctionType.mId},{inlineAsm.mSideEffect},{inlineAsm.mAlignStack},{inlineAsm.mIntelDialect},{inlineAsm.mCanThrow},{inlineAsm.mConstraints}\0{inlineAsm.mAsm}";
			if (mInlineAsm.TryGetValue(key, let known))
				return known;
			mInlineAsm[new .(key)] = inlineAsm;
			return value;
		}
		let splat = value as ConstantSplat;
		if (splat == null)
			return value;
		let type = splat.mType;
		let poison = mContext.GetPoison(type);
		let first = mContext.GetExpr(.InsertElement, type, scope Constant[](poison, (Constant)Lower(splat.Element), mContext.GetInt(mContext.Int64Type, 0)));
		let mask = scope List<int32>();
		mask.Resize((int)type.NumElements);
		return mContext.GetExpr(.ShuffleVector, type, scope Constant[](first, poison), .None, mask);
	}

	/// Kept as raw data, not as a list of constants.
	public static bool IsDataSequence(Constant constant)
	{
		let type = constant.mType;
		if (constant is ConstantString)
			return true;
		if (!(constant is ConstantAggregate) || !(type.IsArray || type.IsVector))
			return false;
		let element = type.ElementType;
		bool isInteger = element.IsIntegerOf(8) || element.IsIntegerOf(16) || element.IsIntegerOf(32) || element.IsIntegerOf(64);
		if (!isInteger && (element.mKind > .Double))
			return false;
		for (int i < constant.NumOperands)
		{
			let value = constant.GetOperand(i);
			if (isInteger ? !(value is ConstantInt) : !(value is ConstantFP))
				return false;
		}
		return true;
	}

	/// The mask as a constant vector.
	public Constant GetMask(IRType resultType, Span<int32> mask)
	{
		let type = mContext.GetVector(mContext.Int32Type, (uint64)mask.Length, resultType.IsScalableVector);
		if (resultType.IsScalableVector)
			return (mask[0] == 0) ? mContext.GetNull(type) : mContext.GetPoison(type);
		let lanes = scope List<Constant>();
		for (let lane in mask)
			lanes.Add((lane < 0) ? mContext.GetPoison(mContext.Int32Type) : mContext.GetInt(mContext.Int32Type, (uint64)lane));
		return mContext.GetAggregate(type, lanes);
	}

	/// The operands of an instruction in upstream's order. Phi nodes leave out their blocks, and switches their case values.
	public void GetOperands(Instruction inst, List<Value> operands)
	{
		switch (inst.mOpcode)
		{
		case .PHI:
			for (int i = 0; i < inst.NumOperands; i += 2)
				operands.Add(Lower(inst.GetOperand(i)));
		case .Switch:
			operands.Add(inst.GetOperand(0));
			for (int i = 1; i < inst.NumOperands; i += 2)
				operands.Add(inst.GetOperand(i));
		case .CleanupPad, .CatchPad:
			for (int i = 1; i < inst.NumOperands; i++)
				operands.Add(Lower(inst.GetOperand(i)));
			operands.Add(inst.GetOperand(0));
		default:
			for (int i < inst.NumOperands)
				operands.Add(Lower(inst.GetOperand(i)));
		}
	}

	/// Personality, prefix and prologue. Missing ones are null pointers if there is any.
	public void GetFunctionData(IRFunction func, List<Constant> data)
	{
		if ((func.Personality == null) && (func.PrefixData == null) && (func.PrologueData == null))
			return;
		for (let constant in Constant[?](func.Personality, func.PrefixData, func.PrologueData))
			data.Add((constant != null) ? (Constant)Lower(constant) : mContext.GetNull(mContext.GetPointer(0)));
	}

	public static void GetSortedMetadata(List<MDAttachment> attachments, List<MDAttachment> sorted)
	{
		if (attachments == null)
			return;
		// Few entries, and the order of equal kinds matters.
		for (let attachment in attachments)
		{
			int index = sorted.Count;
			while ((index > 0) && (sorted[index - 1].mKind > attachment.mKind))
				index--;
			sorted.Insert(index, attachment);
		}
	}

	/// Without the debug location.
	public static void GetSortedMetadata(Instruction inst, List<MDAttachment> sorted)
	{
		GetSortedMetadata(inst.mMetadata, sorted);
		while (!sorted.IsEmpty && (sorted[0].mKind == (int)MDKind.Dbg))
			sorted.RemoveAt(0);
	}

	/// Metadata that is equal upstream may be separate here.
	public Metadata Canonical(Metadata metadata)
	{
		if (let value = metadata as ValueAsMetadata)
			return mContext.GetValueMetadata(value.Value);
		if (let list = metadata as DIArgList)
		{
			let key = scope String();
			for (let arg in list.mArgs)
				key.AppendF($"{mContext.GetValueMetadata(arg.Value).mId},");
			if (mArgLists.TryGetValue(key, let known))
				return known;
			mArgLists[new .(key)] = list;
		}
		return metadata;
	}

	static bool IsLocal(ValueAsMetadata metadata) => !(metadata.Value is Constant);

	List<Metadata> GetNodeOperands(MDNode node)
	{
		if (mNodeOperands.TryGetValue(node, let known))
			return known;
		let operands = new List<Metadata>();
		mNodeOperands[node] = operands;
		if ((node.mKind != null) && !node.mKind.IsInline)
		{
			let record = DIRecord.Find(node.mKind);
			if (record != null)
			{
				for (let field in record.mOperands)
					operands.Add(Canonical(DIRecord.GetMetadata(mContext, node, node.mKind.mFields[field])));
			}
			else
				operands.Add(DIRecord.GetMetadata(mContext, node, node.mKind.mFields[node.mKind.IndexOf((node.mKind.mName == "DIEnumerator") ? "name" : "header")]));
		}
		for (let operand in node.mOperands)
			operands.Add(Canonical(operand));
		return operands;
	}

	// The module

	void EnumerateModule()
	{
		for (let global in mModule.mGlobals)
		{
			EnumerateValue(global);
			EnumerateType(global.mValueType);
		}
		for (let func in mModule.mFunctions)
		{
			EnumerateValue(func);
			EnumerateType(func.mValueType);
			EnumerateAttributes(func.mAttributes);
		}
		for (let globals in List<GlobalIndirect>[?](mModule.mAliases, mModule.mIFuncs))
		{
			for (let global in globals)
			{
				EnumerateValue(global);
				EnumerateType(global.mValueType);
			}
		}
		let firstConstant = mValues.Count;
		for (let global in mModule.mGlobals)
		{
			if (global.Initializer != null)
				EnumerateValue(Lower(global.Initializer));
			if (global.mAttributes != null)
			{
				let list = new AttributeList();
				mGlobalLists.Add(list);
				list.mFn = global.mAttributes;
				EnumerateAttributes(list);
			}
		}
		for (let globals in List<GlobalIndirect>[?](mModule.mAliases, mModule.mIFuncs))
		{
			for (let global in globals)
				EnumerateValue(global.Target);
		}
		let data = scope List<Constant>();
		for (let func in mModule.mFunctions)
			GetFunctionData(func, data);
		for (let constant in data)
			EnumerateValue(constant);
		EnumerateType(mContext.MetadataType);

		for (let named in mModule.mNamedMetadata)
		{
			for (let node in named.mOperands)
				EnumerateMetadata(0, node);
		}
		let attachments = scope List<MDAttachment>();
		void EnumerateAttachments(int func)
		{
			for (let attachment in attachments)
				EnumerateMetadata(func, attachment.mNode);
			attachments.Clear();
		}
		for (let global in mModule.mGlobals)
		{
			GetSortedMetadata(global.mMetadata, attachments);
			EnumerateAttachments(0);
		}
		for (let func in mModule.mFunctions)
		{
			for (let arg in func.mArgs)
				EnumerateType(arg.mType);
			let id = GetValueId(func) + 1;
			GetSortedMetadata(func.mMetadata, attachments);
			EnumerateAttachments(func.IsDeclaration ? 0 : id);
			for (let block in func.Blocks)
			{
				for (let inst in block.Instructions)
				{
					EnumerateInstruction(id, inst);
					GetSortedMetadata(inst, attachments);
					EnumerateAttachments(id);
					// The location has its own kind of record, which refers to the operands.
					let location = inst.GetMetadata((int)MDKind.Dbg);
					if (location != null)
					{
						for (let operand in GetNodeOperands(location))
							EnumerateMetadata(id, operand);
					}
				}
			}
		}
		for (let ifunc in mModule.mIFuncs)
		{
			GetSortedMetadata(ifunc.mMetadata, attachments);
			EnumerateAttachments(0);
		}
		OptimizeConstants(firstConstant, mValues.Count);
		OrganizeMetadata();
	}

	/// The types and metadata an instruction uses, apart from its attachments.
	void EnumerateInstruction(int func, Instruction inst)
	{
		void EnumerateNonLocal(Metadata metadata)
		{
			if (let list = metadata as DIArgList)
			{
				for (let arg in list.mArgs)
				{
					if (!IsLocal(arg))
						EnumerateMetadata(func, arg);
				}
				return;
			}
			let value = metadata as ValueAsMetadata;
			if ((value == null) || !IsLocal(value))
				EnumerateMetadata(func, metadata);
		}

		if (inst.mDbgRecords != null)
		{
			for (let record in inst.mDbgRecords)
			{
				let args = record.mArgs;
				if (record.mKind == "label")
				{
					EnumerateMetadata(func, args[0]);
					EnumerateMetadata(func, args[1]);
					continue;
				}
				EnumerateNonLocal(args[0]);
				EnumerateMetadata(func, args[2]);
				EnumerateMetadata(func, args[1]);
				EnumerateMetadata(func, args.Back);
				if (record.mKind == "assign")
				{
					EnumerateNonLocal(args[4]);
					EnumerateMetadata(func, args[3]);
					EnumerateMetadata(func, args[5]);
				}
			}
		}
		let operands = scope List<Value>();
		GetOperands(inst, operands);
		for (let operand in operands)
		{
			if (let metadata = operand as MetadataAsValue)
				EnumerateNonLocal(metadata.mMetadata);
			else
				EnumerateOperandType(operand);
		}
		if (let shuffle = inst as ShuffleVectorInst)
			EnumerateType(GetMask(shuffle.mType, shuffle.mMask).mType);
		else if (let gep = inst as GetElementPtrInst)
			EnumerateType(gep.mSourceType);
		else if (let alloca = inst as AllocaInst)
			EnumerateType(alloca.mAllocatedType);
		EnumerateType(inst.mType);
		if (let call = inst as CallBase)
		{
			EnumerateAttributes(call.mAttributes);
			EnumerateType(call.mFunctionType);
		}
	}

	// Types

	public int GetTypeId(IRType type) => mTypeIds[type.mId] - 1;

	void EnumerateType(IRType type)
	{
		while (mTypeIds.Count <= type.mId)
			mTypeIds.Add(0);
		if (mTypeIds[type.mId] != 0)
			return;
		if (type.IsStruct && !type.mLiteral)
			mTypeIds[type.mId] = -1;
		for (let part in type.mContained)
			EnumerateType(part);
		// A recursive type can have been reached another way by now.
		if (mTypeIds[type.mId] > 0)
			return;
		mTypes.Add(type);
		mTypeIds[type.mId] = mTypes.Count;
	}

	/// Bits that hold the number of any type.
	public int TypeIdWidth => Log2Ceil((uint64)mTypes.Count + 1);

	public static int Log2Ceil(uint64 value)
	{
		int bits = 0;
		while (((uint64)1 << bits) < value)
			bits++;
		return bits;
	}

	/// The types inside a constant that is not numbered yet.
	void EnumerateOperandType(Value value)
	{
		EnumerateType(value.mType);
		let constant = value as Constant;
		if ((constant == null) || mValueIds.ContainsKey(constant) || (constant is GlobalValue) || IsDataSequence(constant))
			return;
		for (int i < constant.NumOperands)
		{
			let operand = constant.mOperands[i].mValue;
			if (!(operand is BasicBlock))
				EnumerateOperandType(Lower(operand));
		}
		if (let expr = constant as ConstantExpr)
		{
			if (expr.mMask != null)
				EnumerateOperandType(GetMask(expr.mType, expr.mMask));
			if (expr.mSourceType != null)
				EnumerateType(expr.mSourceType);
		}
	}

	// Attributes

	public int GetAttributeListId(AttributeList list)
	{
		if (mListIds.TryGetValue(.() { mList = list }, let id))
			return id;
		return 0;
	}

	public int GetGroupId(AttributeGroup group) => mGroupIds[group];

	public static void GetGroups(AttributeList list, List<AttributeGroup> groups)
	{
		if (list.mFn != null)
			groups.Add(.() { mIndex = uint32.MaxValue, mSet = list.mFn });
		if (list.mRet != null)
			groups.Add(.() { mIndex = 0, mSet = list.mRet });
		for (let set in list.mParams)
		{
			if (set != null)
				groups.Add(.() { mIndex = (uint32)@set.Index + 1, mSet = set });
		}
	}

	void EnumerateAttributes(AttributeList list)
	{
		let groups = scope List<AttributeGroup>();
		GetGroups(list, groups);
		if (groups.IsEmpty)
			return;
		if (mListIds.TryAdd(.() { mList = list }, mAttributeLists.Count + 1))
			mAttributeLists.Add(list);
		for (let group in groups)
		{
			if (!mGroupIds.TryAdd(group, mGroups.Count + 1))
				continue;
			mGroups.Add(group);
			for (let attr in group.mSet.mAttrs)
			{
				if (attr.mType != null)
					EnumerateType(attr.mType);
			}
		}
	}

	// Values

	/// The number a record uses for a value or, wrapped as a value, for metadata.
	public int GetValueId(Value value)
	{
		if (let metadata = value as MetadataAsValue)
			return GetMetadataId(metadata.mMetadata);
		return mValueIds[value] - 1;
	}

	void EnumerateValue(Value value)
	{
		if (mValueIds.TryGetValue(value, let known))
		{
			mValues[known - 1].mUses++;
			return;
		}
		if (let object = value as GlobalObject)
		{
			if ((object.mComdat != null) && mComdatIds.TryAdd(object.mComdat, mComdats.Count + 1))
				mComdats.Add(object.mComdat);
		}
		EnumerateType(value.mType);
		let constant = value as Constant;
		if ((constant != null) && !(constant is GlobalValue) && !IsDataSequence(constant))
		{
			// Operands first, so that the reader sees few forward references.
			for (int i < constant.NumOperands)
			{
				let operand = constant.mOperands[i].mValue;
				if (!(operand is BasicBlock))
					EnumerateValue(Lower(operand));
			}
			if (let expr = constant as ConstantExpr)
			{
				if (expr.mMask != null)
					EnumerateValue(GetMask(expr.mType, expr.mMask));
				if (expr.mSourceType != null)
					EnumerateType(expr.mSourceType);
			}
		}
		mValues.Add((value, 1));
		mValueIds[value] = mValues.Count;
	}

	/// Starts at one.
	public int GetComdatId(Comdat comdat) => mComdatIds[comdat];

	/// Groups constants by type, the most used ones first, with integers in front.
	void OptimizeConstants(int first, int end)
	{
		// Predicted use lists depend on the order in which constants are read.
		if ((end - first <= 1) || mPreserveUseListOrder)
			return;
		let order = scope List<(bool mIsInt, int mType, int mUses, int mIndex)>();
		for (int i = first; i < end; i++)
		{
			let (value, uses) = mValues[i];
			order.Add((value.mType.IsIntOrIntVector, GetTypeId(value.mType), uses, i));
		}
		order.Sort(scope (a, b) =>
			{
				if (a.mIsInt != b.mIsInt)
					return a.mIsInt ? -1 : 1;
				if (a.mType != b.mType)
					return a.mType <=> b.mType;
				if (a.mUses != b.mUses)
					return b.mUses <=> a.mUses;
				return a.mIndex <=> b.mIndex;
			});
		let sorted = scope List<(Value, int)>();
		for (let entry in order)
			sorted.Add(mValues[entry.mIndex]);
		for (let entry in sorted)
		{
			mValues[first + @entry.Index] = entry;
			mValueIds[entry.0] = first + @entry.Index + 1;
		}
	}

	/// The number of a block within its function.
	public int GetGlobalBlockId(BasicBlock block)
	{
		if (!mGlobalBlockIds.TryGetValue(block, var id))
		{
			int index = 0;
			for (let other in block.mFunc.Blocks)
				mGlobalBlockIds[other] = index++;
			id = mGlobalBlockIds[block];
		}
		return id;
	}

	// Metadata

	public Span<Metadata> Strings => ((Span<Metadata>)mMetadata).Slice(mNumModuleMetadata, mNumStrings);
	public Span<Metadata> NonStrings => ((Span<Metadata>)mMetadata).Slice(mNumModuleMetadata + mNumStrings);
	public bool HasMetadata => mMetadata.Count > mNumModuleMetadata;

	/// The number plus one, or 0 for null.
	public int GetMetadataOrNullId(Metadata metadata) => (metadata != null) ? mMetadataIds[Canonical(metadata)].mId : 0;
	public int GetMetadataId(Metadata metadata) => GetMetadataOrNullId(metadata) - 1;

	/// Numbers metadata with everything it refers to, operands first. Distinct nodes used by uniqued ones wait until the uniqued
	/// ones around them are done, since the reader handles forward references to distinct nodes better.
	void EnumerateMetadata(int func, Metadata metadata)
	{
		let delayed = scope List<MDNode>();
		let stack = scope List<(MDNode mNode, int mNext)>();
		let root = AddMetadata(func, Canonical(metadata));
		if (root != null)
			stack.Add((root, 0));
		while (!stack.IsEmpty)
		{
			let node = stack.Back.mNode;
			let operands = GetNodeOperands(node);
			MDNode found = null;
			while ((found == null) && (stack.Back.mNext < operands.Count))
				found = AddMetadata(func, operands[stack.Back.mNext++]);
			if (found != null)
			{
				if (found.mDistinct && !node.mDistinct)
					delayed.Add(found);
				else
					stack.Add((found, 0));
				continue;
			}
			stack.PopBack();
			mMetadata.Add(node);
			mMetadataIds[node].mId = mMetadata.Count;
			if (stack.IsEmpty || stack.Back.mNode.mDistinct)
			{
				for (let distinct in delayed)
					stack.Add((distinct, 0));
				delayed.Clear();
			}
		}
	}

	/// Returns a node that is new, whose operands have to be visited before it gets a number.
	MDNode AddMetadata(int func, Metadata metadata)
	{
		if (metadata == null)
			return null;
		if (mMetadataIds.TryGetValue(metadata, let known))
		{
			if ((known.mFunc != 0) && (known.mFunc != func))
				DropFunction(metadata);
			return null;
		}
		mMetadataIds[metadata] = .() { mFunc = func };
		if (let node = metadata as MDNode)
			return node;
		mMetadata.Add(metadata);
		mMetadataIds[metadata].mId = mMetadata.Count;
		if (let value = metadata as ValueAsMetadata)
			EnumerateValue(Lower(value.Value));
		return null;
	}

	/// Moves metadata and what it refers to from a function to the module.
	void DropFunction(Metadata metadata)
	{
		let worklist = scope List<MDNode>();
		void Push(Metadata entry)
		{
			MetadataIndex index = default;
			if ((entry == null) || !mMetadataIds.TryGetValue(entry, out index) || (index.mFunc == 0))
				return;
			index.mFunc = 0;
			mMetadataIds[entry] = index;
			// The operands of nodes without a number do not have entries yet.
			let node = entry as MDNode;
			if ((index.mId != 0) && (node != null))
				worklist.Add(node);
		}
		Push(metadata);
		while (!worklist.IsEmpty)
		{
			for (let operand in GetNodeOperands(worklist.PopBack()))
				Push(operand);
		}
	}

	void EnumerateLocalMetadata(int func, Metadata metadata)
	{
		if (mMetadataIds.ContainsKey(metadata))
			return;
		if (let list = metadata as DIArgList)
		{
			for (let arg in list.mArgs)
			{
				if (!IsLocal(arg))
					EnumerateMetadata(func, arg);
			}
		}
		mMetadata.Add(metadata);
		mMetadataIds[metadata] = .() { mFunc = func, mId = mMetadata.Count };
		if (let value = metadata as ValueAsMetadata)
			EnumerateValue(value.Value);
	}

	/// Orders metadata by function, strings and values first, and splits off what single functions use.
	void OrganizeMetadata()
	{
		static int TypeOrder(Metadata metadata)
		{
			if (metadata is MDString)
				return 0;
			let node = metadata as MDNode;
			return (node == null) ? 1 : node.mDistinct ? 2 : 3;
		}
		let order = scope List<(int mFunc, int mType, int mId)>();
		for (let metadata in mMetadata)
			order.Add((mMetadataIds[metadata].mFunc, TypeOrder(metadata), @metadata.Index));
		order.Sort(scope (a, b) => (a.mFunc != b.mFunc) ? a.mFunc <=> b.mFunc : (a.mType != b.mType) ? a.mType <=> b.mType : a.mId <=> b.mId);
		let old = scope List<Metadata>(mMetadata.GetEnumerator());
		mMetadata.Clear();
		MetadataRange range = default;
		for (let entry in order)
		{
			let metadata = old[entry.mId];
			let isString = metadata is MDString;
			if (entry.mFunc == 0)
			{
				mMetadata.Add(metadata);
				if (isString)
					mNumStrings++;
				mMetadataIds[metadata].mId = mMetadata.Count;
				continue;
			}
			if ((@entry.Index > 0) && (order[@entry.Index - 1].mFunc != entry.mFunc))
				range = .() { mFirst = mFunctionMetadata.Count };
			mFunctionMetadata.Add(metadata);
			if (isString)
				range.mNumStrings++;
			range.mLast = mFunctionMetadata.Count;
			mFunctionRanges[entry.mFunc] = range;
			mMetadataIds[metadata].mId = mMetadata.Count + range.mLast - range.mFirst;
		}
	}

	// Functions

	public void SetInstructionId(Instruction inst) => mInstructionIds[inst] = mInstructionIds.Count;
	public int GetInstructionId(Instruction inst) => mInstructionIds[inst];

	public void IncorporateFunction(IRFunction func)
	{
		// Clearing would take as long as the largest function so far.
		delete mInstructionIds;
		mInstructionIds = new .();
		mNumModuleValues = mValues.Count;
		mNumModuleMetadata = mMetadata.Count;
		let funcId = GetValueId(func) + 1;
		mFunctionRanges.TryGetValue(funcId, let range);
		mNumStrings = range.mNumStrings;
		for (int i = range.mFirst; i < range.mLast; i++)
			mMetadata.Add(mFunctionMetadata[i]);

		for (let arg in func.mArgs)
			EnumerateValue(arg);
		mFirstConstant = mValues.Count;
		let operands = scope List<Value>();
		for (let block in func.Blocks)
		{
			for (let inst in block.Instructions)
			{
				operands.Clear();
				GetOperands(inst, operands);
				for (let operand in operands)
				{
					if (((operand is Constant) && !(operand is GlobalValue)) || (operand is InlineAsm))
						EnumerateValue(operand);
				}
				if (let shuffle = inst as ShuffleVectorInst)
					EnumerateValue(GetMask(shuffle.mType, shuffle.mMask));
				if (inst.mOpcode == .Switch)
				{
					for (int i = 2; i < inst.NumOperands; i += 2)
						EnumerateValue(inst.GetOperand(i));
				}
			}
			mBlocks.Add(block);
			mValueIds[block] = mBlocks.Count;
		}
		OptimizeConstants(mFirstConstant, mValues.Count);
		mFirstInstruction = mValues.Count;

		let locals = scope List<Metadata>();
		let lists = scope List<Metadata>();
		void AddLocals(Metadata metadata)
		{
			if (let list = metadata as DIArgList)
			{
				lists.Add(Canonical(list));
				for (let arg in list.mArgs)
				{
					if (IsLocal(arg))
						locals.Add(Canonical(arg));
				}
			}
			else if (let value = metadata as ValueAsMetadata)
			{
				if (IsLocal(value))
					locals.Add(Canonical(value));
			}
		}
		for (let block in func.Blocks)
		{
			for (let inst in block.Instructions)
			{
				if (inst is CallBase)
				{
					for (int i < inst.NumOperands)
					{
						if (let metadata = inst.GetOperand(i) as MetadataAsValue)
							AddLocals(metadata.mMetadata);
					}
				}
				if (inst.mDbgRecords != null)
				{
					for (let record in inst.mDbgRecords)
					{
						if (record.mKind == "label")
							continue;
						AddLocals(record.mArgs[0]);
						if (record.mKind == "assign")
							AddLocals(record.mArgs[4]);
					}
				}
				if (!inst.mType.IsVoid)
					EnumerateValue(inst);
			}
		}
		// Lists cannot have forward references, so they come last.
		for (let metadata in locals)
			EnumerateLocalMetadata(funcId, metadata);
		for (let metadata in lists)
			EnumerateLocalMetadata(funcId, metadata);
	}

	public void PurgeFunction()
	{
		for (int i = mNumModuleValues; i < mValues.Count; i++)
			mValueIds.Remove(mValues[i].mValue);
		for (int i = mNumModuleMetadata; i < mMetadata.Count; i++)
			mMetadataIds.Remove(mMetadata[i]);
		for (let block in mBlocks)
			mValueIds.Remove(block);
		mValues.Count = mNumModuleValues;
		mMetadata.Count = mNumModuleMetadata;
		mBlocks.Clear();
		mNumStrings = 0;
	}
}
