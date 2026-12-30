// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/Analysis/BasicAliasAnalysis.cpp
using System;
using System.Collections;
using System.Diagnostics;
using BeefLLVM.ADT;
using BeefLLVM.IR;
using BeefLLVM.Support;

namespace BeefLLVM.Analysis;

/// Aliasing by looking at how pointers are computed: different objects, offsets into the same one, and objects that nobody
/// else knows about.
class BasicAA : AliasAnalysis
{
	/// Steps from a pointer towards the object it points into.
	const int cMaxLookup = 10;

	IRFunction mFunc;
	DataLayout mLayout;
	TargetLibraryInfo mLibrary;
	AssumptionCache mAssumptions;
	DominatorTree mTree;

	public this(IRFunction func, TargetLibraryInfo library, AssumptionCache assumptions, DominatorTree tree)
	{
		mFunc = func;
		mLayout = func.mModule.mDataLayout;
		mLibrary = library;
		mAssumptions = assumptions;
		mTree = tree;
	}

	DominatorTree GetTree(AAQuery query) => query.mUseTree ? mTree : null;
	bool IsNullDefined(int addressSpace = 0) => (addressSpace != 0) || mFunc.mAttributes.HasFn(.NullPointerIsValid);
	bool GetObjectSize(Value object, bool roundToAlign, out uint64 size) =>
		MemoryBuiltins.GetObjectSize(object, mLayout, mLibrary, IsNullDefined(), roundToAlign, out size);

	// Pointers as base + offset + sum of (index * scale)

	/// zext(sext(trunc(value))).
	struct CastedValue
	{
		public Value mValue;
		public int mZExtBits, mSExtBits, mTruncBits;
		/// The result of trunc is known not to be negative, so that sext and zext are the same.
		public bool mIsNonNegative;

		public this(Value value, int zextBits = 0, int sextBits = 0, int truncBits = 0, bool isNonNegative = false)
		{
			mValue = value;
			mZExtBits = zextBits;
			mSExtBits = sextBits;
			mTruncBits = truncBits;
			mIsNonNegative = isNonNegative;
		}

		public int Width => mValue.mType.BitWidth - mTruncBits + mZExtBits + mSExtBits;
		public Self WithValue(Value value, bool preserveNonNegative) =>
			.(value, mZExtBits, mSExtBits, mTruncBits, mIsNonNegative && preserveNonNegative);

		/// For a value that is an extension of source.
		public Self WithExtOf(Value source, bool isSigned, bool isNonNegative)
		{
			let extendBy = mValue.mType.BitWidth - source.mType.BitWidth;
			// The bits are cut off again.
			if (extendBy <= mTruncBits)
				return .(source, mZExtBits, mSExtBits, mTruncBits - extendBy, mIsNonNegative);
			let more = extendBy - mTruncBits;
			if (isSigned)
				return .(source, mZExtBits, mSExtBits + more, 0, mIsNonNegative);
			// zext(sext(zext)) is one zext.
			return .(source, mZExtBits + mSExtBits + more, 0, 0, isNonNegative);
		}

		public APInt Evaluate(APInt value)
		{
			var result = value;
			if (mTruncBits != 0)
				result = result.Trunc(result.Width - mTruncBits);
			if (mSExtBits != 0)
				result = result.SExt(result.Width + mSExtBits);
			if (mZExtBits != 0)
				result = result.ZExt(result.Width + mZExtBits);
			return result;
		}

		public ConstantRange Evaluate(ConstantRange range)
		{
			var result = range;
			if (mTruncBits != 0)
				result = result.Truncate(result.BitWidth - mTruncBits);
			if (mIsNonNegative && !result.IsAllNonNegative)
				result = result.IntersectWith(.(APInt.Zero(result.BitWidth), APInt.SignedMin(result.BitWidth)));
			if (mSExtBits != 0)
				result = result.SignExtend(result.BitWidth + mSExtBits);
			if (mZExtBits != 0)
				result = result.ZeroExtend(result.BitWidth + mZExtBits);
			return result;
		}

		/// ext(x op y) is the same as ext(x) op ext(y).
		public bool CanDistributeOver(bool nuw, bool nsw) => ((mZExtBits == 0) || nuw) && ((mSExtBits == 0) || nsw);

		public bool HasSameCastsAs(Self other)
		{
			if (mValue.mType != other.mValue.mType)
				return false;
			if ((mZExtBits == other.mZExtBits) && (mSExtBits == other.mSExtBits) && (mTruncBits == other.mTruncBits))
				return true;
			return (mIsNonNegative || other.mIsNonNegative) && (mZExtBits + mSExtBits == other.mZExtBits + other.mSExtBits)
				&& (mTruncBits == other.mTruncBits);
		}
	}

	/// value * scale + offset.
	struct LinearExpression
	{
		public CastedValue mValue;
		public APInt mScale, mOffset;
		/// No operation on the way wraps.
		public bool mNUW, mNSW;

		public this(CastedValue value) : this(value, APInt.One(value.Width), APInt.Zero(value.Width)) { }

		public this(CastedValue value, APInt scale, APInt offset, bool nuw = true, bool nsw = true)
		{
			mValue = value;
			mScale = scale;
			mOffset = offset;
			mNUW = nuw;
			mNSW = nsw;
		}

		public Self Multiply(APInt factor, bool nuw, bool nsw)
		{
			// (x * scale + offset) * factor may be free of signed wrap while the product of the parts is not.
			return .(mValue, mScale * factor, mOffset * factor, mNUW && (factor.IsOne || nuw), mNSW && (factor.IsOne || (nsw && mOffset.IsZero)));
		}
	}

	static LinearExpression GetLinearExpression(CastedValue value, int depth = 0)
	{
		if (depth == 6)
			return .(value);
		if (let constant = value.mValue as ConstantInt)
			return .(value, APInt.Zero(value.Width), value.Evaluate(constant.mValue));
		let inst = value.mValue as Instruction;
		if (inst == null)
			return .(value);
		switch (inst.mOpcode)
		{
		case .ZExt: return GetLinearExpression(value.WithExtOf(inst.GetOperand(0), false, inst.mFlags.HasFlag(.NonNeg)), depth + 1);
		case .SExt: return GetLinearExpression(value.WithExtOf(inst.GetOperand(0), true, false), depth + 1);
		case .Add, .Sub, .Mul, .Shl, .Or:
		default: return .(value);
		}
		let constant = inst.GetOperand(1) as ConstantInt;
		if (constant == null)
			return .(value);
		let isOr = inst.mOpcode == .Or;
		if (isOr && !inst.mFlags.HasFlag(.Disjoint))
			return .(value);
		let rhs = value.Evaluate(constant.mValue);
		bool nuw = isOr || inst.mFlags.HasFlag(.NUW), nsw = isOr || inst.mFlags.HasFlag(.NSW);
		if (!value.CanDistributeOver(nuw, nsw))
			return .(value);
		// The operation without wrap has more bits.
		if (value.mTruncBits != 0)
			nuw = nsw = false;

		LinearExpression Inner(bool preserveNonNegative) => GetLinearExpression(value.WithValue(inst.GetOperand(0), preserveNonNegative), depth + 1);
		LinearExpression result;
		switch (inst.mOpcode)
		{
		case .Mul: return Inner(false).Multiply(rhs, nuw, nsw);
		case .Sub:
			result = Inner(false);
			result.mOffset -= rhs;
			nuw = false;
		case .Shl:
			// The value is poison then, and may be anything.
			if (rhs.LimitedValue() > (uint64)value.Width)
				return .(value);
			result = Inner(nsw);
			let amount = (int)rhs.LimitedValue();
			result.mOffset = result.mOffset.Shl(amount);
			result.mScale = result.mScale.Shl(amount);
		default:
			result = Inner(false);
			result.mOffset += rhs;
		}
		result.mNUW &= nuw;
		result.mNSW &= nsw;
		return result;
	}

	struct VariableIndex
	{
		public CastedValue mValue;
		public APInt mScale;
		public Instruction mContext;
		/// value * scale does not wrap.
		public bool mNSW;
		/// Subtracted instead of added.
		public bool mIsNegated;

		public this(CastedValue value, APInt scale, Instruction context, bool nsw, bool isNegated)
		{
			mValue = value;
			mScale = scale;
			mContext = context;
			mNSW = nsw;
			mIsNegated = isNegated;
		}

		public bool HasNegatedScaleOf(Self other) => (mIsNegated == other.mIsNegated) ? mScale == -other.mScale : mScale == other.mScale;
	}

	class DecomposedGEP
	{
		public Value mBase;
		/// All offsets have the width of indices of the address space.
		public APInt mOffset;
		public List<VariableIndex> mIndices = new .() ~ delete _;
		public InstFlags mFlags = .InBounds | .NUSW | .NUW;
	}

	static bool AreBothVScale(Value a, Value b) => IsVScale(a) && IsVScale(b);
	static bool IsVScale(Value value) => (value is CallBase) && (((CallBase)value).IntrinsicBase == "llvm.vscale");

	DecomposedGEP Decompose(Value pointer)
	{
		let context = pointer as Instruction;
		let width = mLayout.IndexBits(pointer.mType.AddressSpace);
		let result = new DecomposedGEP();
		result.mOffset = APInt.Zero(width);
		var value = pointer;
		for (int steps < cMaxLookup)
		{
			result.mBase = value;
			if (let alias = value as GlobalIndirect)
			{
				if (alias.mIsIFunc || alias.IsInterposable)
					return result;
				value = alias.Target;
				continue;
			}
			let user = value as User;
			let opcode = user?.OperatorOpcode;
			if (opcode == null)
				return result;
			if ((opcode == .BitCast) || (opcode == .AddrSpaceCast))
			{
				let source = user.GetOperand(0);
				if (!source.mType.IsPointer || (mLayout.IndexBits(source.mType.AddressSpace) != width))
					return result;
				value = source;
				continue;
			}
			if (!GEPOperator.Match(value, let gep))
			{
				Value next = null;
				if (let phi = value as PHINode)
				{
					// Phi nodes with one entry come from LCSSA form.
					if (phi.NumIncoming == 1)
						next = phi.GetIncomingValue(0);
				}
				else if (let call = value as CallBase)
					next = ValueTracking.GetArgumentAliasingToReturnedPointer(call, false);
				if (next == null)
					return result;
				value = next;
				continue;
			}
			if (!AddIndices(result, gep, width, context))
				return result;
			value = gep.Pointer;
		}
		result.mBase = value;
		return result;
	}

	/// Fails for scalable types, maybe after some of the indices.
	bool AddIndices(DecomposedGEP result, GEPOperator gep, int width, Instruction context)
	{
		result.mFlags &= gep.mFlags;
		var type = gep.mSourceType;
		for (int i < gep.NumIndices)
		{
			let index = gep.GetIndex(i);
			let container = type;
			if ((i > 0) && container.IsStruct)
			{
				let field = (int)((ConstantInt)index).ZExtValue;
				type = container.GetTypeAtIndex((.)field);
				if (field != 0)
					result.mOffset += APInt(width, mLayout.GetStructLayout(container).mOffsets[field]);
				continue;
			}
			if (i > 0)
				type = container.GetTypeAtIndex(0);
			let constant = index as ConstantInt;
			if ((constant != null) && constant.IsNullValue)
				continue;
			if (type.IsScalable)
				return false;
			let stride = APInt(width, (container.IsVector && (i > 0)) ? mLayout.StoreSize(type) : mLayout.AllocSize(type));
			if (constant != null)
			{
				result.mOffset += stride * constant.mValue.SExtOrTrunc(width);
				continue;
			}

			let nusw = gep.IsInBounds || gep.mFlags.HasFlag(.NUSW), nuw = gep.mFlags.HasFlag(.NUW);
			let indexWidth = index.mType.BitWidth;
			var linear = GetLinearExpression(.(index, 0, Math.Max(width - indexWidth, 0), Math.Max(indexWidth - width, 0), nusw && nuw));
			linear = linear.Multiply(stride, nuw, nusw);
			result.mOffset += linear.mOffset;
			var scale = linear.mScale;
			if (!linear.mNUW)
				result.mFlags &= ~.NUW;
			// Fold x * a + x * b.
			for (int j < result.mIndices.Count)
			{
				let other = result.mIndices[j];
				if (((other.mValue.mValue != linear.mValue.mValue) && !AreBothVScale(other.mValue.mValue, linear.mValue.mValue))
					|| !other.mValue.HasSameCastsAs(linear.mValue))
					continue;
				scale += other.mScale;
				linear.mNSW = false;
				result.mIndices.RemoveAt(j);
				break;
			}
			if (!scale.IsZero)
				result.mIndices.Add(.(linear.mValue, scale, context, linear.mNSW, false));
		}
		return true;
	}

	/// Leaves the distance of the pointers, apart from their bases, in dest.
	void Subtract(DecomposedGEP dest, DecomposedGEP source, AAQuery query)
	{
		// Without unsigned wrap, the difference is only known not to wrap as long as it is not negative.
		if (dest.mOffset.ULt(source.mOffset))
			dest.mFlags &= ~.NUW;
		dest.mOffset -= source.mOffset;
		for (let sub in source.mIndices)
		{
			bool isFound = false;
			for (int i < dest.mIndices.Count)
			{
				var index = dest.mIndices[i];
				if ((!IsSameInCycles(index.mValue.mValue, sub.mValue.mValue, query) && !AreBothVScale(index.mValue.mValue, sub.mValue.mValue))
					|| !index.mValue.HasSameCastsAs(sub.mValue))
					continue;
				if (index.mIsNegated)
				{
					index.mScale = -index.mScale;
					index.mIsNegated = false;
					index.mNSW = false;
				}
				if (index.mScale == sub.mScale)
					dest.mIndices.RemoveAt(i);
				else
				{
					if (index.mScale.ULt(sub.mScale))
						dest.mFlags &= ~.NUW;
					index.mScale -= sub.mScale;
					index.mNSW = false;
					dest.mIndices[i] = index;
				}
				isFound = true;
				break;
			}
			if (isFound)
				continue;
			dest.mIndices.Add(.(sub.mValue, sub.mScale, sub.mContext, sub.mNSW, true));
			dest.mFlags &= ~.NUW;
		}
	}

	/// The same SSA value stands for the same address, also when the accesses belong to different iterations.
	bool IsSameInCycles(Value a, Value b, AAQuery query)
	{
		if (a != b)
			return false;
		if (!query.mMayBeCrossIteration)
			return true;
		let inst = a as Instruction;
		return (inst == null) || inst.mParent.IsEntry || !Reachability.IsInCycle(inst, GetTree(query));
	}

	// Calls

	public override ModRefInfo GetModRefInfoMask(MemoryLocation location, AAQuery query, bool ignoreLocals)
	{
		int maxLookup = 8;
		let visited = scope HashSet<Value>();
		let worklist = scope List<Value>() { location.mPtr };
		ModRefInfo result = .NoModRef;
		repeat
		{
			let value = ValueTracking.GetUnderlyingObject(worklist.PopBack());
			if (!visited.Add(value))
				continue;
			if (ignoreLocals && (value is AllocaInst))
				continue;
			// Nobody else may write to memory that a noalias argument only reads.
			if (let argument = value as Argument)
			{
				let attributes = argument.mFunc.mAttributes.GetParam(argument.mIndex);
				if ((attributes?.Get(.NoAlias) != null) && ((attributes.Get(.ReadOnly) != null) || (attributes.Get(.ReadNone) != null)))
				{
					result |= .Ref;
					continue;
				}
			}
			if (let global = value as GlobalVariable)
			{
				if (!global.mIsConstant)
					return .ModRef;
				continue;
			}
			if (let phi = value as PHINode)
			{
				if (phi.NumIncoming > maxLookup)
					return .ModRef;
				for (int i < phi.NumIncoming)
					worklist.Add(phi.GetIncomingValue(i));
				continue;
			}
			let inst = value as Instruction;
			if (inst?.mOpcode == .Select)
			{
				worklist.Add(inst.GetOperand(1));
				worklist.Add(inst.GetOperand(2));
				continue;
			}
			return .ModRef;
		}
		while (!worklist.IsEmpty && (--maxLookup != 0));
		return worklist.IsEmpty ? result : .ModRef;
	}

	public override ModRefEffects GetEffects(CallBase call, AAQuery query)
	{
		let own = call.mAttributes.mFn?.Get(.Memory);
		var result = (own != null) ? ModRefEffects(own.mInt) : ModRefEffects.Unknown;
		if (let func = call.Callee as IRFunction)
		{
			var effects = query.mAA.GetEffects(func);
			// Operand bundles may have effects that the function has not.
			if (call.HasReadingBundles)
				effects |= .ReadOnly;
			if (call.HasClobberingBundles)
				effects |= .WriteOnly;
			if (call.IsVolatileIntrinsic)
				effects |= .InaccessibleMemOnly();
			result &= effects;
		}
		return result;
	}

	public override ModRefEffects GetEffects(IRFunction func)
	{
		// They are only marked as writing to keep them in order with other control flow.
		if ((func.mIntrinsic != null) && (func.Name.StartsWith("llvm.experimental.guard") || func.Name.StartsWith("llvm.experimental.deoptimize")))
			return .ReadOnly | .InaccessibleMemOnly();
		let attr = func.mAttributes.mFn?.Get(.Memory);
		return (attr != null) ? ModRefEffects(attr.mInt) : ModRefEffects.Unknown;
	}

	public override ModRefInfo GetArgModRefInfo(CallBase call, int index)
	{
		if (index < call.mNumArgs)
		{
			if (call.ParamHasAttr(index, .ReadNone))
				return .NoModRef;
			if (call.ParamHasAttr(index, .WriteOnly))
				return .Mod;
		}
		return call.OnlyReadsMemory(index) ? .Ref : .ModRef;
	}

	static bool HasByValArgument(CallBase call)
	{
		for (int i < call.mNumArgs)
		{
			if (call.mAttributes.HasParam(i, .ByVal))
				return true;
		}
		return false;
	}

	public override ModRefInfo GetModRefInfo(CallBase call, MemoryLocation location, AAQuery query)
	{
		let object = ValueTracking.GetUnderlyingObject(location.mPtr);
		if (let alloca = object as AllocaInst)
		{
			// The frame is gone when a tail call runs.
			if ((call.mOpcode == .Call) && ((call.mTailKind == .Tail) || (call.mTailKind == .MustTail)) && !HasByValArgument(call))
				return .NoModRef;
			// Frees dynamic allocas.
			if (!alloca.IsStatic && (call.IntrinsicBase == "llvm.stackrestore"))
				return .Mod;
		}
		let effects = query.mAA.GetEffects(call, query).Without(.InaccessibleMem);
		if (effects.DoesNotAccessMemory)
			return .NoModRef;
		ModRefInfo argAccess = effects[.ArgMem], errnoAccess = effects[.ErrnoMem], otherAccess = effects[.Other];

		// Memory that the function got for itself and told nobody about can only be reached through arguments. A call that
		// returns twice may see it, unless it is on the stack.
		if (!otherAccess.IsNone && !(object is Constant) && (call != object)
			&& ((object is AllocaInst) || !(call.HasFnAttr(.ReturnsTwice))))
		{
			let captured = query.mCaptures.GetCapturesBefore(object, call, false);
			if (!captured.Anything)
				otherAccess = .NoModRef;
			else if ((captured & .Provenance) == .ReadProvenance)
				otherAccess = .Ref;
		}

		if ((argAccess | otherAccess) != otherAccess)
		{
			ModRefInfo found = .NoModRef;
			for (int i < call.NumOperands)
			{
				let arg = call.GetOperand(i);
				if (!call.IsDataOperand(i) || !arg.mType.IsPointer)
					continue;
				let argLocation = (i < call.mNumArgs) ? MemoryLocation.GetForArgument(call, i, mLibrary) : MemoryLocation.GetBeforeOrAfter(arg);
				if (query.mAA.Alias(argLocation, location, query, call) != .NoAlias)
					found |= argAccess & query.mAA.GetArgModRefInfo(call, i);
				if (found == argAccess)
					break;
			}
			argAccess = found;
		}

		ModRefInfo result = argAccess | otherAccess;
		if (((errnoAccess | result) != result) && (query.mAA.AliasErrno(location, call.Module) != .NoAlias))
			result |= errnoAccess;
		if (result != .ModRef)
			return result;

		// Allocation functions only touch the memory they return.
		if (MemoryBuiltins.IsMallocOrCallocLike(call, mLibrary) && (query.mAA.Alias(.GetBeforeOrAfter(call), location, query, null) == .NoAlias))
			return .NoModRef;
		// It is marked as writing to keep it in place.
		return (call.IntrinsicBase == "llvm.invariant.start") ? .Ref : .ModRef;
	}

	public override ModRefInfo GetModRefInfo(CallBase a, CallBase b, AAQuery query)
	{
		// A guard reads everything, as it may leave the function, but writes nothing.
		if (a.IntrinsicBase == "llvm.experimental.guard")
			return GetEffects(b, query).ModRef.IsMod ? .Ref : .NoModRef;
		if (b.IntrinsicBase == "llvm.experimental.guard")
			return GetEffects(a, query).ModRef.IsMod ? .Mod : .NoModRef;
		return .ModRef;
	}

	public override AliasResult AliasErrno(MemoryLocation location, Module module)
	{
		// errno is a C int.
		if (location.mSize.HasValue && (location.mSize.Value * 8 > (.)mLibrary.IntSize))
			return .NoAlias;
		return AAResults.IsIdentifiedFunctionLocal(ValueTracking.GetUnderlyingObject(location.mPtr)) ? .NoAlias : .MayAlias;
	}

	// Pairs of pointers

	public override AliasResult Alias(MemoryLocation a, MemoryLocation b, AAQuery query, Instruction context) =>
		Check(a.mPtr, a.mSize, b.mPtr, b.mSize, query, context);

	static AliasResult Merge(AliasResult a, AliasResult b)
	{
		if (a.IsSame(b))
			return a;
		if (((a == .PartialAlias) && (b == .MustAlias)) || ((b == .PartialAlias) && (a == .MustAlias)))
			return .PartialAlias;
		// Also for PartialAlias with different offsets, as upstream.
		return .MayAlias;
	}

	static bool IsArgumentLike(Value value)
	{
		if (value is Argument)
			return true;
		let inst = value as Instruction;
		return (inst?.mOpcode == .ExtractValue) && (inst.GetOperand(0) is Argument);
	}

	/// The accessed bytes do not fit into the object.
	bool IsSmallerThanAccess(Value object, Value pointer, LocationSize size)
	{
		if (!AAResults.IsIdentifiedObject(object))
			return false;
		uint64 extent = pointer.GetDereferenceableBytes(mLayout, let canBeNull);
		if (canBeNull && IsNullDefined())
			extent = 0;
		if (size.IsPrecise)
			extent = Math.Max(extent, size.Value);
		return GetObjectSize(object, true, let objectSize) && (objectSize < extent);
	}

	/// An assumption says that the objects are separate, and it holds for these pointers.
	bool AreAssumedSeparate(Value a, Value b, Value objectA, Value objectB, AAQuery query, Instruction context)
	{
		for (let element in mAssumptions.AssumptionsFor(objectA))
		{
			let assume = element.mAssume;
			if ((assume == null) || (element.mIndex == AssumptionCache.cExprResultIndex))
				continue;
			let bundle = assume.mBundles[element.mIndex];
			if (bundle.mTag != "separate_storage")
				continue;
			let hintA = ValueTracking.GetUnderlyingObject(assume.GetOperand(bundle.mBegin));
			let hintB = ValueTracking.GetUnderlyingObject(assume.GetOperand(bundle.mBegin + 1));
			if (!((objectA == hintA) && (objectB == hintB)) && !((objectA == hintB) && (objectB == hintA)))
				continue;
			let tree = GetTree(query);
			bool IsValidFor(Value pointer)
			{
				var place = pointer as Instruction;
				if (let argument = pointer as Argument)
					place = argument.mFunc.mFirst.mFirst;
				return (place != null) && ValueTracking.IsValidAssumeForContext(assume, place, tree, true);
			}
			if (((context != null) && ValueTracking.IsValidAssumeForContext(assume, context, tree, true)) || IsValidFor(a) || IsValidFor(b))
				return true;
		}
		return false;
	}

	AliasResult Check(Value pointerA, LocationSize a, Value pointerB, LocationSize b, AAQuery query, Instruction context)
	{
		if (a.IsZero || b.IsZero)
			return .NoAlias;
		var sizeA = a, sizeB = b;
		let ptrA = pointerA.StripPointerCastsForAliasAnalysis(), ptrB = pointerB.StripPointerCastsForAliasAnalysis();
		if ((ptrA is UndefValue) || (ptrB is UndefValue))
			return .NoAlias;
		if (IsSameInCycles(ptrA, ptrB, query))
			return .MustAlias;

		let objectA = ValueTracking.GetUnderlyingObject(ptrA, cMaxLookup), objectB = ValueTracking.GetUnderlyingObject(ptrB, cMaxLookup);
		if (((objectA is ConstantPointerNull) && !IsNullDefined(objectA.mType.AddressSpace))
			|| ((objectB is ConstantPointerNull) && !IsNullDefined(objectB.mType.AddressSpace)))
			return .NoAlias;
		if (objectA != objectB)
		{
			if (AAResults.IsIdentifiedObject(objectA) && AAResults.IsIdentifiedObject(objectB))
				return .NoAlias;
			// The caller cannot know objects of this function.
			if ((IsArgumentLike(objectA) && AAResults.IsIdentifiedFunctionLocal(objectB))
				|| (IsArgumentLike(objectB) && AAResults.IsIdentifiedFunctionLocal(objectA)))
				return .NoAlias;
			if ((AAResults.IsEscapeSource(objectA) && !query.mCaptures.GetCapturesBefore(objectB, objectA as Instruction, true).Anything)
				|| (AAResults.IsEscapeSource(objectB) && !query.mCaptures.GetCapturesBefore(objectA, objectB as Instruction, true).Anything))
				return .NoAlias;
		}
		if (IsSmallerThanAccess(objectB, ptrA, sizeA) || IsSmallerThanAccess(objectA, ptrB, sizeB))
			return .NoAlias;
		if (AreAssumedSeparate(ptrA, ptrB, objectA, objectB, query, context))
			return .NoAlias;

		// From here on only the distance counts, which says nothing for accesses in front of the pointer.
		if (sizeA.MayBeBeforePointer || sizeB.MayBeBeforePointer)
			sizeA = sizeB = .AfterPointer;
		if (query.mDepth >= 512)
			return .MayAlias;

		// Assume NoAlias while following the pointers, which may lead back here through phi nodes.
		var key = AAQuery.Pair(.(ptrA, sizeA, query.mMayBeCrossIteration), .(ptrB, sizeB, query.mMayBeCrossIteration));
		let isSwapped = Internal.UnsafeCastToPtr(ptrA) > Internal.UnsafeCastToPtr(ptrB);
		if (isSwapped)
			Swap!(key.mA, key.mB);
		if (!query.mCache.TryAdd(key, ?, let known))
		{
			if (!known.IsDefinitive)
			{
				query.mNumAssumptionUses++;
				if (known.IsAssumption)
					known.mNumUses++;
			}
			return known.mResult.Swapped(isSwapped);
		}
		*known = .(.NoAlias, 0);

		let numUses = query.mNumAssumptionUses;
		let numAssumptionBased = query.mAssumptionBased.Count;
		var result = CheckRecursive(ptrA, sizeA, ptrB, sizeB, query, objectA, objectB);

		query.mCache.TryGetRef(key, ?, let entry);
		let isDisproven = (entry.mNumUses > 0) && (result != .NoAlias);
		if (isDisproven)
			result = .MayAlias;
		// The assumption is settled now.
		query.mNumAssumptionUses -= entry.mNumUses;
		entry.mResult = result.Swapped(isSwapped);
		let isAssumptionBased = (numUses != query.mNumAssumptionUses) && (result != .MayAlias);
		entry.mNumUses = isAssumptionBased ? AAQuery.Entry.cAssumptionBased : AAQuery.Entry.cDefinitive;
		if (isDisproven)
		{
			while (query.mAssumptionBased.Count > numAssumptionBased)
				query.mCache.Remove(query.mAssumptionBased.PopBack());
		}
		if (isAssumptionBased)
			query.mAssumptionBased.Add(key);

		// All assumptions held.
		if (query.mDepth == 1)
		{
			for (let pair in query.mAssumptionBased)
			{
				if (query.mCache.TryGetRef(pair, ?, let proven))
					proven.mNumUses = AAQuery.Entry.cDefinitive;
			}
			query.mAssumptionBased.Clear();
			query.mNumAssumptionUses = 0;
		}
		return result;
	}

	AliasResult CheckRecursive(Value a, LocationSize sizeA, Value b, LocationSize sizeB, AAQuery query, Value objectA, Value objectB)
	{
		AliasResult result = .MayAlias;
		if (GEPOperator.Match(a, ?))
			result = CheckGEP(a, sizeA, b, sizeB, objectA, objectB, query);
		else if (GEPOperator.Match(b, ?))
			result = CheckGEP(b, sizeB, a, sizeA, objectB, objectA, query).Swapped();
		if (result != .MayAlias)
			return result;

		if (let phi = a as PHINode)
			result = CheckPhi(phi, sizeA, b, sizeB, query);
		else if (let phi = b as PHINode)
			result = CheckPhi(phi, sizeB, a, sizeA, query).Swapped();
		if (result != .MayAlias)
			return result;

		if ((a as Instruction)?.mOpcode == .Select)
			result = CheckSelect((Instruction)a, sizeA, b, sizeB, query);
		else if ((b as Instruction)?.mOpcode == .Select)
			result = CheckSelect((Instruction)b, sizeB, a, sizeA, query).Swapped();
		if (result != .MayAlias)
			return result;

		// An access of the whole object overlaps any other one.
		if ((objectA != objectB) || !sizeA.IsPrecise || !sizeB.IsPrecise)
			return .MayAlias;
		if (!GetObjectSize(objectA, false, let objectSize))
			return .MayAlias;
		let isWhole = (!sizeA.IsScalable && (sizeA.Value == objectSize)) || (!sizeB.IsScalable && (sizeB.Value == objectSize));
		return isWhole ? .PartialAlias : .MayAlias;
	}

	AliasResult CheckSelect(Instruction select, LocationSize size, Value other, LocationSize otherSize, AAQuery query)
	{
		Value otherTrue = other, otherFalse = other;
		if (let otherSelect = other as Instruction)
		{
			// The same condition chooses.
			if ((otherSelect.mOpcode == .Select) && IsSameInCycles(select.GetOperand(0), otherSelect.GetOperand(0), query))
			{
				otherTrue = otherSelect.GetOperand(1);
				otherFalse = otherSelect.GetOperand(2);
			}
		}
		let first = query.mAA.Alias(.(select.GetOperand(1), size), .(otherTrue, otherSize), query, null);
		if (first == .MayAlias)
			return .MayAlias;
		return Merge(query.mAA.Alias(.(select.GetOperand(2), size), .(otherFalse, otherSize), query, null), first);
	}

	AliasResult CheckPhi(PHINode phi, LocationSize size, Value other, LocationSize otherSize, AAQuery query)
	{
		if (phi.NumIncoming == 0)
			return .NoAlias;
		if (let otherPhi = other as PHINode)
		{
			// Both take the values of the same edge.
			if ((otherPhi.mParent == phi.mParent) && !query.mMayBeCrossIteration)
			{
				AliasResult merged = .MayAlias;
				for (int i < phi.NumIncoming)
				{
					let result = query.mAA.Alias(.(phi.GetIncomingValue(i), size), .(otherPhi.GetValueFor(phi.GetIncomingBlock(i)), otherSize), query, null);
					merged = (i == 0) ? result : Merge(merged, result);
					if (merged == .MayAlias)
						break;
				}
				return merged;
			}
		}

		let sources = scope List<Value>();
		bool isRecursive = false;
		Value onePhi = null;
		for (int i < phi.NumIncoming)
		{
			let value = phi.GetIncomingValue(i);
			if (value == phi)
				continue;
			if (value is PHINode)
			{
				// More than one phi node could take exponential time.
				if ((onePhi != null) && (onePhi != value))
					return .MayAlias;
				onePhi = value;
			}
			// The pointer moves through the object that it starts in.
			if (ValueTracking.GetUnderlyingObject(value) == phi)
			{
				isRecursive = true;
				continue;
			}
			if (!sources.Contains(value))
				sources.Add(value);
		}
		if (((onePhi != null) && (sources.Count > 1)) || sources.IsEmpty)
			return .MayAlias;
		let phiSize = isRecursive ? LocationSize.BeforeOrAfterPointer : size;

		// The value may come from another iteration than the other pointer.
		let wasCrossIteration = query.mMayBeCrossIteration;
		query.mMayBeCrossIteration = true;
		defer { query.mMayBeCrossIteration = wasCrossIteration; }
		var merged = query.mAA.Alias(.(sources[0], phiSize), .(other, otherSize), query, null);
		if ((merged == .MayAlias) || (isRecursive && (merged != .NoAlias)))
			return .MayAlias;
		for (int i = 1; i < sources.Count; i++)
		{
			merged = Merge(query.mAA.Alias(.(sources[i], phiSize), .(other, otherSize), query, null), merged);
			if (merged == .MayAlias)
				break;
		}
		return merged;
	}

	static APInt GetGreatestCommonDivisor(APInt a, APInt b)
	{
		var x = a, y = b;
		while (!y.IsZero)
		{
			let rest = x.URem(y);
			x = y;
			y = rest;
		}
		return x;
	}

	AliasResult CheckGEP(Value pointerA, LocationSize accessA, Value pointerB, LocationSize accessB, Value objectA, Value objectB, AAQuery query)
	{
		AliasResult CheckObjects() =>
			(query.mAA.Alias(.GetBeforeOrAfter(objectA), .GetBeforeOrAfter(objectB), query, null) == .NoAlias) ? .NoAlias : .MayAlias;
		if (!accessA.HasValue && !accessB.HasValue)
			return GEPOperator.Match(pointerB, ?) ? CheckObjects() : .MayAlias;

		var a = Decompose(pointerA), b = Decompose(pointerB);
		defer { delete a; delete b; }
		// Nothing was found out.
		if ((a.mBase == pointerA) && (b.mBase == pointerB))
			return .MayAlias;
		if (a.mOffset.Width != b.mOffset.Width)
			return CheckObjects();
		var sizeA = accessA, sizeB = accessB;
		if (a.mIndices.Count < b.mIndices.Count)
		{
			Swap!(a, b);
			Swap!(sizeA, sizeB);
		}
		Subtract(a, b, query);

		let width = a.mOffset.Width;
		let hasFixedA = sizeA.HasValue && !sizeA.IsScalable, hasFixedB = sizeB.HasValue && !sizeB.IsScalable;
		// An inbounds pointer does not get in front of the object, and so not to an access that starts further ahead.
		if (a.mFlags.HasFlag(.InBounds) && a.mIndices.IsEmpty && hasFixedB && a.mOffset.SGe(APInt(width, sizeB.Value)) && IsBaseOfObject(b.mBase))
			return .NoAlias;
		if (b.mFlags.HasFlag(.InBounds) && a.mIndices.IsEmpty && hasFixedA && a.mOffset.SLe(-APInt(width, sizeA.Value)) && IsBaseOfObject(a.mBase))
			return .NoAlias;

		if (a.mOffset.IsZero && a.mIndices.IsEmpty)
			return query.mAA.Alias(.(a.mBase, sizeA), .(b.mBase, sizeB), query, null);
		let baseAlias = query.mAA.Alias(.GetBeforeOrAfter(a.mBase), .GetBeforeOrAfter(b.mBase), query, null);
		if (baseAlias != .MustAlias)
			return baseAlias;

		if (a.mIndices.IsEmpty)
		{
			let result = CheckConstantDistance(a.mOffset, sizeA, sizeB, let isDone);
			if (isDone)
				return result;
		}

		// A distance of vscale * scale.
		if ((a.mIndices.Count == 1) && (a.mIndices[0].mValue.mTruncBits == 0) && a.mOffset.IsZero && IsVScale(a.mIndices[0].mValue.mValue))
		{
			let index = a.mIndices[0];
			let scale = index.mIsNegated ? -index.mScale : index.mScale;
			let leftSize = scale.IsNegative ? sizeA : sizeB;
			bool overflows = !index.mNSW;
			if (overflows)
				ValueTracking.GetVScaleRange(mFunc, scale.Width).SignedMax.SMulOv(scale, out overflows);
			if (!overflows && leftSize.HasValue && scale.Abs().UGe(APInt(width, leftSize.Value)))
				return .NoAlias;
		}

		// All parts of the distance are positive.
		if (!a.mIndices.IsEmpty && a.mFlags.HasFlag(.NUW) && hasFixedB && a.mOffset.UGe(APInt(width, sizeB.Value)))
			return .NoAlias;

		if (!hasFixedA || !hasFixedB)
			return .MayAlias;
		if ((width < 64) && (((sizeA.Value >> width) != 0) || ((sizeB.Value >> width) != 0)))
			return .MayAlias;
		let bytesA = APInt(width, sizeA.Value), bytesB = APInt(width, sizeB.Value);

		// Variable distance: a multiple of the greatest common divisor, within some range.
		var divisor = APInt.Zero(width);
		var range = ConstantRange(a.mOffset);
		let tree = GetTree(query);
		for (let index in a.mIndices)
		{
			let scale = index.mScale;
			// After a wrap only powers of two still divide the product.
			let factor = index.mNSW ? scale.Abs() : APInt.OneBit(scale.Width, scale.CountTrailingZeros());
			divisor = GetGreatestCommonDivisor(divisor, factor);

			let value = index.mValue.mValue;
			let known = ValueTracking.ComputeKnownBits(value, mLayout, mAssumptions, index.mContext, tree);
			var indexRange = ValueTracking.ComputeConstantRange(value, false, true, mAssumptions, index.mContext);
			indexRange = indexRange.IntersectWith(.FromKnownBits(known, true), .Signed);
			indexRange = index.mValue.Evaluate(indexRange).SExtOrTrunc(width);
			indexRange = index.mNSW ? indexRange.SmulSat(.(scale)) : indexRange.SmulFast(.(scale));
			range = index.mIsNegated ? range.Sub(indexRange) : range.Add(indexRange);
		}

		// Both accesses fit between two multiples.
		var rest = a.mOffset.SRem(divisor);
		if (rest.IsNegative)
			rest += divisor;
		if (rest.UGe(bytesB) && (divisor - rest).UGe(bytesA))
			return .NoAlias;

		let rangeA = range.Add(.(APInt.Zero(width), bytesA)), rangeB = ConstantRange(APInt.Zero(width), bytesB);
		if (rangeA.IntersectWith(rangeB).IsEmptySet)
			return .NoAlias;

		// The variable part is not zero, and at least this far from it.
		APInt? minDistance = null;
		if (a.mIndices.Count == 1)
		{
			let index = a.mIndices[0];
			if ((index.mValue.mTruncBits == 0) && IsScalingFreeOfWrap(index)
				&& ValueTracking.IsKnownNonZero(index.mValue.mValue, SimplifyQuery(mLayout, tree, mAssumptions, index.mContext)))
				minDistance = index.mScale.Abs();
		}
		else if (a.mIndices.Count == 2)
		{
			// (x - y) * scale with x != y.
			let x = a.mIndices[0], y = a.mIndices[1];
			if (x.HasNegatedScaleOf(y) && (x.mValue.mTruncBits == 0) && x.mValue.HasSameCastsAs(y.mValue) && !query.mMayBeCrossIteration
				&& IsScalingFreeOfWrap(x) && IsScalingFreeOfWrap(y)
				&& ValueTracking.IsKnownNonEqual(x.mValue.mValue, y.mValue.mValue, SimplifyQuery(mLayout, tree, mAssumptions, x.mContext ?? y.mContext)))
				minDistance = x.mScale.Abs();
		}
		if (minDistance != null)
		{
			let low = a.mOffset - minDistance.Value, high = a.mOffset + minDistance.Value;
			if (low.IsNegative && (-low).UGe(bytesA) && !high.IsNegative && high.UGe(bytesB))
				return .NoAlias;
		}
		return HasConstantDifference(a, sizeA, sizeB, query) ? .NoAlias : .MayAlias;
	}

	static bool IsBaseOfObject(Value value) => (value is AllocaInst) || (value is GlobalVariable);

	static bool IsScalingFreeOfWrap(VariableIndex index)
	{
		if (index.mNSW)
			return true;
		// Bits added by extension leave room for the product.
		let extraBits = index.mValue.Width - index.mValue.mValue.mType.BitWidth;
		return (extraBits > 0) && index.mScale.ULe(APInt.AllOnes(extraBits).ZExtOrTrunc(index.mScale.Width));
	}

	/// The second access starts at 0 and the first one at offset. Leaves isDone false if this does not settle it.
	AliasResult CheckConstantDistance(APInt offset, LocationSize sizeA, LocationSize sizeB, out bool isDone)
	{
		// Look at the access further ahead, on the left.
		let isSwapped = offset.IsNegative;
		let distance = isSwapped ? -offset : offset;
		let left = isSwapped ? sizeA : sizeB, right = isSwapped ? sizeB : sizeA;
		isDone = true;
		if (!left.HasValue)
			return .MayAlias;
		let leftSize = APInt(distance.Width, left.Value);
		if (!left.IsScalable)
		{
			if (!distance.ULt(leftSize))
				return .NoAlias;
			AliasResult result = .PartialAlias;
			// Only say where, if the right one lies within the left one.
			if (right.HasValue && !right.IsScalable && distance.ULe(APInt(distance.Width, (uint64)int32.MaxValue))
				&& (distance + APInt(distance.Width, right.Value)).ULe(leftSize))
			{
				result.SetOffset(-(int64)distance.ZExtValue);
				result = result.Swapped(isSwapped);
			}
			return result;
		}
		let maxSize = ValueTracking.GetVScaleRange(mFunc, distance.Width).UnsignedMax.UMulOv(leftSize, let overflow);
		if (!overflow && distance.UGe(maxSize))
			return .NoAlias;
		isDone = false;
		return .MayAlias;
	}

	/// Handles (x + a) * scale - (x + b) * scale, where the extension of x + a hides x: a and b are apart, even with wraps.
	bool HasConstantDifference(DecomposedGEP gep, LocationSize sizeA, LocationSize sizeB, AAQuery query)
	{
		if ((gep.mIndices.Count != 2) || !sizeA.HasValue || !sizeB.HasValue)
			return false;
		let x = gep.mIndices[0], y = gep.mIndices[1];
		if ((x.mValue.mTruncBits != 0) || !x.mValue.HasSameCastsAs(y.mValue) || !x.HasNegatedScaleOf(y) || (x.mValue.mValue.mType != y.mValue.mValue.mType))
			return false;
		// Without the casts, so that additions may wrap.
		let linearX = GetLinearExpression(.(x.mValue.mValue)), linearY = GetLinearExpression(.(y.mValue.mValue));
		if ((linearX.mScale != linearY.mScale) || !linearX.mValue.HasSameCastsAs(linearY.mValue)
			|| !IsSameInCycles(linearX.mValue.mValue, linearY.mValue.mValue, query))
			return false;
		let difference = linearX.mOffset - linearY.mOffset;
		let minBytes = APInt.UMin(difference, -difference).ZExtOrTrunc(x.mScale.Width) * x.mScale.Abs();
		// The constant offset may bring the accesses closer.
		let offset = gep.mOffset.Abs();
		return minBytes.UGe(APInt(offset.Width, sizeA.Value) + offset) && minBytes.UGe(APInt(offset.Width, sizeB.Value) + offset);
	}
}
