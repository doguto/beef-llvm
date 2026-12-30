// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/Analysis/MemoryBuiltins.cpp (the size of the object behind any pointer)
using System;
using System.Collections;
using BeefLLVM.ADT;
using BeefLLVM.IR;
using BeefLLVM.Support;
using static BeefLLVM.IR.GepTypes;
using static BeefLLVM.IR.InstCast;

namespace BeefLLVM.Analysis;

/// How a pointer that may point to several objects or places is evaluated.
enum ObjectSizeMode
{
	/// All branches must be known and have the same size, starting from the offset, to be merged.
	ExactSizeFromOffset,
	/// All branches must be known and have the same underlying size and offset to be merged.
	ExactUnderlyingSizeAndOffset,
	/// Evaluate all branches of an unknown condition. If all evaluations succeed, pick the minimum size.
	Min,
	/// Same as Min, except we pick the maximum size of all of the branches.
	Max
}

struct ObjectSizeOptions
{
	public ObjectSizeMode mMode;
	/// Whether to round the result up to the alignment of allocas, byval arguments, and global variables.
	public bool mRoundToAlign;
	/// Null pointers in address space 0 cannot be evaluated. Otherwise, null points to a 0 byte region of memory.
	public bool mNullIsUnknownSize;
	/// If set, used for more accurate evaluation.
	public AAResults mAA;
}

/// The bytes of an object in front of a pointer and from it on. Each may be unknown (without a width).
struct OffsetSpan
{
	public APInt mBefore, mAfter;

	public this(APInt before, APInt after)
	{
		mBefore = before;
		mAfter = after;
	}

	public static Self Unknown => .(default, default);
	public bool KnownBefore => !mBefore.IsNone;
	public bool KnownAfter => !mAfter.IsNone;
	public bool BothKnown => KnownBefore && KnownAfter;
}

/// Evaluates the size of an object and the offset into it, both as constants.
class ObjectSizeVisitor
{
	const int cMaxVisitedInstructions = 100;

	DataLayout mLayout;
	TargetLibraryInfo mLibrary;
	ObjectSizeOptions mOptions;
	/// The width of indices of the current pointer.
	int mWidth;
	Dictionary<Instruction, OffsetSpan> mSeen = new .() ~ delete _;
	int mNumVisited;

	public this(DataLayout layout, TargetLibraryInfo library, ObjectSizeOptions options)
	{
		mLayout = layout;
		mLibrary = library;
		mOptions = options;
	}

	/// Fails unless both are known.
	public bool Compute(Value value, out APInt size, out APInt offset)
	{
		mNumVisited = 0;
		var span = ComputeSpan(value);

		// In ExactSizeFromOffset mode, we don't care about the Before Field, so allow
		// us to overwrite it if needs be.
		if (span.KnownAfter && !span.KnownBefore && (mOptions.mMode == .ExactSizeFromOffset))
			span.mBefore = .(span.mAfter.Width, 0);
		size = offset = default;
		if (!span.BothKnown)
			return false;
		size = span.mBefore + span.mAfter;
		offset = span.mBefore;
		return true;
	}

	bool IsMinOrMax => (mOptions.mMode == .Min) || (mOptions.mMode == .Max);

	static bool Better(APInt a, APInt b, ObjectSizeMode mode) => (mode == .Max) ? !a.SLt(b) : !b.SLt(a);

	/// The bound of a value that depends on unknown conditions.
	static APInt? AggregateConstants(Value value, ObjectSizeMode mode, int width, int depth)
	{
		if (depth == 4)
			return null;
		if (let constant = value as ConstantInt)
			return constant.mValue.SExtOrTrunc(width);
		if (let select = AsSelectInst(value))
		{
			let ifTrue = AggregateConstants(select.GetOperand(1), mode, width, depth + 1);
			let ifFalse = AggregateConstants(select.GetOperand(2), mode, width, depth + 1);
			if (!ifTrue.HasValue || !ifFalse.HasValue)
				return null;
			return Better(ifTrue.Value, ifFalse.Value, mode) ? ifTrue : ifFalse;
		}
		if (let phi = value as PHINode)
		{
			APInt? result = null;
			for (int i < phi.NumIncoming)
			{
				let next = AggregateConstants(phi.GetIncomingValue(i), mode, width, depth + 1);
				if (!next.HasValue)
					return null;
				if (!result.HasValue || !Better(result.Value, next.Value, mode))
					result = next;
			}
			return result;
		}
		return null;
	}

	static APInt? GetPossibleConstant(Value value, ObjectSizeMode mode, int width)
	{
		if (let constant = value as ConstantInt)
			return constant.mValue.SExtOrTrunc(width);
		if ((mode != .Min) && (mode != .Max))
			return null;
		// Not using computeConstantRange here because we cannot guarantee it's not
		// doing optimization based on UB which we want to avoid when expanding
		// __builtin_object_size.
		return AggregateConstants(value, mode, width, 0);
	}

	/// Adds the bound of the offset of a GEP. Fails when it is not known.
	bool AccumulateBound(User gep, ObjectSizeMode mode, ref APInt offset)
	{
		let width = mLayout.IndexBits(gep.mType.AddressSpace);
		var total = APInt(width, 0);
		bool usedBound = false;
		bool Accumulate(APInt index, uint64 size, ref APInt total)
		{
			let factor = APInt(64, size).ZExtOrTrunc(width);
			let distance = index.SExtOrTrunc(width);
			if (!usedBound)
			{
				total += distance * factor;
				return true;
			}
			let product = distance.SMulOv(factor, let overflow);
			if (overflow)
				return false;
			total = total.SAddOv(product, let sumOverflow);
			return !sumOverflow;
		}
		var step = GepTypeBegin(gep);
		for (int i = 1; i < gep.NumOperands; i++)
		{
			defer { step.Next(); }
			let index = gep.GetOperand(i);
			let constant = index as ConstantInt;
			if ((constant != null) && constant.mValue.IsZero)
				continue;
			if (step.IndexedType.IsScalable)
				return false;
			if (step.IsStruct)
			{
				if (constant == null)
					return false;
				if (!Accumulate(APInt(width, mLayout.GetStructLayout(step.StructType).mOffsets[(int)constant.ZExtValue]), 1, ref total))
					return false;
				continue;
			}
			let stride = step.GetSequentialElementStride(mLayout).KnownMinValue;
			if (constant != null)
			{
				if (!Accumulate(constant.mValue, stride, ref total))
					return false;
				continue;
			}
			let bound = GetPossibleConstant(index, mode, width);
			if (!bound.HasValue)
				return false;
			usedBound = true;
			if (!Accumulate(bound.Value, stride, ref total))
				return false;
		}
		if (total.SignificantBits > offset.Width)
			return false;
		let sum = offset.SAddOv(total.SExtOrTrunc(offset.Width), let overflow);
		if (overflow)
			return false;
		offset = sum;
		return true;
	}

	OffsetSpan ComputeSpan(Value pointer)
	{
		var value = pointer;
		let initialWidth = mLayout.IndexBits(value.mType.AddressSpace);

		// Stripping pointer casts can strip address space casts which can change the
		// index type size. The invariant is that we use the value type to determine
		// the index type size and if we stripped address space casts we have to
		// readjust the APInt as we pass it upwards in order for the APInt to match
		// the type the caller passed in.
		var offset = APInt(initialWidth, 0);
		value = value.StripAndAccumulateConstantOffsets(mLayout, ref offset, true, true);

		// Give it another try with approximated analysis.
		if (IsMinOrMax)
		{
			// The largest offset leaves the smallest rest.
			let mode = (mOptions.mMode == .Min) ? ObjectSizeMode.Max : ObjectSizeMode.Min;
			let visited = scope HashSet<Value>();
			while (visited.Add(value))
			{
				let gep = AsGEPOperator(value);
				if ((gep == null) || !AccumulateBound(gep, mode, ref offset))
					break;
				value = gep.GetOperand(0).StripAndAccumulateConstantOffsets(mLayout, ref offset, true, true);
			}
		}

		// Later we use the index type size and zero but it will match the type of the
		// value that is passed to ComputeSpan.
		mWidth = mLayout.IndexBits(value.mType.AddressSpace);
		let width = mWidth;
		var span = ComputeValue(value);
		if ((width == initialWidth) && offset.IsZero)
			return span;

		// We stripped an address space cast that changed the index type size or we
		// accumulated some constant offset (or both). Readjust the bit width to match
		// the argument index type size and apply the offset, as required.
		if (width != initialWidth)
		{
			if (span.KnownBefore && !ZExtOrTruncChecked(ref span.mBefore, initialWidth))
				span.mBefore = default;
			if (span.KnownAfter && !ZExtOrTruncChecked(ref span.mAfter, initialWidth))
				span.mAfter = default;
		}
		// If the computed bound is "unknown" we cannot add the stripped offset.
		if (span.KnownBefore)
		{
			let before = span.mBefore.SAddOv(offset, let overflow);
			span.mBefore = overflow ? default : before;
		}
		if (span.KnownAfter)
		{
			let after = span.mAfter.SSubOv(offset, let overflow);
			span.mAfter = overflow ? default : after;
		}

		// We end up pointing on a location that's outside of the original object. This means that we *may* be accessing memory
		// before the allocation. Conservatively return an unknown size. In the other modes, the caller can handle it.
		if (span.KnownBefore && span.mBefore.IsNegative && IsMinOrMax)
			return .Unknown;
		return span;
	}

	static bool ZExtOrTruncChecked(ref APInt value, int width)
	{
		// More bits would be lost than are zero.
		if (value.ActiveBits > width)
			return false;
		value = value.ZExtOrTrunc(width);
		return true;
	}

	OffsetSpan ComputeValue(Value value)
	{
		if (let inst = value as Instruction)
		{
			// If we have already seen this instruction, bail out. Cycles can happen in
			// unreachable code after constant propagation.
			if (!mSeen.TryAdd(inst, .Unknown))
				return mSeen[inst];
			if (++mNumVisited > cMaxVisitedInstructions)
				return .Unknown;
			let result = Visit(inst);
			// Cache the result for later visits. If we happened to visit this during
			// the above recursion, we would consider it unknown until now.
			mSeen[inst] = result;
			return result;
		}
		if (let argument = value as Argument)
		{
			// No interprocedural analysis is done at the moment.
			let type = argument.InMemoryType;
			if ((type == null) || !type.IsSized)
				return .Unknown;
			return Whole(APInt(mWidth, mLayout.AllocSize(type)), argument.mFunc.mAttributes.GetParam(argument.mIndex)?.Get(.Alignment)?.mInt ?? 0);
		}
		// Non-zero address spaces can make use of null, so we don't presume to know anything about that.
		if (value is ConstantPointerNull)
			return (mOptions.mNullIsUnknownSize || (value.mType.AddressSpace != 0)) ? .Unknown : .(.(mWidth, 0), .(mWidth, 0));
		if (let indirect = value as GlobalIndirect)
			return (indirect.mIsIFunc || indirect.IsInterposable) ? .Unknown : ComputeSpan(indirect.Target);
		if (let global = value as GlobalVariable)
		{
			if (!global.mValueType.IsSized || (global.mLinkage == .ExternalWeak) ||
				(((global.Initializer == null) || global.IsInterposable) && (mOptions.mMode != .Min)))
				return .Unknown;
			return Whole(APInt(mWidth, mLayout.AllocSize(global.mValueType)), global.mAlign);
		}
		if (value is UndefValue)
			return .(.(mWidth, 0), .(mWidth, 0));
		return .Unknown;
	}

	/// The pointer is the start of an object. Only sizes that are positive as signed numbers can be represented.
	OffsetSpan Whole(APInt size, uint64 align)
	{
		var size;
		if (mOptions.mRoundToAlign && (align != 0))
			size = .(mWidth, MathExtras.AlignTo(size.ZExtValue, align));
		return .(.(mWidth, 0), size.IsNegative ? default : size);
	}

	OffsetSpan Visit(Instruction inst)
	{
		switch (inst.mOpcode)
		{
		case .Alloca:
			let alloca = (AllocaInst)inst;
			let elementSize = mLayout.TypeAllocSize(alloca.mAllocatedType);
			if (elementSize.IsScalable && (mOptions.mMode != .Min))
				return .Unknown;
			var size = APInt(64, elementSize.KnownMinValue);
			if (!ZExtOrTruncChecked(ref size, mWidth))
				return .Unknown;
			if (!alloca.IsArrayAllocation)
				return Whole(size, alloca.mAlign);
			let count = alloca.GetOperand(0);
			let possible = GetPossibleConstant(count, mOptions.mMode, count.mType.ScalarSizeInBits);
			if (!possible.HasValue)
				return .Unknown;
			var number = possible.Value;
			if (!ZExtOrTruncChecked(ref number, mWidth))
				return .Unknown;
			size = size.UMulOv(number, let overflow);
			return overflow ? .Unknown : Whole(size, alloca.mAlign);
		case .PHI:
			let phi = (PHINode)inst;
			if (phi.NumIncoming == 0)
				return .Unknown;
			var span = ComputeSpan(phi.GetIncomingValue(0));
			for (int i = 1; i < phi.NumIncoming; i++)
				span = Combine(span, ComputeSpan(phi.GetIncomingValue(i)));
			return span;
		case .Select:
			let ifTrue = ComputeSpan(inst.GetOperand(1));
			return Combine(ifTrue, ComputeSpan(inst.GetOperand(2)));
		case .Load:
			if (mOptions.mAA == null)
				return .Unknown;
			int scanned = 0;
			return FindLoadRange((MemoryInst)inst, inst.mParent, inst, scope .(), ref scanned);
		default:
		}
		if (let call = inst as CallBase)
		{
			delegate Value(Value) bound = scope (arg) =>
				{
					if (!arg.mType.IsInteger)
						return arg;
					let possible = GetPossibleConstant(arg, mOptions.mMode, arg.mType.ScalarSizeInBits);
					return possible.HasValue ? ConstantInt.Get(arg.mType, possible.Value) : arg;
				};
			// Very large unsigned value cannot be represented as OffsetSpan.
			if (MemoryBuiltins.GetAllocSize(call, mLibrary, let size, bound) && !size.IsNegative)
				return .(.(mWidth, 0), size);
		}
		return .Unknown;
	}

	OffsetSpan Combine(OffsetSpan a, OffsetSpan b)
	{
		if (!a.BothKnown || !b.BothKnown)
			return .Unknown;
		switch (mOptions.mMode)
		{
		case .Min: return .(a.mBefore.SLt(b.mBefore) ? a.mBefore : b.mBefore, a.mAfter.SLt(b.mAfter) ? a.mAfter : b.mAfter);
		case .Max: return .(a.mBefore.SGt(b.mBefore) ? a.mBefore : b.mBefore, a.mAfter.SGt(b.mAfter) ? a.mAfter : b.mAfter);
		case .ExactSizeFromOffset: return .((a.mBefore == b.mBefore) ? a.mBefore : default, (a.mAfter == b.mAfter) ? a.mAfter : default);
		case .ExactUnderlyingSizeAndOffset: return ((a.mBefore == b.mBefore) && (a.mAfter == b.mAfter)) ? a : .Unknown;
		}
	}

	/// Looks for the pointer that was stored where a load reads it.
	OffsetSpan FindLoadRange(MemoryInst load, BasicBlock block, Instruction from, Dictionary<BasicBlock, OffsetSpan> visited, ref int scanned)
	{
		if (visited.TryGetValue(block, let known))
			return known;
		OffsetSpan Remember(OffsetSpan span)
		{
			visited[block] = span;
			return span;
		}

		for (var inst = from; inst != null; inst = inst.mPrev)
		{
			if (inst.IsDebugOrPseudoInst)
				continue;
			if (++scanned > 128)
				return Remember(.Unknown);
			if (!inst.MayWriteMemory)
				continue;
			if (let store = AsStoreInst(inst))
			{
				let alias = mOptions.mAA.Alias(.GetBeforeOrAfter(store.Pointer), .GetBeforeOrAfter(load.Pointer));
				if (alias == .NoAlias)
					continue;
				if ((alias == .MustAlias) && store.GetOperand(0).mType.IsPointer)
					return Remember(ComputeSpan(store.GetOperand(0)));
				return Remember(.Unknown);
			}

			// TODO: There's probably more interesting case to support here.
			let call = inst as CallBase;
			if ((call?.CalledFunction == null) || (mLibrary == null))
				return Remember(.Unknown);
			if (!mLibrary.GetLibFunc(call.CalledFunction, let func) || !mLibrary.Has(func) || (func != .PosixMemalign))
				return Remember(.Unknown);
			let alias = mOptions.mAA.Alias(.GetBeforeOrAfter(call.GetOperand(0)), .GetBeforeOrAfter(load.Pointer));
			if (alias == .NoAlias)
				continue;
			if (alias != .MustAlias)
				return Remember(.Unknown);

			// Is the error status of posix_memalign correctly checked? If not it
			// would be incorrect to assume it succeeds and load doesn't see the
			// previous value.
			let isChecked = ValueTracking.IsImpliedByDomCondition(SameSignPredicate(.IEQ), call, ConstantInt.Get(call.mType, 0), load, mLayout);
			let size = call.GetOperand(2) as ConstantInt;
			if (!isChecked.GetValueOrDefault(false) || (size == null) || size.mValue.IsNegative)
				return Remember(.Unknown);
			return Remember(.(.(size.mValue.Width, 0), size.mValue));
		}

		let spans = scope List<OffsetSpan>();
		for (let pred in block.GetPredecessors(.. scope .()))
		{
			spans.Add(FindLoadRange(load, pred, pred.Terminator, visited, ref scanned));
			if (!spans.Back.BothKnown)
				return Remember(.Unknown);
		}
		if (spans.IsEmpty)
			return Remember(.Unknown);
		var result = spans[0];
		for (int i = 1; i < spans.Count; i++)
			result = Combine(result, spans[i]);
		return Remember(result);
	}
}

/// Evaluates sizes and offsets that are not constant, by new instructions.
class ObjectSizeEvaluator
{
	struct SizeOffset
	{
		/// Null when not known.
		public Value mSize, mOffset;

		public this(Value size, Value offset)
		{
			mSize = size;
			mOffset = offset;
		}

		public static Self Unknown => .(null, null);
		public bool IsKnown => (mSize != null) && (mOffset != null);
	}

	DataLayout mLayout;
	TargetLibraryInfo mLibrary;
	ObjectSizeOptions mOptions;
	TargetBuilder mBuilder ~ delete _;
	IRType mIndexType;
	Value mZero;
	Dictionary<Value, SizeOffset> mCache = new .() ~ delete _;
	HashSet<Value> mSeen = new .() ~ delete _;
	List<Instruction> mInserted = new .() ~ delete _;

	public this(DataLayout layout, TargetLibraryInfo library, Context context, ObjectSizeOptions options)
	{
		mLayout = layout;
		mLibrary = library;
		mOptions = options;
		mBuilder = new .(context, layout);
		mBuilder.mOnInsert = new (inst) => { mInserted.Add(inst); };
	}

	public bool Compute(Value value, out Value size, out Value offset)
	{
		mIndexType = mLayout.GetIndexType(value.mType);
		mZero = ConstantInt.Get(mIndexType, 0);
		let result = ComputeInner(value);
		size = result.mSize;
		offset = result.mOffset;
		if (!result.IsKnown)
		{
			// Erase any instructions we inserted as part of the traversal.
			for (let inst in mInserted)
				inst.ReplaceAllUsesWith(PoisonValue.Get(inst.mType));
			for (let inst in mInserted)
				inst.EraseFromParent();
			mCache.Clear();
		}
		mSeen.Clear();
		mInserted.Clear();
		return result.IsKnown;
	}

	SizeOffset ComputeInner(Value pointer)
	{
		// Only trust ObjectSizeVisitor in exact mode, otherwise fallback on dynamic computation.
		var options = mOptions;
		options.mMode = .ExactUnderlyingSizeAndOffset;
		if (scope ObjectSizeVisitor(mLayout, mLibrary, options).Compute(pointer, let size, let offset))
			return .(ConstantInt.Get(pointer.Context, size), ConstantInt.Get(pointer.Context, offset));

		let value = pointer.StripPointerCasts();
		if (mCache.TryGetValue(value, let cached))
			return cached;

		// Always generate code immediately before the instruction being
		// processed, so that the generated code dominates the same BBs.
		let guard = scope BeefLLVM.IR.InsertPointGuard(mBuilder);
		let inst = value as Instruction;
		if (inst != null)
			mBuilder.SetInsertPoint(inst);

		// Record the pointers that were handled in this run. This breaks cycles that can occur in dead code.
		SizeOffset result = .Unknown;
		if (mSeen.Add(value))
		{
			if (let gep = AsGEPOperator(value))
			{
				result = ComputeInner(gep.GetOperand(0));
				if (result.IsKnown)
				{
					let distance = GEPOffsets.Emit(mBuilder, mLayout, gep, true);
					result.mOffset = mBuilder.CreateAdd(result.mOffset, distance);
				}
				else
					result = .Unknown;
			}
			else if (inst != null)
				result = Visit(inst);
		}
		mCache[value] = result;
		return result;
	}

	SizeOffset Visit(Instruction inst)
	{
		switch (inst.mOpcode)
		{
		case .Alloca:
			let alloca = (AllocaInst)inst;
			if (!alloca.mAllocatedType.IsSized)
				return .Unknown;
			// If needed, adjust the alloca's operand size to match the pointer indexing
			// size. Subsequent math operations expect the types to match.
			let count = mBuilder.CreateZExtOrTrunc(alloca.GetOperand(0), mLayout.GetIndexType(alloca.mType));
			let elementSize = mBuilder.CreateTypeSize(count.mType, mLayout.AllocSize(alloca.mAllocatedType), alloca.mAllocatedType.IsScalable);
			return .(mBuilder.CreateMul(elementSize, count), mZero);
		case .Select:
			let ifTrue = ComputeInner(inst.GetOperand(1)), ifFalse = ComputeInner(inst.GetOperand(2));
			if (!ifTrue.IsKnown || !ifFalse.IsKnown)
				return .Unknown;
			if ((ifTrue.mSize == ifFalse.mSize) && (ifTrue.mOffset == ifFalse.mOffset))
				return ifTrue;
			let size = mBuilder.CreateSelect(inst.GetOperand(0), ifTrue.mSize, ifFalse.mSize);
			return .(size, mBuilder.CreateSelect(inst.GetOperand(0), ifTrue.mOffset, ifFalse.mOffset));
		case .PHI:
			return VisitPHI((PHINode)inst);
		default:
		}

		let call = inst as CallBase;
		// TODO: implement evaluation of strdup/strndup
		if (call == null)
			return .Unknown;
		if (!MemoryBuiltins.GetAllocSizeOperands(call, mLibrary, let first, let second))
			return .Unknown;
		var bytes = mBuilder.CreateZExtOrTrunc(call.GetOperand(first), mIndexType);
		if (second >= 0)
			bytes = mBuilder.CreateMul(bytes, mBuilder.CreateZExtOrTrunc(call.GetOperand(second), mIndexType));
		return .(bytes, mZero);
	}

	SizeOffset VisitPHI(PHINode phi)
	{
		// Create 2 PHIs: one for size and another for offset.
		let sizePhi = mBuilder.CreatePHI(mIndexType, phi.NumIncoming);
		let offsetPhi = mBuilder.CreatePHI(mIndexType, phi.NumIncoming);

		// Insert right away in the cache to handle recursive PHIs.
		mCache[phi] = .(sizePhi, offsetPhi);

		// Compute offset/size for each PHI incoming pointer.
		for (int i < phi.NumIncoming)
		{
			let block = phi.GetIncomingBlock(i);
			mBuilder.SetInsertPoint(block, block.FirstInsertionPt);
			let edge = ComputeInner(phi.GetIncomingValue(i));
			if (!edge.IsKnown)
			{
				Replace(offsetPhi, PoisonValue.Get(mIndexType));
				Replace(sizePhi, PoisonValue.Get(mIndexType));
				return .Unknown;
			}
			sizePhi.AddIncoming(edge.mSize, block);
			offsetPhi.AddIncoming(edge.mOffset, block);
		}

		Value size = sizePhi, offset = offsetPhi;
		if (let constant = sizePhi.ConstantValue)
		{
			size = constant;
			Replace(sizePhi, constant);
		}
		if (let constant = offsetPhi.ConstantValue)
		{
			offset = constant;
			Replace(offsetPhi, constant);
		}
		return .(size, offset);
	}

	/// Erases an instruction made here, which the cache may still name.
	void Replace(Instruction inst, Value value)
	{
		for (var entry in ref mCache)
		{
			if (entry.valueRef.mSize == inst)
				entry.valueRef.mSize = value;
			if (entry.valueRef.mOffset == inst)
				entry.valueRef.mOffset = value;
		}
		inst.ReplaceAllUsesWith(value);
		mInserted.Remove(inst);
		inst.EraseFromParent();
	}
}

extension MemoryBuiltins
{
	/// The operands whose product is the size of an allocation. The second one is -1 when there is none.
	public static bool GetAllocSizeOperands(CallBase call, TargetLibraryInfo library, out int first, out int second)
	{
		first = second = -1;
		if (let data = GetAllocData(call, .Any, library))
		{
			first = data.mFirst;
			second = data.mSecond;
			return data.mKind != .StrDupLike;
		}
		let attr = GetFnAttr(call, .AllocSize);
		if (attr == null)
			return false;
		first = (.)(attr.mInt >> 32);
		if ((uint32)attr.mInt != uint32.MaxValue)
			second = (uint32)attr.mInt;
		return true;
	}

	/// Computes what llvm.objectsize gives, or null when that is not known unless mustSucceed. Tells the instructions made for it.
	public static Value LowerObjectSizeCall(CallBase call, DataLayout layout, TargetLibraryInfo library, AAResults aa, bool mustSucceed,
		List<Instruction> insertedInstructions = null)
	{
		bool Flag(int index) => !((ConstantInt)call.GetOperand(index)).mValue.IsZero;

		let wantsMax = !Flag(1);
		// Unless we have to fold this to something, try to be as accurate as possible.
		var options = ObjectSizeOptions();
		options.mAA = aa;
		options.mMode = !mustSucceed ? .ExactSizeFromOffset : wantsMax ? .Max : .Min;
		options.mNullIsUnknownSize = Flag(2);

		let type = call.mType;
		let isDynamic = Flag(3);
		if (!isDynamic)
		{
			if (scope ObjectSizeVisitor(layout, library, options).Compute(call.GetOperand(0), let size, let offset))
			{
				let rest = (offset.IsNegative || size.ULt(offset)) ? APInt(size.Width, 0) : size - offset;
				if (rest.ActiveBits <= type.BitWidth)
					return ConstantInt.Get(type, rest.ZExtValue);
			}
		}
		else if (scope ObjectSizeEvaluator(layout, library, call.Context, options).Compute(call.GetOperand(0), let size, let offset))
		{
			let builder = scope TargetBuilder(call.Context, layout);
			builder.mOnInsert = new (inst) => { insertedInstructions?.Add(inst); };
			builder.SetInsertPoint(call);

			// If we've outside the end of the object, then we can always access
			// exactly 0 bytes.
			var rest = builder.CreateSub(size, offset);
			let useZero = builder.CreateICmpULT(size, offset);
			rest = builder.CreateZExtOrTrunc(rest, type);
			let result = builder.CreateSelect(useZero, ConstantInt.Get(type, 0), rest);

			// The non-constant size expression cannot evaluate to -1.
			if (!(size is Constant) || !(offset is Constant))
				builder.CreateAssumption(builder.CreateICmpNE(result, Constant.AllOnesValue(type)));
			return result;
		}

		if (!mustSucceed)
			return null;
		return wantsMax ? Constant.AllOnesValue(type) : Constant.NullValue(type);
	}
}
