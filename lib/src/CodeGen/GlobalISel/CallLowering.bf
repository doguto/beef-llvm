// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/include/llvm/CodeGen/GlobalISel/CallLowering.h, llvm/lib/CodeGen/GlobalISel/CallLowering.cpp and llvm/lib/CodeGen/LowLevelTypeUtils.cpp
using System;
using System.Collections;
using BeefLLVM.ADT;
using BeefLLVM.IR;
using BeefLLVM.MC;
using BeefLLVM.Support;

namespace BeefLLVM.CodeGen;

/// An argument or the result of a library function.
struct CallArg
{
	public Register mReg;
	public IRType mType;
	public int mIndex;
	public bool mIsSExt, mIsReturned;

	public this(Register reg, IRType type, int index)
	{
		this = default;
		mReg = reg;
		mType = type;
		mIndex = index;
	}
}

/// A value that is passed, with the registers that hold its parts.
class CallArgInfo
{
	/// The index of an argument that is not one of the IR.
	public const int cNoIndex = -1;

	public List<Register> mRegs = new .() ~ delete _;
	/// If the value has to be split for the convention, these are the registers from before that.
	public List<Register> mOrigRegs = new .() ~ delete _;
	public IRType mType;
	/// One for each part.
	public List<ArgFlags> mFlags = new .() ~ delete _;
	/// Of the argument in the IR, or null.
	public Value mOrigValue;
	public int mOrigIndex;

	public this(Span<Register> regs, IRType type, int index, ArgFlags flags = default, Value value = null)
	{
		mRegs.AddRange(regs);
		mType = type;
		mFlags.Add(flags);
		mOrigIndex = index;
		mOrigValue = value;
	}

	/// Of a result that is void.
	public bool IsVoid => mType.IsVoid;
}

/// What a call is made of.
class GCallInfo
{
	public uint32 mCallConv;
	/// A register, a global, or the name of a function.
	public MachineOperand mCallee;
	public CallArgInfo mOrigRet ~ delete _;
	public List<CallArgInfo> mOrigArgs = new .() ~ DeleteContainerAndItems!(_);
	public Register mSwiftErrorVReg;
	public MDNode mKnownCallees;
	public CallBase mCall;
	public bool mIsMustTailCall;
	/// Whether it may be a tail call.
	public bool mIsTailCall;
	/// Set when it has become one.
	public bool mLoweredTailCall;
	public bool mIsVarArg;
	/// Whether the result fits into registers. Otherwise it goes to a stack slot whose address is another argument.
	public bool mCanLowerReturn = true;
	public Register mDemoteRegister;
	public int mDemoteStackIndex;
	public bool mIsConvergent = true;

	public void AddArg(CallArg arg)
	{
		var flags = ArgFlags();
		flags.mIsSExt = arg.mIsSExt;
		flags.mIsReturned = arg.mIsReturned;
		mOrigArgs.Add(new .(scope Register[](arg.mReg), arg.mType, arg.mIndex, flags));
	}
	public void SetReturn(CallArg arg)
	{
		mOrigRet = new .(arg.mType.IsVoid ? Span<Register>() : scope Register[](arg.mReg), arg.mType, arg.mIndex);
	}
}

/// Makes the instructions for arguments, results and calls by the rules of a target. Parts that only other targets than x86 ask for are left out.
abstract class CallLowering
{
	/// Decides where values go.
	protected abstract class ValueAssigner
	{
		/// Returns whether it failed.
		public abstract bool AssignArg(int index, MVT valVT, MVT locVT, CCValAssign.LocInfo info, CallArgInfo arg, ArgFlags flags, CCState state);
	}

	/// Moves values to or from the places that were chosen.
	protected abstract class ValueHandler
	{
		public readonly MachineIRBuilder mBuilder;
		public readonly MachineRegisterInfo mRegInfo;
		public readonly bool mIsIncoming;

		public this(MachineIRBuilder builder, bool isIncoming)
		{
			mBuilder = builder;
			mRegInfo = builder.mRegInfo;
			mIsIncoming = isIncoming;
		}

		/// Makes the address of a place on the stack.
		public abstract Register GetStackAddress(uint64 size, int64 offset, out MachinePointerInfo pointer, ArgFlags flags);
		public abstract void AssignValueToReg(Register value, Register physical, CCValAssign loc);
		public abstract void AssignValueToAddress(Register value, Register address, LLT memoryType, MachinePointerInfo pointer, CCValAssign loc);

		/// The type of a part in memory. The place has lost whether it is a pointer, which the flags still say.
		public LLT GetStackValueStoreType(CCValAssign loc, ArgFlags flags)
		{
			let type = LLT.Of(loc.mValVT);
			if (!flags.mIsPointer)
				return type;
			let pointer = LLT.Pointer(flags.mPointerAddressSpace, type.ScalarBits);
			return type.IsVector ? LLT.Vector(type.Count, pointer) : pointer;
		}

		/// Extends a value to the type of its place.
		public Register ExtendRegister(Register value, CCValAssign loc)
		{
			var value;
			let locType = LLT.Of(loc.mLocVT);
			if (locType.Bits == LLT.Of(loc.mValVT).Bits)
				return value;
			let type = mRegInfo.GetType(value);
			if (type.IsPointer)
			{
				// The x32 ABI zero extends pointers of 32 bits, which needs a cast.
				value = mBuilder.BuildPtrToInt(LLT.Scalar(type.Bits), value)[0].Reg;
			}
			switch (loc.mInfo)
			{
			case .Full, .BCvt: return value;
			case .AExt: return mBuilder.BuildAnyExt(locType, value)[0].Reg;
			case .SExt: return mBuilder.BuildSExt(locType, value)[0].Reg;
			case .ZExt: return mBuilder.BuildZExt(locType, value)[0].Reg;
			default: Runtime.FatalError("unable to extend register");
			}
		}
	}

	protected abstract class IncomingValueHandler : ValueHandler
	{
		public this(MachineIRBuilder builder) : base(builder, true)
		{
		}

		/// Says that the bits above a narrower value are known.
		Register BuildExtensionHint(CCValAssign loc, Register source, LLT narrow)
		{
			switch (loc.mInfo)
			{
			case .ZExt: return mBuilder.BuildAssertZExt(mRegInfo.Clone(source), source, narrow.ScalarBits)[0].Reg;
			case .SExt: return mBuilder.BuildAssertSExt(mRegInfo.Clone(source), source, narrow.ScalarBits)[0].Reg;
			default: return source;
			}
		}

		/// Pointers can be copied from registers of integers with the same size, because the places have no types of pointers.
		static bool IsCopyCompatibleType(LLT source, LLT dest)
		{
			if (source == dest)
				return true;
			if (source.Bits != dest.Bits)
				return false;
			let sourceScalar = source.ScalarType, destScalar = dest.ScalarType;
			return (sourceScalar.IsPointer && destScalar.IsScalar) || (destScalar.IsPointer && sourceScalar.IsScalar);
		}

		public override void AssignValueToReg(Register value, Register physical, CCValAssign loc)
		{
			let locType = LLT.Of(loc.mLocVT);
			let type = mRegInfo.GetType(value);
			if (IsCopyCompatibleType(type, locType))
			{
				mBuilder.BuildCopy(value, physical);
				return;
			}
			let copy = mBuilder.BuildCopy(locType, physical);
			mBuilder.BuildTrunc(value, BuildExtensionHint(loc, copy[0].Reg, type));
		}
	}

	protected readonly TargetLowering mTLI;

	public this(TargetLowering lowering)
	{
		mTLI = lowering;
	}

	// What a target does

	/// Returns from the function with a value, which is null for none. Returns whether that is supported, as the other two do.
	public abstract bool LowerReturn(MachineIRBuilder builder, Value value, Span<Register> regs, bool canLowerReturn, Register demoteRegister);
	/// Gets the arguments of the function out of their places. regs has a list for each.
	public abstract bool LowerFormalArguments(MachineIRBuilder builder, IRFunction func, List<List<Register>> regs, bool canLowerReturn, ref Register demoteRegister);
	public abstract bool LowerCall(MachineIRBuilder builder, GCallInfo info);
	protected abstract bool CanLowerReturn(MachineFunction func, uint32 convention, Span<ReturnPart> outs, bool isVarArg);

	/// A register that a result needs.
	protected struct ReturnPart
	{
		public IRType mType;
		public MVT mVT;
		public ArgFlags mFlags;
	}

	// Flags

	static void AddFlags(ref ArgFlags flags, delegate bool(AttrKind) has)
	{
		flags.mIsSExt |= has(.SExt);
		flags.mIsZExt |= has(.ZExt);
		flags.mIsInReg |= has(.InReg);
		flags.mIsSRet |= has(.StructRet);
		flags.mIsNest |= has(.Nest);
		flags.mIsByVal |= has(.ByVal);
		flags.mIsByRef |= has(.ByRef);
		flags.mIsPreallocated |= has(.Preallocated);
		flags.mIsInAlloca |= has(.InAlloca);
		flags.mIsReturned |= has(.Returned);
		flags.mIsSwiftSelf |= has(.SwiftSelf);
		flags.mIsSwiftAsync |= has(.SwiftAsync);
		flags.mIsSwiftError |= has(.SwiftError);
	}

	/// Adds what the type and the attributes of a value say.
	protected void SetArgFlags(CallArgInfo arg, AttributeSet attributes, DataLayout layout)
	{
		ref ArgFlags flags = ref arg.mFlags[0];
		if (attributes != null)
			AddFlags(ref flags, scope (kind) => attributes.Get(kind) != null);
		let scalar = arg.mType.ScalarType;
		if (scalar.IsPointer)
		{
			flags.mIsPointer = true;
			flags.mPointerAddressSpace = (.)scalar.AddressSpace;
		}
		// A value without a size, such as void, has no alignment.
		let typeAlign = arg.mType.IsVoid ? 1 : layout.ABIAlign(arg.mType);
		flags.mOrigAlign = typeAlign;
		let stackAlign = attributes?.Get(.StackAlignment)?.mInt ?? 0;
		flags.mMemAlign = (stackAlign != 0) ? stackAlign : typeAlign;
		if (flags.mIsByVal || flags.mIsByRef)
		{
			let memoryType = (attributes?.Get(.ByVal) ?? attributes?.Get(.ByRef) ?? attributes?.Get(.InAlloca) ?? attributes?.Get(.Preallocated))?.mType;
			if (memoryType != null)
			{
				flags.mByValSize = (.)layout.AllocSize(memoryType);
				if (stackAlign == 0)
					flags.mMemAlign = attributes?.Get(.Alignment)?.mInt ?? mTLI.GetByValTypeAlignment(memoryType, layout);
			}
		}
		if (flags.mIsSwiftSelf)
			flags.mIsReturned = false;
	}

	/// Splits a value into the parts that have simple types of the machine.
	protected void SplitToValueTypes(CallArgInfo arg, List<CallArgInfo> parts, DataLayout layout, uint32 convention)
	{
		let context = arg.mType.mContext;
		let types = scope List<EVT>();
		CodeGenAnalysis.ComputeValueVTs(mTLI, layout, arg.mType, types);
		if (types.IsEmpty)
			return;
		if (types.Count == 1)
		{
			// Nothing to split, but the type may have been one like [1 x double].
			parts.Add(new .(arg.mRegs, types[0].GetType(context), arg.mOrigIndex, arg.mFlags[0], arg.mOrigValue));
			return;
		}
		let needsBlock = mTLI.FunctionArgumentNeedsConsecutiveRegisters(arg.mType, convention, false, layout);
		for (int i < types.Count)
		{
			let part = new CallArgInfo(scope Register[](arg.mRegs[i]), types[i].GetType(context), arg.mOrigIndex, arg.mFlags[0]);
			if (needsBlock)
				part.mFlags[0].mIsInConsecutiveRegs = true;
			parts.Add(part);
		}
		parts.Back.mFlags[0].mIsInConsecutiveRegsLast = true;
	}

	// Parts of values

	/// Puts vectors together that cover the results.
	static void MergeVectorRegsToResultRegs(MachineIRBuilder builder, Span<Register> dests, Span<Register> sources)
	{
		let regInfo = builder.mRegInfo;
		let type = regInfo.GetType(dests[0]);
		let part = regInfo.GetType(sources[0]);
		let cover = GISel.GetCoverTy(type, part);
		if (cover == type)
		{
			// The usual case without padding.
			builder.BuildConcatVectors(dests[0], sources);
			return;
		}
		if (cover != part)
		{
			builder.BuildDeleteTrailingVectorElements(dests[0], builder.BuildMergeLikeInstr(cover, sources));
			return;
		}
		let count = cover.Bits / type.Bits;
		if (count == 1)
		{
			builder.BuildDeleteTrailingVectorElements(dests[0], sources[0]);
			return;
		}
		let padded = scope List<Register>(dests);
		while (padded.Count < count)
			padded.Add(regInfo.CreateGeneric(type));
		builder.BuildUnmerge(padded, sources[0]);
	}

	/// Combines the registers that were passed into the registers of the value.
	static void BuildCopyFromRegs(MachineIRBuilder builder, Span<Register> origRegs, Span<Register> regs, LLT type, LLT part, ArgFlags flags)
	{
		var regs;
		var part;
		let regInfo = builder.mRegInfo;
		if (part == type)
			return;
		let isSingle = (origRegs.Length == 1) && (regs.Length == 1);
		if ((part.Bits == type.Bits) && isSingle)
		{
			builder.BuildBitcast(origRegs[0], regs[0]);
			return;
		}
		// The elements were extended.
		if ((part.IsVector == type.IsVector) && (part.ScalarBits > type.ScalarBits) && (!part.IsVector || (part.Count == type.Count)) && isSingle)
		{
			var source = regs[0];
			let locType = regInfo.GetType(source);
			if (flags.mIsSExt)
				source = builder.BuildAssertSExt(locType, source, type.ScalarBits)[0].Reg;
			else if (flags.mIsZExt)
				source = builder.BuildAssertZExt(locType, source, type.ScalarBits)[0].Reg;
			let origType = regInfo.GetType(origRegs[0]);
			if (origType.IsPointer)
				builder.BuildIntToPtr(origRegs[0], builder.BuildTrunc(LLT.Scalar(origType.Bits), source));
			else
				builder.BuildTrunc(origRegs[0], source);
			return;
		}
		if (!type.IsVector && !part.IsVector)
		{
			let origType = regInfo.GetType(origRegs[0]);
			let size = part.Bits * regs.Length;
			if (size == origType.Bits)
				builder.BuildMergeValues(origRegs[0], regs);
			else
				builder.BuildTrunc(origRegs[0], builder.BuildMergeLikeInstr(LLT.Scalar(size), regs));
			return;
		}
		if (part.IsVector)
		{
			let casts = scope List<Register>(regs);
			// If both the number and the size of the elements differ, the elements get the right size first.
			if ((part.Bits > type.Bits) && (part.ScalarBits == type.ScalarBits * 2) && (regs.Length == 1))
			{
				part = part.ChangeElement(type.Element).ChangeCount(part.Count * 2);
				casts[0] = builder.BuildBitcast(part, regs[0])[0].Reg;
			}
			if (type.ScalarType != part.Element)
			{
				let common = GISel.GetGCDType(type, part);
				for (var reg in ref casts)
					reg = builder.BuildBitcast(common, reg)[0].Reg;
			}
			MergeVectorRegsToResultRegs(builder, origRegs, casts);
			return;
		}
		let element = type.Element;
		// The types of the places are not pointers.
		let realElement = regInfo.GetType(origRegs[0]).Element;
		if (element == part)
		{
			if (realElement.IsPointer)
			{
				for (let reg in regs)
					regInfo.SetType(reg, realElement);
			}
			builder.BuildBuildVector(origRegs[0], regs);
		}
		else if (element.Bits > part.Bits)
		{
			// Each element comes in several registers.
			let merges = scope List<Register>();
			let count = (element.Bits + part.Bits - 1) / part.Bits;
			let extended = LLT.Scalar(part.Bits * count);
			for (int i < type.Count)
			{
				var merge = builder.BuildMergeLikeInstr(extended, regs.Slice(0, count));
				if (extended.Bits > realElement.Bits)
					merge = builder.BuildTrunc(realElement, merge);
				regInfo.SetType(merge[0].Reg, realElement);
				merges.Add(merge[0].Reg);
				regs = regs.Slice(count);
			}
			builder.BuildBuildVector(origRegs[0], merges);
		}
		else
		{
			// Each element was extended.
			let count = type.Count;
			let wide = LLT.Vector(count, part);
			Register vector;
			if (count == regs.Length)
				vector = builder.BuildBuildVector(wide, regs)[0].Reg;
			else
			{
				// Several elements are in one register.
				let origElement = regInfo.GetType(origRegs[0]).Element;
				let perReg = regInfo.GetType(regs[0]).Bits / origElement.Bits;
				let elements = scope List<Register>();
				for (let reg in regs)
				{
					let unmerge = builder.BuildUnmerge(origElement, reg);
					for (int k < perReg)
						elements.Add(builder.BuildAnyExt(part, unmerge[k].Reg)[0].Reg);
				}
				if (elements.Count > count)
					elements.Count = count;
				vector = builder.BuildBuildVector(wide, elements)[0].Reg;
			}
			builder.BuildTrunc(origRegs[0], vector);
		}
	}

	/// Splits or extends a value for the registers that it is passed in.
	static void BuildCopyToRegs(MachineIRBuilder builder, Span<Register> dests, Register source, LLT sourceType, LLT part, int32 extendOp)
	{
		if ((part.IsVector == sourceType.IsVector) && (part.ScalarBits > sourceType.ScalarBits))
		{
			builder.BuildInstr(extendOp, dests[0], source);
			return;
		}
		if (sourceType.IsVector && !part.IsVector && (part.Bits > sourceType.Element.Bits))
		{
			// The elements are passed on their own, and extended.
			let unmerge = builder.BuildUnmerge(sourceType.Element, source);
			for (int i < dests.Length)
				builder.BuildAnyExt(dests[i], unmerge[i].Reg);
			return;
		}
		if (sourceType.IsVector && part.IsVector && (part.Bits == sourceType.Bits) && (sourceType.Count < part.Count))
		{
			// Such as <2 x float> in a register for <4 x float>.
			builder.BuildPadVectorWithUndefElements(dests[0], source);
			return;
		}
		if (GISel.GetGCDType(sourceType, part) == part)
		{
			builder.BuildUnmerge(dests, source);
			return;
		}
		if (sourceType.IsVector && !part.IsVector && (sourceType.ScalarBits > part.Bits))
		{
			let extended = LLT.Vector(sourceType.Count, part.ScalarBits * dests.Length / sourceType.Count);
			builder.BuildUnmerge(dests, builder.BuildAnyExt(extended, source));
			return;
		}
		let destType = builder.mRegInfo.GetType(dests[0]);
		let cover = GISel.GetCoverTy(sourceType, part);
		if (part.IsVector && (cover == part))
		{
			builder.BuildPadVectorWithUndefElements(dests[0], source);
			return;
		}
		let sourceSize = sourceType.Bits;
		var whole = source;
		if (!cover.IsVector && (cover.Bits != sourceSize))
		{
			if (sourceType.IsScalar && destType.IsScalar)
			{
				let size = (int)MathExtras.AlignTo((uint64)sourceSize, (uint64)destType.Bits);
				whole = builder.BuildInstr(extendOp, LLT.Scalar(size), source)[0].Reg;
			}
			else
			{
				let undef = builder.BuildUndef(sourceType)[0].Reg;
				let parts = scope List<Register>()..Add(source);
				for (int size = sourceSize; size != cover.Bits; size += sourceSize)
					parts.Add(undef);
				whole = builder.BuildMergeLikeInstr(cover, parts)[0].Reg;
			}
		}
		if (cover.IsVector && (cover.Bits != sourceSize))
			whole = builder.BuildPadVectorWithUndefElements(cover, source)[0].Reg;
		builder.BuildUnmerge(dests, whole);
	}

	static int32 ExtendOpFromFlags(ArgFlags flags) => flags.mIsSExt ? TargetOpcode.G_SEXT : (flags.mIsZExt ? TargetOpcode.G_ZEXT : TargetOpcode.G_ANYEXT);

	// Places

	protected bool DetermineAndHandleAssignments(ValueHandler handler, ValueAssigner assigner, List<CallArgInfo> args, MachineIRBuilder builder, uint32 convention,
		bool isVarArg)
	{
		let locs = scope List<CCValAssign>();
		let state = scope CCState(convention, isVarArg, builder.mFunc, mTLI, locs);
		return DetermineAssignments(assigner, args, state) && HandleAssignments(handler, args, state, locs, builder);
	}

	bool DetermineAssignments(ValueAssigner assigner, List<CallArgInfo> args, CCState state)
	{
		let layout = state.mMF.DataLayout;
		for (int i < args.Count)
		{
			let arg = args[i];
			let type = mTLI.GetValueType(layout, arg.mType);
			let partVT = mTLI.GetRegisterTypeForCallingConv(state.mCallingConv, type);
			let count = mTLI.GetNumRegistersForCallingConv(state.mCallingConv, type);
			if (count == 1)
			{
				if (assigner.AssignArg(i, partVT, partVT, .Full, arg, arg.mFlags[0], state))
					return false;
				continue;
			}
			let origFlags = arg.mFlags[0];
			arg.mFlags.Clear();
			for (int part < count)
			{
				var flags = origFlags;
				if (part == 0)
					flags.mIsSplit = true;
				else
				{
					flags.mOrigAlign = 1;
					flags.mIsSplitEnd = part == count - 1;
				}
				arg.mFlags.Add(flags);
				if (assigner.AssignArg(i, partVT, partVT, .Full, arg, flags, state))
					return false;
			}
		}
		return true;
	}

	bool HandleAssignments(ValueHandler handler, List<CallArgInfo> args, CCState state, List<CCValAssign> locs, MachineIRBuilder builder)
	{
		let func = builder.mFunc;
		let regInfo = func.mRegInfo;
		let layout = func.DataLayout;
		// Copies to registers wait until all stores are done, so that a stack protector finds the point where it may split the block: between the last store
		// and the first copy.
		let delayed = scope List<(Register reg, CCValAssign loc)>();
		int j = 0;
		for (int i < args.Count)
		{
			let arg = args[i];
			// Places that need more than a move, and those that hold an address, only come with conventions of other systems or with 32 bits.
			if (locs[j].mIsCustom || (locs[j].mInfo == .Indirect))
				return false;
			let locType = LLT.Of(locs[j].mLocVT);
			let valType = LLT.Of(locs[j].mValVT);
			let newType = handler.mIsIncoming ? locType : valType;
			let origType = GISel.GetLLTForType(arg.mType, layout);
			let count = arg.mFlags.Count;
			arg.mOrigRegs.Clear();
			arg.mOrigRegs.AddRange(arg.mRegs);
			if ((count != 1) || (newType != origType))
			{
				arg.mRegs.Clear();
				for (int part < count)
					arg.mRegs.Add(regInfo.CreateGeneric(newType));
			}
			if (!handler.mIsIncoming && (origType != valType))
				BuildCopyToRegs(builder, arg.mRegs, arg.mOrigRegs[0], origType, valType, ExtendOpFromFlags(arg.mFlags[0]));
			for (int part < count)
			{
				let reg = arg.mRegs[part];
				let loc = locs[j + part];
				let flags = arg.mFlags[part];
				if (loc.IsMem && !flags.mIsByVal)
				{
					let memoryType = handler.GetStackValueStoreType(loc, flags);
					let address = handler.GetStackAddress((.)memoryType.Bytes, loc.Offset, let pointer, flags);
					handler.AssignValueToAddress(reg, address, memoryType, pointer, loc);
				}
				else if (loc.IsMem)
				{
					// No target passes these to here.
					return false;
				}
				else if (handler.mIsIncoming)
					handler.AssignValueToReg(reg, loc.Register, loc);
				else
					delayed.Add((reg, loc));
			}
			if (handler.mIsIncoming && (mTLI.GetValueType(layout, arg.mType) != EVT(locs[j].mLocVT)))
				BuildCopyFromRegs(builder, arg.mOrigRegs, arg.mRegs, origType, locType, arg.mFlags[0]);
			j += count;
		}
		for (let (reg, loc) in delayed)
			handler.AssignValueToReg(reg, loc.Register, loc);
		return true;
	}

	// Results in memory

	/// Loads the parts of a result from the place that was passed to the function.
	protected void InsertSRetLoads(MachineIRBuilder builder, IRType returnType, Span<Register> regs, Register demoteReg, int frameIndex)
	{
		let func = builder.mFunc;
		let layout = func.DataLayout;
		let types = scope List<EVT>();
		let offsets = scope List<uint64>();
		CodeGenAnalysis.ComputeValueVTs(mTLI, layout, returnType, types, null, offsets);
		let align = layout.PreferredAlign(returnType);
		let offsetType = LLT.Scalar(layout.IndexBits(layout.mAllocaAddressSpace));
		let pointer = MachinePointerInfo.FixedStack(func, frameIndex);
		for (int i < types.Count)
		{
			Register address = .None;
			builder.MaterializeObjectPtrOffset(ref address, demoteReg, offsetType, offsets[i]);
			builder.BuildLoad(regs[i], address, func.CreateMemOperand(pointer, .Load, func.mRegInfo.GetType(regs[i]), MathExtras.CommonAlignment(align, offsets[i])));
		}
	}

	protected void InsertSRetStores(MachineIRBuilder builder, IRType returnType, Span<Register> regs, Register demoteReg)
	{
		let func = builder.mFunc;
		let layout = func.DataLayout;
		let types = scope List<EVT>();
		let offsets = scope List<uint64>();
		CodeGenAnalysis.ComputeValueVTs(mTLI, layout, returnType, types, null, offsets);
		let align = layout.PreferredAlign(returnType);
		let offsetType = LLT.Scalar(layout.IndexBits(layout.mAllocaAddressSpace));
		let pointer = MachinePointerInfo.Unknown(layout.mAllocaAddressSpace);
		for (int i < types.Count)
		{
			Register address = .None;
			builder.MaterializeObjectPtrOffset(ref address, demoteReg, offsetType, offsets[i]);
			builder.BuildStore(regs[i], address, func.CreateMemOperand(pointer, .Store, func.mRegInfo.GetType(regs[i]), MathExtras.CommonAlignment(align, offsets[i])));
		}
	}

	/// Adds the argument with the address for the result in front of the others.
	protected void InsertSRetIncomingArgument(IRFunction func, List<CallArgInfo> args, ref Register demoteReg, MachineRegisterInfo regInfo, DataLayout layout)
	{
		let space = layout.mAllocaAddressSpace;
		demoteReg = regInfo.CreateGeneric(.Pointer(space, layout.PointerBits(space)));
		let pointerType = func.mModule.mContext.GetPointer(space);
		let arg = new CallArgInfo(scope Register[](demoteReg), mTLI.GetValueType(layout, pointerType).GetType(func.mModule.mContext), CallArgInfo.cNoIndex);
		SetArgFlags(arg, func.mAttributes.mRet, layout);
		arg.mFlags[0].mIsSRet = true;
		args.Insert(0, arg);
	}

	void InsertSRetOutgoingArgument(MachineIRBuilder builder, CallBase call, GCallInfo info)
	{
		let layout = builder.DataLayout;
		let type = call.mType;
		let space = layout.mAllocaAddressSpace;
		let frameIndex = builder.mFunc.mFrame.CreateObject((.)layout.AllocSize(type), layout.PreferredAlign(type));
		let demoteReg = builder.BuildFrameIndex(LLT.Pointer(space, layout.PointerBits(space)), frameIndex)[0].Reg;
		let arg = new CallArgInfo(scope Register[](demoteReg), type.mContext.GetPointer(space), CallArgInfo.cNoIndex);
		SetArgFlags(arg, call.mAttributes.mRet, layout);
		arg.mFlags[0].mIsSRet = true;
		info.mOrigArgs.Insert(0, arg);
		info.mDemoteStackIndex = frameIndex;
		info.mDemoteRegister = demoteReg;
	}

	// Results

	protected static bool CheckReturn(CCState state, Span<ReturnPart> outs, CCAssignFn assign)
	{
		for (int i < outs.Length)
		{
			if (assign(i, outs[i].mVT, outs[i].mVT, .Full, outs[i].mFlags, outs[i].mType, state))
				return false;
		}
		return true;
	}

	void GetReturnInfo(uint32 convention, IRType type, AttributeList attributes, List<ReturnPart> outs, DataLayout layout)
	{
		let types = scope List<EVT>();
		CodeGenAnalysis.ComputeValueVTs(mTLI, layout, type, types);
		var flags = ArgFlags();
		AddFlags(ref flags, scope (kind) => attributes.HasRet(kind));
		for (let each in types)
		{
			let part = mTLI.GetRegisterTypeForCallingConv(convention, each);
			for (int i < mTLI.GetNumRegistersForCallingConv(convention, each))
				outs.Add(.() { mType = EVT(part).GetType(type.mContext), mVT = part, mFlags = flags });
		}
	}

	/// Whether the result of the function fits into registers.
	public bool CheckReturnTypeForCallConv(MachineFunction func)
	{
		let source = func.mSource;
		let parts = scope List<ReturnPart>();
		GetReturnInfo(source.mCallingConv, source.ReturnType, source.mAttributes, parts, func.DataLayout);
		return CanLowerReturn(func, source.mCallingConv, parts, source.FunctionType.mVarArg);
	}

	/// Makes a call of the IR. calleeReg is asked for the register of the callee if the call is an indirect one.
	public bool LowerCall(MachineIRBuilder builder, CallBase call, Span<Register> resultRegs, List<List<Register>> argRegs, Register swiftErrorVReg,
		delegate Register() calleeReg)
	{
		let info = scope GCallInfo();
		let layout = builder.DataLayout;
		let func = builder.mFunc;
		let regInfo = func.mRegInfo;
		var canBeTailCalled = call.IsTailCall && CodeGenAnalysis.IsInTailCallPosition(call, mTLI) &&
			(func.mSource.GetFnAttribute("disable-tail-calls")?.mString != "true");
		let convention = call.mCallingConv;
		let returnType = call.mType;
		let isVarArg = call.mFunctionType.mVarArg;
		let parts = scope List<ReturnPart>();
		GetReturnInfo(convention, returnType, call.mAttributes, parts, layout);
		info.mCanLowerReturn = CanLowerReturn(func, convention, parts, isVarArg);
		info.mIsConvergent = call.IsConvergent;
		if (!info.mCanLowerReturn)
		{
			// The address of the result points into the frame of the caller, which a tail call would remove.
			InsertSRetOutgoingArgument(builder, call, info);
			canBeTailCalled = false;
		}
		for (int i < call.mNumArgs)
		{
			let value = call.GetOperand(i);
			let arg = new CallArgInfo(argRegs[i], value.mType, i, default, value);
			AddFlags(ref arg.mFlags[0], scope (kind) => call.ParamHasAttr(i, kind));
			SetArgFlags(arg, call.mAttributes.GetParam(i), layout);
			if (i >= call.mFunctionType.NumParams)
				arg.mFlags[0].mIsVarArg = true;
			// It may point to memory of this function.
			if (arg.mFlags[0].mIsSRet && (value is Instruction))
				canBeTailCalled = false;
			info.mOrigArgs.Add(arg);
		}
		let callee = call.Callee.StripPointerCasts();
		if (let target = callee as IRFunction)
		{
			if (target.HasFnAttribute(.NonLazyBind))
				info.mCallee = .Use(builder.BuildGlobalValue(GISel.GetLLTForType(target.mType, layout), target)[0].Reg);
			else
				info.mCallee = .Global(target);
		}
		else if (let target = callee as GlobalIndirect)
			info.mCallee = .Global(target);
		else
			info.mCallee = .Use(calleeReg());

		Register alignReg = .None;
		info.mOrigRet = new CallArgInfo(resultRegs, returnType, 0);
		AddFlags(ref info.mOrigRet.mFlags[0], scope (kind) => call.HasRetAttr(kind));
		let returnAlign = call.RetAlign;
		if (!returnType.IsVoid)
		{
			SetArgFlags(info.mOrigRet, call.mAttributes.mRet, layout);
			if (returnAlign > 1)
			{
				alignReg = regInfo.Clone(resultRegs[0]);
				info.mOrigRet.mRegs[0] = alignReg;
			}
		}
		info.mCall = call;
		info.mCallConv = convention;
		info.mSwiftErrorVReg = swiftErrorVReg;
		info.mIsMustTailCall = call.IsMustTailCall;
		info.mIsTailCall = canBeTailCalled;
		info.mIsVarArg = isVarArg;
		if (!LowerCall(builder, info))
			return false;
		if (alignReg.IsValid && !info.mLoweredTailCall)
			builder.BuildAssertAlign(resultRegs[0], alignReg, returnAlign);
		return true;
	}
}
