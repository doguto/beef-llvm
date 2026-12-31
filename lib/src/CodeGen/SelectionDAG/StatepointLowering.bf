// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/CodeGen/SelectionDAG/StatepointLowering.cpp
using System;
using System.Collections;
using BeefLLVM.ADT;
using BeefLLVM.Analysis;
using BeefLLVM.IR;

namespace BeefLLVM.CodeGen;

/// Where the value of a gc.relocate is after its statepoint.
struct StatepointRelocation
{
	public enum Kind
	{
		/// The value did not need to be relocated and can be used directly.
		case NoRelocate;
		/// Value was spilled to stack and needs filled at the gc.relocate.
		case Spill;
		/// The result of the statepoint in a register for another block.
		case VReg;
		/// The result of the statepoint in the same block.
		case Node;
	}

	public Kind mKind;
	public int mFrameIndex;
	public Register mRegister;
}

extension FunctionLoweringInfo
{
	/// Stack slots that were allocated for statepoints. Each statepoint can use them again.
	public List<int> mStatepointStackSlots = new .() ~ delete _;
	/// What happened to the values that are relocated, for each statepoint.
	public Dictionary<Value, Dictionary<Value, StatepointRelocation>> mStatepointRelocations = new .() ~ DeleteDictionaryAndValues!(_);
}

/// What the lowering of one statepoint has to remember.
class StatepointLoweringState
{
	/// Maps pre-relocation value (gc pointer directly incoming into statepoint) into its location (currently only stack slots).
	Dictionary<SDValue, SDValue> mLocations = new .() ~ delete _;
	/// A boolean indicator for each slot listed in the FunctionInfo as to whether it has been used in the current statepoint.
	List<bool> mAllocatedStackSlots = new .() ~ delete _;
	/// Points just beyond the last slot known to have been allocated.
	int mNextSlotToAllocate;

	public void StartNewStatepoint(FunctionLoweringInfo info)
	{
		mLocations.Clear();
		mNextSlotToAllocate = 0;
		mAllocatedStackSlots.Clear();
		mAllocatedStackSlots.Resize(info.mStatepointStackSlots.Count);
	}

	public void Clear()
	{
		mLocations.Clear();
		mAllocatedStackSlots.Clear();
	}

	/// Not valid if the value has no location.
	public SDValue GetLocation(SDValue value) => mLocations.TryGetValue(value, let location) ? location : default;
	public void SetLocation(SDValue value, SDValue location) => mLocations[value] = location;
	public bool IsStackSlotAllocated(int index) => mAllocatedStackSlots[index];
	public void ReserveStackSlot(int index) => mAllocatedStackSlots[index] = true;

	/// Get a stack slot we can use to store an value of type ValueType. This will hopefully be a recylced slot from another statepoint.
	public int AllocateStackSlot(EVT type, SelectionDAG dag, FunctionLoweringInfo info)
	{
		let frame = dag.mMF.mFrame;
		let slots = info.mStatepointStackSlots;
		// First look for a previously created stack slot which is not in use (accounting for the fact arbitrary slots may already be reserved), or to create a
		// new stack slot and use it.
		for (; mNextSlotToAllocate < slots.Count; mNextSlotToAllocate++)
		{
			if (!mAllocatedStackSlots[mNextSlotToAllocate] && ((int64)frame[slots[mNextSlotToAllocate]].mSize == (int64)type.StoreSize))
			{
				mAllocatedStackSlots[mNextSlotToAllocate] = true;
				return slots[mNextSlotToAllocate];
			}
		}
		// Couldn't find a free slot, so create a new one.
		let index = ((FrameIndexSDNode)dag.CreateStackTemporary(type).mNode).mIndex;
		frame[index].mIsStatepointSpillSlot = true;
		slots.Add(index);
		mAllocatedStackSlots.Add(true);
		return index;
	}
}

/// Describes a gc.statepoint or a gc.statepoint like thing for the purposes of lowering into a STATEPOINT node.
class StatepointLoweringInfo
{
	/// Bases[i] is the base pointer for Ptrs[i]. Together they denote the set of gc pointers this STATEPOINT has to relocate.
	public List<Value> mBases = new .() ~ delete _;
	public List<Value> mPointers = new .() ~ delete _;
	/// The set of gc.relocate calls associated with this gc.statepoint.
	public List<CallBase> mRelocates = new .() ~ delete _;
	/// The full list of gc-live arguments to the gc.statepoint being lowered.
	public List<Value> mGCLives = new .() ~ delete _;
	/// The gc.statepoint instruction, or null.
	public CallBase mStatepoint;
	/// The list of GC transition arguments present in the gc.statepoint being lowered.
	public List<Value> mTransitionArgs = new .() ~ delete _;
	/// The ID that the resulting STATEPOINT instruction has to report.
	public uint64 mID = uint64.MaxValue;
	/// Information regarding the underlying call instruction.
	public CallLoweringInfo mCall ~ delete _;
	/// The deoptimization state associated with this gc.statepoint call, if any.
	public List<Value> mDeoptState = new .() ~ delete _;
	/// Flags associated with the meta arguments being lowered.
	public uint64 mFlags = uint64.MaxValue;
	/// The number of patchable bytes the call needs to get lowered into.
	public int mNumPatchBytes = -1;
	/// The exception handling unwind destination, in case this represents an invoke of gc.statepoint.
	public BasicBlock mEHPad;

	public this(SelectionDAG dag)
	{
		mCall = new .(dag);
	}
}

extension SelectionDAGBuilder
{
	/// What a runtime finds in place of an undefined value.
	const int64 cUndefMarker = 0xFEFEFEFEL;

	StatepointLoweringState mStatepointState = new .() ~ delete _;

	EVT FrameIndexType => TLI.GetFrameIndexTy(Layout);

	void PushStackMapConstant(List<SDValue> operands, uint64 value)
	{
		let loc = Loc;
		operands.Add(mDAG.GetTargetConstant(StackMaps.cConstantOp, loc, MVT.i64));
		operands.Add(mDAG.GetTargetConstant(value, loc, MVT.i64));
	}

	/// Utility function for reservePreviousStackSlotForValue. Tries to find stack slot index to use if value was spilled as part of a previous statepoint.
	int? FindPreviousSpillSlot(Value value, int depth)
	{
		// Can not look any further - give up now
		if (depth <= 0)
			return null;
		// Spill location is known for gc relocates
		if (let relocate = InstCast.AsGCRelocateInst(value))
		{
			let statepoint = relocate.Statepoint;
			if ((statepoint is CallBase) && mFuncInfo.mStatepointRelocations.TryGetValue(statepoint, let map) && map.TryGetValue(relocate, let record) &&
				(record.mKind == .Spill))
				return record.mFrameIndex;
			return null;
		}
		// Look through bitcast instructions.
		let inst = value as Instruction;
		if ((inst != null) && (inst.mOpcode == .BitCast))
			return FindPreviousSpillSlot(inst.GetOperand(0), depth - 1);
		// Look through phi nodes. All incoming values should have same known stack slot, otherwise result is unknown.
		if (let phi = value as PHINode)
		{
			int? merged = null;
			for (int i < phi.NumIncoming)
			{
				let slot = FindPreviousSpillSlot(phi.GetIncomingValue(i), depth - 1);
				if (!slot.HasValue || (merged.HasValue && (merged.Value != slot.Value)))
					return null;
				merged = slot;
			}
			return merged;
		}
		return null;
	}

	/// Return true if-and-only-if the given SDValue can be lowered as either a constant argument or a stack reference. The key point is that the value doesn't
	/// need to be spilled or tracked as a vreg use.
	static bool WillLowerDirectly(SDValue incoming)
	{
		// We are making an unchecked assumption that the frame size <= 2^16 as that is the largest offset which can be encoded in the stackmap format.
		if (incoming.mNode is FrameIndexSDNode)
			return true;
		// The largest constant describeable in the StackMap format is 64 bits.
		if (incoming.Type.Bits > 64)
			return false;
		return SDPattern.IsIntOrFPConstant(incoming) || incoming.IsUndef;
	}

	/// Try to find existing copies of the incoming values in stack slots used for statepoint spilling. If we can find a spill slot for the incoming value, mark
	/// that slot as allocated, and reuse the same slot for this safepoint. This helps to avoid series of loads and stores that only serve to reshuffle values on
	/// the stack between calls.
	void ReservePreviousStackSlotForValue(Value value)
	{
		let incoming = GetValue(value);
		// Constants, undefined values and objects of the stack are not spilled, and duplicates have their place already.
		if (WillLowerDirectly(incoming) || mStatepointState.GetLocation(incoming).IsValid)
			return;
		let found = FindPreviousSpillSlot(value, 6);
		if (!found.HasValue)
			return;
		let offset = mFuncInfo.mStatepointStackSlots.IndexOf(found.Value);
		Runtime.Assert(offset >= 0, "Value spilled to the unknown stack slot");
		// The slot may have been used for another value.
		if (mStatepointState.IsStackSlotAllocated(offset))
			return;
		// Reserve this stack slot
		mStatepointState.ReserveStackSlot(offset);
		// Cache this slot so we find it when going through the normal assignment loop.
		mStatepointState.SetLocation(incoming, mDAG.GetTargetFrameIndex(found.Value, FrameIndexType));
	}

	/// Extract call from statepoint, lower it and return pointer to the call node. Also update NodeMap so that getValue(statepoint) will reference lowered call
	/// result.
	(SDValue result, SDNode call) LowerCallFromStatepointInfo(StatepointLoweringInfo info)
	{
		let result = LowerInvokable(info.mCall, info.mEHPad);
		var end = result.chain.mNode;
		if (end.mOpcode == ISD.EH_LABEL)
			end = end[0].mNode;
		if (!info.mCall.mRetType.IsVoid)
		{
			if (end.mOpcode == ISD.LOAD)
				end = end[0].mNode;
			else
			{
				while (end.mOpcode == ISD.CopyFromReg)
					end = end[0].mNode;
			}
		}
		Runtime.Assert(end.mOpcode == ISD.CALLSEQ_END, "expected the end of a call");
		return (result.result, end[0].mNode);
	}

	MachineMemOperand GetSlotMemOperand(int index, MachineMemOperand.Flags flags = .Store | .Load | .Volatile)
	{
		let object = ref MF.mFrame[index];
		return MF.CreateMemOperand(MachinePointerInfo.FixedStack(MF, index), flags, LLT.Scalar(object.mSize * 8), object.mAlign);
	}

	/// Lower a single value incoming to a statepoint node. This value can be either a deopt value or a gc value, the handling is the same.
	void LowerIncomingStatepointValue(SDValue incoming, bool requiresSpillSlot, List<SDValue> operands, List<MachineMemOperand> memory)
	{
		if (WillLowerDirectly(incoming))
		{
			if (let object = incoming.mNode as FrameIndexSDNode)
			{
				// This handles allocas as arguments to the statepoint (this is only really meaningful for a deopt value. For GC, we'd be trying to relocate the
				// address of the alloca itself?)
				operands.Add(mDAG.GetTargetFrameIndex(object.mIndex, FrameIndexType));
				memory.Add(GetSlotMemOperand(object.mIndex));
			}
			// Put an easily recognized constant that's unlikely to be a valid value so that uses of undef by the consumer of the stackmap is easily recognized.
			else if (incoming.IsUndef)
				PushStackMapConstant(operands, (.)cUndefMarker);
			// If the original value was a constant, make sure it gets recorded as such in the stackmap. This is required so that the consumer can parse any
			// internal format to the deopt state. It also handles null pointers and other constant pointers in GC states.
			else if (let constant = incoming.mNode as ConstantSDNode)
				PushStackMapConstant(operands, (.)constant.SExtValue);
			else
				PushStackMapConstant(operands, ((ConstantFPSDNode)incoming.mNode).APFValue.mBits.ZExtValue);
			return;
		}
		if (!requiresSpillSlot)
		{
			// If this value is live in (not live-on-return, or live-through), we can treat it the same way patchpoint treats it's "live in" values. We'll end up
			// folding some of these into stack references, but they'll be handled by the register allocator. Note that we do not have the notion of a late use so
			// these values might be placed in registers which are clobbered by the call. This is fine for live-in. For live-through fix-up pass should be executed
			// to force spilling of such registers.
			operands.Add(incoming);
			return;
		}
		// Otherwise, locate a spill slot and explicitly spill it so it can be found by the runtime later. Note: We know all of these spills are independent, but
		// don't bother to exploit that chain wise. DAGCombine will happily do so as needed, so doing it here would be a small compile time win at most.
		var chain = GetRoot();
		var location = mStatepointState.GetLocation(incoming);
		// Emit new store if we didn't do it for this ptr before
		if (!location.IsValid)
		{
			let index = mStatepointState.AllocateStackSlot(incoming.Type, mDAG, mFuncInfo);
			// We use TargetFrameIndex so that isel will not select it into LEA
			location = mDAG.GetTargetFrameIndex(index, FrameIndexType);
			chain = mDAG.GetStore(chain, Loc, incoming, location, GetSlotMemOperand(index, .Store));
			memory.Add(GetSlotMemOperand(index));
			mStatepointState.SetLocation(incoming, location);
		}
		operands.Add(location);
		mDAG.SetRoot(chain);
	}

	/// Return true if value V represents the GC value. The behavior is conservative in case it is not sure that value is not GC the function returns true.
	bool IsGCValue(Value value)
	{
		if (!value.mType.ScalarType.IsPointer)
			return false;
		let collector = MF.mSource.mGC;
		if (collector == null)
			return true;
		return GCStrategy.IsGCManagedPointer(collector, value.mType) ?? true;
	}

	/// Lower deopt state and gc pointer arguments of the statepoint. The actual lowering is described in lowerIncomingStatepointValue. This function is
	/// responsible for lowering everything in the right position and playing some tricks to avoid redundant stack manipulation where possible. On completion,
	/// operands will contain ready to use operands for machine code statepoint. registers gets the results for the pointers that stay in registers.
	void LowerStatepointMetaArgs(List<SDValue> operands, List<MachineMemOperand> memory, List<SDValue> pointers, Dictionary<SDValue, int> registers,
		StatepointLoweringInfo info)
	{
		let options = TLI.mTM.mOptions;
		// Lower the deopt and gc arguments for this statepoint. Layout will be: deopt argument length, deopt arguments.., gc arguments...
		let isLiveIn = (info.mFlags & StatepointFlags.cDeoptLiveIn) != 0;
		let landingPadPointers = scope HashSet<SDValue>();
		if (!options.mUseRegistersForGCPointersInLandingPad && (info.mStatepoint != null) && (info.mStatepoint.mOpcode == .Invoke))
		{
			let landingPad = info.mStatepoint.UnwindDest.FirstNonPHI;
			for (let relocate in info.mRelocates)
			{
				if (relocate.GetOperand(0) == landingPad)
				{
					landingPadPointers.Add(GetValue(relocate.BasePtr));
					landingPadPointers.Add(GetValue(relocate.DerivedPtr));
				}
			}
		}

		// Decide which deriver pointers will go on VRegs. pointers lists each of them once.
		let indices = scope Dictionary<SDValue, int>();
		void ProcessPointer(Value value)
		{
			let node = GetValue(value);
			if (!indices.TryAdd(node, pointers.Count))
				return; // skip duplicates
			pointers.Add(node);
			if ((registers.Count >= options.mMaxRegistersForGCPointers) || node.Type.IsVector || landingPadPointers.Contains(node) || WillLowerDirectly(node))
				return;
			registers[node] = registers.Count;
		}
		// Process derived pointers first to give them more chance to go on VReg.
		for (let value in info.mPointers)
			ProcessPointer(value);
		for (let value in info.mBases)
			ProcessPointer(value);

		bool RequiresSpillSlot(Value value)
		{
			let node = GetValue(value);
			if (!TLI.IsTypeLegal(node.Type))
				return true;
			if (IsGCValue(value))
				return !registers.ContainsKey(node);
			return !(isLiveIn || options.mUseRegistersForDeoptValues);
		}

		// Before we actually start lowering (and allocating spill slots for values), reserve any stack slots which we judge to be profitable to reuse for a
		// particular value. This is purely an optimization over the code below and doesn't change semantics at all. It is important for performance that we
		// reserve slots for both deopt and gc values before lowering either.
		for (let value in info.mDeoptState)
		{
			if (RequiresSpillSlot(value))
				ReservePreviousStackSlotForValue(value);
		}
		for (let value in info.mPointers)
		{
			if (!registers.ContainsKey(GetValue(value)))
				ReservePreviousStackSlotForValue(value);
		}
		for (let value in info.mBases)
		{
			if (!registers.ContainsKey(GetValue(value)))
				ReservePreviousStackSlotForValue(value);
		}

		// First, prefix the list with the number of unique values to be lowered. Note that this is the number of *Values* not the number of SDValues required to
		// lower them.
		PushStackMapConstant(operands, (.)info.mDeoptState.Count);
		// The vm state arguments are lowered in an opaque manner. We do not know what type of values are contained within.
		for (let value in info.mDeoptState)
		{
			SDValue incoming = default;
			// If this is a function argument at a static frame index, generate it as the frame index.
			if (let argument = value as Argument)
			{
				let index = mFuncInfo.GetArgumentFrameIndex(argument);
				if (index != null)
					incoming = mDAG.GetFrameIndex(index.Value, FrameIndexType);
			}
			if (!incoming.IsValid)
				incoming = GetValue(value);
			LowerIncomingStatepointValue(incoming, RequiresSpillSlot(value), operands, memory);
		}

		// Finally, go ahead and lower all the gc arguments.
		PushStackMapConstant(operands, (.)pointers.Count);
		for (let node in pointers)
			LowerIncomingStatepointValue(node, !registers.ContainsKey(node), operands, memory);

		// If there are any explicit spill slots passed to the statepoint, record them, but otherwise do not do anything special. These are user provided allocas
		// and give control over placement to the consumer. In this case, it is the contents of the slot which may get updated, not the pointer to the alloca
		let allocas = scope List<SDValue>();
		for (let value in info.mGCLives)
		{
			if (let object = GetValue(value).mNode as FrameIndexSDNode)
			{
				// This handles allocas as arguments to the statepoint
				allocas.Add(mDAG.GetTargetFrameIndex(object.mIndex, FrameIndexType));
				memory.Add(GetSlotMemOperand(object.mIndex));
			}
		}
		PushStackMapConstant(operands, (.)allocas.Count);
		operands.AddRange(allocas);

		// Now construct GC base/derived map;
		PushStackMapConstant(operands, (.)info.mPointers.Count);
		let loc = Loc;
		for (int i < info.mPointers.Count)
		{
			operands.Add(mDAG.GetTargetConstant((.)indices[GetValue(info.mBases[i])], loc, MVT.i64));
			operands.Add(mDAG.GetTargetConstant((.)indices[GetValue(info.mPointers[i])], loc, MVT.i64));
		}
	}

	/// Appends the values for the target at a transition between code with and without garbage collection.
	void PushTransitionArgs(StatepointLoweringInfo info, List<SDValue> operands)
	{
		for (let value in info.mTransitionArgs)
		{
			operands.Add(GetValue(value));
			if (value.mType.IsPointer)
				operands.Add(mDAG.GetSrcValue(value));
		}
	}

	/// Lower into a STATEPOINT instruction. Returns the result of the call.
	SDValue LowerAsStatepoint(StatepointLoweringInfo info)
	{
		// The basic scheme here is that information about both the original call and the safepoint is encoded in the CallInst. We create a temporary call and lower
		// it, then reverse engineer the calling sequence.
		mStatepointState.StartNewStatepoint(mFuncInfo);
		// We schedule gc relocates before removeDuplicateGCPtrs since we _will_ encounter the duplicate gc relocates we elide in removeDuplicateGCPtrs.
		Runtime.Assert((MF.mSource.mGC != null) || info.mBases.IsEmpty, "No gc specified, so cannot relocate pointers!");

		// Lower statepoint vmstate and gcstate arguments
		let metaArgs = scope List<SDValue>();
		let pointers = scope List<SDValue>();
		let memory = scope List<MachineMemOperand>();
		// Maps derived pointer SDValue to statepoint result of relocated pointer.
		let registers = scope Dictionary<SDValue, int>();
		LowerStatepointMetaArgs(metaArgs, memory, pointers, registers, info);

		// Now that we've emitted the spills, we need to update the root so that the call sequence is ordered correctly.
		info.mCall.mChain = GetRoot();
		// Get call node, we will replace it later with statepoint
		let (returnValue, call) = LowerCallFromStatepointInfo(info);

		// Construct the actual GC_TRANSITION_START, STATEPOINT, and GC_TRANSITION_END nodes with all the appropriate arguments and return values.

		// Call Node: Chain, Target, {Args}, RegMask, [Glue]
		var chain = call[0];
		SDValue glue = default;
		let hasGlue = call.GluedNode != null;
		if (hasGlue)
			glue = call[call.NumOperands - 1];
		// Build the GC_TRANSITION_START node if necessary. The operands to the GC_TRANSITION_{START,END} nodes are laid out in the order given to
		// LowerGCTransition{Start,End}. For pointers, there is a SrcValue as well.
		let isTransition = (info.mFlags & StatepointFlags.cGCTransition) != 0;
		if (isTransition)
		{
			let operands = scope List<SDValue>() { chain };
			PushTransitionArgs(info, operands);
			if (hasGlue)
				operands.Add(glue);
			let start = mDAG.GetNode(ISD.GC_TRANSITION_START, Loc, mDAG.GetVTList(MVT.Other, MVT.Glue), (Span<SDValue>)operands);
			chain = start.GetValue(0);
			glue = start.GetValue(1);
		}

		// First build up the operands: <id>, <numPatchBytes>, the number of arguments in registers and the target.
		let operands = scope List<SDValue>();
		operands.Add(mDAG.GetTargetConstant(info.mID, Loc, MVT.i64));
		operands.Add(mDAG.GetTargetConstant((.)info.mNumPatchBytes, Loc, MVT.i32));
		// Calculate and push starting position of vmstate arguments.
		let numArgs = call.NumOperands - (hasGlue ? 4 : 3);
		operands.Add(mDAG.GetTargetConstant((.)numArgs, Loc, MVT.i32));
		operands.Add(SDValue(call[1].mNode, 0));
		// Add call arguments. Get position of register mask in the call.
		let maskIndex = call.NumOperands - (hasGlue ? 2 : 1);
		for (int i = 2; i < maskIndex; i++)
			operands.Add(call[i]);
		// Add a constant argument for the calling convention and for the flags.
		PushStackMapConstant(operands, info.mCall.mCallConv);
		PushStackMapConstant(operands, info.mFlags);
		// Insert all vmstate and gcstate arguments
		operands.AddRange(metaArgs);
		// Add register mask from call node, chain and glue.
		operands.Add(call[maskIndex]);
		operands.Add(chain);
		if (glue.IsValid)
			operands.Add(glue);

		// Compute return values. Provide a glue output since we consume one as input. This allows someone else to chain off us as needed.
		let types = scope List<EVT>();
		for (let node in pointers)
		{
			if (registers.ContainsKey(node))
				types.Add(node.Type);
		}
		types.Add(MVT.Other);
		types.Add(MVT.Glue);
		let statepoint = mDAG.GetMachineNode(TargetOpcode.STATEPOINT, Loc, mDAG.GetVTList((Span<EVT>)types), (Span<SDValue>)operands);
		mDAG.SetNodeMemRefs(statepoint, memory);

		// For values lowered to tied-defs, create the virtual registers if used in other blocks. For local gc.relocate record appropriate SDValue.
		let parent = info.mStatepoint?.mParent;
		let exported = scope Dictionary<SDValue, Register>();
		for (let relocate in info.mRelocates)
		{
			let node = GetValue(relocate.DerivedPtr);
			if (!registers.TryGetValue(node, let resultNumber))
				continue;
			// Handle multiple gc.relocates of the same input efficiently.
			let relocated = SDValue(statepoint, (.)resultNumber);
			if (parent == relocate.mParent)
			{
				if (!mStatepointState.GetLocation(node).IsValid)
					mStatepointState.SetLocation(node, relocated);
				continue;
			}
			if (exported.ContainsKey(node))
				continue;
			let type = relocate.mType;
			let register = mFuncInfo.CreateRegs(type);
			let parts = scope RegsForValue(TLI, Layout, register, type, null);
			var copyChain = mDAG.Root;
			parts.GetCopyToRegs(relocated, mDAG, Loc, ref copyChain, null);
			mPendingExports.Add(copyChain);
			exported[node] = register;
		}

		// Record for later use how each relocation was lowered. This is needed to allow later gc.relocates to mirror the lowering chosen.
		if (info.mStatepoint != null)
		{
			if (mFuncInfo.mStatepointRelocations.TryAdd(info.mStatepoint, ?, var mapEntry))
				*mapEntry = new .();
			let map = *mapEntry;
			for (let relocate in info.mRelocates)
			{
				let value = relocate.DerivedPtr;
				let node = GetValue(value);
				let location = mStatepointState.GetLocation(node);
				StatepointRelocation record = default;
				if (registers.ContainsKey(node))
				{
					if (relocate.mParent == parent)
						record.mKind = .Node;
					else
					{
						record.mKind = .VReg;
						record.mRegister = exported[node];
					}
				}
				else if (location.IsValid)
				{
					record.mKind = .Spill;
					record.mFrameIndex = ((FrameIndexSDNode)location.mNode).mIndex;
				}
				else
				{
					record.mKind = .NoRelocate;
					// If we didn't relocate a value, we'll essentialy end up inserting an additional use of the original value when lowering the gc.relocate. We
					// need to make sure the value is available at the new use, which might be in another block.
					if (relocate.mParent != parent)
						ExportFromCurrentBlock(value);
				}
				map[relocate] = record;
			}
		}

		// Build the GC_TRANSITION_END node if necessary. See the comment above regarding GC_TRANSITION_START for the layout of the operands.
		SDNode sink = statepoint;
		if (isTransition)
		{
			let ends = scope List<SDValue>();
			ends.Add(SDValue(statepoint, (.)(types.Count - 2)));
			PushTransitionArgs(info, ends);
			ends.Add(SDValue(statepoint, (.)(types.Count - 1)));
			sink = mDAG.GetNode(ISD.GC_TRANSITION_END, Loc, mDAG.GetVTList(MVT.Other, MVT.Glue), (Span<SDValue>)ends).mNode;
		}
		// Replace original call. Call: ch,glue = CALL ... Statepoint: [gc relocates],ch,glue = STATEPOINT ...
		let numValues = sink.NumValues;
		SDValue[2] results = .(SDValue(sink, (.)(numValues - 2)), SDValue(sink, (.)(numValues - 1)));
		mDAG.ReplaceAllUsesWith(call, Span<SDValue>(&results, 2));
		// Remove original call node
		mDAG.DeleteNode(call);
		// Since we always emit CopyToRegs (even for local relocates), we must update root, so that they are emitted before any local uses.
		GetControlRoot();
		return returnValue;
	}

	/// The uses of a statepoint's result in its own block and in others.
	static (CallBase local, CallBase other) GetGCResults(CallBase statepoint)
	{
		(CallBase local, CallBase other) result = (null, null);
		for (let use in statepoint.Uses)
		{
			let call = use.mUser as CallBase;
			if ((call == null) || !call.IsGCResult)
				continue;
			if (call.mParent == statepoint.mParent)
				result.local = call;
			else
				result.other = call;
		}
		return result;
	}

	void LowerStatepoint(CallBase inst, BasicBlock ehPad = null)
	{
		Runtime.Assert(inst.mCallingConv != CallingConv.cAnyReg, "anyregcc is not supported on statepoints!");
		if (MF.mSource.mGC == null)
			CodeGenError.Fatal("statepoint in a function without a garbage collector");
		let callee = GetValue(inst.StatepointCallee);
		// With patchable space, the target is ignored: whoever patches the code decides.
		let actualCallee = (inst.StatepointPatchBytes > 0) ? mDAG.GetUndef(callee.Type) : callee;
		let results = GetGCResults(inst);

		let info = scope StatepointLoweringInfo(mDAG);
		PopulateCallLoweringInfo(info.mCall, inst, inst.StatepointCallArgsBegin, inst.NumStatepointCallArgs, actualCallee, inst.StatepointReturnType,
			(results.local != null) ? results.local.mAttributes.mRet : null, false);

		// There may be duplication in the gc.relocate list; such as two copies of each relocation on normal and exceptional path for an invoke. We only need to
		// spill once and record one copy in the stackmap, but we need to reload once per gc.relocate. (Dedupping gc.relocates is trickier and best handled as a CSE
		// problem elsewhere.)
		let seen = scope HashSet<SDValue>();
		inst.GetGCRelocates(info.mRelocates);
		for (let relocate in info.mRelocates)
		{
			if (seen.Add(GetValue(relocate.DerivedPtr)))
			{
				info.mBases.Add(relocate.BasePtr);
				info.mPointers.Add(relocate.DerivedPtr);
			}
		}
		// If we find a deopt value which isn't explicitly added, we need to ensure it gets lowered such that gc cycles occurring before the deoptimization event
		// during the lifetime of the call don't invalidate the pointer we're deopting with. Note that we assume that all pointers passed to deopt are base
		// pointers; relaxing that assumption would require relatively large changes to how we represent relocations.
		inst.GetBundleInputs("deopt", info.mDeoptState);
		for (let value in info.mDeoptState)
		{
			if (IsGCValue(value) && seen.Add(GetValue(value)))
			{
				info.mBases.Add(value);
				info.mPointers.Add(value);
			}
		}
		inst.GetBundleInputs("gc-live", info.mGCLives);
		info.mStatepoint = inst;
		info.mID = inst.StatepointID;
		inst.GetBundleInputs("gc-transition", info.mTransitionArgs);
		info.mFlags = inst.StatepointFlags;
		info.mNumPatchBytes = inst.StatepointPatchBytes;
		info.mEHPad = ehPad;
		let returnValue = LowerAsStatepoint(info);

		// Export the result value if needed
		if ((results.local == null) && (results.other == null))
		{
			// The return value is not needed, just generate a poison value.
			SetValue(inst, mDAG.GetIntPtrConstant(uint64.MaxValue, Loc));
			return;
		}
		// Result value will be used in a same basic block. Don't export it or perform any explicit register copies.
		if (results.local != null)
			SetValue(inst, returnValue);
		if (results.other == null)
			return;
		// Result value will be used in a different basic block so we need to export it now. Default exporting mechanism will not work here because statepoint call
		// has a different type than the actual call. It means that by default llvm will create export register of the wrong type (always i32 in our case). So
		// instead we need to create export register with correct type manually.
		let type = results.other.mType;
		let register = mFuncInfo.CreateRegs(type);
		let parts = scope RegsForValue(TLI, Layout, register, type, inst.mCallingConv);
		var chain = mDAG.EntryNode;
		parts.GetCopyToRegs(returnValue, mDAG, Loc, ref chain, null);
		mPendingExports.Add(chain);
		mFuncInfo.mValueMap[inst] = register;
	}

	void LowerCallSiteWithDeoptBundle(CallBase call, SDValue callee, BasicBlock ehPad, bool isVarArgDisallowed = false, bool forceVoidReturn = false)
	{
		let info = scope StatepointLoweringInfo(mDAG);
		info.mCall.mCall = call;
		PopulateCallLoweringInfo(info.mCall, call, 0, call.mNumArgs, callee, forceVoidReturn ? mDAG.mContext.VoidType : call.mType, call.mAttributes.mRet, false);
		if (!isVarArgDisallowed)
			info.mCall.mIsVarArg = call.mFunctionType.mVarArg;
		call.GetStatepointDirectives(let id, let patchBytes);
		info.mID = id ?? CallBase.cDeoptBundleStatepointID;
		info.mNumPatchBytes = patchBytes ?? 0;
		call.GetBundleInputs("deopt", info.mDeoptState);
		info.mFlags = StatepointFlags.cNone;
		info.mEHPad = ehPad;
		// NB! The GC arguments are deliberately left empty.
		let result = LowerAsStatepoint(info);
		if (result.IsValid)
			SetValue(call, LowerRangeToAssertZExt(call, result));
	}

	void VisitGCResult(CallBase inst)
	{
		// The result value of the gc_result is simply the result of the actual call. We've already emitted this, so just grab the value.
		let statepoint = inst.GetOperand(0) as CallBase;
		if (statepoint == null)
			return;
		if (statepoint.mParent == inst.mParent)
		{
			SetValue(inst, GetValue(statepoint));
			return;
		}
		// Statepoint is in different basic block so we should have stored call result in a virtual register. We can not use default getValue() functionality to copy
		// value from this register because statepoint and actual call return types can be different, and getValue() will use CopyFromReg of the wrong type, which is
		// always i32 in our case.
		SetValue(inst, GetCopyFromRegs(statepoint, inst.mType));
	}

	void VisitGCRelocate(CallBase relocate)
	{
		let statepoint = relocate.Statepoint as CallBase;
		if (statepoint == null)
			return;
		let derived = relocate.DerivedPtr;
		if (!mFuncInfo.mStatepointRelocations.TryGetValue(statepoint, let map))
			CodeGenError.Fatal("Relocating not lowered gc value");
		if (!map.TryGetValue(relocate, let record))
			CodeGenError.Fatal("Relocating not lowered gc value");
		switch (record.mKind)
		{
		// If relocation was done via virtual register..
		case .Node:
			SetValue(relocate, mStatepointState.GetLocation(GetValue(derived)));
		case .VReg:
			let parts = scope RegsForValue(TLI, Layout, record.mRegister, relocate.mType, null);
			// We generate copy to/from regs even for local uses, hence we must chain with current root to ensure proper ordering of copies w.r.t. statepoint.
			var chain = mDAG.Root;
			SetValue(relocate, parts.GetCopyFromRegs(mDAG, mFuncInfo, Loc, ref chain, null));
		case .Spill:
			let slot = mDAG.GetFrameIndex(record.mFrameIndex, FrameIndexType);
			// All the reloads are independent and are reading memory only modified by statepoints (i.e. no other aliasing stores); informing SelectionDAG of this
			// lets CSE kick in for free and allows reordering of instructions if possible. The lowering for statepoint sets the root, so this is ordering all reloads
			// with the either a) the statepoint node itself, or b) the entry of the current block for an invoke statepoint.
			let load = mDAG.GetLoad(TLI.GetValueType(Layout, relocate.mType), Loc, mDAG.Root, slot, GetSlotMemOperand(record.mFrameIndex, .Load));
			mPendingLoads.Add(load.GetValue(1));
			SetValue(relocate, load);
		case .NoRelocate:
			// We didn't need to spill these special cases (constants and allocas). See the handling in spillIncomingValueForStatepoint for detail.
			let node = GetValue(derived);
			if (node.IsUndef && (node.Type.Bits <= 64))
				// Lowering relocate(undef) as arbitrary constant. Current constant value is chosen such that it's unlikely to be a valid pointer.
				SetValue(relocate, mDAG.GetConstant((.)cUndefMarker, SDLoc(node), MVT.i64));
			else
				SetValue(relocate, node);
		}
	}

	void LowerDeoptimizeCall(CallBase call)
	{
		let name = TLI.GetLibcallName(.DEOPTIMIZE);
		if (name.IsEmpty)
			CodeGenError.Fatal("no deoptimize libcall available");
		// We don't lower calls to __llvm_deoptimize as varargs, but as a regular call. We also do not lower the return value to any virtual register, and change
		// the immediately following return to a trap instruction.
		LowerCallSiteWithDeoptBundle(call, mDAG.GetExternalSymbol(name, TLI.GetPointerTy(Layout)), null, true, true);
	}

	/// The return after llvm.experimental.deoptimize, whose call does not return.
	void LowerDeoptimizingReturn()
	{
		if (TLI.mTM.mOptions.mTrapUnreachable)
			mDAG.SetRoot(mDAG.GetNode(ISD.TRAP, Loc, MVT.Other, mDAG.Root));
	}

	/// Whether the block returns what llvm.experimental.deoptimize gives.
	static bool HasTerminatingDeoptimizeCall(BasicBlock block)
	{
		let terminator = block.Terminator as Instruction;
		if ((terminator == null) || (terminator.mOpcode != .Ret))
			return false;
		let call = terminator.mPrev as CallBase;
		return (call != null) && (call.IntrinsicID == .ExperimentalDeoptimize);
	}
}
