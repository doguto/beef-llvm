// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/include/llvm/CodeGen/WinEHFuncInfo.h and of the numbering of states in llvm/lib/CodeGen/WinEHPrepare.cpp
using System;
using System.Collections;
using BeefLLVM.IR;
using BeefLLVM.MC;
using BeefLLVM.TargetParser;

namespace BeefLLVM.CodeGen;

/// A handler, which gets its machine block when the function is lowered.
struct WinEHBlock
{
	public BasicBlock mSource;
	public MachineBasicBlock mBlock;

	public this(BasicBlock source)
	{
		mSource = source;
		mBlock = null;
	}
}

struct CxxUnwindMapEntry
{
	public int32 mToState;
	public WinEHBlock mCleanup;
}

/// Similar to CxxUnwindMapEntry, but supports SEH filters.
struct SEHUnwindMapEntry
{
	/// If unwinding continues through this handler, transition to the handler at this state. This indexes into mSEHUnwindMap.
	public int32 mToState;
	public bool mIsFinally;
	/// Holds the filter expression function.
	public IRFunction mFilter;
	/// Holds the __except or __finally basic block.
	public WinEHBlock mHandler;
}

struct WinEHHandlerType
{
	public int32 mAdjectives;
	/// The object of a catch starts out life as an alloca and is eventually turned into a frame index.
	public AllocaInst mCatchAlloca;
	public int32 mCatchFrameIndex;
	public GlobalVariable mTypeDescriptor;
	public WinEHBlock mHandler;
}

class WinEHTryBlockMapEntry
{
	public int32 mTryLow, mTryHigh, mCatchHigh;
	public List<WinEHHandlerType> mHandlers = new .() ~ delete _;
}

enum ClrHandlerType : int32
{
	Catch,
	Finally,
	Fault,
	Filter
}

struct ClrEHUnwindMapEntry
{
	public WinEHBlock mHandler;
	public uint32 mTypeToken;
	/// Outer handler enclosing this entry's handler
	public int32 mHandlerParentState;
	/// Outer try region enclosing this entry's try region, treating later catches on same try as "outer"
	public int32 mTryParentState;
	public ClrHandlerType mHandlerType;
}

/// The data for the .xdata tables of the various Windows-related EH personalities.
class WinEHFuncInfo
{
	public const int32 cNone = int32.MaxValue;

	public Dictionary<Instruction, int32> mEHPadStateMap = new .() ~ delete _;
	public Dictionary<Instruction, int32> mFuncletBaseStateMap = new .() ~ delete _;
	public Dictionary<CallBase, int32> mInvokeStateMap = new .() ~ delete _;
	public Dictionary<MCSymbol, (int32 mState, MCSymbol mEnd)> mLabelToStateMap = new .() ~ delete _;
	/// For asynchronous exceptions.
	public Dictionary<BasicBlock, int32> mBlockToStateMap = new .() ~ delete _;
	public List<CxxUnwindMapEntry> mCxxUnwindMap = new .() ~ delete _;
	public List<WinEHTryBlockMapEntry> mTryBlockMap = new .() ~ DeleteContainerAndItems!(_);
	public List<SEHUnwindMapEntry> mSEHUnwindMap = new .() ~ delete _;
	public List<ClrEHUnwindMapEntry> mClrEHUnwindMap = new .() ~ delete _;
	public int32 mUnwindHelpFrameIndex = cNone;
	public int32 mPSPSymFrameIndex = cNone;
	public int32 mEHRegNodeFrameIndex = cNone;
	public int32 mEHRegNodeEndOffset = cNone;
	public int32 mEHGuardFrameIndex = cNone;
	public int32 mSEHSetFrameOffset = cNone;

	public int32 LastStateNumber => (.)mCxxUnwindMap.Count - 1;

	public void AddIPToStateRange(CallBase invoke, MCSymbol begin, MCSymbol end) => AddIPToStateRange(mInvokeStateMap[invoke], begin, end);

	public void AddIPToStateRange(int32 state, MCSymbol begin, MCSymbol end) => mLabelToStateMap[begin] = (state, end);

	public bool IsCatchObject(AllocaInst alloca)
	{
		for (let entry in mTryBlockMap)
		{
			for (let handler in entry.mHandlers)
			{
				if (handler.mCatchAlloca == alloca)
					return true;
			}
		}
		return false;
	}

	public void SetCatchFrameIndex(AllocaInst alloca, int32 index)
	{
		for (let entry in mTryBlockMap)
		{
			for (var handler in ref entry.mHandlers)
			{
				if (handler.mCatchAlloca == alloca)
					handler.mCatchFrameIndex = index;
			}
		}
	}

	public void MapBlocks(Dictionary<BasicBlock, MachineBasicBlock> blocks)
	{
		void Map(ref WinEHBlock block)
		{
			if (block.mSource != null)
				block.mBlock = blocks[block.mSource];
		}

		for (let entry in mTryBlockMap)
		{
			for (var handler in ref entry.mHandlers)
				Map(ref handler.mHandler);
		}
		for (var entry in ref mCxxUnwindMap)
			Map(ref entry.mCleanup);
		for (var entry in ref mSEHUnwindMap)
			Map(ref entry.mHandler);
		for (var entry in ref mClrEHUnwindMap)
			Map(ref entry.mHandler);
	}

	int32 AddUnwindMapEntry(int32 toState, BasicBlock block)
	{
		mCxxUnwindMap.Add(.() { mToState = toState, mCleanup = .(block) });
		return LastStateNumber;
	}

	static Value StripCasts(Value value)
	{
		var result = value;
		while (true)
		{
			let expression = result as ConstantExpr;
			if (expression == null)
				return result;
			result = expression.GetOperand(0);
		}
	}

	void AddTryBlockMapEntry(int32 tryLow, int32 tryHigh, int32 catchHigh, List<Instruction> handlers)
	{
		let entry = new WinEHTryBlockMapEntry() { mTryLow = tryLow, mTryHigh = tryHigh, mCatchHigh = catchHigh };
		for (let pad in handlers)
		{
			// The arguments of a pad are behind its parent.
			entry.mHandlers.Add(.()
				{
					mTypeDescriptor = pad.GetOperand(1) as GlobalVariable,
					mAdjectives = (.)((ConstantInt)pad.GetOperand(2)).ZExtValue,
					mHandler = .(pad.mParent),
					mCatchAlloca = pad.GetOperand(3) as AllocaInst,
					mCatchFrameIndex = cNone
				});
		}
		mTryBlockMap.Add(entry);
	}

	static BasicBlock GetUnwindDest(CatchSwitchInst catchSwitch) =>
		catchSwitch.mHasUnwindDest ? (BasicBlock)catchSwitch.GetOperand(catchSwitch.NumOperands - 1) : null;

	static BasicBlock GetUnwindDest(Instruction cleanupRet) => (cleanupRet.NumOperands > 1) ? (BasicBlock)cleanupRet.GetOperand(1) : null;

	static BasicBlock GetCleanupRetUnwindDest(Instruction cleanupPad)
	{
		for (let use in cleanupPad.Uses)
		{
			let user = (Instruction)use.mUser;
			if (user.mOpcode == .CleanupRet)
				return GetUnwindDest(user);
		}
		return null;
	}

	void CalculateStateNumbersForInvokes(IRFunction func)
	{
		let colors = EHPersonality.ColorFunclets(func);
		defer { DeleteDictionaryAndValues!(colors); }
		for (let block in func.Blocks)
		{
			if (block.Terminator.mOpcode != .Invoke)
				continue;
			let invoke = (CallBase)block.Terminator;
			let entry = colors[block][0];
			BasicBlock funcletUnwindDest = null;
			var pad = entry.FirstNonPhi;
			switch (pad.mOpcode)
			{
			case .CatchPad: funcletUnwindDest = GetUnwindDest((CatchSwitchInst)pad.GetOperand(0));
			case .CleanupPad: funcletUnwindDest = GetCleanupRetUnwindDest(pad);
			default: pad = null;
			}
			let invokeUnwindDest = invoke.GetSuccessor(1);
			int32 baseState = -1;
			if ((funcletUnwindDest == invokeUnwindDest) && (pad != null))
			{
				if (mFuncletBaseStateMap.TryGetValue(pad, let found))
					baseState = found;
			}
			mInvokeStateMap[invoke] = (baseState != -1) ? baseState : mEHPadStateMap[invokeUnwindDest.FirstNonPhi];
		}
	}

	/// Given BB which ends in an unwind edge, return the EHPad that this BB belongs to. If the unwind edge came from an invoke, return null.
	static BasicBlock GetEHPadFromPredecessor(BasicBlock block, Value parentPad)
	{
		let end = block.Terminator;
		if (end.mOpcode == .Invoke)
			return null;
		if (let catchSwitch = end as CatchSwitchInst)
			return (catchSwitch.GetOperand(0) == parentPad) ? block : null;
		let cleanupPad = (Instruction)end.GetOperand(0);
		return (cleanupPad.GetOperand(0) == parentPad) ? cleanupPad.mParent : null;
	}

	/// The pads that end up here when they are left.
	static void GetInnerPads(BasicBlock block, Value parentPad, List<Instruction> pads)
	{
		for (let pred in block.GetPredecessors(.. scope .()))
		{
			let inner = GetEHPadFromPredecessor(pred, parentPad);
			if (inner != null)
				pads.Add(inner.FirstNonPhi);
		}
	}

	/// The pads inside of a catchpad that are left where its catchswitch is.
	static void GetNestedPads(Instruction catchPad, List<Instruction> pads)
	{
		let outer = GetUnwindDest((CatchSwitchInst)catchPad.GetOperand(0));
		for (let use in catchPad.Uses)
		{
			let user = (Instruction)use.mUser;
			BasicBlock unwindDest;
			if (let catchSwitch = user as CatchSwitchInst)
				unwindDest = GetUnwindDest(catchSwitch);
			else if (user.mOpcode == .CleanupPad)
				unwindDest = GetCleanupRetUnwindDest(user);
			else
				continue;
			// If a nested pad reports a null unwind destination and the enclosing catch pad doesn't it must be post-dominated by an unreachable instruction.
			if ((unwindDest == null) || (unwindDest == outer))
				pads.Add(user);
		}
	}

	// Starting from a EHPad, Backward walk through control-flow graph to produce two primary outputs: the states of the pads and the map for unwinding.
	void CalculateCXXStateNumbers(Instruction first, int32 parentState)
	{
		let block = first.mParent;
		if (let catchSwitch = first as CatchSwitchInst)
		{
			let handlers = scope List<Instruction>();
			for (int i < catchSwitch.NumHandlers)
				handlers.Add(((BasicBlock)catchSwitch.GetOperand(i + 1)).FirstNonPhi);
			let tryLow = AddUnwindMapEntry(parentState, null);
			mEHPadStateMap[catchSwitch] = tryLow;
			for (let inner in GetInnerPads(block, catchSwitch.GetOperand(0), .. scope .()))
				CalculateCXXStateNumbers(inner, tryLow);
			let catchLow = AddUnwindMapEntry(parentState, null);

			// catchpads are separate funclets in C++ EH due to the way rethrow works.
			let tryHigh = catchLow - 1;

			// MSVC FrameHandler3/4 on x64&Arm64 expect Catch Handlers in $tryMap$ stored in pre-order (outer first, inner next), not post-order. Add to map
			// here. Fix the CatchHigh after children are processed.
			let isPreOrder = Triple(block.mFunc.mModule.mTargetTriple).IsX86_64;
			if (isPreOrder)
				AddTryBlockMapEntry(tryLow, tryHigh, catchLow, handlers);
			let index = mTryBlockMap.Count - 1;
			for (let pad in handlers)
			{
				mFuncletBaseStateMap[pad] = catchLow;
				mEHPadStateMap[pad] = catchLow;
				for (let nested in GetNestedPads(pad, .. scope .()))
					CalculateCXXStateNumbers(nested, catchLow);
			}
			let catchHigh = LastStateNumber;
			// Now child Catches are processed, update CatchHigh.
			if (isPreOrder)
				mTryBlockMap[index].mCatchHigh = catchHigh;
			else
				AddTryBlockMapEntry(tryLow, tryHigh, catchHigh, handlers);
			return;
		}

		// It's possible for a cleanup to be visited twice: it might have multiple cleanupret instructions.
		if (mEHPadStateMap.ContainsKey(first))
			return;
		let cleanupState = AddUnwindMapEntry(parentState, block);
		mEHPadStateMap[first] = cleanupState;
		for (let inner in GetInnerPads(block, first.GetOperand(0), .. scope .()))
			CalculateCXXStateNumbers(inner, cleanupState);
		for (let use in first.Uses)
		{
			if (((Instruction)use.mUser).IsEHPad)
				CodeGenError.Fatal("Cleanup funclets for the MSVC++ personality cannot contain exceptional actions");
		}
	}

	int32 AddSEHEntry(int32 parentState, bool isFinally, IRFunction filter, BasicBlock handler)
	{
		mSEHUnwindMap.Add(.() { mToState = parentState, mIsFinally = isFinally, mFilter = filter, mHandler = .(handler) });
		return (.)mSEHUnwindMap.Count - 1;
	}

	// Starting from a EHPad, Backward walk through control-flow graph to produce two primary outputs: the states of the pads and the map for unwinding.
	void CalculateSEHStateNumbers(Instruction first, int32 parentState)
	{
		let block = first.mParent;
		if (let catchSwitch = first as CatchSwitchInst)
		{
			// Extract the filter function and the __except basic block and create a state for them.
			let pad = ((BasicBlock)catchSwitch.GetOperand(1)).FirstNonPhi;
			let tryState = AddSEHEntry(parentState, false, StripCasts(pad.GetOperand(1)) as IRFunction, pad.mParent);
			// Everything in the __try block uses TryState as its parent state.
			mEHPadStateMap[catchSwitch] = tryState;
			mEHPadStateMap[pad] = tryState;
			for (let inner in GetInnerPads(block, catchSwitch.GetOperand(0), .. scope .()))
				CalculateSEHStateNumbers(inner, tryState);
			// Everything in the __except block unwinds to ParentState, just like code outside the __try.
			for (let nested in GetNestedPads(pad, .. scope .()))
				CalculateSEHStateNumbers(nested, parentState);
			return;
		}

		// It's possible for a cleanup to be visited twice: it might have multiple cleanupret instructions.
		if (mEHPadStateMap.ContainsKey(first))
			return;
		let cleanupState = AddSEHEntry(parentState, true, null, block);
		mEHPadStateMap[first] = cleanupState;
		for (let inner in GetInnerPads(block, first.GetOperand(0), .. scope .()))
			CalculateSEHStateNumbers(inner, cleanupState);
		for (let use in first.Uses)
		{
			if (((Instruction)use.mUser).IsEHPad)
				CodeGenError.Fatal("Cleanup funclets for the SEH personality cannot contain exceptional actions");
		}
	}

	static bool IsTopLevelPadForMSVC(Instruction pad)
	{
		if (!(pad.GetOperand(0) is ConstantTokenNone))
			return false;
		if (let catchSwitch = pad as CatchSwitchInst)
			return !catchSwitch.mHasUnwindDest;
		return (pad.mOpcode == .CleanupPad) && (GetCleanupRetUnwindDest(pad) == null);
	}

	static bool IsAsynchronous(IRFunction func) => func.mModule.GetModuleFlag("eh-asynch") != null;

	/// The states of blocks, for exceptions that any instruction can raise. The central theory of this routine is based on the following:
	///   A _try scope is always a SEME (Single Entry Multiple Exits) region as jumping into a _try is not allowed.
	///   The single entry must start with a seh_try_begin() invoke with a correct State number that is the initial state of the SEME.
	///   Through control-flow, state number is propagated into all blocks.
	///   Side exits marked by seh_try_end() will unwind to parent state via existing SEHUnwindMap[].
	///   Side exits can ONLY jump into parent scopes (lower state number).
	///   Thus, when a block succeeds various states from its predecessors, the lowest State trumphs others.
	///   If some exits flow to unreachable, propagation on those paths terminate, not affecting remaining blocks.
	void CalculateStatesForAsynchEH(IRFunction func, bool isSEH)
	{
		let worklist = scope List<(BasicBlock mBlock, int32 mState)>() { (func.mFirst, -1) };
		int32 Parent(int32 state) => isSEH ? mSEHUnwindMap[state].mToState : mCxxUnwindMap[state].mToState;
		while (!worklist.IsEmpty)
		{
			var (block, state) = worklist.PopBack();
			// Skip blocks already visited by lower State.
			if (mBlockToStateMap.TryGetValue(block, let known) && (known <= state))
				continue;
			let first = block.FirstNonPhi;
			let terminator = block.Terminator;
			if (first.IsEHPad)
				state = mEHPadStateMap[first];
			mBlockToStateMap[block] = state;
			let isReturn = (terminator.mOpcode == .CleanupRet) || (terminator.mOpcode == .CatchRet);
			if (isSEH && (first.mOpcode == .CatchPad) && (terminator.mOpcode == .CatchRet))
			{
				let filter = first.GetOperand(1).StripPointerCasts() as IRFunction;
				if ((filter == null) || !filter.Name.StartsWith("__IsLocalUnwind"))
					state = Parent(state);
			}
			else if (isReturn && (state > 0))
				state = Parent(state);
			else if (terminator.mOpcode == .Invoke)
			{
				let invoke = (CallBase)terminator;
				switch (invoke.IntrinsicID)
				{
				case .SehTryBegin:
					state = mInvokeStateMap[invoke];
				case .SehTryEnd:
					// End of current state, retrieve new state from UnwindMap. In case of conditional ctor, let's retrieve State from Invoke.
					state = Parent(isSEH ? state : mInvokeStateMap[invoke]);
				case .SehScopeBegin:
					if (!isSEH)
						state = mInvokeStateMap[invoke];
				case .SehScopeEnd:
					if (!isSEH)
						state = Parent(mInvokeStateMap[invoke]);
				default:
				}
			}
			for (let succ in block.GetSuccessors(.. scope .()))
				worklist.Add((succ, state));
		}
	}

	/// Analyze the IR in ParentFn and it's handlers to build WinEHFuncInfo, which describes the state numbers and tables used by __CxxFrameHandler3. This
	/// analysis assumes that WinEHPrepare has already been run.
	public void CalculateCXX(IRFunction func)
	{
		// Return if it's already been done.
		if (!mEHPadStateMap.IsEmpty)
			return;
		for (let block in func.Blocks)
		{
			let first = block.FirstNonPhi;
			if (first.IsEHPad && IsTopLevelPadForMSVC(first))
				CalculateCXXStateNumbers(first, -1);
		}
		CalculateStateNumbersForInvokes(func);
		if (IsAsynchronous(func))
			CalculateStatesForAsynchEH(func, false);
	}

	public void CalculateSEH(IRFunction func)
	{
		// Don't compute state numbers twice.
		if (!mSEHUnwindMap.IsEmpty)
			return;
		for (let block in func.Blocks)
		{
			let first = block.FirstNonPhi;
			if (first.IsEHPad && IsTopLevelPadForMSVC(first))
				CalculateSEHStateNumbers(first, -1);
		}
		CalculateStateNumbersForInvokes(func);
		if (IsAsynchronous(func))
			CalculateStatesForAsynchEH(func, true);
	}

	int32 AddClrHandler(int32 handlerParentState, int32 tryParentState, ClrHandlerType type, uint32 typeToken, BasicBlock handler)
	{
		mClrEHUnwindMap.Add(.()
			{
				mHandlerParentState = handlerParentState,
				mTryParentState = tryParentState,
				mHandler = .(handler),
				mHandlerType = type,
				mTypeToken = typeToken
			});
		return (.)mClrEHUnwindMap.Count - 1;
	}

	public void CalculateClr(IRFunction func)
	{
		// Return if it's already been done.
		if (!mEHPadStateMap.IsEmpty)
			return;

		// This numbering assigns one state number to each catchpad and cleanuppad. It also computes two tree-like relations over states:
		// 1) Each state has a "HandlerParentState", which is the state of the next outer handler enclosing this state's handler (same as nearest ancestor per
		//    the ParentPad linkage on EH pads, but skipping over catchswitches).
		// 2) Each state has a "TryParentState", which:
		//    a) for a catchpad that's not the last handler on its catchswitch, is the state of the next catchpad on that catchswitch
		//    b) for all other pads, is the state of the pad whose try region is the next outer try region enclosing this state's try region. The "try regions
		//       are not present as such in the IR, but will be inferred based on the placement of invokes and pads which reach each other by exceptional exits

		// Step one: walk down from outermost to innermost funclets, assigning each catchpad and cleanuppad a state number. Add an entry to the ClrEHUnwindMap
		// for each state, recording its HandlerParentState and handler attributes. Record the TryParentState as well for each catchpad that's not the last on
		// its catchswitch, but initialize all other entries' TryParentStates to a sentinel -1 value that the next pass will update.

		// Seed a worklist with pads that have no parent.
		let worklist = scope List<(Instruction, int32)>();
		for (let block in func.Blocks)
		{
			let first = block.FirstNonPhi;
			if (((first.mOpcode == .CleanupPad) || (first is CatchSwitchInst)) && (first.GetOperand(0) is ConstantTokenNone))
				worklist.Add((first, -1));
		}
		void AddInnerPads(Instruction pad, int32 state)
		{
			for (let use in pad.Uses)
			{
				let user = (Instruction)use.mUser;
				if (user.IsEHPad)
					worklist.Add((user, state));
			}
		}

		// Use the worklist to visit all pads, from outer to inner. Record HandlerParentState for all pads. Record TryParentState only for catchpads that
		// aren't the last on their catchswitch (setting all other entries' TryParentStates to an initial value of -1). This loop is also responsible for
		// setting the EHPadStateMap entry for all catchpads, cleanuppads, and catchswitches.
		while (!worklist.IsEmpty)
		{
			let (pad, parentState) = worklist.PopBack();
			if (pad.mOpcode == .CleanupPad)
			{
				// Create the entry for this cleanup with the appropriate handler properties. Finally and fault handlers are distinguished by arity.
				let state = AddClrHandler(parentState, -1, (pad.NumOperands > 1) ? .Fault : .Finally, 0, pad.mParent);
				// Queue any child EH pads on the worklist.
				AddInnerPads(pad, state);
				// Remember this pad's state.
				mEHPadStateMap[pad] = state;
				continue;
			}
			// Walk the handlers of this catchswitch in reverse order since all but the last need to set the following one as its TryParentState.
			let catchSwitch = (CatchSwitchInst)pad;
			int32 state = -1, follower = -1;
			for (int i = catchSwitch.NumHandlers; i > 0; i--)
			{
				// Create the entry for this catch with the appropriate handler properties.
				let handler = (BasicBlock)catchSwitch.GetOperand(i);
				let catchPad = handler.FirstNonPhi;
				state = AddClrHandler(parentState, follower, .Catch, (.)((ConstantInt)catchPad.GetOperand(1)).ZExtValue, handler);
				// Queue any child EH pads on the worklist.
				AddInnerPads(catchPad, state);
				// Remember this catch's state.
				mEHPadStateMap[catchPad] = state;
				follower = state;
			}
			// Associate the catchswitch with the state of its first catch.
			mEHPadStateMap[catchSwitch] = state;
		}

		// Step two: record the TryParentState of each state. For cleanuppads that don't have cleanuprets, we may need to infer this from descendants' unwind
		// dests. Those will be handled first since the map is walked from inner to outer.
		for (int index = mClrEHUnwindMap.Count - 1; index >= 0; index--)
		{
			var entry = ref mClrEHUnwindMap[index];
			let pad = entry.mHandler.mSource.FirstNonPhi;
			// For most pads, the TryParentState is the state associated with the unwind dest of exceptional exits from it.
			BasicBlock unwindDest = null;
			if (pad.mOpcode == .CatchPad)
			{
				// If a catch is not the last in its catchswitch, its TryParentState is the state associated with the next catch in the switch, even though
				// that's not the unwind dest of exceptions escaping the catch. Those cases were already assigned a TryParentState in the first pass, so skip
				// them.
				if (entry.mTryParentState != -1)
					continue;
				// Otherwise, get the unwind dest from the catchswitch.
				unwindDest = GetUnwindDest((CatchSwitchInst)pad.GetOperand(0));
			}
			else
			{
				for (let use in pad.Uses)
				{
					let user = (Instruction)use.mUser;
					// Common and unambiguous case -- cleanupret indicates cleanup's unwind dest.
					if (user.mOpcode == .CleanupRet)
					{
						unwindDest = GetUnwindDest(user);
						break;
					}
					// Get an unwind dest for the user
					BasicBlock userUnwindDest = null;
					if (user.mOpcode == .Invoke)
						userUnwindDest = user.GetSuccessor(1);
					else if (let catchSwitch = user as CatchSwitchInst)
						userUnwindDest = GetUnwindDest(catchSwitch);
					else if (user.mOpcode == .CleanupPad)
					{
						let unwindState = mClrEHUnwindMap[mEHPadStateMap[user]].mTryParentState;
						if (unwindState != -1)
							userUnwindDest = mClrEHUnwindMap[unwindState].mHandler.mSource;
					}
					// Not having an unwind dest for this user might indicate that it doesn't unwind, so can't be taken as proof that the cleanup itself may
					// unwind to caller (see e.g. SimplifyUnreachable and RemoveUnwindEdge).
					if (userUnwindDest == null)
						continue;
					// Now we have an unwind dest for the user, but we need to see if it unwinds all the way out of the cleanup or if it stays within it. The
					// unwind stays within the cleanup iff the user targets a child of the cleanup.
					if (userUnwindDest.FirstNonPhi.GetOperand(0) == pad)
						continue;
					// This unwind exits the cleanup, so its dest is the cleanup's dest.
					unwindDest = userUnwindDest;
					break;
				}
			}
			// Record the state of the unwind dest as the TryParentState. If UnwindDest is null at this point, either the pad in question can be exited by
			// unwind to caller, or it cannot be exited by unwind.
			entry.mTryParentState = (unwindDest == null) ? -1 : mEHPadStateMap[unwindDest.FirstNonPhi];
		}

		// Step three: transfer information from pads to invokes.
		CalculateStateNumbersForInvokes(func);
	}
}
