// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/Target/X86/X86WinEHState.cpp
using System;
using System.Collections;
using BeefLLVM.Analysis;
using BeefLLVM.CodeGen;
using BeefLLVM.IR;
using BeefLLVM.Passes;
using BeefLLVM.Support;
using BeefLLVM.Transforms.Utils;

namespace BeefLLVM.Target;

/// All functions using an MSVC EH personality use an explicitly updated state number stored in an exception registration stack object. The registration object is
/// linked into a thread-local chain of registrations stored at fs:00. This pass adds the registration object and EH state updates.
class X86WinEHStatePass : FunctionPass
{
	const int32 cOverdefinedState = int32.MinValue;

	Module mModule;
	Context mContext;
	IRType mLinkType, mCXXType, mSEHType;
	IRType mInt32Type, mPointerType;
	IRFunction mSetJmp3, mLongjmpUnwind;

	EHPersonality mPersonality;
	IRFunction mPersonalityFunc;
	bool mUsesStackGuard;
	int32 mParentBaseState;
	Constant mCookie;
	/// The stack allocation containing all EH data, including the link in the fs:00 chain and the current state.
	AllocaInst mRegNode;
	IRType mRegNodeType;
	/// The allocation containing the EH security guard.
	AllocaInst mEHGuardNode;
	/// The index of the state field of the node.
	int mStateFieldIndex;
	/// The linked list node subobject inside of the node.
	Value mLink;
	WinEHFuncInfo mInfo;
	Dictionary<BasicBlock, List<BasicBlock>> mColors;

	public override bool IsRequired => true;

	public override PreservedAnalyses Run(IRFunction func, AnalysisManager analyses)
	{
		// Don't insert state stores or exception handler thunks for available_externally functions. The handler needs to reference the LSDA, which will not be
		// emitted in this case.
		if ((func.mLinkage == .AvailableExternally) || (func.Personality == null))
			return PreservedAnalyses.All();
		mPersonalityFunc = func.Personality.StripPointerCasts() as IRFunction;
		if (mPersonalityFunc == null)
			return PreservedAnalyses.All();
		mPersonality = EHPersonality.Classify(mPersonalityFunc);
		if (!mPersonality.IsFunclet)
			return PreservedAnalyses.All();
		// Skip this function if there are no EH pads and we aren't using IR-level outlining.
		bool hasPads = false;
		for (let block in func.Blocks)
			hasPads |= block.IsEHPad;
		if (!hasPads)
			return PreservedAnalyses.All();

		if (mModule != func.mModule)
		{
			mModule = func.mModule;
			mContext = func.Context;
			mLinkType = null;
			mCXXType = null;
			mSEHType = null;
		}
		mInt32Type = mContext.Int32Type;
		mPointerType = mContext.GetPointer();
		mUsesStackGuard = false;
		mRegNode = null;
		mEHGuardNode = null;
		mSetJmp3 = GetOrInsertFunction("_setjmp3", mContext.GetFunction(mInt32Type, scope IRType[](mPointerType, mInt32Type), true));
		EmitExceptionRegistrationRecord(func);

		// The state numbers calculated here in IR must agree with what we calculate later on for the MachineFunction. In particular, if an IR pass deletes an
		// unreachable EH pad after this point before machine CFG construction, we will be in trouble.
		mInfo = scope .();
		AddStateStores(func);
		UpdateEspForInAllocas(func);
		return PreservedAnalyses.None();
	}

	IRFunction GetOrInsertFunction(StringView name, IRType type)
	{
		let existing = mModule.GetNamed(name);
		if (existing == null)
			return mModule.AddFunction(name, type);
		let func = existing as IRFunction;
		if (func == null)
			CodeGenError.Fatal(scope $"'{name}' is not a function");
		return func;
	}

	// Types

	IRType CreateStruct(StringView name, params Span<IRType> fields)
	{
		let type = mContext.CreateStruct(name);
		type.SetBody(fields, false);
		return type;
	}

	/// The common EH registration subobject:
	///   typedef _EXCEPTION_DISPOSITION (*PEXCEPTION_ROUTINE)(
	///       _EXCEPTION_RECORD *, void *, _CONTEXT *, void *);
	///   struct EHRegistrationNode {
	///     EHRegistrationNode *Next;
	///     PEXCEPTION_ROUTINE Handler;
	///   };
	IRType LinkType
	{
		get
		{
			if (mLinkType == null)
				mLinkType = CreateStruct("EHRegistrationNode", mPointerType, mPointerType);
			return mLinkType;
		}
	}

	/// The __CxxFrameHandler3 registration node:
	///   struct CXXExceptionRegistration {
	///     void *SavedESP;
	///     EHRegistrationNode SubRecord;
	///     int32_t TryLevel;
	///   };
	IRType CXXRegistrationType
	{
		get
		{
			if (mCXXType == null)
			{
				let link = LinkType;
				mCXXType = CreateStruct("CXXExceptionRegistration", mPointerType, link, mInt32Type);
			}
			return mCXXType;
		}
	}

	/// The _except_handler3/4 registration node:
	///   struct EH4ExceptionRegistration {
	///     void *SavedESP;
	///     _EXCEPTION_POINTERS *ExceptionPointers;
	///     EHRegistrationNode SubRecord;
	///     int32_t EncodedScopeTable;
	///     int32_t TryLevel;
	///   };
	IRType SEHRegistrationType
	{
		get
		{
			if (mSEHType == null)
			{
				let link = LinkType;
				mSEHType = CreateStruct("SEHExceptionRegistration", mPointerType, mPointerType, link, mInt32Type, mInt32Type);
			}
			return mSEHType;
		}
	}

	// The registration record

	static Value Field(FoldingBuilder builder, IRType type, Value pointer, int index) =>
		builder.CreateGEP(type, pointer, scope Value[](builder.GetInt32((uint64)0), builder.GetInt32((uint64)index)), default, .InBounds | .NUSW | .NUW);

	/// SavedESP = llvm.stacksave()
	void SaveStackPointer(FoldingBuilder builder)
	{
		let stackSave = Intrinsic.Get(.Stacksave).Declare(mModule, mContext.GetPointer(mModule.mDataLayout.mAllocaAddressSpace));
		let pointer = builder.Call(stackSave, .());
		builder.CreateStore(pointer, Field(builder, mRegNodeType, mRegNode, 0));
	}

	CallBase EmitLSDA(FoldingBuilder builder, IRFunction func) => builder.Call(Intrinsic.Get(.X86SehLsda).Declare(mModule), scope Value[](func));

	AllocaInst CreateAlloca(FoldingBuilder builder, IRType type) => builder.CreateAlloca(type, mModule.mDataLayout.mAllocaAddressSpace, null);

	/// Emits an exception registration record. These are stack allocations with the common subobject of two pointers: the previous registration record (the old
	/// fs:00) and the personality function for the current frame. The data before and after that is personality function specific.
	void EmitExceptionRegistrationRecord(IRFunction func)
	{
		let builder = scope FoldingBuilder(mContext);
		builder.SetInsertPoint(func.mFirst, func.mFirst.mFirst, true);
		if (mPersonality == .MSVC_CXX)
		{
			mRegNodeType = CXXRegistrationType;
			mRegNode = CreateAlloca(builder, mRegNodeType);
			SaveStackPointer(builder);
			// TryLevel = -1
			mStateFieldIndex = 2;
			mParentBaseState = -1;
			InsertStateNumberStore(builder, mParentBaseState);
			// Handler = __ehhandler$F
			let trampoline = GenerateLSDAInEAXThunk(func);
			mLink = Field(builder, mRegNodeType, mRegNode, 1);
			LinkExceptionRegistration(builder, trampoline);
			mLongjmpUnwind = GetOrInsertFunction("__CxxLongjmpUnwind", mContext.GetFunction(mContext.VoidType, scope IRType[](mPointerType)));
		}
		else if (mPersonality == .MSVC_X86SEH)
		{
			// If _except_handler4 is in use, some additional guard checks and prologue stuff is required.
			mUsesStackGuard = mPersonalityFunc.Name == "_except_handler4";
			// Allocate local structures.
			mRegNodeType = SEHRegistrationType;
			mRegNode = CreateAlloca(builder, mRegNodeType);
			if (mUsesStackGuard)
				mEHGuardNode = CreateAlloca(builder, mInt32Type);
			SaveStackPointer(builder);
			// TryLevel = -2 / -1
			mStateFieldIndex = 4;
			mParentBaseState = mUsesStackGuard ? -2 : -1;
			InsertStateNumberStore(builder, mParentBaseState);
			// ScopeTable = llvm.x86.seh.lsda(F)
			var table = builder.CreatePtrToInt(EmitLSDA(builder, func), mInt32Type);
			// If using _except_handler4, xor the address of the table with __security_cookie.
			if (mUsesStackGuard)
			{
				mCookie = mModule.GetNamed("__security_cookie");
				if (mCookie == null)
					mCookie = mModule.AddGlobal("__security_cookie", mInt32Type, false, .External, null);
				table = builder.CreateXor(table, builder.CreateLoad(mInt32Type, mCookie, "cookie"));
			}
			builder.CreateStore(table, Field(builder, mRegNodeType, mRegNode, 3));
			// If using _except_handler4, the EHGuard contains: FramePtr xor Cookie.
			if (mUsesStackGuard)
			{
				let cookie = builder.CreateLoad(mInt32Type, mCookie);
				let frameAddress = Intrinsic.Get(.Frameaddress).Declare(mModule, mContext.GetPointer(mModule.mDataLayout.mAllocaAddressSpace));
				let address = builder.Call(frameAddress, scope Value[](builder.GetInt32((uint64)0)), "frameaddr");
				builder.CreateStore(builder.CreateXor(builder.CreatePtrToInt(address, mInt32Type), cookie), mEHGuardNode);
			}
			// Register the exception handler.
			mLink = Field(builder, mRegNodeType, mRegNode, 2);
			LinkExceptionRegistration(builder, mPersonalityFunc);
			mLongjmpUnwind = GetOrInsertFunction(mUsesStackGuard ? "_seh_longjmp_unwind4" : "_seh_longjmp_unwind",
				mContext.GetFunction(mContext.VoidType, scope IRType[](mPointerType)));
		}
		else
			CodeGenError.Fatal(scope $"'{func.Name}': the personality '{mPersonalityFunc.Name}' in 32-bit code is not supported yet");
		mLongjmpUnwind.mCallingConv = 64;

		// Insert an unlink before all returns.
		for (let block in func.Blocks)
		{
			var last = block.Terminator;
			if (last.mOpcode != .Ret)
				continue;
			// If there is a musttail call, that's the de-facto terminator.
			if (let call = block.TerminatingMustTailCall)
				last = call;
			UnlinkExceptionRegistration(scope FoldingBuilder(last));
		}
	}

	/// Generates a thunk that puts the LSDA of the function in EAX and then calls the personality function, forwarding the parameters passed to
	/// PEXCEPTION_ROUTINE. We essentially want this code:
	///   movl $lsda, %eax
	///   jmpl ___CxxFrameHandler3
	IRFunction GenerateLSDAInEAXThunk(IRFunction parent)
	{
		let thunk = mModule.AddFunction(scope $"__ehhandler${DwarfDebug.DropManglingEscape(parent.Name)}",
			mContext.GetFunction(mInt32Type, scope IRType[](mPointerType, mPointerType, mPointerType, mPointerType)), .Internal);
		if (parent.mComdat != null)
			thunk.mComdat = parent.mComdat;
		let builder = scope FoldingBuilder(mContext);
		builder.SetInsertPoint(thunk.AddBlock("entry"));
		let args = scope List<Value>() { EmitLSDA(builder, parent) };
		for (let arg in thunk.mArgs)
			args.Add(arg);
		let type = mContext.GetFunction(mInt32Type, scope IRType[](mPointerType, mPointerType, mPointerType, mPointerType, mPointerType));
		let call = builder.Insert(new CallBase(.Call, type, mPersonalityFunc, args));
		// Can't use musttail due to prototype mismatch, but we can use tail.
		call.mTailKind = .Tail;
		// Set inreg so we pass it in EAX.
		call.mAttributes.AddParam(mContext, 0, new IRAttribute(.InReg));
		builder.Insert(new Instruction(.Ret, mContext.VoidType, call));
		return thunk;
	}

	Constant FSZero => mContext.GetNull(mContext.GetPointer(X86AS.FS));

	void LinkExceptionRegistration(FoldingBuilder builder, IRFunction handler)
	{
		// Emit the .safeseh directive for this function.
		handler.AddFnAttr("safeseh", "");
		// Handler = Handler
		builder.CreateStore(handler, Field(builder, LinkType, mLink, 1));
		// Next = [fs:00]
		let next = builder.CreateLoad(mPointerType, FSZero);
		builder.CreateStore(next, Field(builder, LinkType, mLink, 0));
		// [fs:00] = Link
		builder.CreateStore(mLink, FSZero);
	}

	void UnlinkExceptionRegistration(FoldingBuilder builder)
	{
		// Clone Link into the current BB for better address mode folding.
		if (let gep = mLink as GetElementPtrInst)
			mLink = builder.Insert(gep.Clone());
		// [fs:00] = Link->Next
		let next = builder.CreateLoad(mPointerType, Field(builder, LinkType, mLink, 0));
		builder.CreateStore(next, FSZero);
	}

	// setjmp

	/// Calls to setjmp(p) are lowered to _setjmp3(p, 0) by the frontend. The idea behind _setjmp3 is that it takes an optional number of personality specific
	/// parameters to indicate how to restore the personality-specific frame state when longjmp is initiated. Typically, the current TryLevel is saved.
	void RewriteSetJmpCall(FoldingBuilder builder, IRFunction func, CallBase call, Value state)
	{
		// Don't rewrite calls with a weird number of arguments.
		if (call.mNumArgs != 2)
			return;
		let args = scope List<Value>() { call.GetOperand(0), null, mLongjmpUnwind, state };
		if (mPersonality == .MSVC_CXX)
			args.Add(EmitLSDA(builder, func));
		else if (mUsesStackGuard)
			args.Add(mCookie);
		args[1] = builder.GetInt32((uint64)(args.Count - 2));
		let replacement = new CallBase(call.mOpcode, mSetJmp3.FunctionType, mSetJmp3, args);
		replacement.CopyOperandBundles(call);
		if (call.mOpcode == .Invoke)
			replacement.AddDestinations(call.GetSuccessor(0), call.GetSuccessor(1));
		else
			replacement.mTailKind = call.mTailKind;
		replacement.mCallingConv = call.mCallingConv;
		replacement.mAttributes.CopyFrom(call.mAttributes);
		builder.Insert(replacement);
		replacement.DebugLoc = call.DebugLoc;
		replacement.TakeName(call);
		call.ReplaceAllUsesWith(replacement);
		call.EraseFromParent();
	}

	// States

	/// What state we should assign calls in this block.
	int32 GetBaseState(BasicBlock block)
	{
		let pad = mColors[block][0].FirstNonPhi;
		if (((pad.mOpcode == .CatchPad) || (pad.mOpcode == .CleanupPad)) && mInfo.mFuncletBaseStateMap.TryGetValue(pad, let state))
			return state;
		return mParentBaseState;
	}

	/// The state a call-site is in.
	int32 GetStateForCall(CallBase call)
	{
		if (call.mOpcode == .Invoke)
			return (call.IntrinsicID == .SehScopeEnd) ? GetBaseState(call.GetSuccessor(0)) : mInfo.mInvokeStateMap[call];
		// Possibly throwing call instructions have no actions to take after an unwind. Ensure they are in the -1 state.
		return GetBaseState(call.mParent);
	}

	/// The intersection of all the final states for a block's predecessors.
	int32 GetPredState(Dictionary<BasicBlock, int32> finalStates, IRFunction func, BasicBlock block)
	{
		// The entry block has no predecessors but we know that the prologue always sets us up with a fixed state.
		if (block == func.mFirst)
			return mParentBaseState;
		// This is an EH Pad, conservatively report this basic block as overdefined.
		if (block.IsEHPad)
			return cOverdefinedState;
		var common = cOverdefinedState;
		for (let pred in block.GetPredecessors(.. scope .()))
		{
			// We didn't manage to get a state for one of these predecessors, or the code is reachable via exceptional control flow.
			if (!finalStates.TryGetValue(pred, let state) || (pred.Terminator.mOpcode == .CatchRet))
				return cOverdefinedState;
			if (common == cOverdefinedState)
				common = state;
			// At least two predecessors have different final states.
			if (common != state)
				return cOverdefinedState;
		}
		return common;
	}

	/// The intersection of all the initial states for a block's successors.
	int32 GetSuccState(Dictionary<BasicBlock, int32> initialStates, BasicBlock block)
	{
		// This block rejoins normal control flow, conservatively report this basic block as overdefined.
		if (block.Terminator.mOpcode == .CatchRet)
			return cOverdefinedState;
		var common = cOverdefinedState;
		for (let succ in block.GetSuccessors(.. scope .()))
		{
			if (!initialStates.TryGetValue(succ, let state) || succ.IsEHPad)
				return cOverdefinedState;
			if (common == cOverdefinedState)
				common = state;
			if (common != state)
				return cOverdefinedState;
		}
		return common;
	}

	bool IsStateStoreNeeded(CallBase call)
	{
		if ((call.IntrinsicID == .SehScopeBegin) || (call.IntrinsicID == .SehScopeEnd))
			return true;
		// If the function touches memory, it needs a state store.
		if (mPersonality.IsAsynchronous)
			return !call.DoesNotAccessMemory;
		// If the function throws, it needs a state store.
		return !call.DoesNotThrow;
	}

	void AddStateStores(IRFunction func)
	{
		// Mark the registration node. The backend needs to know which alloca it is so that it can recover the original frame pointer.
		void Mark(AllocaInst alloca, IntrinsicID id)
		{
			let builder = scope FoldingBuilder(alloca.mNext);
			builder.Call(Intrinsic.Get(id).Declare(mModule), scope Value[](alloca));
		}
		Mark(mRegNode, .X86SehEhregnode);
		if (mEHGuardNode != null)
			Mark(mEHGuardNode, .X86SehEhguard);

		// Calculate state numbers.
		if (mPersonality.IsAsynchronous)
			mInfo.CalculateSEH(func);
		else
			mInfo.CalculateCXX(func);

		// Iterate all the instructions and emit state number stores.
		mColors = EHPersonality.ColorFunclets(func);
		defer { DeleteDictionaryAndValues!(mColors); mColors = null; }
		let order = GraphUtils.GetReversePostOrder(func.mFirst, .. scope List<BasicBlock>());

		// The states of the first and last call-sites for a block.
		let initialStates = scope Dictionary<BasicBlock, int32>();
		let finalStates = scope Dictionary<BasicBlock, int32>();
		// Used to revisit blocks with indeterminate states.
		let worklist = scope Queue<BasicBlock>();
		for (let block in order)
		{
			var initialState = cOverdefinedState;
			var finalState = cOverdefinedState;
			if (block == func.mFirst)
			{
				initialState = mParentBaseState;
				finalState = mParentBaseState;
			}
			for (let inst in block.Instructions)
			{
				let call = inst as CallBase;
				if ((call == null) || !IsStateStoreNeeded(call))
					continue;
				let state = GetStateForCall(call);
				if (initialState == cOverdefinedState)
					initialState = state;
				finalState = state;
			}
			// No call-sites in this basic block? That's OK, we will come back to these in a later pass.
			if (initialState == cOverdefinedState)
			{
				worklist.Add(block);
				continue;
			}
			initialStates.TryAdd(block, initialState);
			finalStates.TryAdd(block, finalState);
		}

		// Try to fill-in the states of blocks which have no call-sites.
		while (!worklist.IsEmpty)
		{
			let block = worklist.PopFront();
			// This block has already been figured out, nothing more we can do.
			if (initialStates.ContainsKey(block))
				continue;
			let state = GetPredState(finalStates, func, block);
			if (state == cOverdefinedState)
				continue;
			// We successfully inferred this block's state via its predecessors; enqueue its successors to see if we can infer their states.
			initialStates.TryAdd(block, state);
			finalStates.TryAdd(block, state);
			for (let succ in block.GetSuccessors(.. scope .()))
				worklist.Add(succ);
		}

		// Try to hoist stores from successors.
		for (let block in order)
		{
			let state = GetSuccState(initialStates, block);
			// Upstream only inserts here, which leaves the states that are there.
			if (state != cOverdefinedState)
				finalStates.TryAdd(block, state);
		}

		// Finally, insert state stores before call-sites which transition us to a new state.
		for (let block in order)
		{
			if (mColors[block][0].FirstNonPhi.mOpcode == .CleanupPad)
				continue;
			var previous = GetPredState(finalStates, func, block);
			for (let inst in block.Instructions)
			{
				let call = inst as CallBase;
				if ((call == null) || !IsStateStoreNeeded(call))
					continue;
				let state = GetStateForCall(call);
				if (state != previous)
					InsertStateNumberStore(scope FoldingBuilder(call), state);
				previous = state;
			}
			// We might have hoisted a state store into this block, emit it now.
			if (finalStates.TryGetValue(block, let end) && (end != previous))
				InsertStateNumberStore(scope FoldingBuilder(block.Terminator), end);
		}

		let setJmpCalls = scope List<CallBase>();
		for (let block in order)
		{
			for (let inst in block.Instructions)
			{
				let call = inst as CallBase;
				if ((call != null) && (call.Callee.StripPointerCasts() == mSetJmp3))
					setJmpCalls.Add(call);
			}
		}
		for (let call in setJmpCalls)
		{
			let builder = scope FoldingBuilder(call);
			Value state;
			if (mColors[call.mParent][0].FirstNonPhi.mOpcode == .CleanupPad)
				state = builder.CreateLoad(mInt32Type, Field(builder, mRegNodeType, mRegNode, mStateFieldIndex));
			else
				state = builder.GetInt32((uint64)(uint32)GetStateForCall(call));
			RewriteSetJmpCall(builder, func, call, state);
		}
	}

	void InsertStateNumberStore(FoldingBuilder builder, int32 state)
	{
		let field = Field(builder, mRegNodeType, mRegNode, mStateFieldIndex);
		builder.CreateStore(builder.GetInt32((uint64)(uint32)state), field);
	}

	void UpdateEspForInAllocas(IRFunction func)
	{
		for (let block in func.Blocks)
		{
			for (let inst in block.Instructions)
			{
				if (let alloca = inst as AllocaInst)
				{
					if (!alloca.IsStatic)
						SaveStackPointer(scope FoldingBuilder(alloca.mNext));
				}
				else if (inst.IntrinsicID == .Stackrestore)
					SaveStackPointer(scope FoldingBuilder(inst.mNext));
			}
		}
	}
}
