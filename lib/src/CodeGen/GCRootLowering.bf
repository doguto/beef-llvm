// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/CodeGen/GCRootLowering.cpp and llvm/lib/CodeGen/GCMetadata.cpp
using System;
using System.Collections;
using BeefLLVM.Analysis;
using BeefLLVM.IR;
using BeefLLVM.MC;
using BeefLLVM.Passes;

namespace BeefLLVM.CodeGen;

/// What a garbage collector has to know about a function.
class GCFunctionInfo
{
	public const uint64 cUnknownSize = uint64.MaxValue;

	/// Stack slots with roots, and where they are from the register that the frame is addressed with.
	public List<(int index, int64 offset)> mRoots = new .() ~ delete _;
	/// Labels behind the calls.
	public List<MCSymbol> mSafePoints = new .() ~ delete _;
	public uint64 mFrameSize = cUnknownSize;
}

/// Replaces gcread and gcwrite by loads and stores, and initializes the roots of the garbage collector. The code generator needs to see gcroot.
class GCLoweringPass : FunctionPass
{
	public override bool IsRequired => true;

	public override PreservedAnalyses Run(IRFunction func, AnalysisManager analyses)
	{
		if (func.mGC == null)
			return .All();
		if (!GCStrategy.IsKnown(func.mGC))
			CodeGenError.Fatal(scope $"unsupported GC: {func.mGC}");
		return Lower(func) ? .CFG() : .All();
	}

	/// Whether the instruction could introduce a safe point. The natural definition of those are calls, phis (loops), and exits. However, instructions as seemingly
	/// innocuous as arithmetic can become libcalls upon lowering, so instead it is necessary to take a conservative approach.
	static bool CouldBecomeSafePoint(Instruction inst)
	{
		switch (inst.mOpcode)
		{
		case .Alloca, .GetElementPtr, .Store, .Load: return false;
		// llvm.gcroot is safe because it doesn't do anything at runtime.
		case .Call: return ((CallBase)inst).IntrinsicID != .Gcroot;
		default: return true;
		}
	}

	static bool InsertRootInitializers(IRFunction func, List<AllocaInst> roots)
	{
		// Scroll past alloca instructions.
		var inst = func.mFirst.mFirst;
		while (inst is AllocaInst)
			inst = inst.mNext;
		// Search for initializers in the initial BB.
		let initialized = scope HashSet<AllocaInst>();
		for (; !CouldBecomeSafePoint(inst); inst = inst.mNext)
		{
			if (inst.mOpcode != .Store)
				continue;
			if (let alloca = inst.GetOperand(1).StripPointerCasts() as AllocaInst)
				initialized.Add(alloca);
		}
		// Add root initializers.
		bool changed = false;
		for (let root in roots)
		{
			if (initialized.Contains(root))
				continue;
			let builder = scope FoldingBuilder(func.Context);
			builder.SetInsertPoint(root.mParent, root.mNext);
			builder.mLocation = null;
			builder.CreateStore(func.Context.GetNull(root.mAllocatedType), root);
			changed = true;
		}
		return changed;
	}

	static bool Lower(IRFunction func)
	{
		let roots = scope List<AllocaInst>();
		bool changed = false;
		for (let block in func.Blocks)
		{
			var next = block.mFirst;
			while (next != null)
			{
				let inst = next;
				next = inst.mNext;
				let call = inst as CallBase;
				if (call == null)
					continue;
				let builder = scope FoldingBuilder(call);
				builder.mLocation = null;
				switch (call.IntrinsicID)
				{
				// Replace a write barrier with a simple store.
				case .Gcwrite:
					builder.CreateStore(call.GetOperand(0), call.GetOperand(2));
					call.EraseFromParent();
					changed = true;
				// Replace a read barrier with a simple load.
				case .Gcread:
					let load = builder.CreateLoad(call.mType, call.GetOperand(1));
					load.TakeName(call);
					call.ReplaceAllUsesWith(load);
					call.EraseFromParent();
					changed = true;
				// Initialize the GC root, but do not delete the intrinsic. The backend needs the intrinsic to flag the stack slot.
				case .Gcroot: roots.Add((AllocaInst)((Value)call.GetOperand(0)).StripPointerCasts());
				default:
				}
			}
		}
		if (!roots.IsEmpty)
			changed |= InsertRootInitializers(func, roots);
		return changed;
	}
}

/// Identifies safe points for the garbage collector in the machine code, puts labels there, and notes where the roots are.
static class GCMachineCodeAnalysis
{
	public static void Run(MachineFunction func, MachinePassManager manager)
	{
		if (func.mSource.mGC == null)
			return;
		// Machine IR that was read has none.
		let info = func.mGCInfo ?? (func.mGCInfo = new .());
		// There may be no correct static frame size.
		let isDynamic = func.mFrame.mHasVariableSizedObjects || func.mRegisterInfo.HasStackRealignment(func);
		info.mFrameSize = isDynamic ? GCFunctionInfo.cUnknownSize : (uint64)func.mFrame.mStackSize;
		if (GCStrategy.UsesMetadata(func.mSource.mGC))
		{
			for (let block in func.Blocks)
			{
				for (var inst = block.mFirst; inst != null; inst = inst.mNext)
				{
					// Do not treat tail or sibling call sites as safe points. This is legal since any arguments passed to the callee which live in the remnants of
					// the callers frame will be owned and updated by the callee if required.
					if (!inst.IsCall || inst.IsTerminator)
						continue;
					// Find the return address (next instruction), since that's what will be on the stack when the call is suspended.
					let label = func.mContext.CreateTempSymbol();
					func.Build(block, inst.mNext, TargetOpcode.GC_LABEL, inst.mDebugLoc).Add(.Symbol(label));
					info.mSafePoints.Add(label);
				}
			}
		}
		// Find the concrete stack offsets for all roots (stack slots)
		for (int i = 0; i < info.mRoots.Count;)
		{
			// If the root references a dead object, no need to keep it.
			if (func.mFrame[info.mRoots[i].index].IsDead)
			{
				info.mRoots.RemoveAt(i);
				continue;
			}
			info.mRoots[i].offset = func.mSubtarget.FrameLowering.GetFrameIndexReference(func, info.mRoots[i].index, ?);
			i++;
		}
	}
}
