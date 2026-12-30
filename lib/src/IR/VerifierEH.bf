// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/IR/Verifier.cpp: exception handling, with parts of llvm/lib/IR/EHPersonalities.cpp
using System;
using System.Collections;

namespace BeefLLVM.IR;

extension Verifier
{
	static bool IsEHPad(Instruction inst) => (inst != null) &&
		((inst.mOpcode == .LandingPad) || (inst.mOpcode == .CatchSwitch) || (inst.mOpcode == .CatchPad) || (inst.mOpcode == .CleanupPad));

	static bool IsFuncletPad(Value value) => (OpcodeOf(value) == .CatchPad) || (OpcodeOf(value) == .CleanupPad);

	/// The parent of a catchswitch, catchpad or cleanuppad.
	static Value GetParentPad(Value pad) => ((User)pad).GetOperand(0);

	/// Where a cleanupret, catchswitch or invoke unwinds to; null for the caller.
	static BasicBlock GetUnwindDest(Instruction inst)
	{
		switch (inst.mOpcode)
		{
		case .Invoke: return inst.GetSuccessor(1);
		case .CleanupRet: return (inst.NumSuccessors > 0) ? inst.GetSuccessor(0) : null;
		case .CatchSwitch: return ((CatchSwitchInst)inst).mHasUnwindDest ? inst.GetSuccessor(0) : null;
		default: return null;
		}
	}

	/// Lowered to a call in the end, which may unwind.
	static bool MayLowerToCall(IRFunction func) => func.Name.StartsWith("llvm.objc.");

	void VisitPadPredecessors(Instruction pad)
	{
		let block = pad.mParent;
		Check!(!block.IsEntry, "EH pad cannot be in entry block.", pad);
		let preds = scope List<BasicBlock>();
		block.GetPredecessors(preds);
		if (pad.mOpcode == .LandingPad)
		{
			for (let pred in preds)
			{
				let invoke = pred.Terminator;
				Check!((invoke.mOpcode == .Invoke) && (invoke.GetSuccessor(1) == block) && (invoke.GetSuccessor(0) != block),
					"Block containing LandingPadInst must be jumped to only by the unwind edge of an invoke.", pad);
			}
			return;
		}
		if (pad.mOpcode == .CatchPad)
		{
			let catchSwitch = (Instruction)pad.GetOperand(0);
			for (let pred in preds)
				Check!(pred == catchSwitch.mParent, "Block containg CatchPadInst must be jumped to only by its catchswitch.", pad);
			Check!(GetUnwindDest(catchSwitch) != block, "Catchswitch cannot unwind to one of its catchpads", catchSwitch);
			return;
		}
		let parent = GetParentPad(pad);
		for (let pred in preds)
		{
			let terminator = pred.Terminator;
			Value from;
			switch (terminator.mOpcode)
			{
			case .Invoke:
				Check!((terminator.GetSuccessor(1) == block) && (terminator.GetSuccessor(0) != block), "EH pad must be jumped to via an unwind edge", pad);
				let invoke = (CallBase)terminator;
				let called = StripPointerCasts(invoke.Callee) as IRFunction;
				if ((called != null) && called.IsIntrinsic && invoke.HasFnAttr(.NoUnwind) && !MayLowerToCall(called))
					continue;
				from = GetBundleInput(invoke, "funclet");
				if (from == null)
					from = mContext.GetNull(mContext.TokenType);
			case .CleanupRet:
				from = terminator.GetOperand(0);
				Check!(from != parent, "A cleanupret must exit its cleanup", terminator);
			case .CatchSwitch: from = terminator;
			default:
				Fail("EH pad must be jumped to via an unwind edge", pad);
				return;
			}
			let seen = scope HashSet<Value>();
			while (true)
			{
				Check!(from != pad, "EH pad cannot handle exceptions raised within it", from);
				if (from == parent)
					break;
				Check!(!(from is ConstantTokenNone), "A single unwind edge may only enter one EH pad", terminator);
				Check!(seen.Add(from), "EH pad jumps through a cycle of pads", from);
				Check!(IsFuncletPad(from) || (OpcodeOf(from) == .CatchSwitch), "Parent pad must be catchpad/cleanuppad/catchswitch", terminator);
				from = GetParentPad(from);
			}
		}
	}

	void VisitLandingPad(LandingPadInst pad)
	{
		Check!((pad.NumOperands > 0) || pad.mCleanup, "LandingPadInst needs at least one clause or to be a cleanup.", pad);
		VisitPadPredecessors(pad);
		if (mLandingPadType == null)
			mLandingPadType = pad.mType;
		else
			Check!(mLandingPadType == pad.mType, "The landingpad instruction should have a consistent result type inside a function.", pad);
		Check!(pad.Func.Personality != null, "LandingPadInst needs to be in a function with a personality.", pad);
		Check!(pad.mParent.FirstNonPhi == pad, "LandingPadInst not the first non-PHI instruction in the block.", pad);
		for (int i < pad.NumOperands)
		{
			let clause = pad.GetOperand(i);
			if (clause.mType.IsArray)
				Check!((clause is ConstantAggregate) || (clause is ConstantAggregateZero) || (clause is ConstantSplat),
					"Filter operand is not an array of constants!", pad);
			else
				Check!(clause.mType.IsPointer, "Catch operand does not have pointer type!", pad);
		}
		VisitCommon(pad);
	}

	void VisitResume(Instruction inst)
	{
		Check!(inst.Func.Personality != null, "ResumeInst needs to be in a function with a personality.", inst);
		let type = inst.GetOperand(0).mType;
		if (mLandingPadType == null)
			mLandingPadType = type;
		else
			Check!(mLandingPadType == type, "The resume instruction should have a consistent result type inside a function.", inst);
		VisitTerminator(inst);
	}

	void VisitCatchPad(Instruction pad)
	{
		Check!(pad.Func.Personality != null, "CatchPadInst needs to be in a function with a personality.", pad);
		Check!(OpcodeOf(pad.GetOperand(0)) == .CatchSwitch, "CatchPadInst needs to be directly nested in a CatchSwitchInst.", pad.GetOperand(0));
		Check!(pad.mParent.FirstNonPhi == pad, "CatchPadInst not the first non-PHI instruction in the block.", pad);
		VisitPadPredecessors(pad);
		VisitFuncletPad(pad);
	}

	void VisitCleanupPad(Instruction pad)
	{
		Check!(pad.Func.Personality != null, "CleanupPadInst needs to be in a function with a personality.", pad);
		Check!(pad.mParent.FirstNonPhi == pad, "CleanupPadInst not the first non-PHI instruction in the block.", pad);
		let parent = GetParentPad(pad);
		Check!((parent is ConstantTokenNone) || IsFuncletPad(parent), "CleanupPadInst has an invalid parent.", pad);
		VisitPadPredecessors(pad);
		VisitFuncletPad(pad);
	}

	/// Checks that all unwind edges out of a funclet, also from pads nested in it, go to the same place.
	void VisitFuncletPad(Instruction pad)
	{
		let none = mContext.GetNull(mContext.TokenType);
		Instruction firstUser = null;
		Value firstUnwindPad = null;
		let worklist = scope List<Instruction>()..Add(pad);
		let seen = scope HashSet<Instruction>();
		while (!worklist.IsEmpty)
		{
			let current = worklist.PopBack();
			Check!(seen.Add(current), "FuncletPadInst must not be nested within itself", current);
			Value unresolvedAncestor = null;
			for (let use in current.Uses)
			{
				let user = use.mUser as Instruction;
				BasicBlock unwindDest;
				switch (user.mOpcode)
				{
				case .CleanupRet, .Invoke: unwindDest = GetUnwindDest(user);
				case .CatchSwitch:
					unwindDest = GetUnwindDest(user);
					// An unwind to the caller is allowed inside pads that unwind elsewhere, as catchswitch has no nounwind variant.
					if (unwindDest == null)
						continue;
				case .Call: continue;
				case .CleanupPad:
					worklist.Add(user);
					continue;
				default:
					Check!(user.mOpcode == .CatchRet, "Bogus funclet pad use", user);
					continue;
				}

				Value unwindPad;
				bool exitsPad = false;
				if (unwindDest != null)
				{
					unwindPad = unwindDest.FirstNonPhi;
					if (!IsEHPad((Instruction)unwindPad) || (OpcodeOf(unwindPad) == .LandingPad))
						continue;
					let unwindParent = GetParentPad(unwindPad);
					// Edges that stay inside the current pad do not matter.
					if (unwindParent == current)
						continue;
					Value exited = current;
					repeat
					{
						if (exited == pad)
						{
							exitsPad = true;
							unresolvedAncestor = pad;
							break;
						}
						let exitedParent = GetParentPad(exited);
						if (exitedParent == unwindParent)
						{
							unresolvedAncestor = exitedParent;
							break;
						}
						exited = exitedParent;
					}
					while (!(exited is ConstantTokenNone));
				}
				else
				{
					unwindPad = none;
					exitsPad = true;
					unresolvedAncestor = pad;
				}
				if (exitsPad)
				{
					if (firstUser != null)
						Check!(unwindPad == firstUnwindPad, "Unwind edges out of a funclet pad must have the same unwind dest", pad);
					else
					{
						firstUser = user;
						firstUnwindPad = unwindPad;
						if ((pad.mOpcode == .CleanupPad) && !(unwindPad is ConstantTokenNone) && (GetParentPad(unwindPad) == GetParentPad(pad)))
							mSiblingUnwinds.Add((pad, user));
					}
				}
				// One edge is enough to know where a nested pad unwinds to.
				if (current != pad)
					break;
			}
			if ((unresolvedAncestor == null) || (current == unresolvedAncestor))
				continue;
			// Drop the pads whose unwind destination follows from the one just found.
			Value resolved = current;
			while (!worklist.IsEmpty)
			{
				let ancestor = GetParentPad(worklist.Back);
				while (resolved != ancestor)
				{
					let resolvedParent = GetParentPad(resolved);
					if (resolvedParent == unresolvedAncestor)
						break;
					resolved = resolvedParent;
				}
				if (resolved != ancestor)
					break;
				worklist.PopBack();
			}
		}
		if ((firstUnwindPad != null) && (OpcodeOf(GetParentPad(pad)) == .CatchSwitch))
		{
			let dest = GetUnwindDest((Instruction)GetParentPad(pad));
			Value switchPad = none;
			if (dest != null)
				switchPad = dest.FirstNonPhi;
			Check!(switchPad == firstUnwindPad, "Unwind edges out of a catch must have the same unwind dest as the parent catchswitch", pad);
		}
		VisitCommon(pad);
	}

	void VisitCatchSwitch(CatchSwitchInst inst)
	{
		Check!(inst.Func.Personality != null, "CatchSwitchInst needs to be in a function with a personality.", inst);
		Check!(inst.mParent.FirstNonPhi == inst, "CatchSwitchInst not the first non-PHI instruction in the block.", inst);
		let parent = GetParentPad(inst);
		Check!((parent is ConstantTokenNone) || IsFuncletPad(parent), "CatchSwitchInst has an invalid parent.", parent);
		let unwindDest = GetUnwindDest(inst);
		if (unwindDest != null)
		{
			let target = unwindDest.FirstNonPhi;
			Check!(IsEHPad(target) && (target.mOpcode != .LandingPad), "CatchSwitchInst must unwind to an EH block which is not a landingpad.", inst);
			if (GetParentPad(target) == parent)
				mSiblingUnwinds.Add((inst, inst));
		}
		Check!(inst.NumHandlers != 0, "CatchSwitchInst cannot have empty handler list", inst);
		for (int i < inst.NumHandlers)
			Check!(((BasicBlock)inst.GetOperand(1 + i)).FirstNonPhi.mOpcode == .CatchPad, "CatchSwitchInst handlers must be catchpads", inst);
		VisitPadPredecessors(inst);
		VisitTerminator(inst);
	}

	void VisitCleanupReturn(Instruction inst)
	{
		Check!(OpcodeOf(inst.GetOperand(0)) == .CleanupPad, "CleanupReturnInst needs to be provided a CleanupPad", inst);
		let unwindDest = GetUnwindDest(inst);
		if (unwindDest != null)
			Check!(IsEHPad(unwindDest.FirstNonPhi) && (unwindDest.FirstNonPhi.mOpcode != .LandingPad),
				"CleanupReturnInst must unwind to an EH block which is not a landingpad.", inst);
		VisitTerminator(inst);
	}

	/// Checks that pads next to each other do not unwind to each other in a circle.
	void VerifySiblingUnwinds()
	{
		Instruction Follow(Instruction pad)
		{
			for (let (from, unwind) in mSiblingUnwinds)
			{
				if (from == pad)
					return GetUnwindDest(unwind)?.FirstNonPhi;
			}
			return null;
		}
		let visited = scope HashSet<Instruction>();
		let active = scope HashSet<Instruction>();
		for (let (start, _) in mSiblingUnwinds)
		{
			active.Clear();
			var pad = start;
			while ((pad != null) && !visited.Contains(pad))
			{
				visited.Add(pad);
				active.Add(pad);
				pad = Follow(pad);
				Check!((pad == null) || !active.Contains(pad), "EH pads can't handle each other's exceptions", pad);
			}
		}
	}

	/// Personalities that run handlers as funclets: MSVC C++, SEH, CoreCLR and WebAssembly.
	static bool HasScopedPersonality(IRFunction func)
	{
		if (func.Personality == null)
			return false;
		let personality = StripPointerCasts(func.Personality) as GlobalValue;
		if ((personality == null) || !personality.mValueType.IsFunction)
			return false;
		var name = personality.Name;
		if (func.mModule.mTargetTriple.StartsWith("arm64ec") && name.StartsWith('#'))
			name.RemoveFromStart(1);
		switch (name)
		{
		case "__CxxFrameHandler3", "_except_handler3", "_except_handler4", "__C_specific_handler", "ProcessCLRException", "__gxx_wasm_personality_v0": return true;
		default: return false;
		}
	}

	/// Finds the funclets that each block belongs to. The entry block stands for the function itself.
	void ColorFunclets(IRFunction func)
	{
		if (mFuncletColors != null)
			return;
		mFuncletColors = new .();
		let entry = func.mFirst;
		let worklist = scope List<(BasicBlock mBlock, BasicBlock mColor)>()..Add((entry, entry));
		let successors = scope List<BasicBlock>();
		while (!worklist.IsEmpty)
		{
			var (block, color) = worklist.PopBack();
			if (IsEHPad(block.FirstNonPhi))
				color = block;
			if (!mFuncletColors.TryGetValue(block, var colors))
			{
				colors = new .();
				mFuncletColors[block] = colors;
			}
			if (colors.Contains(color))
				continue;
			colors.Add(color);
			let terminator = block.Terminator;
			if (terminator.mOpcode == .CatchRet)
			{
				// The code after a catch belongs to what is around the catchswitch.
				let parent = GetParentPad(GetParentPad(terminator.GetOperand(0)));
				color = (parent is ConstantTokenNone) ? entry : ((Instruction)parent).mParent;
			}
			successors.Clear();
			block.GetSuccessors(successors);
			for (let successor in successors)
				worklist.Add((successor, color));
		}
	}
}
