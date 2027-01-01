// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/CodeGen/WinEHPrepare.cpp: the pass; for the numbers of states see WinEHFuncInfo.bf
using System;
using System.Collections;
using BeefLLVM.ADT;
using BeefLLVM.Analysis;
using BeefLLVM.IR;
using BeefLLVM.Passes;
using BeefLLVM.Transforms.Utils;

namespace BeefLLVM.CodeGen;

/// Prepares functions whose handlers become functions of their own ("funclets"), as Windows wants it: each block belongs to one funclet then, and no phi node
/// is in the first block of one. SSA values can still be used across funclets; the register allocator spills them because funclets clobber all registers.
class WinEHPreparePass : FunctionPass
{
	/// Demote catchswitch BBs only (for wasm EH)
	readonly bool mDemotesCatchSwitchPhisOnly;

	EHPersonality mPersonality;
	IRFunction mFunc;
	Dictionary<BasicBlock, List<BasicBlock>> mColors ~ DeleteDictionaryAndValues!(_);
	/// The first blocks of the funclets, in the order of their first use, with all blocks.
	List<(BasicBlock mPad, List<BasicBlock> mBlocks)> mFunclets = new .() ~ { ClearFunclets(); delete _; };

	public this(bool demotesCatchSwitchPhisOnly = false)
	{
		mDemotesCatchSwitchPhisOnly = demotesCatchSwitchPhisOnly;
	}

	void ClearFunclets()
	{
		for (let funclet in mFunclets)
			delete funclet.mBlocks;
		mFunclets.Clear();
	}

	public override PreservedAnalyses Run(IRFunction func, AnalysisManager analyses)
	{
		// Do nothing if this is not a scope-based personality.
		if (func.Personality == null)
			return PreservedAnalyses.All();
		mPersonality = EHPersonality.Classify(func.Personality);
		if (!mPersonality.IsScoped)
			return PreservedAnalyses.All();
		mFunc = func;
		// Remove unreachable blocks. It is not valuable to assign them a color and their existence can trick us into thinking values are alive when they are
		// not.
		var changed = Local.RemoveUnreachableBlocks(func);
		// Determine which blocks are reachable from which funclet entries.
		ColorFunclets();
		changed |= CloneCommonBlocks();
		changed |= DemotePhisOnFunclets();
		changed |= RemoveImplausibleInstructions();
		changed |= CleanUp();
		return changed ? PreservedAnalyses.None() : PreservedAnalyses.All();
	}

	void AddToFunclet(BasicBlock pad, BasicBlock block)
	{
		for (let funclet in mFunclets)
		{
			if (funclet.mPad == pad)
			{
				funclet.mBlocks.Add(block);
				return;
			}
		}
		mFunclets.Add((pad, new List<BasicBlock>()..Add(block)));
	}

	void ColorFunclets()
	{
		if (mColors != null)
			DeleteDictionaryAndValues!(mColors);
		mColors = EHPersonality.ColorFunclets(mFunc);
		ClearFunclets();
		// Invert the map from BB to colors to color to BBs.
		for (let block in mFunc.Blocks)
		{
			for (let color in mColors[block])
				AddToFunclet(color, block);
		}
	}

	/// The pad whose catchswitch is inside of the result, or the token "none": where the code after the catch belongs to.
	static Value GetCatchSwitchParentPad(Instruction catchRet) =>
		((Instruction)((Instruction)catchRet.GetOperand(0)).GetOperand(0)).GetOperand(0);

	/// We need to clone all blocks which belong to multiple funclets. Values are remapped throughout the funclet to propagate both the new instructions *and*
	/// the new basic blocks themselves.
	bool CloneCommonBlocks()
	{
		bool changed = false;
		for (int index < mFunclets.Count)
		{
			let (pad, blocks) = mFunclets[index];
			let token = (pad == mFunc.mFirst) ? null : pad.FirstNonPhi;
			bool IsToken(Value value) => (token == null) ? (value is ConstantTokenNone) : (value == token);

			let clones = scope List<(BasicBlock mOld, BasicBlock mNew)>();
			let map = scope ValueMap();
			for (let block in blocks)
			{
				// We don't need to do anything if the block is monochromatic.
				if (mColors[block].Count == 1)
					continue;
				// Create a new basic block and copy instructions into it!
				let clone = Cloning.CloneBasicBlock(block, map, scope $".for.{pad.Name}");
				// Insert the clone immediately after the original to ensure determinism and to keep the same relative ordering of any funclet's blocks.
				BasicBlockUtils.MoveAfter(clone, block);
				// Add basic block mapping.
				map.Set(block, clone);
				// Record delta operations that we need to perform to our color mappings.
				clones.Add((block, clone));
			}
			// If nothing was cloned, we're done cloning in this funclet.
			if (clones.IsEmpty)
				continue;
			changed = true;

			// Update our color mappings to reflect that one block has lost a color and another has gained a color.
			for (let (old, clone) in clones)
			{
				blocks.Add(clone);
				mColors[clone] = new List<BasicBlock>()..Add(pad);
				blocks.Remove(old);
				mColors[old].Remove(pad);
			}

			// Loop over all of the instructions in this funclet, fixing up operand references as we go. This uses VMap to do all the hard work.
			for (let block in blocks)
			{
				for (let inst in block.Instructions)
					map.Remap(inst);
			}

			// Catchrets targeting cloned blocks need to be updated separately from the loop above because they are not in the current funclet.
			for (let (old, clone) in clones)
			{
				let returns = scope List<Instruction>();
				for (let pred in old.GetPredecessors(.. scope .()))
				{
					let end = pred.Terminator;
					if ((end.mOpcode == .CatchRet) && IsToken(GetCatchSwitchParentPad(end)))
						returns.Add(end);
				}
				for (let end in returns)
					end.SetOperand(1, clone);
			}

			void UpdatePhi(PHINode phi, bool isForOldBlock)
			{
				for (int i = phi.NumIncoming - 1; i >= 0; i--)
				{
					let incoming = phi.GetIncomingBlock(i);
					let end = incoming.Terminator;
					let targetsFunclet = (end.mOpcode == .CatchRet) ? IsToken(GetCatchSwitchParentPad(end)) : (mColors[incoming][0] == pad);
					if (isForOldBlock == targetsFunclet)
						phi.RemoveIncomingInOrder(i);
				}
			}

			for (let (old, clone) in clones)
			{
				for (let phi in old.Phis)
					UpdatePhi(phi, true);
				for (let phi in clone.Phis)
					UpdatePhi(phi, false);
			}

			// Check to see if SuccBB has PHI nodes. If so, we need to add entries to the PHI nodes for NewBB now.
			for (let (old, clone) in clones)
			{
				for (let successor in clone.GetSuccessors(.. scope .()))
				{
					for (let phi in successor.Phis)
					{
						// Ok, we have a PHI node. Figure out what the incoming value was for the OldBlock.
						var value = phi.GetValueFor(old);
						if (value == null)
							break;
						// Remap the value if necessary.
						if (value is Instruction)
							value = map.Find(value) ?? value;
						phi.AddIncoming(value, clone);
					}
				}
			}

			for (let (old, clone) in clones)
			{
				var copy = clone.mFirst;
				for (let inst in old.Instructions)
				{
					defer { copy = copy.mNext; }
					// If there were values defined in BB that are used outside the funclet, then we now have to update all uses of the value to use either the
					// original value, the cloned value, or some PHI derived value.
					let uses = scope List<Use*>();
					for (let use in inst.Uses)
					{
						let colors = mColors[((Instruction)use.mUser).mParent];
						if ((colors.Count > 1) || (colors[0] != pad))
							uses.Add(use);
					}
					// If there are no uses outside the block, we're done with this instruction.
					if (uses.IsEmpty)
						continue;
					// We found a use of OldI outside of the funclet. Rename all uses of OldI that are outside its block to be uses of the appropriate PHI node
					// etc.
					let updater = scope SSAUpdater();
					updater.Initialize(inst.mType, inst.Name);
					updater.AddAvailableValue(old, inst);
					updater.AddAvailableValue(clone, copy);
					while (!uses.IsEmpty)
					{
						let use = uses.PopBack();
						if (let phi = use.mUser as PHINode)
							use.Set(updater.GetValueAtEndOfBlock(phi.GetIncomingBlock(use.OperandIndex / 2)));
						else
							use.Set(updater.GetValueAtEndOfBlock(((Instruction)use.mUser).mParent));
					}
				}
			}
		}
		return changed;
	}

	/// Strip PHI nodes off of EH pads.
	bool DemotePhisOnFunclets()
	{
		let phis = scope List<PHINode>();
		for (var block = mFunc.mFirst; block != null;)
		{
			let next = block.mNext;
			if (block.FirstNonPhi.IsEHPad)
			{
				for (let phi in block.Phis)
				{
					// If DemoteCatchSwitchPHIOnly is true, we only demote a PHI when either the PHI is in a catchswitch block, or an incoming block is one.
					if (mDemotesCatchSwitchPhisOnly)
					{
						var hasCatchSwitch = block.FirstNonPhi is CatchSwitchInst;
						for (int i < phi.NumIncoming)
							hasCatchSwitch |= phi.GetIncomingBlock(i).FirstNonPhi is CatchSwitchInst;
						if (!hasCatchSwitch)
							break;
					}
					let slot = InsertPhiLoads(phi);
					if (slot != null)
						InsertPhiStores(phi, slot);
					phis.Add(phi);
				}
			}
			block = next;
		}
		for (let phi in phis)
		{
			// There may be lingering uses on other EH PHIs being removed
			phi.ReplaceAllUsesWith(mFunc.Context.GetPoison(phi.mType));
			phi.EraseFromParent();
		}
		return !phis.IsEmpty;
	}

	/// Removes calls that are not allowed in their funclet, and returns from other funclets than the own one.
	bool RemoveImplausibleInstructions()
	{
		bool changed = false;
		// Remove implausible terminators and replace them with UnreachableInst.
		for (let (padBlock, blocks) in mFunclets)
		{
			let first = padBlock.FirstNonPhi;
			let catchPad = (first.mOpcode == .CatchPad) ? first : null, cleanupPad = (first.mOpcode == .CleanupPad) ? first : null;
			let pad = catchPad ?? cleanupPad;
			for (let block in blocks)
			{
				for (let inst in block.Instructions)
				{
					let call = inst as CallBase;
					if (call == null)
						continue;
					Value operand = null;
					let bundle = call.FindBundle("funclet");
					if (bundle >= 0)
						operand = call.GetOperand(call.mBundles[bundle].mBegin);
					if (operand == pad)
						continue;
					// Skip call sites which are nounwind intrinsics or inline asm.
					let callee = call.Callee as IRFunction;
					if ((call.Callee is InlineAsm) || ((callee != null) && callee.IsIntrinsic && !call.MayThrow))
						continue;
					changed = true;
					// This call site was not part of this funclet, remove it.
					if (call.mOpcode == .Invoke)
					{
						// Remove the unwind edge if it was an invoke. Get a pointer to the new call.
						Local.RemoveUnwindEdge(block);
						Local.ChangeToUnreachable(block.Terminator.mPrev);
					}
					else
						Local.ChangeToUnreachable(inst);
					// There are no more instructions in the block (except for unreachable), we are done.
					break;
				}

				let end = block.Terminator;
				// CatchPadInst and CleanupPadInst can't transfer control to a ReturnInst.
				let isUnreachableRet = (end.mOpcode == .Ret) && (pad != null);
				// The token consumed by a CatchReturnInst or a CleanupReturnInst must match the funclet token.
				let isUnreachableCatchRet = (end.mOpcode == .CatchRet) && (end.GetOperand(0) != catchPad);
				let isUnreachableCleanupRet = (end.mOpcode == .CleanupRet) && (end.GetOperand(0) != cleanupPad);
				if (isUnreachableRet || isUnreachableCatchRet || isUnreachableCleanupRet)
				{
					changed = true;
					Local.ChangeToUnreachable(end);
				}
				else if ((end.mOpcode == .Invoke) && (mPersonality == .MSVC_CXX) && (cleanupPad != null))
				{
					changed = true;
					// Invokes within a cleanuppad for the MSVC++ personality never transfer control to their unwind edge: the personality will terminate the
					// program.
					Local.RemoveUnwindEdge(block);
				}
			}
		}
		return changed;
	}

	/// Clean-up some of the mess we made by removing useless PHI nodes, trivial branches, etc.
	bool CleanUp()
	{
		bool changed = false;
		for (var block = mFunc.mFirst; block != null;)
		{
			let next = block.mNext;
			changed |= Local.SimplifyInstructionsInBlock(block);
			changed |= Local.ConstantFoldTerminator(block, true);
			changed |= BasicBlockUtils.MergeBlockIntoPredecessor(block);
			block = next;
		}
		// We might have some unreachable blocks after cleaning up some impossible control flow.
		changed |= Local.RemoveUnreachableBlocks(mFunc);
		return changed;
	}

	AllocaInst CreateSlot(PHINode phi)
	{
		let start = mFunc.mFirst.mFirst;
		let builder = scope FoldingBuilder(start);
		builder.SetInsertPoint(start, true);
		builder.mLocation = null;
		return builder.CreateAlloca(phi.mType, mFunc.DataLayout.mAllocaAddressSpace, null, scope $"{phi.Name}.wineh.spillslot");
	}

	MemoryInst CreateReload(PHINode phi, AllocaInst slot, Instruction before, bool atHead = false)
	{
		let builder = scope FoldingBuilder(before);
		builder.SetInsertPoint(before, atHead);
		builder.mLocation = null;
		return builder.CreateAlignedLoad(phi.mType, slot, 0, false, scope $"{phi.Name}.wineh.reload");
	}

	/// Share code between catchswitch and cleanuppad. Returns null if no use needs a slot.
	AllocaInst InsertPhiLoads(PHINode phi)
	{
		let block = phi.mParent;
		if (!block.FirstNonPhi.IsTerminator)
		{
			// If the EHPad isn't a terminator, then we can insert a load in this block that will dominate all uses.
			let slot = CreateSlot(phi);
			phi.ReplaceAllUsesWith(CreateReload(phi, slot, block.FirstInsertionPoint, true));
			return slot;
		}
		// Otherwise, we have a PHI on a terminator EHPad, and we give up and insert loads of the slot before every use.
		AllocaInst slot = null;
		let loads = scope Dictionary<BasicBlock, Value>();
		let uses = scope List<Use*>();
		for (let use in phi.Uses)
			uses.Add(use);
		for (let use in uses)
		{
			let user = (Instruction)use.mUser;
			// Use is on an EH pad phi. Leave it alone; we'll insert loads and stores for it separately.
			if ((user is PHINode) && user.mParent.FirstNonPhi.IsEHPad)
				continue;
			ReplaceUseWithLoad(phi, use, ref slot, loads);
		}
		return slot;
	}

	// TODO: improve store placement. Inserting at def is probably good, but need to be careful not to introduce interfering stores (needs liveness analysis).
	void InsertPhiStores(PHINode original, AllocaInst slot)
	{
		// Use a worklist of (Block, Value) pairs -- the given Value needs to be stored to the spill slot by the end of the given Block.
		let worklist = scope List<(BasicBlock, Value)>()..Add((original.mParent, original));
		while (!worklist.IsEmpty)
		{
			let (block, value) = worklist.PopBack();
			let phi = value as PHINode;
			if ((phi != null) && (phi.mParent == block))
			{
				// The value is defined by another PHI we need to remove, with no room to insert a store after the PHI, so each predecessor needs to store its
				// incoming value.
				for (int i < phi.NumIncoming)
				{
					let incoming = phi.GetIncomingValue(i);
					// Undef can safely be skipped.
					if (!(incoming is UndefValue))
						InsertPhiStore(phi.GetIncomingBlock(i), incoming, slot, worklist);
				}
			}
			else
			{
				// We need to store InVal, which dominates EHBlock, but can't put a store in EHBlock, so need to put stores in each predecessor.
				for (let pred in block.GetPredecessors(.. scope .()))
					InsertPhiStore(pred, value, slot, worklist);
			}
		}
	}

	void InsertPhiStore(BasicBlock pred, Value value, AllocaInst slot, List<(BasicBlock, Value)> worklist)
	{
		let first = pred.FirstNonPhi;
		if (first.IsEHPad && first.IsTerminator)
		{
			// Pred is unsplittable, so we need to queue it on the worklist.
			worklist.Add((pred, value));
			return;
		}
		// Otherwise, insert the store at the end of the basic block.
		let builder = scope FoldingBuilder(pred.Terminator);
		builder.mLocation = null;
		builder.CreateStore(value, slot);
	}

	void ReplaceUseWithLoad(PHINode phi, Use* use, ref AllocaInst slot, Dictionary<BasicBlock, Value> loads)
	{
		// Lazilly create the spill slot.
		if (slot == null)
			slot = CreateSlot(phi);
		let user = (Instruction)use.mUser;
		let userPhi = user as PHINode;
		if (userPhi == null)
		{
			// Reload right before the old use.
			use.Set(CreateReload(phi, slot, user));
			return;
		}
		// If this is a PHI node, we can't insert a load of the value before the use. Instead insert the load in the predecessor block corresponding to the
		// incoming value.
		// Note that if there are multiple edges from a basic block to this PHI node that we cannot have multiple loads. The problem is that the resulting PHI
		// node will have multiple values (from each load) coming in from the same block, which is illegal SSA form. For this reason, we keep track of and reuse
		// loads we insert.
		var incoming = userPhi.GetIncomingBlock(use.OperandIndex / 2);
		let end = incoming.Terminator;
		if (end.mOpcode == .CatchRet)
		{
			// Putting a load above a catchret and use on the phi would still leave a cross-funclet def/use. We need to split the edge, change the catchret to
			// target the new block, and put the load there.
			let phiBlock = user.mParent;
			let split = BasicBlockUtils.SplitEdge(incoming, phiBlock);
			// SplitEdge gives us: IncomingBlock: ... br label %NewBlock; NewBlock: catchret label %PHIBlock. But we need: IncomingBlock: ... catchret label
			// %NewBlock; NewBlock: br label %PHIBlock. So move the terminators to each others' blocks and swap their successors.
			let jump = incoming.Terminator;
			jump.RemoveFromParent();
			end.RemoveFromParent();
			incoming.Insert(end);
			split.Insert(jump);
			jump.SetOperand(0, phiBlock);
			end.SetOperand(1, split);
			// Update the color mapping for the newly split edge. Grab a reference to the ColorVector to be inserted before getting the reference to the vector
			// we are copying because inserting the new element in BlockColors might cause the map to be reallocated.
			let colors = new List<BasicBlock>();
			colors.AddRange(mColors[phiBlock]);
			mColors[split] = colors;
			for (let pad in colors)
				AddToFunclet(pad, split);
			// Treat the new block as incoming for load insertion.
			incoming = split;
		}
		// Insert the load into the predecessor block
		if (!loads.TryGetValue(incoming, var load))
		{
			load = CreateReload(phi, slot, incoming.Terminator);
			loads[incoming] = load;
		}
		use.Set(load);
	}
}
