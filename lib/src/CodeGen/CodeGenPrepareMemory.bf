// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of the parts for memory addresses and the types of phi nodes in llvm/lib/CodeGen/CodeGenPrepare.cpp
using System;
using System.Collections;
using BeefLLVM.ADT;
using BeefLLVM.Analysis;
using BeefLLVM.IR;
using BeefLLVM.Support;
using BeefLLVM.Transforms.Utils;
using static BeefLLVM.IR.InstCast;

namespace BeefLLVM.CodeGen;

extension CodeGenPrepare
{
	/// Return true if the specified values are defined in a
	/// different basic block than BB.
	static bool IsNonLocalValue(Value v, BasicBlock bb)
	{
		if (let i = v as Instruction)
			return i.mParent != bb;
		return false;
	}

	/// Find an insert position of Addr for MemoryInst. We can't guarantee MemoryInst
	/// is the first instruction that will use Addr. So we need to find the first
	/// user of Addr in current BB.
	static Instruction FindInsertPos(Value addr, Instruction memoryInst, Value sunkAddr)
	{
		if (addr.HasOneUse)
			return memoryInst;
		// We already have a SunkAddr in current BB, but we may need to insert cast
		// instruction after it.
		if (sunkAddr != null)
		{
			if (let addrInst = sunkAddr as Instruction)
				return addrInst.mNext;
		}
		// Find the first user of Addr in current BB.
		var earliest = memoryInst;
		for (let u in addr.Users)
		{
			let userInst = u as Instruction;
			if ((userInst != null) && (userInst.mParent == memoryInst.mParent))
			{
				if ((userInst is PHINode) || userInst.IsDebugOrPseudoInst)
					continue;
				if (userInst.ComesBefore(earliest))
					earliest = userInst;
			}
		}
		return earliest;
	}

	static Value CreateThreadLocalAddress(FoldingBuilder builder, GlobalValue global)
	{
		let call = builder.CreateIntrinsic(.ThreadlocalAddress, scope IRType[](global.mType), scope Value[](global));
		let align = (global as GlobalVariable)?.mAlign ?? 0;
		if (align != 0)
		{
			call.SetParamAlign(0, align);
			call.SetRetAlign(align);
		}
		return call;
	}

	/// Sink addressing mode computation immediate before MemoryInst if doing so
	/// can be done without increasing register pressure.  The need for the
	/// register pressure constraint means this can end up being an all or nothing
	/// decision for all uses of the same addressing computation.
	/// Load and Store Instructions often have addressing modes that can do
	/// significant amounts of computation. As such, instruction selection will try
	/// to get the load or store to do as much computation as possible for the
	/// program. The problem is that isel can only see within a single block. As
	/// such, we sink as much legal addressing mode work into the block as possible.
	/// This method is used to optimize both load/store and inline asms with memory
	/// operands.  It's also used to sink addressing computations feeding into cold
	/// call sites into their (cold) basic block.
	/// The motivation for handling sinking into cold blocks is that doing so can
	/// both enable other address mode sinking (by satisfying the register pressure
	/// constraint above), and reduce register pressure globally (by removing the
	/// addressing mode computation from the fast path entirely.).
	bool OptimizeMemoryInst(Instruction memoryInst, Value addr, IRType accessTy, int addrSpace)
	{
		let repl = addr;
		// Try to collapse single-value PHI nodes.  This is necessary to undo
		// unprofitable PRE transformations.
		let worklist = scope List<Value>();
		let visited = scope HashSet<Value>();
		worklist.Add(addr);
		// Use a worklist to iteratively look through PHI and select nodes, and
		// ensure that the addressing mode obtained from the non-PHI/select roots of
		// the graph are compatible.
		var phiOrSelectSeen = false;
		let addrModeInsts = scope List<Instruction>();
		let addrModes = scope AddressingModeCombiner(mDL, addr);
		let tpt = scope TypePromotionTransaction(mRemovedInsts);
		let lastKnownGood = tpt.GetRestorationPoint();
		while (!worklist.IsEmpty)
		{
			let v = worklist.PopBack();
			// We allow traversing cyclic Phi nodes.
			// In case of success after this loop we ensure that traversing through
			// Phi nodes ends up with all cases to compute address of the form
			//    BaseGV + Base + Scale * Index + Offset
			// where Scale and Offset are constans and BaseGV, Base and Index
			// are exactly the same Values in all cases.
			// It means that BaseGV, Scale and Offset dominate our memory instruction
			// and have the same value as they had in address computation represented
			// as Phi. So we can safely sink address computation to memory instruction.
			if (!visited.Add(v))
				continue;
			// For a PHI node, push all of its incoming values.
			if (let p = v as PHINode)
			{
				for (let incoming in p.IncomingValues)
					worklist.Add(incoming);
				phiOrSelectSeen = true;
				continue;
			}
			// Similar for select.
			let si = AsSelectInst(v);
			if (si != null)
			{
				worklist.Add(si.GetOperand(2));
				worklist.Add(si.GetOperand(1));
				phiOrSelectSeen = true;
				continue;
			}
			// For non-PHIs, determine the addressing mode being computed.  Note that
			// the result may differ depending on what other uses our candidate
			// addressing instructions might have.
			addrModeInsts.Clear();
			let matcher = scope AddressingModeMatcher(this, addrModeInsts, accessTy, addrSpace, memoryInst, tpt);
			var newAddrMode = matcher.Match(v);
			if (matcher.mLargeOffsetGEP != null)
				CodeGenError.Fatal("splitting of addresses with large offsets");
			newAddrMode.mOriginalValue = v;
			if (!addrModes.AddNewAddrMode(newAddrMode))
				break;
		}
		// Try to combine the AddrModes we've collected. If we couldn't collect any,
		// or we have multiple but either couldn't combine them or combining them
		// wouldn't do anything useful, bail out now.
		if (!addrModes.CombineAddrModes())
		{
			tpt.Rollback(lastKnownGood);
			return false;
		}
		let modified = tpt.Commit();
		// Get the combined AddrMode (or the only AddrMode, if we only had one).
		var addrMode = addrModes.AddrMode;
		// If all the instructions matched are already in this BB, don't do anything.
		// If we saw a Phi node then it is not local definitely, and if we saw a
		// select then we want to push the address calculation past it even if it's
		// already in this BB.
		bool isNonLocal = phiOrSelectSeen;
		for (let inst in addrModeInsts)
			isNonLocal |= IsNonLocalValue(inst, memoryInst.mParent);
		if (!isNonLocal)
			return modified;
		// Now that we determined the addressing expression we want to use and know
		// that we have to sink it into this block.  Check to see if we have already
		// done this for some other load/store instr in this block.  If so, reuse
		// the computation.  Before attempting reuse, check if the address is valid
		// as it may have been erased.
		var sunkAddr = mSunkAddrs[addr];
		let intPtrTy = mDL.GetIntPtrType(addr.mType);
		// The current BB may be optimized multiple times, we can't guarantee the
		// reuse of Addr happens later, call findInsertPos to find an appropriate
		// insert position.
		let insertPos = FindInsertPos(addr, memoryInst, sunkAddr);
		// TODO: Adjust insert point considering (Base|Scaled)Reg if possible.
		if (sunkAddr == null)
		{
			let dt = GetDT(memoryInst.Func);
			if (((addrMode.mBaseReg != null) && !dt.Dominates(addrMode.mBaseReg, insertPos)) || ((addrMode.mScaledReg != null) &&
				!dt.Dominates(addrMode.mScaledReg, insertPos)))
				return modified;
		}
		let builder = scope FoldingBuilder(insertPos);
		if (sunkAddr != null)
		{
			if (sunkAddr.mType != addr.mType)
			{
				if ((sunkAddr.mType.AddressSpace != addr.mType.AddressSpace) && !mDL.IsNonIntegralPointerType(addr.mType))
				{
					// There are two reasons the address spaces might not match: a no-op
					// addrspacecast, or a ptrtoint/inttoptr pair. Either way, we emit a
					// ptrtoint/inttoptr pair to ensure we match the original semantics.
					// TODO: allow bitcast between different address space pointers with the
					// same size.
					sunkAddr = builder.Cast(.PtrToInt, sunkAddr, intPtrTy, "sunkaddr");
					sunkAddr = builder.Cast(.IntToPtr, sunkAddr, addr.mType, "sunkaddr");
				}
				else
					sunkAddr = builder.CreatePointerCast(sunkAddr, addr.mType);
			}
		}
		else
		{
			// By default, we use the GEP-based method when AA is used later. This
			// prevents new inttoptr/ptrtoint pairs from degrading AA capabilities.
			Value resultPtr = null;
			Value resultIndex = null;
			// First, find the pointer.
			if ((addrMode.mBaseReg != null) && addrMode.mBaseReg.mType.IsPointer)
			{
				resultPtr = addrMode.mBaseReg;
				addrMode.mBaseReg = null;
			}
			if ((addrMode.mScale != 0) && addrMode.mScaledReg.mType.IsPointer)
			{
				// We can't add more than one pointer together, nor can we scale a
				// pointer (both of which seem meaningless).
				if ((resultPtr != null) || (addrMode.mScale != 1))
					return modified;
				resultPtr = addrMode.mScaledReg;
				addrMode.mScale = 0;
			}
			// It is only safe to sign extend the BaseReg if we know that the math
			// required to create it did not overflow before we extend it. Since
			// the original IR value was tossed in favor of a constant back when
			// the AddrMode was created we need to bail out gracefully if widths
			// do not match instead of extending it.
			// (See below for code to add the scale.)
			if (addrMode.mScale != 0)
			{
				let scaledRegTy = addrMode.mScaledReg.mType;
				if (intPtrTy.BitWidth > scaledRegTy.BitWidth)
					return modified;
			}
			let baseGV = addrMode.mBaseGV;
			if (baseGV != null)
			{
				if (resultPtr != null)
					return modified;
				if ((baseGV.mThreadLocal != .None))
					resultPtr = CreateThreadLocalAddress(builder, baseGV);
				else
					resultPtr = baseGV;
			}
			// If the real base value actually came from an inttoptr, then the matcher
			// will look through it and provide only the integer value. In that case,
			// use it here.
			if (!mDL.IsNonIntegralPointerType(addr.mType))
			{
				if ((resultPtr == null) && (addrMode.mBaseReg != null))
				{
					resultPtr = builder.Cast(.IntToPtr, addrMode.mBaseReg, addr.mType, "sunkaddr");
					addrMode.mBaseReg = null;
				}
				else if ((resultPtr == null) && (addrMode.mScale == 1))
				{
					resultPtr = builder.Cast(.IntToPtr, addrMode.mScaledReg, addr.mType, "sunkaddr");
					addrMode.mScale = 0;
				}
			}
			if ((resultPtr == null) && (addrMode.mBaseReg == null) && (addrMode.mScale == 0) && (addrMode.mBaseOffs == 0))
				sunkAddr = Constant.NullValue(addr.mType);
			else if (resultPtr == null)
				return modified;
			else
			{
				let i8PtrTy = memoryInst.Context.GetPointer(addr.mType.AddressSpace);
				// Start with the base register. Do this first so that subsequent address
				// matching finds it last, which will prevent it from trying to match it
				// as the scaled value in case it happens to be a mul. That would be
				// problematic if we've sunk a different mul for the scale, because then
				// we'd end up sinking both muls.
				if (addrMode.mBaseReg != null)
				{
					var v = addrMode.mBaseReg;
					if (v.mType != intPtrTy)
						v = builder.CreateIntCast(v, intPtrTy, true, "sunkaddr");
					resultIndex = v;
				}
				// Add the scale value.
				if (addrMode.mScale != 0)
				{
					var v = addrMode.mScaledReg;
					if (v.mType == intPtrTy)
					{
						// done.
					}
					else
						v = builder.Cast(.Trunc, v, intPtrTy, "sunkaddr");
					if (addrMode.mScale != 1)
						v = builder.Binary(.Mul, v, ConstantInt.GetSigned(intPtrTy, addrMode.mScale), "sunkaddr");
					if (resultIndex != null)
						resultIndex = builder.Binary(.Add, resultIndex, v, "sunkaddr");
					else
						resultIndex = v;
				}
				// Add in the Base Offset if present.
				if (addrMode.mBaseOffs != 0)
				{
					let v = ConstantInt.GetSigned(intPtrTy, addrMode.mBaseOffs);
					if (resultIndex != null)
					{
						// We need to add this separately from the scale above to help with
						// SDAG consecutive load/store merging.
						if (resultPtr.mType != i8PtrTy)
							resultPtr = builder.CreatePointerCast(resultPtr, i8PtrTy);
						resultPtr = builder.PtrAdd(resultPtr, resultIndex, "sunkaddr", addrMode.mInBounds ? .InBounds : .None);
					}
					resultIndex = v;
				}
				if (resultIndex == null)
				{
					let ptrInst = resultPtr as Instruction;
					// We know that we have a pointer without any offsets. If this pointer
					// originates from a different basic block than the current one, we
					// must be able to recreate it in the current basic block.
					// We do not support the recreation of any instructions yet.
					if ((ptrInst != null) && (ptrInst.mParent != memoryInst.mParent))
						return modified;
					sunkAddr = resultPtr;
				}
				else
				{
					if (resultPtr.mType != i8PtrTy)
						resultPtr = builder.CreatePointerCast(resultPtr, i8PtrTy);
					sunkAddr = builder.PtrAdd(resultPtr, resultIndex, "sunkaddr", addrMode.mInBounds ? .InBounds : .None);
				}
				if (sunkAddr.mType != addr.mType)
				{
					if ((sunkAddr.mType.AddressSpace != addr.mType.AddressSpace) && !mDL.IsNonIntegralPointerType(addr.mType))
					{
						// There are two reasons the address spaces might not match: a no-op
						// addrspacecast, or a ptrtoint/inttoptr pair. Either way, we emit a
						// ptrtoint/inttoptr pair to ensure we match the original semantics.
						// TODO: allow bitcast between different address space pointers with
						// the same size.
						sunkAddr = builder.Cast(.PtrToInt, sunkAddr, intPtrTy, "sunkaddr");
						sunkAddr = builder.Cast(.IntToPtr, sunkAddr, addr.mType, "sunkaddr");
					}
					else
						sunkAddr = builder.CreatePointerCast(sunkAddr, addr.mType);
				}
			}
		}
		memoryInst.ReplaceUsesOfWith(repl, sunkAddr);
		// Store the newly computed address into the cache. In the case we reused a
		// value, this should be idempotent.
		mSunkAddrs[addr] = sunkAddr;
		// If we have no uses, recursively delete the value and all dead instructions
		// using it.
		if (!repl.HasUses)
		{
			ResetIteratorIfInvalidatedWhileCalling(mCurInstIterator.mParent, scope () =>
			{
				Local.RecursivelyDeleteTriviallyDeadInstructions(repl, mTLInfo);
			});
		}
		return true;
	}

	/// Rewrite GEP input to gather/scatter to enable SelectionDAGBuilder to find
	/// a uniform base to use for ISD::MGATHER/MSCATTER. SelectionDAGBuilder can
	/// only handle a 2 operand GEP in the same basic block or a splat constant
	/// vector. The 2 operands to the GEP must have a scalar pointer and a vector
	/// index.
	/// If the existing GEP has a vector base pointer that is splat, we can look
	/// through the splat to find the scalar pointer. If we can't find a scalar
	/// pointer there's nothing we can do.
	/// If we have a GEP with more than 2 indices where the middle indices are all
	/// zeroes, we can replace it with 2 GEPs where the second has 2 operands.
	/// If the final index isn't a vector or is a splat, we can emit a scalar GEP
	/// followed by a GEP with an all zeroes vector index. This will enable
	/// SelectionDAGBuilder to use the scalar GEP as the uniform base and have a
	/// zero index.
	bool OptimizeGatherScatterInst(Instruction memoryInst, Value ptr)
	{
		Value newAddr = null;
		if (let gep = ptr as GetElementPtrInst)
		{
			// Don't optimize GEPs that don't have indices.
			if (!(gep.NumOperands > 1))
				return false;
			// If the GEP and the gather/scatter aren't in the same BB, don't optimize.
			// FIXME: We should support this by sinking the GEP.
			if (memoryInst.mParent != gep.mParent)
				return false;
			let ops = scope List<Value>(gep.Operands);
			var rewriteGEP = false;
			if (ops[0].mType.IsVector)
			{
				ops[0] = VectorUtils.GetSplatValue(ops[0]);
				if (ops[0] == null)
					return false;
				rewriteGEP = true;
			}
			int finalIndex = ops.Count - 1;
			// Ensure all but the last index is 0.
			// FIXME: This isn't strictly required. All that's required is that they are
			// all scalars or splats.
			for (int i = 1; i < finalIndex; i++)
			{
				var c = ops[i] as Constant;
				if (c == null)
					return false;
				if (c.mType.IsVector)
					c = c.GetSplatValue();
				let ci = c as ConstantInt;
				if ((ci == null) || !ci.mValue.IsZero)
					return false;
				// Scalarize the index if needed.
				ops[i] = ci;
			}
			// Try to scalarize the final index.
			if (ops[finalIndex].mType.IsVector)
			{
				let v = VectorUtils.GetSplatValue(ops[finalIndex]);
				if (v != null)
				{
					let c = v as ConstantInt;
					// Don't scalarize all zeros vector.
					if ((c == null) || !c.mValue.IsZero)
					{
						ops[finalIndex] = v;
						rewriteGEP = true;
					}
				}
			}
			// If we made any changes or the we have extra operands, we need to generate
			// new instructions.
			if (!rewriteGEP && (ops.Count == 2))
				return false;
			let numElts = ptr.mType.ElementCount;
			let builder = scope FoldingBuilder(memoryInst);
			var sourceTy = gep.mSourceType;
			let scalarIndexTy = mDL.GetIndexType(ops[0].mType.ScalarType);
			// If the final index isn't a vector, emit a scalar GEP containing all ops
			// and a vector GEP with all zeroes final index.
			if (!(ops[finalIndex].mType.IsVector))
			{
				newAddr = builder.GEP(sourceTy, ops[0], ((Span<Value>)ops).Slice(1));
				let indexTy = IRType.Vector(scalarIndexTy, numElts);
				let secondTy = GetElementPtrInst.GetTypeAtIndices(sourceTy, ((Span<Value>)ops).Slice(1));
				newAddr = builder.GEP(secondTy, newAddr, scope Value[](Constant.NullValue(indexTy)));
			}
			else
			{
				var baseValue = ops[0];
				let index = ops[finalIndex];
				// Create a scalar GEP if there are more than 2 operands.
				if (ops.Count != 2)
				{
					// Replace the last index with 0.
					ops[finalIndex] = Constant.NullValue(ops[finalIndex].mType.ScalarType);
					baseValue = builder.GEP(sourceTy, baseValue, ((Span<Value>)ops).Slice(1));
					sourceTy = GetElementPtrInst.GetTypeAtIndices(sourceTy, ((Span<Value>)ops).Slice(1));
				}
				// Now create the GEP with scalar pointer and vector index.
				newAddr = builder.GEP(sourceTy, baseValue, scope Value[](index));
			}
		}
		else if (!(ptr is Constant))
		{
			// Not a GEP, maybe its a splat and we can create a GEP to enable
			// SelectionDAGBuilder to use it as a uniform base.
			let v = VectorUtils.GetSplatValue(ptr);
			if (v == null)
				return false;
			let numElts = ptr.mType.ElementCount;
			let builder = scope FoldingBuilder(memoryInst);
			// Emit a vector GEP with a scalar pointer and all 0s vector index.
			let scalarIndexTy = mDL.GetIndexType(v.mType.ScalarType);
			let indexTy = IRType.Vector(scalarIndexTy, numElts);
			IRType scalarTy = null;
			if (memoryInst.IntrinsicID == .MaskedGather)
				scalarTy = memoryInst.mType.ScalarType;
			else
				scalarTy = memoryInst.GetOperand(0).mType.ScalarType;
			newAddr = builder.GEP(scalarTy, v, scope Value[](Constant.NullValue(indexTy)));
		}
		else
		{
			// Constant, SelectionDAGBuilder knows to check if its a splat.
			return false;
		}
		memoryInst.ReplaceUsesOfWith(ptr, newAddr);
		// If we have no uses, recursively delete the value and all dead instructions
		// using it.
		if (!ptr.HasUses)
		{
			Local.RecursivelyDeleteTriviallyDeadInstructions(ptr, mTLInfo);
		}
		return true;
	}

	/// If there are any memory operands, use OptimizeMemoryInst to sink their
	/// address computing into the block when possible / profitable.
	bool OptimizeInlineAsmInst(CallBase cs)
	{
		var madeChange = false;
		let infos = scope List<AsmLoweringInfo>();
		defer { ClearAndDeleteItems!(infos); }
		mTLI.ParseConstraints(cs, infos);
		int argNo = 0;
		for (let info in infos)
		{
			// Compute the constraint code and ConstraintType to use.
			mTLI.ComputeConstraintToUse(info, .());
			// TODO: Also handle C_Address?
			if ((info.mConstraintType == .Memory) && info.IsIndirect)
			{
				let opVal = cs.GetOperand(argNo++);
				madeChange |= OptimizeMemoryInst(cs, opVal, opVal.mType, -1);
			}
			else if (info.IsInput)
				argNo++;
		}
		return madeChange;
	}

	static Instruction NewBitCast(Value value, IRType type, StringView name, Instruction before)
	{
		let cast = new Instruction(.BitCast, type, value);
		cast.InsertBefore(before);
		cast.SetName(name);
		return cast;
	}

	bool OptimizePhiType(PHINode i, HashSet<PHINode> visited, SetVector<Instruction> deletedInstrs)
	{
		// We are looking for a collection on interconnected phi nodes that together
		// only use loads/bitcasts and are used by stores/bitcasts, and the bitcasts
		// are of the same type. Convert the whole set of nodes to the type of the
		// bitcast.
		let phiTy = i.mType;
		IRType convertTy = null;
		if ((visited.Contains(i)) || (!i.mType.IsInteger && !i.mType.IsFloatingPoint))
			return false;
		let worklist = scope List<Instruction>();
		worklist.Add(i);
		let phiNodes = scope SetVector<PHINode>();
		let constants = scope SetVector<Constant>();
		phiNodes.Add(i);
		visited.Add(i);
		let defs = scope SetVector<Instruction>();
		let uses = scope SetVector<Instruction>();
		// This works by adding extra bitcasts between load/stores and removing
		// existing bicasts. If we have a phi(bitcast(load)) or a store(bitcast(phi))
		// we can get in the situation where we remove a bitcast in one iteration
		// just to add it again in the next. We need to ensure that at least one
		// bitcast we remove are anchored to something that will not change back.
		var anyAnchored = false;
		while (!worklist.IsEmpty)
		{
			let ii = worklist.PopBack();
			if (let phi = ii as PHINode)
			{
				// Handle Defs, which might also be PHI's
				for (let v in phi.IncomingValues)
				{
					if (let opPhi = v as PHINode)
					{
						if (!phiNodes.Contains(opPhi))
						{
							if (!visited.Add(opPhi))
								return false;
							phiNodes.Add(opPhi);
							worklist.Add(opPhi);
						}
					}
					else
					{
						let opLoad = AsLoadInst(v);
						if (opLoad != null)
						{
							if (!opLoad.IsSimpleAccess)
								return false;
							if (defs.Add(opLoad))
								worklist.Add(opLoad);
						}
						else
						{
							let opEx = AsExtractElementInst(v);
							if (opEx != null)
							{
								if (defs.Add(opEx))
									worklist.Add(opEx);
							}
							else
							{
								let opBC = AsBitCastInst(v);
								if (opBC != null)
								{
									if (convertTy == null)
										convertTy = opBC.GetOperand(0).mType;
									if (opBC.GetOperand(0).mType != convertTy)
										return false;
									if (defs.Add(opBC))
									{
										worklist.Add(opBC);
										anyAnchored |= !IsLoadInst(opBC.GetOperand(0)) && !IsExtractElementInst(opBC.GetOperand(0));
									}
								}
								else if ((v is Constant) && !(v is ConstantExpr) && !(v is GlobalValue))
									constants.Add((Constant)v);
								else
									return false;
							}
						}
					}
				}
			}
			// Handle uses which might also be phi's
			for (let v in ii.Users)
			{
				if (let opPhi = v as PHINode)
				{
					if (!phiNodes.Contains(opPhi))
					{
						if (visited.Contains(opPhi))
							return false;
						phiNodes.Add(opPhi);
						visited.Add(opPhi);
						worklist.Add(opPhi);
					}
				}
				else
				{
					let opStore = AsStoreInst(v);
					if (opStore != null)
					{
						if (!opStore.IsSimpleAccess || (opStore.GetOperand(0) != ii))
							return false;
						uses.Add(opStore);
					}
					else
					{
						let opBC = AsBitCastInst(v);
						if (opBC != null)
						{
							if (convertTy == null)
								convertTy = opBC.mType;
							if (opBC.mType != convertTy)
								return false;
							uses.Add(opBC);
							for (let u in opBC.Users)
								anyAnchored |= !IsStoreInst(u);
						}
						else
							return false;
					}
				}
			}
		}
		if ((convertTy == null) || !anyAnchored || !mTLI.ShouldConvertPhiType(phiTy, convertTy))
			return false;
		// Create all the new phi nodes of the new type, and bitcast any loads to the
		// correct type.
		let valMap = scope Dictionary<Value, Value>();
		for (let c in constants)
			valMap[c] = ConstantExpr.BitCast(c, convertTy);
		for (let d in defs)
		{
			if (IsBitCastInst(d))
			{
				valMap[d] = d.GetOperand(0);
				deletedInstrs.Add(d);
			}
			else
			{
				let insertPt = d.mNext;
				valMap[d] = NewBitCast(d, convertTy, scope $"{d.Name}.bc", insertPt);
			}
		}
		for (let phi in phiNodes)
		{
			let newPhi = PHINode.Create(convertTy);
			newPhi.InsertBefore(phi);
			newPhi.SetName(scope $"{phi.Name}.tc");
			valMap[phi] = newPhi;
		}
		// Pipe together all the PhiNodes.
		for (let phi in phiNodes)
		{
			let newPhi = (PHINode)valMap[phi];
			for (int i < phi.NumIncoming)
				newPhi.AddIncoming(valMap[phi.GetIncomingValue(i)], phi.GetIncomingBlock(i));
			visited.Add(newPhi);
		}
		// And finally pipe up the stores and bitcasts
		for (let u in uses)
		{
			if (IsBitCastInst(u))
			{
				deletedInstrs.Add(u);
				ReplaceAllUses(u, valMap[u.GetOperand(0)]);
			}
			else
				u.SetOperand(0, NewBitCast(valMap[u.GetOperand(0)], phiTy, "bc", u));
		}
		// Save the removed phis to be deleted later.
		for (let phi in phiNodes)
			deletedInstrs.Add(phi);
		return true;
	}

	bool OptimizePhiTypes(IRFunction f)
	{
		var changed = false;
		let visited = scope HashSet<PHINode>();
		let deletedInstrs = scope SetVector<Instruction>();
		// Attempt to optimize all the phis in the functions to the correct type.
		for (let bb in f.Blocks)
		{
			for (let phi in bb.Phis)
				changed |= OptimizePhiType(phi, visited, deletedInstrs);
		}
		// Remove any old phi's that have been converted.
		for (let i in deletedInstrs)
		{
			ReplaceAllUses(i, PoisonValue.Get(i.mType));
			i.EraseFromParent();
		}
		return changed;
	}
}
