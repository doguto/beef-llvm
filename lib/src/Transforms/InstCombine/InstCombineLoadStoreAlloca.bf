// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/Transforms/InstCombine/InstCombineLoadStoreAlloca.cpp
using System;
using System.Collections;
using BeefLLVM.ADT;
using BeefLLVM.Analysis;
using BeefLLVM.IR;
using BeefLLVM.Support;
using BeefLLVM.Transforms.Utils;
using static BeefLLVM.Analysis.ValueTracking;
using static BeefLLVM.Analysis.VectorUtils;
using static BeefLLVM.IR.Algorithms;
using static BeefLLVM.IR.GepTypes;
using static BeefLLVM.IR.InstCast;
using static BeefLLVM.IR.PatternMatch;

namespace BeefLLVM.Transforms.InstCombine;

extension InstCombiner
{
	/// Maximum users to visit in copy from constant transform.
	const int cMaxCopiedFromConstantUsers = 300;

	struct ValueAndIsOffset : IHashable
	{
		public Value mValue;
		public bool mIsOffset;

		public this(Value value, bool isOffset)
		{
			mValue = value;
			mIsOffset = isOffset;
		}

		public int GetHashCode() => (int)Internal.UnsafeCastToPtr(mValue) + (mIsOffset ? 1 : 0);
		public static bool operator==(Self a, Self b) => (a.mValue == b.mValue) && (a.mIsOffset == b.mIsOffset);
	}

	/// isOnlyCopiedFromConstantMemory - Recursively walk the uses of a (derived)
	/// pointer to an alloca.  Ignore any reads of the pointer, return false if we
	/// see any stores or other unknown uses.  If we see pointer arithmetic, keep
	/// track of whether it moves the pointer (with IsOffset) but otherwise traverse
	/// the uses.  If we see a memcpy/memmove that targets an unoffseted pointer to
	/// the alloca, and if the source pointer is a pointer to a constant memory
	/// location, we can optimize this.
	static bool IsOnlyCopiedFromConstantMemory(AAResults aa, AllocaInst v, ref CallBase theCopy, List<Instruction> toDelete)
	{
		// We track lifetime intrinsics as we encounter them.  If we decide to go
		// ahead and replace the value with the memory location, this lets the caller
		// quickly eliminate the markers.
		let worklist = scope List<ValueAndIsOffset>();
		let visited = scope HashSet<ValueAndIsOffset>();
		worklist.Add(.(v, false));
		while (!worklist.IsEmpty)
		{
			let elem = worklist.PopBack();
			if (!visited.Add(elem))
				continue;
			if (visited.Count > cMaxCopiedFromConstantUsers)
				return false;

			bool isOffset = elem.mIsOffset;
			for (let u in elem.mValue.Uses)
			{
				var inst = (Instruction)u.mUser;

				if (let li = AsLoadInst(inst))
				{
					// Ignore non-volatile loads, they are always ok.
					if (!li.IsSimple)
						return false;
					continue;
				}

				if (((inst is PHINode) || IsSelectInst(inst)))
				{
					// We set IsOffset=true, to forbid the memcpy from occurring after the
					// phi: If one of the phi operands is not based on the alloca, we
					// would incorrectly omit a write.
					worklist.Add(.(inst, true));
					continue;
				}
				if ((IsBitCastInst(inst) || IsAddrSpaceCastInst(inst)))
				{
					// If uses of the bitcast are ok, we are ok.
					worklist.Add(.(inst, isOffset));
					continue;
				}
				if (let gep = inst as GetElementPtrInst)
				{
					// If the GEP has all zero indices, it doesn't offset the pointer. If it
					// doesn't, it does.
					worklist.Add(.(inst, isOffset || !gep.HasAllZeroIndices));
					continue;
				}

				if (let call = inst as CallBase)
				{
					// If this is the function being called then we treat it like a load and
					// ignore it.
					if (u.OperandIndex == call.NumOperands - 1)
						continue;

					int dataOpNo = u.OperandIndex;
					bool isArgOperand = (u.OperandIndex < call.mNumArgs);

					// Inalloca arguments are clobbered by the call.
					if (isArgOperand && call.IsInAllocaArgument(dataOpNo))
						return false;

					// If this call site doesn't modify the memory, then we know it is just
					// a load (but one that potentially returns the value itself), so we can
					// ignore it if we know that the value isn't captured.
					bool noCapture = call.DoesNotCapture(dataOpNo);
					if (noCapture && (call.OnlyReadsMemory() || call.OnlyReadsMemory(dataOpNo)))
						continue;
				}

				// Lifetime intrinsics can be handled by the caller.
				if (inst.IsLifetimeStartOrEnd)
				{
					toDelete.Add(inst);
					continue;
				}

				// If this is isn't our memcpy/memmove, reject it as something we can't
				// handle.
				let mi = AsMemTransferInst(inst);
				if (mi == null)
					return false;

				// If the transfer is volatile, reject it.
				if (mi.IsVolatileMemIntrinsic)
					return false;

				// If the transfer is using the alloca as a source of the transfer, then
				// ignore it since it is a load (unless the transfer is volatile).
				if (u.OperandIndex == 1)
					continue;

				// If we already have seen a copy, reject the second one.
				if (theCopy != null)
					return false;

				// If the pointer has been offset from the start of the alloca, we can't
				// safely handle this.
				if (isOffset)
					return false;

				// If the memintrinsic isn't using the alloca as the dest, reject it.
				if (u.OperandIndex != 0)
					return false;

				// If the source of the memcpy/move is not constant, reject it.
				if (aa.GetModRefInfoMask(.GetBeforeOrAfter(mi.GetOperand(1).StripPointerCasts())).IsMod)
					return false;

				// Otherwise, the transform is safe.  Remember the copy instruction.
				theCopy = mi;
			}
		}
		return true;
	}

	/// isOnlyCopiedFromConstantMemory - Return true if the specified alloca is only
	/// modified by a copy from a constant memory location. If we can prove this, we
	/// can replace any uses of the alloca with uses of the memory location
	/// directly.
	static CallBase IsOnlyCopiedFromConstantMemory(AAResults aa, AllocaInst ai, List<Instruction> toDelete)
	{
		CallBase theCopy = null;
		if (IsOnlyCopiedFromConstantMemory(aa, ai, ref theCopy, toDelete))
			return theCopy;
		return null;
	}

	/// Returns true if V is dereferenceable for size of alloca.
	static bool IsDereferenceableForAllocaSize(Value v, AllocaInst ai, DataLayout dl)
	{
		if (ai.IsArrayAllocation)
			return false;
		uint64 allocaSize = dl.TypeStoreSize(ai.mAllocatedType);
		if (allocaSize == 0)
			return false;
		return Loads.IsDereferenceableAndAligned(v, ai.mAlign, APInt(64, allocaSize), dl);
	}

	static Instruction SimplifyAllocaArraySize(InstCombiner ic, AllocaInst ai, DominatorTree dt)
	{
		// Check for array size of 1 (scalar allocation).
		if (!ai.IsArrayAllocation)
		{
			// i32 1 is the canonical array size for scalar allocations.
			if (ai.GetOperand(0).mType.IsIntegerOf(32))
				return null;

			// Canonicalize it.
			return ic.ReplaceOperand(ai, 0, ic.mBuilder.GetInt32(1));
		}

		// Convert: alloca Ty, C - where C is a constant != 1 into: alloca [C x Ty], 1
		if (let c = ai.GetOperand(0) as ConstantInt)
		{
			if (c.mValue.ActiveBits <= 64)
			{
				let newTy = ai.mAllocatedType.mContext.GetArray(ai.mAllocatedType, c.ZExtValue);
				let new_ = ic.mBuilder.CreateAlloca(newTy, ai.mType.AddressSpace, null, ai.Name);
				new_.mAlign = ai.mAlign;
				new_.mInAlloca = ai.mInAlloca;

				Local.ReplaceAllDbgUsesWith(ai, new_, new_, dt);
				return ic.ReplaceInstUsesWith(ai, new_);
			}
		}

		if (ai.GetOperand(0) is UndefValue)
			return ic.ReplaceInstUsesWith(ai, Constant.NullValue(ai.mType));

		// Ensure that the alloca array size argument has type equal to the offset
		// size of the alloca() pointer, which, in the tyical case, is intptr_t,
		// so that any casting is exposed early.
		let ptrIdxTy = ic.DataLayout.GetIndexType(ai.mType);
		if (ai.GetOperand(0).mType != ptrIdxTy)
		{
			let v = ic.mBuilder.CreateIntCast(ai.GetOperand(0), ptrIdxTy, false);
			return ic.ReplaceOperand(ai, 0, v);
		}

		return null;
	}

	// If I and V are pointers in different address space, it is not allowed to
	// use replaceAllUsesWith since I and V have different types. A
	// non-target-specific transformation should not use addrspacecast on V since
	// the two address space may be disjoint depending on target.
	//
	// This class chases down uses of the old pointer until reaching the load
	// instructions, then replaces the old pointer in the load instructions with
	// the new pointer. If during the chasing it sees bitcast or GEP, it will
	// create new bitcast or GEP with the new pointer and use them in the load
	// instruction.
	class PointerReplacer
	{
		public this(InstCombiner ic, Instruction root, int srcAS)
		{
			mIC = ic;
			mRoot = root;
			mFromAS = srcAS;
		}

		public Value GetReplacement(Value v)
		{
			return mWorkMap.GetValueOrDefault(v);
		}

		public bool IsAvailable(Instruction inst)
		{
			return (inst == mRoot) || mUsersToReplace.Contains(inst);
		}

		public bool IsEqualOrValidAddrSpaceCast(Instruction inst, int fromAS)
		{
			let asc = AsAddrSpaceCastInst(inst);
			if (asc == null)
				return false;
			int toAS = asc.mType.AddressSpace;
			return (fromAS == toAS) || mIC.IsValidAddrSpaceCast(fromAS, toAS);
		}
		SetVector<Instruction> mUsersToReplace = new .() ~ delete _;
		Dictionary<Value, Value> mWorkMap = new .() ~ delete _;
		InstCombiner mIC;
		public Instruction mRoot;
		public int mFromAS;

		// end anonymous namespace
		public bool CollectUsers()
		{
			let worklist = scope List<Instruction>();
			let valuesToRevisit = scope SetVector<Instruction>();

			void PushUsersToWorklist(Instruction inst)
			{
				for (let u in inst.Users)
				{
					if (var inst2 = u as Instruction)
					{
						if (!IsAvailable(inst2) && !valuesToRevisit.Contains(inst2))
							worklist.Add(inst2);
					}
				}
			}

			bool TryPushInstOperand(Instruction instOp)
			{
				if (!mUsersToReplace.Contains(instOp))
				{
					if (!valuesToRevisit.Add(instOp))
						return false;
					worklist.Add(instOp);
				}
				return true;
			}

			PushUsersToWorklist(mRoot);
			while (!worklist.IsEmpty)
			{
				let inst = worklist.PopBack();
				if (let load = AsLoadInst(inst))
				{
					if (load.IsVolatile)
						return false;
					mUsersToReplace.Add(load);
				}
				else if (var phi = inst as PHINode)
				{
					// TODO: Handle poison and null pointers for PHI and select.
					// If all incoming values are available, mark this PHI as
					// replacable and push it's users into the worklist.
					bool isReplaceable = AllOf(phi.IncomingValues, scope (v) => v is Instruction);
					if (isReplaceable && AllOf(phi.IncomingValues, scope (v) => IsAvailable((Instruction)v)))
					{
						mUsersToReplace.Add(phi);
						PushUsersToWorklist(phi);
						continue;
					}

					// Either an incoming value is not an instruction or not all
					// incoming values are available. If this PHI was already
					// visited prior to this iteration, return false.
					if (!isReplaceable || !valuesToRevisit.Add(phi))
						return false;

					// Push PHI back into the stack, followed by unavailable
					// incoming values.
					worklist.Add(phi);
					for (int idx = 0; idx < phi.NumIncoming; idx++)
					{
						if (!TryPushInstOperand((Instruction)phi.GetIncomingValue(idx)))
							return false;
					}
				}
				else if (var si = AsSelectInst(inst))
				{
					let trueInst = si.GetOperand(1) as Instruction;
					let falseInst = si.GetOperand(2) as Instruction;
					if ((trueInst == null) || (falseInst == null))
						return false;

					if (IsAvailable(trueInst) && IsAvailable(falseInst))
					{
						mUsersToReplace.Add(si);
						PushUsersToWorklist(si);
						continue;
					}

					// Push select back onto the stack, followed by unavailable true/false
					// value.
					worklist.Add(si);
					if (!TryPushInstOperand(trueInst) || !TryPushInstOperand(falseInst))
						return false;
				}
				else if (var gep = inst as GetElementPtrInst)
				{
					let ptrOp = gep.GetOperand(0) as Instruction;
					if (ptrOp == null)
						return false;
					if (IsAvailable(ptrOp))
					{
						mUsersToReplace.Add(gep);
						PushUsersToWorklist(gep);
						continue;
					}

					worklist.Add(gep);
					if (!TryPushInstOperand(ptrOp))
						return false;
				}
				else if (let mi = AsMemTransferInst(inst))
				{
					if (mi.IsVolatileMemIntrinsic)
						return false;
					mUsersToReplace.Add(inst);
				}
				else if (IsEqualOrValidAddrSpaceCast(inst, mFromAS))
				{
					mUsersToReplace.Add(inst);
					PushUsersToWorklist(inst);
				}
				else if (inst.IsLifetimeStartOrEnd)
					continue;
				else
				{
					// TODO: For arbitrary uses with address space mismatches, should we check
					// if we can introduce a valid addrspacecast?
					return false;
				}
			}

			return true;
		}

		public void ReplacePointer(Value v)
		{
			mWorkMap[mRoot] = v;
			let worklist = scope List<Instruction>();
			let postOrderWorklist = scope SetVector<Instruction>();
			let visited = scope HashSet<Instruction>();

			// Perform a postorder traversal of the users of Root.
			worklist.Add(mRoot);
			while (!worklist.IsEmpty)
			{
				let inst = worklist.Back;

				// If I has not been processed before, push each of its
				// replacable users into the worklist.
				if (visited.Add(inst))
				{
					for (let u in inst.Users)
					{
						let userInst = (Instruction)u;
						if (mUsersToReplace.Contains(userInst) && !visited.Contains(userInst))
							worklist.Add(userInst);
					}
					// Otherwise, users of I have already been pushed into
					// the PostOrderWorklist. Push I as well.
				}
				else
				{
					postOrderWorklist.Add(inst);
					worklist.PopBack();
				}
			}

			// Replace pointers in reverse-postorder.
			for (int i = postOrderWorklist.Count - 1; i >= 0; i--)
				Replace(postOrderWorklist[i]);
		}

		public void Replace(Instruction inst)
		{
			if (GetReplacement(inst) != null)
				return;

			if (let lt = AsLoadInst(inst))
			{
				let v = GetReplacement(lt.Pointer);
				let newI = MemoryInst.CreateLoad(lt.mType, v, "", lt.IsVolatile, lt.mAlign);
				newI.CopyAtomicity(lt);
				newI.TakeName(lt);
				Local.CopyMetadataForLoad(newI, lt);

				mIC.InsertNewInstWith(newI, lt);
				mIC.ReplaceInstUsesWith(lt, newI);
				// LT has actually been replaced by NewI. It is useless to insert LT into
				// the map. Instead, we insert NewI into the map to indicate this is the
				// replacement (new value).
				mWorkMap[newI] = newI;
			}
			else if (let phi = inst as PHINode)
			{
				// Create a new PHI by replacing any incoming value that is a user of the
				// root pointer and has a replacement.
				let v = mWorkMap.GetValueOrDefault(phi.GetIncomingValue(0));
				phi.mType = (v != null) ? v.mType : phi.GetIncomingValue(0).mType;
				for (int i = 0; i < phi.NumIncoming; i++)
				{
					let v = mWorkMap.GetValueOrDefault(phi.GetIncomingValue(i));
					phi.SetIncomingValue(i, (v != null) ? v : phi.GetIncomingValue(i));
				}
				mWorkMap[phi] = phi;
			}
			else if (let gep = inst as GetElementPtrInst)
			{
				let v = GetReplacement(gep.GetOperand(0));
				let indices = scope List<Value>()..AddRange(gep.Indices);
				let newI = GetElementPtrInst.Create(gep.GEPSourceType, v, indices);
				mIC.InsertNewInstWith(newI, gep);
				newI.TakeName(gep);
				newI.SetNoWrapFlags(gep.GEPFlags);
				mWorkMap[gep] = newI;
			}
			else if (let si = AsSelectInst(inst))
			{
				var trueValue = si.GetOperand(1);
				var falseValue = si.GetOperand(2);
				if (let replacement = GetReplacement(trueValue))
					trueValue = replacement;
				if (let replacement = GetReplacement(falseValue))
					falseValue = replacement;
				let newSI = Instruction.CreateSelect(si.GetOperand(0), trueValue, falseValue, si.Name, null, si);
				mIC.InsertNewInstWith(newSI, si);
				newSI.TakeName(si);
				mWorkMap[si] = newSI;
			}
			else if (let memCpy = AsMemTransferInst(inst))
			{
				var destV = memCpy.GetOperand(0);
				var srcV = memCpy.GetOperand(1);

				if (let destReplace = GetReplacement(destV))
					destV = destReplace;
				if (let srcReplace = GetReplacement(srcV))
					srcV = srcReplace;

				mIC.mBuilder.SetInsertPoint(memCpy);
				let newI = mIC.mBuilder.CreateMemTransferInst(memCpy.IntrinsicID, destV, memCpy.DestAlign, srcV, memCpy.SourceAlign,
					memCpy.GetOperand(2), memCpy.IsVolatileMemIntrinsic);
				let aamd = AAMDNodes(memCpy);
				if (!aamd.IsEmpty)
					aamd.ApplyTo(newI);

				mIC.EraseInstFromFunction(memCpy);
				mWorkMap[memCpy] = newI;
			}
			else if (let asc = AsAddrSpaceCastInst(inst))
			{
				let v = GetReplacement(asc.GetOperand(0));

				if (v.mType.AddressSpace != asc.mType.AddressSpace)
				{
					let newI = Instruction.CreateCast(.AddrSpaceCast, v, asc.mType, "");
					newI.TakeName(asc);
					mIC.InsertNewInstWith(newI, asc);
					mWorkMap[asc] = newI;
				}
				else
					mWorkMap[asc] = v;
			}
			else
				Runtime.FatalError("should never reach here");
		}
	}

	// Are we allowed to form a atomic load or store of this type?
	static bool IsSupportedAtomicType(IRType ty)
	{
		return (ty.IsInteger || ty.IsPointer) || ty.IsFloatingPoint;
	}

	/// Combine a store to a new type.
	///
	/// Returns the newly created store instruction.
	static MemoryInst CombineStoreToNewValue(InstCombiner ic, MemoryInst si, Value v)
	{
		let ptr = si.Pointer;
		let newStore = ic.mBuilder.CreateAlignedStore(v, ptr, si.mAlign, si.IsVolatile);
		newStore.SetAtomic(si.mOrdering, si.SyncScope);
		if (si.mMetadata == null)
			return newStore;
		for (let attachment in si.mMetadata)
		{
			// Note, essentially every kind of metadata should be preserved here! This
			// routine is supposed to clone a store instruction changing *only its
			// type*. The only metadata it makes sense to drop is metadata which is
			// invalidated when the pointer type changes. This should essentially
			// never be the case in LLVM, but we explicitly switch over only known
			// metadata to be conservatively correct. If you are adding metadata to
			// LLVM which pertains to stores, you almost certainly want to add it
			// here.
			switch ((MDKind)attachment.mKind)
			{
			case .Dbg, .DIAssignID, .TBAA, .Prof, .FPMath, .TBAAStruct, .AliasScope, .NoAlias, .NonTemporal, .MemParallelLoopAccess, .AccessGroup:
				// All of these directly apply.
				newStore.SetMetadata(attachment.mKind, attachment.mNode);
			case .InvariantLoad, .NonNull, .NoUndef, .Range, .Align, .Dereferenceable, .DereferenceableOrNull:
				break;
			// These don't apply for stores.
			default:
			}
		}

		return newStore;
	}

	/// Combine loads to match the type of their uses' value after looking
	/// through intervening bitcasts.
	///
	/// The core idea here is that if the result of a load is used in an operation,
	/// we should load the type most conducive to that operation. For example, when
	/// loading an integer and converting that immediately to a pointer, we should
	/// instead directly load a pointer.
	///
	/// However, this routine must never change the width of a load or the number of
	/// loads as that would introduce a semantic change. This combine is expected to
	/// be a semantic no-op which just allows loads to more closely model the types
	/// of their consuming operations.
	///
	/// Currently, we also refuse to change the precise type used for an atomic load
	/// or a volatile load. This is debatable, and might be reasonable to change
	/// later. However, it is risky in case some backend or other part of LLVM is
	/// relying on the exact type loaded to select appropriate atomic operations.
	static Instruction CombineLoadToOperationType(InstCombiner ic, MemoryInst load)
	{
		// FIXME: We could probably with some care handle both volatile and ordered
		// atomic loads here but it isn't clear that this is important.
		if (!load.IsUnordered)
			return null;

		if (!load.HasUses)
			return null;

		// swifterror values can't be bitcasted.
		if (load.Pointer.IsSwiftError)
			return null;

		// Fold away bit casts of the loaded value by loading the desired type.
		// Note that we should not do this for pointer<->integer casts,
		// because that would result in type punning.
		if (load.HasOneUse)
		{
			// Don't transform when the type is x86_amx, it makes the pass that lower
			// x86_amx type happy.
			let loadTy = load.mType;
			if (let bc = AsBitCastInst(load.UserBack))
			{
				if ((bc.mType.mKind == .X86AMX))
					return null;
			}

			if (let castUser = AsCastInst(load.UserBack))
			{
				let destTy = castUser.mType;
				if (castUser.IsNoopCast(ic.DataLayout) && (loadTy.IsPtrOrPtrVector == destTy.IsPtrOrPtrVector) &&
					(!load.IsAtomic || IsSupportedAtomicType(destTy)))
				{
					let newLoad = ic.CombineLoadToNewType(load, destTy);
					castUser.ReplaceAllUsesWith(newLoad);
					ic.EraseInstFromFunction(castUser);
					return load;
				}
			}
		}

		// FIXME: We should also canonicalize loads of vectors when their elements are
		// cast to other types.
		return null;
	}

	static Instruction UnpackLoadToAggregate(InstCombiner ic, MemoryInst li)
	{
		// FIXME: We could probably with some care handle both volatile and atomic
		// stores here but it isn't clear that this is important.
		if (!li.IsSimple)
			return null;

		let t = li.mType;
		if (!t.IsAggregate)
			return null;

		let name = li.Name;

		if (let st = t.AsStruct)
		{
			// If the struct only have one element, we unpack.
			int numElements = st.mContained.Count;
			if (numElements == 1)
			{
				let newLoad = ic.CombineLoadToNewType(li, st.GetTypeAtIndex(0), ".unpack");
				AAMDNodes(li).ApplyTo(newLoad);
				// Copy invariant metadata from parent load.
				newLoad.CopyMetadata(li, .InvariantLoad);
				return ic.ReplaceInstUsesWith(li, ic.mBuilder.CreateInsertValue(PoisonValue.Get(t), newLoad, 0, name));
			}

			// We don't want to break loads with padding here as we'd loose
			// the knowledge that padding exists for the rest of the pipeline.
			let dl = ic.DataLayout;
			let sl = dl.GetStructLayout(st);

			if (sl.mHasPadding)
				return null;

			let align = li.mAlign;
			let addr = li.Pointer;
			let idxType = dl.GetIndexType(addr.mType);

			Value v = PoisonValue.Get(t);
			for (int i = 0; i < numElements; i++)
			{
				let ptr = ic.mBuilder.CreateInBoundsPtrAdd(addr, ic.mBuilder.CreateTypeSize(idxType, sl.mOffsets[i], st.IsScalable), scope $"{name}.elt");
				let l = ic.mBuilder.CreateAlignedLoad(st.mContained[i], ptr, MathExtras.CommonAlignment(align, sl.mOffsets[i]), scope $"{name}.unpack");
				// Propagate AA metadata. It'll still be valid on the narrowed load.
				AAMDNodes(li).ApplyTo(l);
				// Copy invariant metadata from parent load.
				l.CopyMetadata(li, .InvariantLoad);
				v = ic.mBuilder.CreateInsertValue(v, l, i);
			}

			(v as Instruction)?.SetName(name);
			return ic.ReplaceInstUsesWith(li, v);
		}

		if (let at = t.AsArray)
		{
			let et = at.ElementType;
			uint64 numElements = (uint64)at.NumElements;
			if (numElements == 1)
			{
				let newLoad = ic.CombineLoadToNewType(li, et, ".unpack");
				AAMDNodes(li).ApplyTo(newLoad);
				return ic.ReplaceInstUsesWith(li, ic.mBuilder.CreateInsertValue(PoisonValue.Get(t), newLoad, 0, name));
			}

			// Bail out if the array is too large. Ideally we would like to optimize
			// arrays of arbitrary size but this has a terrible impact on compile time.
			// The threshold here is chosen arbitrarily, maybe needs a little bit of
			// tuning.
			if (numElements > ic.mMaxArraySizeForCombine)
				return null;

			let dl = ic.DataLayout;
			let eltSize = dl.TypeAllocSize(et);
			let align = li.mAlign;

			let addr = li.Pointer;
			let idxType = t.mContext.Int64Type;
			let zero = ConstantInt.Get(idxType, 0);

			Value v = PoisonValue.Get(t);
			uint64 offset = 0;
			for (uint64 i = 0; i < numElements; i++)
			{
				let indices = scope Value[](zero, ConstantInt.Get(idxType, (uint64)i));
				let ptr = ic.mBuilder.CreateInBoundsGEP(at, addr, indices, scope $"{name}.elt");
				let eltAlign = MathExtras.CommonAlignment(align, offset);
				let l = ic.mBuilder.CreateAlignedLoad(at.ElementType, ptr, eltAlign, scope $"{name}.unpack");
				AAMDNodes(li).ApplyTo(l);
				v = ic.mBuilder.CreateInsertValue(v, l, (int)i);
				offset += eltSize;
			}

			(v as Instruction)?.SetName(name);
			return ic.ReplaceInstUsesWith(li, v);
		}

		return null;
	}

	// If we can determine that all possible objects pointed to by the provided
	// pointer value are, not only dereferenceable, but also definitively less than
	// or equal to the provided maximum size, then return true. Otherwise, return
	// false (constant global values and allocas fall into this category).
	//
	// FIXME: This should probably live in ValueTracking (or similar).
	static bool IsObjectSizeLessThanOrEq(Value v, uint64 maxSize, DataLayout dl)
	{
		let visited = scope HashSet<Value>();
		let worklist = scope List<Value>()..AddRepeated(1, v);

		repeat
		{
			var p = worklist.PopBack();
			p = p.StripPointerCasts();

			if (!visited.Add(p))
				continue;

			if (let si = AsSelectInst(p))
			{
				worklist.Add(si.GetOperand(1));
				worklist.Add(si.GetOperand(2));
				continue;
			}

			if (let pn = p as PHINode)
			{
				worklist.AppendRange(pn.IncomingValues);
				continue;
			}

			if (let ga = AsGlobalAlias(p))
			{
				if (ga.IsInterposable)
					return false;
				worklist.Add(ga.Target);
				continue;
			}

			// If we know how big this object is, and it is less than MaxSize, continue
			// searching. Otherwise, return false.
			if (let ai = p as AllocaInst)
			{
				if (!ai.mAllocatedType.IsSized)
					return false;

				let cs = ai.GetOperand(0) as ConstantInt;
				if (cs == null)
					return false;

				let ts = dl.TypeAllocSize(ai.mAllocatedType);
				if (ts.IsScalable)
					return false;
				// Make sure that, even if the multiplication below would wrap as an
				// uint64_t, we still do the right thing.
				if ((cs.mValue.ZExt(128) * APInt(128, ts)).UGt(maxSize))
					return false;
				continue;
			}

			if (let gv = p as GlobalVariable)
			{
				if (!gv.HasDefinitiveInitializer || !gv.mIsConstant)
					return false;

				uint64 initSize = dl.TypeAllocSize(gv.mValueType);
				if (initSize > maxSize)
					return false;
				continue;
			}

			return false;
		}
		while (!worklist.IsEmpty);

		return true;
	}

	// If we're indexing into an object of a known size, and the outer index is
	// not a constant, but having any value but zero would lead to undefined
	// behavior, replace it with zero.
	//
	// For example, if we have:
	// @f.a = private unnamed_addr constant [1 x i32] [i32 12], align 4
	// ...
	// %arrayidx = getelementptr inbounds [1 x i32]* @f.a, i64 0, i64 %x
	// ... = load i32* %arrayidx, align 4
	// Then we know that we can replace %x in the GEP with i64 0.
	//
	// FIXME: We could fold any GEP index to zero that would cause UB if it were
	// not zero. Currently, we only handle the first such index. Also, we could
	// also search through non-zero constant indices if we kept track of the
	// offsets those indices implied.
	static bool CanReplaceGEPIdxWithZero(InstCombiner ic, GetElementPtrInst gepi, Instruction memI, ref int idx)
	{
		if (gepi.NumOperands < 2)
			return false;

		// Find the first non-zero index of a GEP. If all indices are zero, return
		// one past the last index.
		int FirstNZIdx(GetElementPtrInst gepi)
		{
			int i = 1;
			for (int ie = gepi.NumOperands; i != ie; i++)
			{
				let v = gepi.GetOperand(i);
				if (let ci = v as ConstantInt)
				{
					if (ci.mValue.IsZero)
						continue;
				}

				break;
			}

			return i;
		}

		// Skip through initial 'zero' indices, and find the corresponding pointer
		// type. See if the next index is not a constant.
		idx = FirstNZIdx(gepi);
		if (idx == gepi.NumOperands)
			return false;
		if (gepi.GetOperand(idx) is Constant)
			return false;

		let ops = scope List<Value>();
		for (int i = 1; i <= idx; i++)
			ops.Add(gepi.GetOperand(i));
		let sourceElementType = gepi.GEPSourceType;
		// Size information about scalable vectors is not available, so we cannot
		// deduce whether indexing at n is undefined behaviour or not. Bail out.
		if (sourceElementType.IsScalable)
			return false;

		let allocTy = GetElementPtrInst.GetIndexedType(sourceElementType, ops);
		if ((allocTy == null) || !allocTy.IsSized)
			return false;
		let dl = ic.DataLayout;
		uint64 tyAllocSize = dl.TypeAllocSize(allocTy);

		// If there are more indices after the one we might replace with a zero, make
		// sure they're all non-negative. If any of them are negative, the overall
		// address being computed might be before the base address determined by the
		// first non-zero index.
		bool IsAllNonNegative()
		{
			for (int i2 = idx + 1, int e = gepi.NumOperands; i2 != e; i2++)
			{
				let known = ic.ComputeKnownBits(gepi.GetOperand(i2), memI);
				if (known.IsNonNegative)
					continue;
				return false;
			}

			return true;
		}

		// FIXME: If the GEP is not inbounds, and there are extra indices after the
		// one we'll replace, those could cause the address computation to wrap
		// (rendering the IsAllNonNegative() check below insufficient). We can do
		// better, ignoring zero indices (and other indices we can prove small
		// enough not to wrap).
		if (((idx + 1) != gepi.NumOperands) && !gepi.IsInBounds)
			return false;

		// Note that isObjectSizeLessThanOrEq will return true only if the pointer is
		// also known to be dereferenceable.
		return IsObjectSizeLessThanOrEq(gepi.GetOperand(0), tyAllocSize, dl) && IsAllNonNegative();
	}

	// If we're indexing into an object with a variable index for the memory
	// access, but the object has only one element, we can assume that the index
	// will always be zero. If we replace the GEP, return it.
	static Instruction ReplaceGEPIdxWithZero(InstCombiner ic, Value ptr, Instruction memI)
	{
		if (let gepi = ptr as GetElementPtrInst)
		{
			int idx = 0;
			if (CanReplaceGEPIdxWithZero(ic, gepi, memI, ref idx))
			{
				let newGEPI = gepi.Clone();
				newGEPI.SetOperand(idx, ConstantInt.Get(gepi.GetOperand(idx).mType, 0));
				ic.InsertNewInstBefore(newGEPI, gepi);
				return newGEPI;
			}
		}

		return null;
	}

	static bool CanSimplifyNullStoreOrGEP(MemoryInst si)
	{
		if (IRFunction.IsNullPointerDefined(si.Func, si.Pointer.mType.AddressSpace))
			return false;

		var ptr = si.Pointer;
		if (let gepi = ptr as GetElementPtrInst)
			ptr = gepi.GetOperand(0);
		return (ptr is ConstantPointerNull) && !IRFunction.IsNullPointerDefined(si.Func, si.Pointer.mType.AddressSpace);
	}

	static bool CanSimplifyNullLoadOrGEP(MemoryInst li, Value op)
	{
		if (let gepi = op as GetElementPtrInst)
		{
			let gepi0 = gepi.GetOperand(0);
			if ((gepi0 is ConstantPointerNull) && !IRFunction.IsNullPointerDefined(li.Func, gepi.mType.AddressSpace))
				return true;
		}
		if ((op is UndefValue) || ((op is ConstantPointerNull) && !IRFunction.IsNullPointerDefined(li.Func, li.Pointer.mType.AddressSpace)))
			return true;
		return false;
	}

	/// Look for extractelement/insertvalue sequence that acts like a bitcast.
	///
	/// underlying value that was "cast", or nullptr otherwise.
	///
	/// For example, if we have:
	///
	///     %E0 = extractelement <2 x double> %U, i32 0
	///     %V0 = insertvalue [2 x double] undef, double %E0, 0
	///     %E1 = extractelement <2 x double> %U, i32 1
	///     %V1 = insertvalue [2 x double] %V0, double %E1, 1
	///
	/// and the layout of a <2 x double> is isomorphic to a [2 x double],
	/// then %V1 can be safely approximated by a conceptual "bitcast" of %U.
	/// Note that %U may contain non-undef values where %V1 has undef.
	static Value LikeBitCastFromVector(InstCombiner ic, Value v)
	{
		var v;
		Value u = null;
		while (true)
		{
			let iv = AsInsertValueInst(v);
			if (iv == null)
				break;
			let e = AsExtractElementInst(iv.GetOperand(1));
			if (e == null)
				return null;
			let w = e.GetOperand(0);
			if (u == null)
				u = w;
			else if (u != w)
				return null;
			let ci = e.GetOperand(1) as ConstantInt;
			if ((ci == null) || (iv.mIndices.Count != 1) || (ci.ZExtValue != ((uint64)(iv.mIndices[0]))))
				return null;
			v = iv.GetOperand(0);
		}
		if (!Match(v, m_Undef()) || (u == null))
			return null;

		let ut = u.mType;
		let vt = v.mType;
		// Check that types UT and VT are bitwise isomorphic.
		let dl = ic.DataLayout;
		if (dl.TypeStoreSizeInBits(ut) != dl.TypeStoreSizeInBits(vt))
			return null;
		if (let at = vt.AsArray)
		{
			if (at.NumElements != ut.NumElements)
				return null;
		}
		else
		{
			let st = vt;
			if (st.mContained.Count != ((int)ut.NumElements))
				return null;
			for (let eltT in st.mContained)
			{
				if (eltT != ut.ElementType)
					return null;
			}
		}
		return u;
	}

	/// Combine stores to match the type of value being stored.
	///
	/// The core idea here is that the memory does not have any intrinsic type and
	/// where we can we should match the type of a store to the type of value being
	/// stored.
	///
	/// However, this routine must never change the width of a store or the number of
	/// stores as that would introduce a semantic change. This combine is expected to
	/// be a semantic no-op which just allows stores to more closely model the types
	/// of their incoming values.
	///
	/// Currently, we also refuse to change the precise type used for an atomic or
	/// volatile store. This is debatable, and might be reasonable to change later.
	/// However, it is risky in case some backend or other part of LLVM is relying
	/// on the exact type stored to select appropriate atomic operations.
	///
	/// true if the store was successfully combined away. This indicates
	/// the caller must erase the store instruction. We have to let the caller erase
	/// the store instruction as otherwise there is no way to signal whether it was
	/// combined or not: IC.EraseInstFromFunction returns a null pointer.
	static bool CombineStoreToValueType(InstCombiner ic, MemoryInst si)
	{
		// FIXME: We could probably with some care handle both volatile and ordered
		// atomic stores here but it isn't clear that this is important.
		if (!si.IsUnordered)
			return false;

		// swifterror values can't be bitcasted.
		if (si.Pointer.IsSwiftError)
			return false;

		var v = si.GetOperand(0);

		// Fold away bit casts of the stored value by storing the original type.
		if (let bc = AsBitCastInst(v))
		{
			v = bc.GetOperand(0);
			// Don't transform when the type is x86_amx, it makes the pass that lower
			// x86_amx type happy.
			if ((v.mType.mKind == .X86AMX))
				return false;
			if (!si.IsAtomic || IsSupportedAtomicType(v.mType))
			{
				CombineStoreToNewValue(ic, si, v);
				return true;
			}
		}

		if (let u = LikeBitCastFromVector(ic, v))
		{
			if (!si.IsAtomic || IsSupportedAtomicType(u.mType))
			{
				CombineStoreToNewValue(ic, si, u);
				return true;
			}
		}

		// FIXME: We should also canonicalize stores of vectors when their elements
		// are cast to other types.
		return false;
	}

	static bool UnpackStoreToAggregate(InstCombiner ic, MemoryInst si)
	{
		// FIXME: We could probably with some care handle both volatile and atomic
		// stores here but it isn't clear that this is important.
		if (!si.IsSimple)
			return false;

		var v = si.GetOperand(0);
		let t = v.mType;

		if (!t.IsAggregate)
			return false;

		if (let st = t.AsStruct)
		{
			// If the struct only have one element, we unpack.
			int count = st.mContained.Count;
			if (count == 1)
			{
				v = ic.mBuilder.CreateExtractValue(v, 0);
				CombineStoreToNewValue(ic, si, v);
				return true;
			}

			// We don't want to break loads with padding here as we'd loose
			// the knowledge that padding exists for the rest of the pipeline.
			let dl = ic.DataLayout;
			let sl = dl.GetStructLayout(st);

			if (sl.mHasPadding)
				return false;

			let align = si.mAlign;

			let eltName = scope String(v.Name);
			eltName.Append(".elt");
			let addr = si.Pointer;
			let addrName = scope String(addr.Name);
			addrName.Append(".repack");

			let idxType = dl.GetIndexType(addr.mType);
			for (int i = 0; i < count; i++)
			{
				let ptr = ic.mBuilder.CreateInBoundsPtrAdd(addr, ic.mBuilder.CreateTypeSize(idxType, sl.mOffsets[i], st.IsScalable), addrName);
				let val = ic.mBuilder.CreateExtractValue(v, i, eltName);
				let eltAlign = MathExtras.CommonAlignment(align, sl.mOffsets[i]);
				let ns = ic.mBuilder.CreateAlignedStore(val, ptr, eltAlign);
				AAMDNodes(si).ApplyTo(ns);
			}

			return true;
		}

		if (let at = t.AsArray)
		{
			// If the array only have one element, we unpack.
			uint64 numElements = (uint64)at.NumElements;
			if (numElements == 1)
			{
				v = ic.mBuilder.CreateExtractValue(v, 0);
				CombineStoreToNewValue(ic, si, v);
				return true;
			}

			// Bail out if the array is too large. Ideally we would like to optimize
			// arrays of arbitrary size but this has a terrible impact on compile time.
			// The threshold here is chosen arbitrarily, maybe needs a little bit of
			// tuning.
			if (numElements > ic.mMaxArraySizeForCombine)
				return false;

			let dl = ic.DataLayout;
			let eltSize = dl.TypeAllocSize(at.ElementType);
			let align = si.mAlign;

			let eltName = scope String(v.Name);
			eltName.Append(".elt");
			let addr = si.Pointer;
			let addrName = scope String(addr.Name);
			addrName.Append(".repack");

			let idxType = t.mContext.Int64Type;
			let zero = ConstantInt.Get(idxType, 0);

			uint64 offset = 0;
			for (uint64 i = 0; i < numElements; i++)
			{
				let indices = scope Value[](zero, ConstantInt.Get(idxType, (uint64)i));
				let ptr = ic.mBuilder.CreateInBoundsGEP(at, addr, indices, addrName);
				let val = ic.mBuilder.CreateExtractValue(v, (int)i, eltName);
				let eltAlign = MathExtras.CommonAlignment(align, offset);
				let ns = ic.mBuilder.CreateAlignedStore(val, ptr, eltAlign);
				AAMDNodes(si).ApplyTo(ns);
				offset += eltSize;
			}

			return true;
		}

		return false;
	}

	/// equivalentAddressValues - Test if A and B will obviously have the same
	/// value. This includes recognizing that %t0 and %t1 will have the same
	/// value in code like this:
	///   %t0 = getelementptr \@a, 0, 3
	///   store i32 0, i32* %t0
	///   %t1 = getelementptr \@a, 0, 3
	///   %t2 = load i32* %t1
	///
	static bool EquivalentAddressValues(Value a, Value b)
	{
		// Test if the values are trivially equivalent.
		if (a == b)
			return true;

		// Test if the values come form identical arithmetic instructions.
		// This uses isIdenticalToWhenDefined instead of isIdenticalTo because
		// its only used to compare two uses within the same basic block, which
		// means that they'll always either have the same value or one of them
		// will have an undefined value.
		if (IsBinaryOperator(a) || IsCastInst(a) || (a is PHINode) || (a is GetElementPtrInst))
		{
			if (let bi = b as Instruction)
			{
				if (((Instruction)a).IsIdenticalToWhenDefined(bi))
					return true;
			}
		}

		// Otherwise they may not be equivalent.
		return false;
	}

	public Instruction VisitAllocaInst(AllocaInst ai)
	{
		if (let inst = SimplifyAllocaArraySize(this, ai, mTree))
			return inst;

		if (ai.mAllocatedType.IsSized)
		{
			// Move all alloca's of zero byte objects to the entry block and merge them
			// together.  Note that we only do this for alloca's, because malloc should
			// allocate and return a unique pointer, even for a zero byte allocation.
			if (mLayout.TypeAllocSize(ai.mAllocatedType) == 0)
			{
				// For a zero sized alloca there is no point in doing an array allocation.
				// This is helpful if the array size is a complicated expression not used
				// elsewhere.
				if (ai.IsArrayAllocation)
					return ReplaceOperand(ai, 0, ConstantInt.Get(ai.GetOperand(0).mType, 1));

				// Get the first instruction in the entry block.
				let entryBlock = ai.mParent.mFunc.mFirst;
				var firstInst = entryBlock.FirstNonPHI;
				if (firstInst != ai)
				{
					// If the entry block doesn't start with a zero-size alloca then move
					// this one to the start of the entry block.  There is no problem with
					// dominance as the array size was forced to a constant earlier already.
					let entryAI = firstInst as AllocaInst;
					if ((entryAI == null) || !entryAI.mAllocatedType.IsSized || (mLayout.TypeAllocSize(entryAI.mAllocatedType) != 0))
					{
						ai.MoveBefore(firstInst);
						return ai;
					}

					// Replace this zero-sized alloca with the one at the start of the entry
					// block after ensuring that the address will be aligned enough for both
					// types.
					let maxAlign = Math.Max(entryAI.mAlign, ai.mAlign);
					entryAI.mAlign = maxAlign;
					return ReplaceInstUsesWith(ai, entryAI);
				}
			}
		}

		// Check to see if this allocation is only modified by a memcpy/memmove from
		// a memory location whose alignment is equal to or exceeds that of the
		// allocation. If this is the case, we can change all users to use the
		// constant memory location instead.  This is commonly produced by the CFE by
		// constructs like "void foo() { int A[] = {1,2,3,4,5,6,7,8,9...}; }" if 'A'
		// is only subsequently read.
		let toDelete = scope List<Instruction>();
		if (let copy = IsOnlyCopiedFromConstantMemory(mAA, ai, toDelete))
		{
			let theSrc = copy.GetOperand(1).StripPointerCasts();
			let allocaAlign = ai.mAlign;
			let sourceAlign = Local.GetOrEnforceKnownAlignment(theSrc, allocaAlign, mLayout, ai, mAssumptions, mTree);
			if ((allocaAlign <= sourceAlign) && IsDereferenceableForAllocaSize(theSrc, ai, mLayout) && (!(theSrc is Instruction)))
			{
				// FIXME: Can we sink instructions without violating dominance when TheSrc
				// is an instruction instead of a constant or argument?
				int srcAddrSpace = theSrc.mType.AddressSpace;
				if (ai.mType.AddressSpace == srcAddrSpace)
				{
					for (let dead in toDelete)
						EraseInstFromFunction(dead);

					let newI = ReplaceInstUsesWith(ai, theSrc);
					EraseInstFromFunction(copy);
					return newI;
				}

				let ptrReplacer = scope PointerReplacer(this, ai, srcAddrSpace);
				if (ptrReplacer.CollectUsers())
				{
					for (let dead in toDelete)
						EraseInstFromFunction(dead);

					ptrReplacer.ReplacePointer(theSrc);
				}
			}
		}

		// At last, use the generic allocation site handler to aggressively remove
		// unused allocas.
		return VisitAllocSite(ai);
	}

	/// Helper to combine a load to a new type.
	///
	/// This just does the work of combining a load to a new type. It handles
	/// metadata, etc., and returns the new instruction. The NewTy should be the
	/// loaded *value* type. This will convert it to a pointer, cast the operand to
	/// that pointer type, load it, etc.
	///
	/// Note that this will create all of the instructions with whatever insert
	/// point the InstCombinerImpl currently is using.
	public MemoryInst CombineLoadToNewType(MemoryInst li, IRType newTy, StringView suffix = "")
	{
		let newLoad = mBuilder.CreateAlignedLoad(newTy, li.Pointer, li.mAlign, li.IsVolatile, scope $"{li.Name}{suffix}");
		newLoad.SetAtomic(li.mOrdering, li.SyncScope);
		Local.CopyMetadataForLoad(newLoad, li);
		return newLoad;
	}

	/// Simplify \p V given that it is known to be non-null.
	/// Returns the simplified value if possible, otherwise returns nullptr.
	/// If \p HasDereferenceable is true, the simplification will not perform
	/// same object checks.
	public Value SimplifyNonNullOperand(Value v, bool hasDereferenceable, int depth = 0)
	{
		if (let sel = AsSelectInst(v))
		{
			if (sel.GetOperand(1) is ConstantPointerNull)
				return sel.GetOperand(2);

			if (sel.GetOperand(2) is ConstantPointerNull)
				return sel.GetOperand(1);
		}

		if (!v.HasOneUse)
			return null;

		int recursionLimit = 3;
		if (depth == recursionLimit)
			return null;

		if (let gep = v as GetElementPtrInst)
		{
			if (hasDereferenceable || gep.IsInBounds)
			{
				if (let res = SimplifyNonNullOperand(gep.GetOperand(0), hasDereferenceable, depth + 1))
				{
					ReplaceOperand(gep, 0, res);
					AddToWorklist(gep);
					return null;
				}
			}
		}

		if (let phi = v as PHINode)
		{
			bool changed = false;
			for (var u in phi.IncomingUses)
			{
				// We set Depth to RecursionLimit to avoid expensive recursion.
				if (let res = SimplifyNonNullOperand(u.mValue, hasDereferenceable, recursionLimit))
				{
					ReplaceUse(u, res);
					changed = true;
				}
			}
			if (changed)
				AddToWorklist(phi);
			return null;
		}

		return null;
	}

	public Instruction VisitLoadInst(MemoryInst li)
	{
		let op = li.GetOperand(0);
		if (let res = InstructionSimplify.SimplifyLoadInst(li, op, mSQ.GetWithInstruction(li)))
			return ReplaceInstUsesWith(li, res);

		// Try to canonicalize the loaded type.
		if (let res = CombineLoadToOperationType(this, li))
			return res;

		// Replace GEP indices if possible.
		if (let newGEPI = ReplaceGEPIdxWithZero(this, op, li))
			return ReplaceOperand(li, 0, newGEPI);

		if (let res = UnpackLoadToAggregate(this, li))
			return res;

		// Do really simple store-to-load forwarding and load CSE, to catch cases
		// where there are several consecutive memory accesses to the same location,
		// separated by a few arithmetic operations.
		bool isLoadCSE = false;
		if (let availableVal = Loads.FindAvailableLoadedValue(li, scope .(mAA), ref isLoadCSE))
		{
			if (isLoadCSE)
				Local.CombineMetadataForCSE((MemoryInst)availableVal, li, false);

			return ReplaceInstUsesWith(li, mBuilder.CreateBitOrPointerCast(availableVal, li.mType, scope $"{li.Name}.cast"));
		}

		// None of the following transforms are legal for volatile/ordered atomic
		// loads.  Most of them do apply for unordered atomics.
		if (!li.IsUnordered)
			return null;

		// load(gep null, ...) -> unreachable
		// load null/undef -> unreachable
		// TODO: Consider a target hook for valid address spaces for this xforms.
		if (CanSimplifyNullLoadOrGEP(li, op))
		{
			CreateNonTerminatorUnreachable(li);
			return ReplaceInstUsesWith(li, PoisonValue.Get(li.mType));
		}

		if (op.HasOneUse)
		{
			// Change select and PHI nodes to select values instead of addresses: this
			// helps alias analysis out a lot, allows many others simplifications, and
			// exposes redundancy in the code.
			//
			// Note that we cannot do the transformation unless we know that the
			// introduced loads cannot trap!  Something like this is valid as long as
			// the condition is always false: load (select bool %C, int* null, int* %G),
			// but it would not be valid if we transformed it to load from null
			// unconditionally.
			//
			if (let si = AsSelectInst(op))
			{
				// load (select (Cond, &V1, &V2))  --> select(Cond, load &V1, load &V2).
				let alignment = li.mAlign;
				if (Loads.IsSafeToLoadUnconditionally(si.GetOperand(1), li.mType, alignment, mLayout, si) &&
					Loads.IsSafeToLoadUnconditionally(si.GetOperand(2), li.mType, alignment, mLayout, si))
				{
					let v1 = mBuilder.CreateLoad(li.mType, si.GetOperand(1), scope $"{si.GetOperand(1).Name}.val");
					let v2 = mBuilder.CreateLoad(li.mType, si.GetOperand(2), scope $"{si.GetOperand(2).Name}.val");
					v1.mAlign = alignment;
					v1.SetAtomic(li.mOrdering, li.SyncScope);
					v2.mAlign = alignment;
					v2.SetAtomic(li.mOrdering, li.SyncScope);
					// It is safe to copy any metadata that does not trigger UB. Copy any
					// poison-generating metadata.
					v1.CopyMetadata(li, .Range, .NonNull, .Align);
					v2.CopyMetadata(li, .Range, .NonNull, .Align);
					return Instruction.CreateSelect(si.GetOperand(0), v1, v2);
				}
			}
		}

		if (!IRFunction.IsNullPointerDefined(li.Func, li.Pointer.mType.AddressSpace))
		{
			if (let v = SimplifyNonNullOperand(op, true))
				return ReplaceOperand(li, 0, v);
		}

		return null;
	}

	public Instruction VisitStoreInst(MemoryInst si)
	{
		let val = si.GetOperand(0);
		let ptr = si.GetOperand(1);

		// Try to canonicalize the stored type.
		if (CombineStoreToValueType(this, si))
			return EraseInstFromFunction(si);

		// Try to canonicalize the stored type.
		if (UnpackStoreToAggregate(this, si))
			return EraseInstFromFunction(si);

		// Replace GEP indices if possible.
		if (let newGEPI = ReplaceGEPIdxWithZero(this, ptr, si))
			return ReplaceOperand(si, 1, newGEPI);

		// Don't hack volatile/ordered stores.
		// FIXME: Some bits are legal for ordered atomic stores; needs refactoring.
		if (!si.IsUnordered)
			return null;

		// If the RHS is an alloca with a single use, zapify the store, making the
		// alloca dead.
		if (ptr.HasOneUse)
		{
			if (ptr is AllocaInst)
				return EraseInstFromFunction(si);
			if (let gep = ptr as GetElementPtrInst)
			{
				if (gep.GetOperand(0) is AllocaInst)
				{
					if (gep.GetOperand(0).HasOneUse)
						return EraseInstFromFunction(si);
				}
			}
		}

		// If we have a store to a location which is known constant, we can conclude
		// that the store must be storing the constant value (else the memory
		// wouldn't be constant), and this must be a noop.
		if (!mAA.GetModRefInfoMask(.GetBeforeOrAfter(ptr)).IsMod)
			return EraseInstFromFunction(si);

		// Do really simple DSE, to catch cases where there are several consecutive
		// stores to the same location, separated by a few arithmetic operations. This
		// situation often occurs with bitfield accesses.
		Instruction bbi = si;
		for (int scanInsts = 6; (bbi != si.mParent.mFirst) && (scanInsts != 0); scanInsts--)
		{
			bbi = bbi.mPrev;
			// Don't count debug info directives, lest they affect codegen,
			// and we skip pointer-to-pointer bitcasts, which are NOPs.
			if (bbi.IsDebugOrPseudoInst)
			{
				scanInsts++;
				continue;
			}

			if (let prevSI = AsStoreInst(bbi))
			{
				// Prev store isn't volatile, and stores to the same location?
				if (prevSI.IsUnordered && EquivalentAddressValues(prevSI.GetOperand(1), si.GetOperand(1)) &&
					(prevSI.GetOperand(0).mType == si.GetOperand(0).mType))
				{
					// Manually add back the original store to the worklist now, so it will
					// be processed after the operands of the removed store, as this may
					// expose additional DSE opportunities.
					mWorklist.Push(si);
					EraseInstFromFunction(prevSI);
					return null;
				}
				break;
			}

			// If this is a load, we have to stop.  However, if the loaded value is from
			// the pointer we're loading and is producing the pointer we're storing,
			// then *this* store is dead (X = load P; store X -> P).
			if (let li = AsLoadInst(bbi))
			{
				if ((li == val) && EquivalentAddressValues(li.GetOperand(0), ptr))
					return EraseInstFromFunction(si);

				// Otherwise, this is a load from some other location.  Stores before it
				// may not be dead.
				break;
			}

			// Don't skip over loads, throws or things that can modify memory.
			if (bbi.MayWriteMemory || bbi.MayReadMemory || bbi.MayThrow)
				break;
		}

		// store X, null    -> turns into 'unreachable' in SimplifyCFG
		// store X, GEP(null, Y) -> turns into 'unreachable' in SimplifyCFG
		if (CanSimplifyNullStoreOrGEP(si))
		{
			if (!(val is PoisonValue))
				return ReplaceOperand(si, 0, PoisonValue.Get(val.mType));
			return null;
			// Do not modify these!
		}

		// This is a non-terminator unreachable marker. Don't remove it.
		if (ptr is UndefValue)
		{
			// Remove guaranteed-to-transfer instructions before the marker.
			RemoveInstructionsBeforeUnreachable(si);

			// Remove all instructions after the marker and handle dead blocks this
			// implies.
			let worklist = scope List<BasicBlock>();
			HandleUnreachableFrom(si.mNext, worklist);
			HandlePotentiallyDeadBlocks(worklist);
			return null;
		}

		// store undef, Ptr -> noop
		// FIXME: This is technically incorrect because it might overwrite a poison
		// value. Change to PoisonValue once #52930 is resolved.
		if (val is UndefValue)
			return EraseInstFromFunction(si);

		if (!IRFunction.IsNullPointerDefined(si.Func, si.Pointer.mType.AddressSpace))
		{
			if (let v = SimplifyNonNullOperand(ptr, true))
				return ReplaceOperand(si, 1, v);
		}

		return null;
	}

	/// Try to transform:
	///   if () { *P = v1; } else { *P = v2 }
	/// or:
	///   *P = v1; if () { *P = v2; }
	/// into a phi node with a store in the successor.
	public bool MergeStoreIntoSuccessor(MemoryInst si)
	{
		if (!si.IsUnordered)
			return false;

		// This code has not been audited for volatile/ordered case.
		// Check if the successor block has exactly 2 incoming edges.
		let storeBB = si.mParent;
		let destBB = storeBB.Terminator.GetSuccessor(0);
		let preds = destBB.GetPredecessors(.. scope .());
		if (preds.Count != 2)
			return false;

		// Capture the other block (the block that doesn't contain our store).
		let otherBB = (preds[0] == storeBB) ? preds[1] : preds[0];

		// Bail out if all of the relevant blocks aren't distinct. This can happen,
		// for example, if SI is in an infinite loop.
		if ((storeBB == destBB) || (otherBB == destBB))
			return false;

		// Verify that the other block ends in a branch and is not otherwise empty.
		var bbi = otherBB.Terminator;
		let otherBr = AsBranchInst(bbi);
		if ((otherBr == null) || (bbi == otherBB.mFirst))
			return false;

		bool OtherStoreIsMergeable(MemoryInst otherStore)
		{
			if ((otherStore == null) || (otherStore.Pointer != si.Pointer))
				return false;

			let sivTy = si.GetOperand(0).mType;
			let osvTy = otherStore.GetOperand(0).mType;
			return Instruction.IsBitOrNoopPointerCastable(osvTy, sivTy, mLayout) && si.HasSameSpecialState(otherStore);
		}

		// If the other block ends in an unconditional branch, check for the 'if then
		// else' case. There is an instruction before the branch.
		MemoryInst otherStore = null;
		if (otherBr.IsUnconditional)
		{
			bbi = bbi.mPrev;
			// Skip over debugging info and pseudo probes.
			while (bbi.IsDebugOrPseudoInst)
			{
				if (bbi == otherBB.mFirst)
					return false;
				bbi = bbi.mPrev;
			}
			// If this isn't a store, isn't a store to the same location, or is not the
			// right kind of store, bail out.
			otherStore = AsStoreInst(bbi);
			if (!OtherStoreIsMergeable(otherStore))
				return false;
		}
		else
		{
			// Otherwise, the other block ended with a conditional branch. If one of the
			// destinations is StoreBB, then we have the if/then case.
			if ((otherBr.GetSuccessor(0) != storeBB) && (otherBr.GetSuccessor(1) != storeBB))
				return false;

			// Okay, we know that OtherBr now goes to Dest and StoreBB, so this is an
			// if/then triangle. See if there is a store to the same ptr as SI that
			// lives in OtherBB.
			for (; ; bbi = bbi.mPrev)
			{
				// Check to see if we find the matching store.
				otherStore = AsStoreInst(bbi);
				if (OtherStoreIsMergeable(otherStore))
					break;

				// If we find something that may be using or overwriting the stored
				// value, or if we run out of instructions, we can't do the transform.
				if (bbi.MayReadMemory || bbi.MayThrow || bbi.MayWriteMemory || (bbi == otherBB.mFirst))
					return false;
			}

			// In order to eliminate the store in OtherBr, we have to make sure nothing
			// reads or overwrites the stored value in StoreBB.
			for (var inst = storeBB.mFirst; inst != si; inst = inst.mNext)
			{
				// FIXME: This should really be AA driven.
				if (inst.MayReadMemory || inst.MayThrow || inst.MayWriteMemory)
					return false;
			}
		}

		// Insert a PHI node now if we need it.
		var mergedVal = otherStore.GetOperand(0);
		// The debug locations of the original instructions might differ. Merge them.
		let mergedLoc = DebugInfo.GetMergedLocation(si.DebugLoc, otherStore.DebugLoc);
		if (mergedVal != si.GetOperand(0))
		{
			let pn = PHINode.Create(si.GetOperand(0).mType, "storemerge");
			pn.AddIncoming(si.GetOperand(0), si.mParent);
			mBuilder.SetInsertPoint(otherStore);
			pn.AddIncoming(mBuilder.CreateBitOrPointerCast(mergedVal, pn.mType), otherBB);
			mergedVal = InsertNewInstBefore(pn, destBB.Begin);
			pn.DebugLoc = mergedLoc;
		}

		// Advance to a place where it is safe to insert the new store and insert it.
		let newSI = MemoryInst.CreateStore(mergedVal, si.GetOperand(1), si.IsVolatile, si.mAlign);
		newSI.CopyAtomicity(si);
		InsertNewInstBefore(newSI, destBB.FirstInsertionPt);
		newSI.DebugLoc = mergedLoc;
		Local.MergeDIAssignID(newSI, si, otherStore);

		// If the two stores had AA tags, merge them.
		let aaTags = AAMDNodes(si);
		if (!aaTags.IsEmpty)
			aaTags.Merge(AAMDNodes(otherStore)).ApplyTo(newSI);

		// Nuke the old stores.
		EraseInstFromFunction(si);
		EraseInstFromFunction(otherStore);
		return true;
	}
}
