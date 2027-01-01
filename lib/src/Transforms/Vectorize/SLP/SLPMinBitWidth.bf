// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/Transforms/Vectorize/SLPVectorizer.cpp: the smallest bit widths that are enough for the values of a tree
using System;
using System.Collections;
using BeefLLVM.ADT;
using BeefLLVM.Analysis;
using BeefLLVM.IR;
using BeefLLVM.Passes;
using BeefLLVM.Support;
using BeefLLVM.Transforms.Utils;
using static BeefLLVM.IR.PatternMatch;
using static BeefLLVM.Transforms.Vectorize.SLPUtils;

namespace BeefLLVM.Transforms.Vectorize;

extension BoUpSLP
{
	bool IsSigned(Value value) => !(value is PoisonValue) && !ValueTracking.IsKnownNonNegative(value, .(mLayout));
	int SignBits(Value value) => ValueTracking.ComputeNumSignBits(value, mLayout, mAssumptions, null, mDominators);
	bool AreHighBitsZero(Value value, int width, int from) => ValueTracking.MaskedValueIsZero(value, .BitsSetFrom(width, from), .(mLayout));
	int ScalarWidth(Value value) => (int)mLayout.SizeInBits(value.mType.ScalarType);

	int DemandedWidth(Instruction inst)
	{
		let mask = mDemandedBits.GetDemandedBits(inst);
		return mask.Width - mask.CountLeadingZeros();
	}

	/// The vector element size in bits to use when vectorizing the expression tree ending at the value. If it is a store, the size is the width
	/// of the stored value. Otherwise, the size is the width of the largest loaded value reaching it.
	public int GetVectorElementSize(Value original)
	{
		var value = original;
		let boolType = mFunc.Context.GetInt(1);
		// If V is a store, just return the width of the stored value (or value truncated just before storing) without traversing the expression
		// tree. This is the common case.
		if (IsOpcode(value, .Store))
			return (.)mLayout.SizeInBits(((User)value).GetOperand(0).mType);
		if (IsOpcode(value, .InsertElement))
			return GetVectorElementSize(((User)value).GetOperand(1));
		if (mInstrElementSize.TryGetValue(value, let known))
			return known;
		// If V is not a store, we can traverse the expression tree to find loads that feed it. The type of the loaded value may indicate a more
		// suitable width than V's type. We want to base the vector element size on the width of memory operations where possible.
		let work = scope List<(Instruction inst, BasicBlock parent, int level)>();
		let visited = scope HashSet<Instruction>();
		if (let inst = value as Instruction)
		{
			work.Add((inst, inst.mParent, 0));
			visited.Add(inst);
		}
		// Traverse the expression tree in bottom-up order looking for loads. If we encounter an instruction we don't yet handle, we give up.
		int width = 0;
		Value firstNonBool = null;
		WorkLoop: while (!work.IsEmpty)
		{
			let (inst, parent, level) = work.PopBack();
			// We should only be looking at scalar instructions here. If the current instruction has a vector type, skip.
			let type = inst.mType;
			if (type.IsVector)
				continue;
			if ((type != boolType) && (firstNonBool == null))
				firstNonBool = inst;
			if (level > mOptions.mRecursionMaxDepth)
				continue;
			switch (inst.mOpcode)
			{
			// If the current instruction is a load, update MaxWidth to reflect the width of the loaded value.
			case .Load, .ExtractElement, .ExtractValue: width = Math.Max(width, (int)mLayout.SizeInBits(type));
			// Otherwise, we need to visit the operands of the instruction. We only handle the interesting cases from BuildTree here. If an
			// operand is an instruction we haven't yet visited and from the same basic block as the user or the use is a PHI node, we add it to
			// the worklist.
			case .PHI, .GetElementPtr, .ICmp, .FCmp, .Select, .FNeg:
				AddOperands();
			default:
				if (!inst.IsCast && !inst.IsBinaryOp)
					break WorkLoop;
				AddOperands();
			}

			void AddOperands()
			{
				for (let operand in inst.Operands)
				{
					if (let op = operand as Instruction)
					{
						if (visited.Add(op) && ((inst is PHINode) || (op.mParent == parent)))
						{
							work.Add((op, op.mParent, level + 1));
							continue;
						}
					}
					if ((firstNonBool == null) && (operand.mType != boolType))
						firstNonBool = operand;
				}
			}
		}
		// If we didn't encounter a memory access in the expression tree, or if we gave up for some reason, just return the width of V. Otherwise,
		// return the maximum width we found.
		if (width == 0)
		{
			if ((value.mType == boolType) && (firstNonBool != null))
				value = firstNonBool;
			width = (.)mLayout.SizeInBits(value.mType);
		}
		for (let inst in visited)
			mInstrElementSize[inst] = width;
		return width;
	}

	delegate bool WidthChecker(int bitWidth, int origBitWidth);

	/// Collects the nodes that can be computed in a narrower type.
	class Demoter
	{
		BoUpSLP mR;
		HashSet<int> mNodesToKeepBWs;
		List<int> mToDemote;
		HashSet<TreeEntry> mVisited = new .() ~ delete _;
		bool mIsProfitableToDemoteRoot;
		bool mIsTruncRoot;
		public bool mIsProfitableToDemote;
		/// Common to all of the nodes. Grows when a value needs more.
		public int mBitWidth;

		public this(BoUpSLP r, HashSet<int> nodesToKeepBWs, List<int> toDemote, bool isProfitableToDemoteRoot, bool isTruncRoot)
		{
			mR = r;
			mNodesToKeepBWs = nodesToKeepBWs;
			mToDemote = toDemote;
			mIsProfitableToDemoteRoot = isProfitableToDemoteRoot;
			mIsTruncRoot = isTruncRoot;
		}

		bool IsPotentiallyTruncated(Value value, int origBitWidth, bool isSignedNode)
		{
			if (value is PoisonValue)
				return true;
			if (mR.GetTreeEntries(value).Length > 1)
				return false;
			// For lat shuffle of sext/zext with many uses need to check the extra bit for unsigned values, otherwise may have incorrect casting
			// for reused scalars.
			if ((!isSignedNode || mR.IsSigned(value)) && (origBitWidth > mBitWidth) && mR.AreHighBitsZero(value, origBitWidth, mBitWidth))
				return true;
			int width1 = origBitWidth - mR.SignBits(value);
			if (isSignedNode)
				width1++;
			if (let inst = value as Instruction)
			{
				int width2 = Math.Max(1, mR.DemandedWidth(inst));
				while (!isSignedNode && (width2 < origBitWidth) && !mR.AreHighBitsZero(value, origBitWidth, width2 - 1))
					width2 *= 2;
				width1 = Math.Min(width1, width2);
			}
			mBitWidth = Math.Max(mBitWidth, width1);
			return (mBitWidth > 0) && (origBitWidth >= mBitWidth * 2);
		}

		bool FinalAnalysis(TreeEntry entry, int origBitWidth, bool isSignedNode, ref int maxDepthLevel)
		{
			if (!mIsProfitableToDemote)
				return false;
			for (let value in entry.mScalars)
			{
				if (!IsPotentiallyTruncated(value, origBitWidth, isSignedNode))
					return false;
			}
			if (!entry.IsGather)
				return true;
			// Demote gathers.
			if (entry.HasState)
			{
				let same = mR.GetSameValuesTreeEntry(entry.MainOp, entry.mScalars);
				if ((same != null) && Collect(same, ref maxDepthLevel))
				{
					mToDemote.Add(entry.mIdx);
					return true;
				}
			}
			// Check possible extractelement instructions bases and final vector length.
			let bases = scope HashSet<Value>();
			for (let value in entry.mScalars)
			{
				if (IsOpcode(value, .ExtractElement))
					bases.Add(((User)value).GetOperand(0));
			}
			let type = entry.mScalars[0].mType;
			let vf = entry.mScalars.Count;
			if ((bases.Count <= 2) ||
				(mR.GetNumberOfParts(GetWidenedType(type, vf)) >= mR.GetNumberOfParts(GetWidenedType(type.mContext.GetInt((.)mBitWidth), vf))))
				mToDemote.Add(entry.mIdx);
			return true;
		}

		bool AttemptCheckBitWidth(TreeEntry entry, int origBitWidth, bool isSignedNode, ref int maxDepthLevel, WidthChecker checker, out bool needToExit)
		{
			// Try all bitwidth < OrigBitWidth.
			needToExit = false;
			int bestFailBitWidth = 0;
			for (; mBitWidth < origBitWidth; mBitWidth *= 2)
			{
				if (checker(mBitWidth, origBitWidth))
					return true;
				if ((bestFailBitWidth == 0) && FinalAnalysis(entry, origBitWidth, isSignedNode, ref maxDepthLevel))
					bestFailBitWidth = mBitWidth;
			}
			if (bestFailBitWidth == 0)
			{
				mBitWidth = origBitWidth;
				return false;
			}
			maxDepthLevel = 1;
			mBitWidth = bestFailBitWidth;
			needToExit = true;
			return true;
		}

		bool TryProcessInstruction(TreeEntry entry, int origBitWidth, bool isSignedNode, ref int maxDepthLevel, Span<TreeEntry> operands = default,
			WidthChecker checker = null)
		{
			if (operands.IsEmpty)
			{
				if (!mIsTruncRoot)
					maxDepthLevel = 1;
				for (let value in entry.mScalars)
					IsPotentiallyTruncated(value, origBitWidth, isSignedNode);
			}
			else
			{
				// Several vectorized uses? Check if we can truncate it, otherwise - exit.
				for (let value in entry.mScalars)
				{
					if (!value.HasOneUse && !IsPotentiallyTruncated(value, origBitWidth, isSignedNode))
						return false;
				}
				bool needToExit = false;
				if ((checker != null) && !AttemptCheckBitWidth(entry, origBitWidth, isSignedNode, ref maxDepthLevel, checker, out needToExit))
					return false;
				if (needToExit)
					return true;
				let initLevel = maxDepthLevel;
				for (let operand in operands)
				{
					int level = initLevel;
					if (!Collect(operand, ref level))
					{
						if (!mIsProfitableToDemote)
							return false;
						needToExit = true;
						if (!FinalAnalysis(entry, origBitWidth, isSignedNode, ref maxDepthLevel))
							return false;
						continue;
					}
					maxDepthLevel = Math.Max(maxDepthLevel, level);
				}
				if (needToExit)
					return true;
			}
			maxDepthLevel++;
			// Record the entry that we can demote.
			mToDemote.Add(entry.mIdx);
			return mIsProfitableToDemote;
		}

		/// All of the users are insertelement instructions that are not vectorized.
		bool IsOnlyInserted(Value value)
		{
			for (let use in value.Uses)
			{
				if (!IsOpcode(use.mUser, .InsertElement) || mR.IsVectorized(use.mUser))
					return false;
			}
			return true;
		}

		bool AreUsersNarrow(TreeEntry entry, Value value)
		{
			for (let use in value.Uses)
			{
				let user = use.mUser;
				if (mR.IsVectorized(user) || ((entry.mIdx == 0) && (mR.mUserIgnoreList != null) && mR.mUserIgnoreList.Contains(user)))
					continue;
				if ((user is CmpInst) || !user.mType.IsSized || user.mType.IsScalableVector || ((int)mR.mLayout.SizeInBits(user.mType) > mBitWidth))
					return false;
			}
			return true;
		}

		bool IsShiftSmall(Instruction inst, int bitWidth)
		{
			let amount = ValueTracking.ComputeKnownBits(inst.GetOperand(1), mR.mLayout);
			return amount.MaxValue.LimitedValue() < (.)bitWidth;
		}

		/// The value fits as an operand of a signed minimum, maximum or absolute value.
		bool IsSignedOperandNarrow(Value value, int bitWidth, int origBitWidth)
		{
			let signBits = origBitWidth - bitWidth;
			let known = mR.SignBits(value);
			return (signBits <= known) &&
				(((signBits != known) && !ValueTracking.IsKnownNonNegative(value, .(mR.mLayout))) || mR.AreHighBitsZero(value, origBitWidth, bitWidth - 1));
		}

		/// Checks whether the value of a node that needs more than its operands can be computed in the width.
		bool IsNarrow(TreeEntry entry, Opcode opcode, IntrinsicID id, Value value, int bitWidth, int origBitWidth)
		{
			if (opcode == .Call)
			{
				let inst = (Instruction)value;
				if ((id == .Umin) || (id == .Umax))
					return mR.AreHighBitsZero(inst.GetOperand(0), origBitWidth, bitWidth) && mR.AreHighBitsZero(inst.GetOperand(1), origBitWidth, bitWidth);
				return IsSignedOperandNarrow(inst.GetOperand(0), bitWidth, origBitWidth) &&
					((id == .Abs) || IsSignedOperandNarrow(inst.GetOperand(1), bitWidth, origBitWidth));
			}
			if ((value is PoisonValue) && (opcode != .UDiv) && (opcode != .URem))
				return true;
			if (entry.IsCopyableElement(value) && (opcode != .AShr))
				return (opcode == .Shl) || mR.AreHighBitsZero(value, origBitWidth, bitWidth);
			let inst = value as Instruction;
			// Poison in a division, which upstream does not expect.
			if (inst == null)
				return false;
			switch (opcode)
			{
			// If we are truncating the result of this SHL, and if it's a shift of an inrange amount, we can always perform a SHL in a smaller type.
			case .Shl: return IsShiftSmall(inst, bitWidth);
			// If this is a truncate of a logical shr, we can truncate it to a smaller lshr iff we know that the bits we would otherwise be
			// shifting in are already zeros.
			case .LShr: return IsShiftSmall(inst, bitWidth) && mR.AreHighBitsZero(inst.GetOperand(0), origBitWidth, bitWidth);
			// If this is a truncate of an arithmetic shr, we can truncate it to a smaller ashr iff we know that all the bits from the sign bit of
			// the original type and the sign bit of the truncate type are similar.
			case .AShr: return IsShiftSmall(inst, bitWidth) && (origBitWidth - bitWidth < mR.SignBits(inst.GetOperand(0)));
			// UDiv and URem can be truncated if all the truncated bits are zero.
			default:
				return mR.AreHighBitsZero(inst.GetOperand(0), origBitWidth, bitWidth) && mR.AreHighBitsZero(inst.GetOperand(1), origBitWidth, bitWidth);
			}
		}

		/// Checks if it is possible and profitable to demote the node and its operands.
		public bool Collect(TreeEntry entry, ref int maxDepthLevel)
		{
			// We can always demote constants.
			if (All(entry.mScalars, => IsAnyConstant))
				return true;
			let origBitWidth = mR.ScalarWidth(entry.mScalars[0]);
			if (origBitWidth == mBitWidth)
			{
				maxDepthLevel = 1;
				return true;
			}
			// Check if the node was analyzed already and must keep its original bitwidth.
			if (mNodesToKeepBWs.Contains(entry.mIdx))
				return false;
			// If the value is not a vectorized instruction in the expression and not used by the insertelement instruction and not used in
			// multiple vector nodes, it cannot be demoted.
			bool isSignedNode = false;
			for (let value in entry.mScalars)
			{
				if (mR.IsSigned(value))
				{
					isSignedNode = true;
					break;
				}
			}
			bool isFinal = entry.IsGather || !mVisited.Add(entry);
			for (let value in entry.mScalars)
			{
				if (isFinal)
					break;
				isFinal = !(value is Constant) && IsOnlyInserted(value);
			}
			if (isFinal)
				return FinalAnalysis(entry, origBitWidth, isSignedNode, ref maxDepthLevel);
			for (let value in entry.mScalars)
			{
				if (!(value is Constant) && !AreUsersNarrow(entry, value) && !IsPotentiallyTruncated(value, origBitWidth, isSignedNode))
					return false;
			}
			let operands = scope List<TreeEntry>();
			if (entry.mState == .SplitVectorize)
			{
				operands.Add(mR.mTree[entry.mCombinedEntriesWithIndices[0].entry]);
				operands.Add(mR.mTree[entry.mCombinedEntriesWithIndices.Back.entry]);
				return TryProcessInstruction(entry, origBitWidth, isSignedNode, ref maxDepthLevel, operands);
			}
			// Combining these opcodes may lead to incorrect analysis, skip for now.
			if (entry.IsAltShuffle && (entry.AltOpcode.IsShift || entry.AltOpcode.IsIntDivRem))
				return FinalAnalysis(entry, origBitWidth, isSignedNode, ref maxDepthLevel);
			let opcode = entry.Opcode;
			switch (opcode)
			{
			// We can always demote truncations and extensions. Since truncations can seed additional demotion, we save the truncated value.
			case .Trunc:
				if (mIsProfitableToDemoteRoot)
					mIsProfitableToDemote = true;
				return TryProcessInstruction(entry, origBitWidth, isSignedNode, ref maxDepthLevel);
			case .ZExt, .SExt:
				let user = entry.mUserTreeIndex.mUserTE;
				if ((user != null) && user.HasOpcode(.BitCast) && user.MainOp.mType.ScalarType.IsFloatingPoint)
					return false;
				mIsProfitableToDemote = true;
				return TryProcessInstruction(entry, origBitWidth, isSignedNode, ref maxDepthLevel);
			// We can demote certain binary operations if we can demote both of their operands.
			case .Add, .Sub, .Mul, .And, .Or, .Xor:
				operands.Add(mR.GetOperandEntry(entry, 0));
				operands.Add(mR.GetOperandEntry(entry, 1));
				return TryProcessInstruction(entry, origBitWidth, isSignedNode, ref maxDepthLevel, operands);
			case .Freeze:
				operands.Add(mR.GetOperandEntry(entry, 0));
				return TryProcessInstruction(entry, origBitWidth, isSignedNode, ref maxDepthLevel, operands);
			case .Shl, .LShr, .AShr, .UDiv, .URem:
				operands.Add(mR.GetOperandEntry(entry, 0));
				operands.Add(mR.GetOperandEntry(entry, 1));
				return TryProcessInstruction(entry, origBitWidth, isSignedNode, ref maxDepthLevel, operands, scope (bits, origBits) => AreAllNarrow(entry, opcode, .None, bits, origBits));
			// We can demote selects if we can demote their true and false values.
			case .Select:
				operands.Add(mR.GetOperandEntry(entry, 1));
				operands.Add(mR.GetOperandEntry(entry, 2));
				return TryProcessInstruction(entry, origBitWidth, isSignedNode, ref maxDepthLevel, operands);
			// We can demote phis if we can demote all their incoming operands.
			case .PHI:
				for (int i < entry.NumOperands)
					operands.Add(mR.GetOperandEntry(entry, i));
				return TryProcessInstruction(entry, origBitWidth, isSignedNode, ref maxDepthLevel, operands);
			case .Call:
				let call = entry.MainOp as CallBase;
				if (call.IntrinsicID == .None)
					break;
				let id = VectorUtils.GetVectorIntrinsicIDForCall(call, mR.mLibrary);
				if ((id != .Abs) && (id != .Smin) && (id != .Smax) && (id != .Umin) && (id != .Umax))
					break;
				operands.Add(mR.GetOperandEntry(entry, 0));
				if (id != .Abs)
					operands.Add(mR.GetOperandEntry(entry, 1));
				// Choose the best bitwidth based on cost estimations.
				InstructionCost[1] bestCost = .(int64.MaxValue);
				int[1] bestBitWidth = .(mBitWidth);
				let vf = entry.mScalars.Count;
				AttemptCheckBitWidth(entry, origBitWidth, isSignedNode, ref maxDepthLevel, scope [&] (bits, origBits) =>
					{
						let minBits = BitCeil(bits);
						let types = scope List<IRType>();
						mR.BuildIntrinsicArgTypes(call, id, vf, minBits, types);
						let costs = mR.GetVectorCallCosts(call, GetWidenedType(call.Context.GetInt((.)minBits), vf), types);
						let cost = (costs.library < costs.intrinsic) ? costs.library : costs.intrinsic;
						if (cost < bestCost[0])
						{
							bestCost[0] = cost;
							bestBitWidth[0] = bits;
						}
						return false;
					}, ?);
				mBitWidth = bestBitWidth[0];
				return TryProcessInstruction(entry, origBitWidth, isSignedNode, ref maxDepthLevel, operands, scope (bits, origBits) => AreAllNarrow(entry, opcode, id, bits, origBits));
			// Otherwise, conservatively give up.
			default:
			}
			maxDepthLevel = 1;
			return FinalAnalysis(entry, origBitWidth, isSignedNode, ref maxDepthLevel);
		}

		bool AreAllNarrow(TreeEntry entry, Opcode opcode, IntrinsicID id, int bitWidth, int origWidth)
		{
			for (let value in entry.mScalars)
			{
				if (!IsNarrow(entry, opcode, id, value, bitWidth, origWidth))
					return false;
			}
			return true;
		}
	}

	static bool IsAnyConstant(Value value) => value is Constant;
	static bool IsIntToFP(Instruction inst) => (inst.mOpcode == .SIToFP) || (inst.mOpcode == .UIToFP);
	static bool KeepsWidth(Instruction inst) => (inst.IsCast && !IsIntToFP(inst)) || inst.IsBinaryOp || (inst.mOpcode == .Freeze) || (inst.mOpcode == .PHI) ||
		(inst.mOpcode == .Select);

	/// The users of a scalar below a truncation keep the scalar wide.
	bool HasWideUser(Value value, TreeEntry userEntry)
	{
		for (let use in value.Uses)
		{
			let user = use.mUser;
			let entries = GetTreeEntries(user);
			if (entries.IsEmpty || ContainsEntry(entries, userEntry))
				continue;
			let inst = user as Instruction;
			if ((inst == null) || !KeepsWidth(inst) || (userEntry.HasState && !KeepsWidth(userEntry.MainOp)))
				return true;
			let userSize = (int)mLayout.SizeInBits(userEntry.mScalars[0].mType);
			bool areAllWider = true;
			for (let entry in entries)
				areAllWider &= mMinBWs.TryGetValue(entry, let width) && (width.bits > userSize);
			if (areAllWider || ((int)mLayout.SizeInBits(user.mType) > userSize))
				return true;
		}
		return false;
	}

	/// The smallest width for the node, or 0. ToDemote gets the nodes that can have it.
	int ComputeMaxBitWidth(TreeEntry entry, bool isTopRoot, bool isProfitableToDemoteRoot, int limit, bool isTruncRoot, bool isSignedCmp, bool isStoreOrInsert,
		HashSet<int> nodesToKeepBWs, List<int> toDemote)
	{
		toDemote.Clear();
		let userEntry = entry.mUserTreeIndex.mUserTE;
		// Check if the root is trunc and the next node is gather/buildvector, then keep trunc in scalars, which is free in most cases.
		if (entry.IsGather && isTruncRoot && (userEntry != null) && !nodesToKeepBWs.Contains(entry.mIdx) && (entry.mIdx > (isStoreOrInsert ? 2 : 1)))
		{
			bool isFree = true;
			for (let value in entry.mScalars)
				isFree = isFree && (value.HasOneUse || (value is Constant) || (!value.HasNUsesOrMore(cUsesLimit) && !HasWideUser(value, userEntry)));
			if (isFree)
			{
				toDemote.Add(entry.mIdx);
				if (mMinBWs.TryGetValue(userEntry, let width))
					return width.bits;
				let bits = BitCeil((.)mLayout.SizeInBits(userEntry.mScalars[0].mType));
				return ((bits < 8) && (bits > 1)) ? 8 : bits;
			}
		}
		if (!entry.HasState)
			return 0;
		let vf = entry.VectorFactor;
		let scalarType = entry.mScalars[0].mType;
		let rootType = scalarType.ScalarType;
		if (!rootType.IsInteger)
			return 0;
		for (let value in entry.mScalars)
		{
			if (mAnalyzedMinBWVals.Contains(value))
				return 0;
		}
		let numParts = GetNumberOfParts(GetWidenedType(rootType, vf * GetNumElements(scalarType)));
		// The maximum bit width required to represent all the values that can be demoted without loss of precision. It would be safe to truncate
		// the roots of the expression to this width.
		int maxBitWidth = 1;
		// True if the roots can be zero-extended back to their original type, rather than sign-extended. We know that if the leading bits are not
		// demanded, we can safely zero-extend. Determine if the sign bit of all the roots is known to be zero. If not, this is false.
		bool isKnownPositive = !isSignedCmp;
		for (let value in entry.mScalars)
		{
			if (!isKnownPositive)
				break;
			isKnownPositive = (value is PoisonValue) || ValueTracking.ComputeKnownBits(value, mLayout).IsNonNegative;
		}
		if (!isKnownPositive && !isTopRoot && (userEntry != null) && userEntry.HasOpcode(.UIToFP))
			maxBitWidth = (.)Math.Min(mLayout.SizeInBits(userEntry.mScalars[0].mType), mLayout.SizeInBits(scalarType));
		// We first check if all the bits of the roots are demanded. If they're not, we can truncate the roots to this narrower type.
		for (let root in entry.mScalars)
		{
			if (root is PoisonValue)
				continue;
			int width = ScalarWidth(root) - SignBits(root);
			// If we can't prove that the sign bit is zero, we must add one to the maximum bit width to account for the unknown sign bit. This
			// preserves the existing sign bit so we can safely sign-extend the root back to the original type. Otherwise, if we know the sign bit
			// is zero, we will zero-extend the root instead.
			if (!isKnownPositive)
				width++;
			if (let inst = root as Instruction)
				width = Math.Min(width, DemandedWidth(inst));
			maxBitWidth = Math.Max(maxBitWidth, width);
		}
		if ((maxBitWidth < 8) && (maxBitWidth > 1))
			maxBitWidth = 8;
		// If the original type is large, but reduced type does not improve the reg use - ignore it.
		if ((numParts > 1) && (numParts == GetNumberOfParts(GetWidenedType(mFunc.Context.GetInt((.)BitCeil(maxBitWidth)), vf))))
			return 0;
		let opcode = entry.Opcode;
		let isExtension = (opcode == .SExt) || (opcode == .ZExt);
		// Conservatively determine if we can actually truncate the roots of the expression. Collect the values that can be demoted in ToDemote and
		// additional roots that require investigating in Roots.
		let demoter = scope Demoter(this, nodesToKeepBWs, toDemote, isProfitableToDemoteRoot, isTruncRoot);
		demoter.mBitWidth = maxBitWidth;
		demoter.mIsProfitableToDemote = (opcode == .Trunc) || isExtension || (numParts > 1);
		int maxDepthLevel = isTruncRoot ? limit : 1;
		if (!demoter.Collect(entry, ref maxDepthLevel))
			return 0;
		if ((maxDepthLevel <= limit) &&
			!(isExtension && (!isTopRoot || !(isStoreOrInsert || (mUserIgnoreList != null)) ||
				(mLayout.SizeInBits(rootType) / mLayout.SizeInBits(entry.MainOp.GetOperand(0).mType) > 2))))
			return 0;
		// Round MaxBitWidth up to the next power-of-two.
		return BitCeil(demoter.mBitWidth);
	}

	void ComputeReductionBitWidth()
	{
		let root = mTree[0];
		// Convert vector_reduce_add(ZExt(<n x i1>)) to ZExtOrTrunc(ctpop(bitcast <n x i1> to in)).
		bool isCount = (root.mState == .Vectorize) && (root.Opcode == .ZExt) && (root.MainOp.GetOperand(0).mType == mFunc.Context.GetInt(1));
		for (let value in mUserIgnoreList)
			isCount = isCount && ((value is PoisonValue) || (OpcodeOf(value) == .Add));
		if (isCount)
		{
			mReductionBitWidth = 1;
			return;
		}
		for (let value in mUserIgnoreList)
		{
			if (value is PoisonValue)
				continue;
			int width = ScalarWidth(value) - SignBits(value);
			if (IsSigned(value))
				width++;
			if (!HorizontalReduction.KindOf(value).IsIntMinMax)
				width = Math.Min(width, DemandedWidth((Instruction)value));
			mReductionBitWidth = Math.Max(width, mReductionBitWidth);
		}
		if ((mReductionBitWidth < 8) && (mReductionBitWidth > 1))
			mReductionBitWidth = 8;
		mReductionBitWidth = BitCeil(mReductionBitWidth);
	}

	bool IsTruncNode(int index) => (index < mTree.Count) && (mTree[index].mState == .Vectorize) && (mTree[index].Opcode == .Trunc);

	/// A comparison that depends on the signs of its operands.
	bool HasSignedCompare(TreeEntry entry)
	{
		for (let value in entry.mScalars)
		{
			let compare = value as CmpInst;
			if ((compare != null) && compare.mPredicate.IsInt &&
				(compare.mPredicate.IsSigned || !ValueTracking.IsKnownNonNegative(compare.GetOperand(0), .(mLayout)) ||
				!ValueTracking.IsKnownNonNegative(compare.GetOperand(1), .(mLayout))))
				return true;
		}
		return false;
	}

	/// Compute the minimum type sizes required to represent the entries in a vectorizable tree.
	public void ComputeMinimumValueSizes()
	{
		// We only attempt to truncate integer expressions.
		let root = mTree[0];
		let isStoreOrInsert = root.HasOpcode(.Store) || root.HasOpcode(.InsertElement);
		if ((isStoreOrInsert || (mUserIgnoreList != null)) && (mExtraBitWidthNodes.Count <= 1) &&
			(!mCastMaxMinBWSizes.HasValue || (mCastMaxMinBWSizes.Value.min == 0) || (mCastMaxMinBWSizes.Value.max / mCastMaxMinBWSizes.Value.min <= 2)))
			return;
		int nodeIdx = (isStoreOrInsert && !root.IsGather) ? 1 : 0;
		// Ensure the roots of the vectorizable tree don't form a cycle. The first value node for store/insertelement is sext/zext/trunc? Skip it,
		// resize to the final type.
		bool isTruncRoot = false;
		bool isProfitableToDemoteRoot = !isStoreOrInsert;
		let rootDemotes = scope List<int>();
		let nodesToKeepBWs = scope HashSet<int>();
		if ((nodeIdx != 0) && IsTruncNode(nodeIdx))
		{
			isTruncRoot = true;
			rootDemotes.Add(nodeIdx++);
			isProfitableToDemoteRoot = true;
		}
		// Analyzed the reduction already and not profitable - exit.
		if (mAnalyzedMinBWVals.Contains(mTree[nodeIdx].mScalars[0]))
			return;
		// If we can truncate the root, we must collect additional values that might be demoted as a result. That is, those seeded by truncations we
		// will modify.
		// Add reduction ops sizes, if any.
		if ((mUserIgnoreList != null) && root.mScalars[0].mType.IsInteger)
			ComputeReductionBitWidth();
		bool isTopRoot = nodeIdx == 0;
		while (IsTruncNode(nodeIdx))
		{
			rootDemotes.Add(nodeIdx++);
			isTruncRoot = true;
		}
		bool isSignedCmp = mUserIgnoreList != null;
		if (mUserIgnoreList != null)
		{
			for (let value in mUserIgnoreList)
				isSignedCmp = isSignedCmp && Match(value, m_CombineOr(m_SMin(m_Value(), m_Value()), m_SMax(m_Value(), m_Value())));
		}
		// The order is that of a DenseSet, from which the first one is taken each time.
		let extraNodes = scope List<int>();
		{
			let order = scope DenseUIntMap<int>();
			for (let index in mExtraBitWidthNodes)
				order.Set((.)index, index);
			order.GetValues(extraNodes);
		}
		mExtraBitWidthNodes.Clear();
		let toDemote = scope List<int>();
		while (nodeIdx < mTree.Count)
		{
			let treeRoot = mTree[nodeIdx].mScalars;
			let limit = (isTopRoot && (mReductionBitWidth == (int)mLayout.SizeInBits(root.mScalars[0].mType))) ? 3 : 2;
			let maxBitWidth = ComputeMaxBitWidth(mTree[nodeIdx], isTopRoot, isProfitableToDemoteRoot, limit, isTruncRoot, isSignedCmp, isStoreOrInsert,
				nodesToKeepBWs, toDemote);
			if ((mReductionBitWidth != 0) && (isTopRoot || !rootDemotes.IsEmpty))
			{
				if ((maxBitWidth != 0) && (mReductionBitWidth < maxBitWidth))
					mReductionBitWidth = BitCeil(maxBitWidth);
				else if (maxBitWidth == 0)
					mReductionBitWidth = 0;
			}
			for (let index in rootDemotes)
			{
				bool isNarrow = true;
				for (let value in mTree[index].mScalars)
				{
					let origBitWidth = ScalarWidth(value);
					isNarrow = isNarrow && (origBitWidth > maxBitWidth) && AreHighBitsZero(value, origBitWidth, maxBitWidth);
				}
				if (isNarrow)
					toDemote.Add(index);
			}
			rootDemotes.Clear();
			isTopRoot = false;
			isProfitableToDemoteRoot = true;
			if (extraNodes.IsEmpty)
				nodeIdx = mTree.Count;
			else
			{
				int newIdx;
				repeat
					newIdx = extraNodes.PopFront();
				while ((newIdx <= nodeIdx) && !extraNodes.IsEmpty);
				nodeIdx = newIdx;
				let edge = (nodeIdx < mTree.Count) ? mTree[nodeIdx].mUserTreeIndex : EdgeInfo();
				isTruncRoot = edge.IsValid && (edge.mEdgeIdx == 0) && edge.mUserTE.HasOpcode(.Trunc) && !edge.mUserTE.IsAltShuffle;
				isSignedCmp = edge.IsValid && edge.mUserTE.HasOpcode(.ICmp) && HasSignedCompare(edge.mUserTE);
			}
			// If the maximum bit width we compute is less than the width of the roots' type, we can proceed with the narrowing. Otherwise, do
			// nothing.
			if ((maxBitWidth == 0) || (maxBitWidth >= treeRoot[0].mType.ScalarType.BitWidth))
			{
				if (mUserIgnoreList != null)
				{
					for (let value in treeRoot)
						mAnalyzedMinBWVals.Add(value);
				}
				for (let index in toDemote)
					nodesToKeepBWs.Add(index);
				continue;
			}
			// Finally, map the values we can demote to the maximum bit with we computed.
			for (let index in toDemote)
			{
				let entry = mTree[index];
				if (mMinBWs.ContainsKey(entry))
					continue;
				bool isSigned = false;
				for (let value in entry.mScalars)
					isSigned = isSigned || IsSigned(value);
				mMinBWs[entry] = (maxBitWidth, isSigned);
			}
		}
	}
}
