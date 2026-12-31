// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/Target/X86/X86ISelLowering.cpp (chains of shuffles)
using System;
using System.Collections;
using BeefLLVM.ADT;
using BeefLLVM.Analysis;
using BeefLLVM.CodeGen;
using BeefLLVM.IR;
using BeefLLVM.MC;
using BeefLLVM.Support;

namespace BeefLLVM.Target;

extension X86TargetLowering
{
	const int cMaxShuffleCombineDepth = 8;

	static SDValue CombineX86ShuffleChainWithExtract(Span<SDValue> inputs, int32 rootOpcode, MVT rootVT, Span<int32> baseMask, int depth,
		Span<SDNode> srcNodes, bool allowVariableCrossLaneMask, bool allowVariablePerLaneMask, bool isMaskedShuffle, SelectionDAG dag, SDLoc loc,
		X86Subtarget subtarget)
	{
		var depth;
		let numMaskElts = baseMask.Count;
		let numInputs = inputs.Count;
		if (numInputs == 0)
			return default;
		int rootSizeInBits = rootVT.Bits;
		int rootEltSizeInBits = rootSizeInBits / numMaskElts;
		// Peek through subvectors to find widest legal vector.
		// TODO: Handle ISD::TRUNCATE
		var wideSizeInBits = rootSizeInBits;
		for (var input in inputs)
		{
			input = SDPattern.PeekThroughBitcasts(input);
			while (true)
			{
				if (input.Opcode == ISD.EXTRACT_SUBVECTOR)
				{
					input = SDPattern.PeekThroughBitcasts(input[0]);
					continue;
				}
				if ((input.Opcode == ISD.INSERT_SUBVECTOR) && input[0].IsUndef && SDPattern.IsNullConstant(input[2]))
				{
					input = SDPattern.PeekThroughBitcasts(input[1]);
					continue;
				}
				break;
			}
			if (dag.mTLI.IsTypeLegal(input.Type) && (wideSizeInBits < input.Bits))
				wideSizeInBits = input.Bits;
		}
		// Bail if we fail to find a source larger than the existing root.
		if ((wideSizeInBits <= rootSizeInBits) || ((wideSizeInBits % rootSizeInBits) != 0))
			return default;
		// Create new mask for larger type.
		let wideMask = scope List<int32>();
		GrowShuffleMask(baseMask, wideMask, rootSizeInBits, wideSizeInBits);
		// Attempt to peek through inputs and adjust mask when we extract from an
		// upper subvector.
		int adjustedMasks = 0;
		let wideInputs = scope List<SDValue>(inputs);
		for (int i = 0; i != numInputs; ++i)
		{
			var input = ref wideInputs[i];
			input = SDPattern.PeekThroughBitcasts(input);
			while (true)
			{
				if ((input.Opcode == ISD.EXTRACT_SUBVECTOR) && (input[0].Bits <= wideSizeInBits))
				{
					var idx = input.GetConstantOperand(1);
					if (idx != 0)
					{
						++adjustedMasks;
						int inputEltSizeInBits = input.ScalarBits;
						idx = (idx * (uint64)inputEltSizeInBits) / (uint64)rootEltSizeInBits;
						int lo = i * wideMask.Count;
						int hi = (i + 1) * wideMask.Count;
						for (var m in ref wideMask)
						{
							if ((lo <= m) && (m < hi))
								m += (int32)idx;
						}
					}
					input = SDPattern.PeekThroughBitcasts(input[0]);
					continue;
				}
				// TODO: Handle insertions into upper subvectors.
				if ((input.Opcode == ISD.INSERT_SUBVECTOR) && input[0].IsUndef && SDPattern.IsNullConstant(input[2]))
				{
					input = SDPattern.PeekThroughBitcasts(input[1]);
					continue;
				}
				break;
			}
		}
		// Remove unused/repeated shuffle source ops.
		ResolveTargetShuffleInputsAndMask(wideInputs, wideMask);
		// Bail if we're always extracting from the lowest subvectors,
		// combineX86ShuffleChain should match this for the current width, or the
		// shuffle still references too many inputs.
		if ((adjustedMasks == 0) || (wideInputs.Count > 2))
			return default;
		// Minor canonicalization of the accumulated shuffle mask to make it easier
		// to match below. All this does is detect masks with sequential pairs of
		// elements, and shrink them to the half-width mask. It does this in a loop
		// so it will reduce the size of the mask to the minimal width mask which
		// performs an equivalent shuffle.
		while (wideMask.Count > 1)
		{
			let widenedMask = scope List<int32>();
			if (!CanWidenShuffleElements(wideMask, widenedMask))
				break;
			wideMask..Clear().AddRange(widenedMask);
		}
		// Canonicalization of binary shuffle masks to improve pattern matching by
		// commuting the inputs.
		if ((wideInputs.Count == 2) && CanonicalizeShuffleMaskWithCommute(wideMask))
		{
			ShuffleVectorSDNode.CommuteMask(wideMask);
			Swap!(ref wideInputs[0], ref wideInputs[1]);
		}
		// Increase depth for every upper subvector we've peeked through.
		depth += adjustedMasks;
		// Attempt to combine wider chain.
		// TODO: Can we use a better Root?
		let wideRoot = (wideInputs.Front.Bits > wideInputs.Back.Bits) ? wideInputs.Front : wideInputs.Back;
		var wideShuffle = CombineX86ShuffleChain(wideInputs, rootOpcode, wideRoot.SimpleType, wideMask, depth, srcNodes, allowVariableCrossLaneMask,
			allowVariablePerLaneMask, isMaskedShuffle, dag, wideRoot, subtarget);
		if (wideShuffle.IsValid)
		{
			wideShuffle = ExtractSubVector(wideShuffle, 0, dag, loc, rootSizeInBits);
			return dag.GetBitcast(rootVT, wideShuffle);
		}
		return default;
	}

	/// Attempt to constant fold all of the constant source ops.
	/// Returns true if the entire shuffle is folded to a constant.
	/// TODO: Extend this to merge multiple constant Ops and update the mask.
	static SDValue CombineX86ShufflesConstants(MVT type, Span<SDValue> ops, Span<int32> mask, Span<SDNode> srcNodes, SelectionDAG dag, SDLoc loc,
		X86Subtarget subtarget)
	{
		var ops;
		var srcNodes;
		int sizeInBits = type.Bits;
		let numMaskElts = mask.Count;
		int maskSizeInBits = sizeInBits / numMaskElts;
		let numOps = ops.Count;
		// Extract constant bits from each source op.
		let undefEltsOps = scope List<APInt>()..Resize(numOps);
		let rawBitsOps = scope List<List<APInt>>(numOps);
		for (int i < numOps)
			rawBitsOps.Add(scope:: .());
		for (int i = 0; i != numOps; ++i)
		{
			if (!GetTargetConstantBitsFromNode(ops[i], maskSizeInBits, ref undefEltsOps[i], rawBitsOps[i], true, true))
				return default;
		}
		// If we're optimizing for size, only fold if at least one of the constants is
		// only used once or the combined shuffle has included a variable mask
		// shuffle, this is to avoid constant pool bloat.
		let isOptimizingSize = dag.ShouldOptForSize;
		let hasVariableMask = AnyOf(srcNodes, scope (n) => IsTargetShuffleVariableMask(n.mOpcode));
		if (isOptimizingSize && !hasVariableMask && NoneOf(ops, scope (srcOp) => srcOp.mNode.HasOneUse))
			return default;
		// Shuffle the constant bits according to the mask.
		var undefElts = APInt(numMaskElts, 0);
		var zeroElts = APInt(numMaskElts, 0);
		var constantElts = APInt(numMaskElts, 0);
		let constantBitData = scope List<APInt>()..Resize(numMaskElts, APInt.Zero(maskSizeInBits));
		for (int i = 0; i != numMaskElts; ++i)
		{
			let m = mask[i];
			if (m == cSentinelUndef)
			{
				undefElts.SetBit(i);
				continue;
			}
			else if (m == cSentinelZero)
			{
				zeroElts.SetBit(i);
				continue;
			}
			int srcOpIdx = m / numMaskElts;
			int srcMaskIdx = m % numMaskElts;
			let srcUndefElts = undefEltsOps[srcOpIdx];
			if (srcUndefElts[srcMaskIdx])
			{
				undefElts.SetBit(i);
				continue;
			}
			let srcEltBits = rawBitsOps[srcOpIdx];
			let bits = srcEltBits[srcMaskIdx];
			if (bits.IsZero)
			{
				zeroElts.SetBit(i);
				continue;
			}
			constantElts.SetBit(i);
			constantBitData[i] = bits;
		}
		// Attempt to create a zero vector.
		if ((undefElts | zeroElts).IsAllOnes)
			return GetZeroVector(type, subtarget, dag, loc);
		// Create the constant data.
		MVT maskSVT = default;
		if (type.IsFloatingPoint && ((maskSizeInBits == 32) || (maskSizeInBits == 64)))
			maskSVT = MVT.FloatingPoint(maskSizeInBits);
		else
			maskSVT = MVT.Integer(maskSizeInBits);
		let maskVT = MVT.Vector(maskSVT, numMaskElts);
		if (!dag.mTLI.IsTypeLegal(maskVT))
			return default;
		let cstOp = GetConstVector(constantBitData, undefElts, maskVT, dag, loc);
		return dag.GetBitcast(type, cstOp);
	}

	/// namespace X86
	/// namespace llvm
	/// Fully generic combining of x86 shuffle instructions.
	/// This should be the last combine run over the x86 shuffle instructions. Once
	/// they have been fully optimized, this will recursively consider all chains
	/// of single-use shuffle instructions, build a generic model of the cumulative
	/// shuffle operation, and check for simpler instructions which implement this
	/// operation. We use this primarily for two purposes:
	/// 1) Collapse generic shuffles to specialized single instructions when
	///    equivalent. In most cases, this is just an encoding size win, but
	///    sometimes we will collapse multiple generic shuffles into a single
	///    special-purpose shuffle.
	/// 2) Look for sequences of shuffle instructions with 3 or more total
	///    instructions, and replace them with the slightly more expensive SSSE3
	///    PSHUFB instruction if available. We do this as the last combining step
	///    to ensure we avoid using PSHUFB if we can implement the shuffle with
	///    a suitable short sequence of other instructions. The PSHUFB will either
	///    use a register or have to read from memory and so is slightly (but only
	///    slightly) more expensive than the other shuffle instructions.
	/// Because this is inherently a quadratic operation (for each shuffle in
	/// a chain, we recurse up the chain), the depth is limited to 8 instructions.
	/// This should never be an issue in practice as the shuffle lowering doesn't
	/// produce sequences of more than 8 instructions.
	/// FIXME: We will currently miss some cases where the redundant shuffling
	/// would simplify under the threshold for PSHUFB formation because of
	/// combine-ordering. To fix this, we should do the redundant instruction
	/// combining in this recursive walk.
	static SDValue CombineX86ShufflesRecursively(Span<SDValue> srcOps, int srcOpIndex, int32 rootOpc, MVT rootVT, Span<int32> rootMask, Span<SDNode> srcNodes,
		int depth, int maxDepth, bool allowVariableCrossLaneMask, bool allowVariablePerLaneMask, bool isMaskedShuffle, SelectionDAG dag, SDLoc loc,
		X86Subtarget subtarget)
	{
		int rootSizeInBits = rootVT.Bits;
		let tli = dag.mTLI;
		// Bound the depth of our recursive combine because this is ultimately
		// quadratic in nature.
		if (depth >= maxDepth)
			return default;
		// Directly rip through bitcasts to find the underlying operand.
		var op = srcOps[srcOpIndex];
		op = SDPattern.PeekThroughOneUseBitcasts(op);
		let type = op.Type;
		if (!type.IsVector || !type.IsSimple)
			return default;
		// Bail if we hit a non-simple non-vector.
		// FIXME: Just bail on f16 for now.
		if (type.Scalar == MVT.f16)
			return default;
		// Create a demanded elts mask from the referenced elements of Op.
		var opDemandedElts = APInt.Zero(rootMask.Count);
		for (let m in rootMask)
		{
			int baseIdx = rootMask.Count * srcOpIndex;
			if (IsInRange(m, baseIdx, baseIdx + rootMask.Count))
				opDemandedElts.SetBit(m - baseIdx);
		}
		if (rootSizeInBits != type.Bits)
		{
			// Op is smaller than Root - extract the demanded elts for the subvector.
			int scale = rootSizeInBits / type.Bits;
			int numOpMaskElts = rootMask.Count / scale;
			opDemandedElts = opDemandedElts.Extract(numOpMaskElts, 0);
		}
		opDemandedElts = APInt.ScaleBitMask(opDemandedElts, type.Count);
		// Extract target shuffle mask and resolve sentinels and inputs.
		let opMask = scope List<int32>();
		let opInputs = scope List<SDValue>();
		APInt opUndef = default;
		APInt opZero = default;
		if (GetTargetShuffleInputs(op, opDemandedElts, opInputs, opMask, ref opUndef, ref opZero, dag, depth, false))
		{
			// Shuffle inputs must not be larger than the shuffle result.
			// TODO: Relax this for single input faux shuffles (e.g. trunc).
			if (AnyOf(opInputs, scope (opInput) => opInput.Bits > type.Bits))
				return default;
		}
		else if ((op.Opcode == ISD.EXTRACT_SUBVECTOR) && ((rootSizeInBits % op[0].Bits) == 0) && !SDPattern.IsNullConstant(op[1]))
		{
			let srcVec = op[0];
			int extractIdx = (int)op.GetConstantOperand(1);
			let numElts = type.Count;
			opInputs..Clear().Add((srcVec));
			opMask..Clear().Resize(numElts, cSentinelUndef);
			Iota(opMask, 0, opMask.Count, extractIdx);
			opZero = opUndef = APInt.Zero(numElts);
		}
		else
			return default;
		// If the shuffle result was smaller than the root, we need to adjust the
		// mask indices and pad the mask with undefs.
		if (rootSizeInBits > type.Bits)
		{
			int numSubVecs = rootSizeInBits / type.Bits;
			let opMaskSize = opMask.Count;
			if (opInputs.Count > 1)
			{
				int paddedMaskSize = numSubVecs * opMaskSize;
				for (var m in ref opMask)
				{
					if (m < 0)
						continue;
					int eltIdx = m % opMaskSize;
					int opIdx = m / opMaskSize;
					m = (int32)((paddedMaskSize * opIdx) + eltIdx);
				}
			}
			opZero = opZero.ZExt(numSubVecs * opMaskSize);
			opUndef = opUndef.ZExt(numSubVecs * opMaskSize);
			opMask.Resize(opMask.Count + ((numSubVecs - 1) * opMaskSize), (.)(cSentinelUndef));
		}
		let mask = scope List<int32>();
		let ops = scope List<SDValue>();
		// We don't need to merge masks if the root is empty.
		let emptyRoot = (depth == 0) && (rootMask.Count == 1);
		if (emptyRoot)
		{
			// Only resolve zeros if it will remove an input, otherwise we might end
			// up in an infinite loop.
			var resolveKnownZeros = true;
			if (!opZero.IsZero)
			{
				var usedInputs = APInt.Zero(opInputs.Count);
				let e = opMask.Count;
				for (int i = 0; i != e; ++i)
				{
					let m = opMask[i];
					if (opUndef[i] || opZero[i] || IsUndefOrZero(m))
						continue;
					usedInputs.SetBit(m / opMask.Count);
					if (usedInputs.IsAllOnes)
					{
						resolveKnownZeros = false;
						break;
					}
				}
			}
			ResolveTargetShuffleFromZeroables(opMask, opUndef, opZero, resolveKnownZeros);
			mask..Clear().AddRange(opMask);
			ops.AddRange(opInputs);
		}
		else
		{
			ResolveTargetShuffleFromZeroables(opMask, opUndef, opZero);
			// Add the inputs to the Ops list, avoiding duplicates.
			ops.AddRange(srcOps);
			int AddOp(SDValue input, int insertionPoint)
			{
				// Attempt to find an existing match.
				let inputBC = SDPattern.PeekThroughBitcasts(input);
				let e = ops.Count;
				for (int i = 0; i < e; ++i)
				{
					if (inputBC == SDPattern.PeekThroughBitcasts(ops[i]))
						return i;
				}
				// Match failed - should we replace an existing Op?
				if (insertionPoint >= 0)
				{
					ops[insertionPoint] = input;
					return insertionPoint;
				}
				// Add to the end of the Ops list.
				ops.Add(input);
				return ops.Count - 1;
			}
			let opInputIdx = scope List<int32>();
			for (let opInput in opInputs)
				opInputIdx.Add((int32)(AddOp(opInput, opInputIdx.IsEmpty ? srcOpIndex : -1)));
			// This function can be performance-critical, so we rely on the power-of-2
			// knowledge that we have about the mask sizes to replace div/rem ops with
			// bit-masks and shifts.
			let rootMaskSizeLog2 = MathExtras.CountTrailingZeros((uint64)rootMask.Count);
			let opMaskSizeLog2 = MathExtras.CountTrailingZeros((uint64)opMask.Count);
			let maskWidth = Math.Max(opMask.Count, rootMask.Count);
			let rootRatio = Math.Max(1, opMask.Count >> rootMaskSizeLog2);
			let opRatio = Math.Max(1, rootMask.Count >> opMaskSizeLog2);
			let rootRatioLog2 = MathExtras.CountTrailingZeros((uint64)rootRatio);
			let opRatioLog2 = MathExtras.CountTrailingZeros((uint64)opRatio);
			mask.Resize(maskWidth, cSentinelUndef);
			// Merge this shuffle operation's mask into our accumulated mask. Note that
			// this shuffle's mask will be the first applied to the input, followed by
			// the root mask to get us all the way to the root value arrangement. The
			// reason for this order is that we are recursing up the operation chain.
			for (int i = 0; i < maskWidth; ++i)
			{
				int rootIdx = i >> rootRatioLog2;
				if (rootMask[rootIdx] < 0)
				{
					// This is a zero or undef lane, we're done.
					mask[i] = rootMask[rootIdx];
					continue;
				}
				int rootMaskedIdx = (rootRatio == 1) ? rootMask[rootIdx] : ((rootMask[rootIdx] << rootRatioLog2) + (i & (rootRatio - 1)));
				// Just insert the scaled root mask value if it references an input other
				// than the SrcOp we're currently inserting.
				if ((rootMaskedIdx < (srcOpIndex * maskWidth)) || (((srcOpIndex + 1) * maskWidth) <= rootMaskedIdx))
				{
					mask[i] = (int32)(rootMaskedIdx);
					continue;
				}
				rootMaskedIdx = rootMaskedIdx & (maskWidth - 1);
				int opIdx = rootMaskedIdx >> opRatioLog2;
				if (opMask[opIdx] < 0)
				{
					// The incoming lanes are zero or undef, it doesn't matter which ones we
					// are using.
					mask[i] = opMask[opIdx];
					continue;
				}
				// Ok, we have non-zero lanes, map them through to one of the Op's inputs.
				int opMaskedIdx = (opRatio == 1) ? opMask[opIdx] : ((opMask[opIdx] << opRatioLog2) + (rootMaskedIdx & (opRatio - 1)));
				opMaskedIdx = opMaskedIdx & (maskWidth - 1);
				int inputIdx = opMask[opIdx] / opMask.Count;
				opMaskedIdx += opInputIdx[inputIdx] * maskWidth;
				mask[i] = (int32)(opMaskedIdx);
			}
		}
		// Peek through any free bitcasts to insert_subvector vector widenings or
		// extract_subvector nodes back to root size.
		// TODO: Can resolveTargetShuffleInputsAndMask do some of this?
		for (int i < ops.Count)
		{
			var op = ref ops[i];
			var bc = op;
			while (true)
			{
				if ((bc.Opcode == ISD.BITCAST) && bc.HasOneUse)
				{
					bc = bc[0];
					continue;
				}
				if ((bc.Opcode == ISD.INSERT_SUBVECTOR) && bc[0].IsUndef && SDPattern.IsNullConstant(bc[2]))
				{
					// Set out of bounds mask indices to undef.
					op = bc = bc[1];
					int scale = rootSizeInBits / op.Bits;
					int lo = i * mask.Count;
					int hi = (i + 1) * mask.Count;
					int newHi = lo + (mask.Count / scale);
					for (var m in ref mask)
					{
						if ((lo <= m) && (newHi <= m) && (m < hi))
							m = cSentinelUndef;
					}
					continue;
				}
				if ((bc.Opcode == ISD.EXTRACT_SUBVECTOR) && ((rootSizeInBits % bc[0].Bits) == 0) && SDPattern.IsNullConstant(bc[1]))
				{
					op = bc = bc[0];
					continue;
				}
				break;
			}
		}
		// Remove unused/repeated shuffle source ops.
		ResolveTargetShuffleInputsAndMask(ops, mask);
		// Handle the all undef/zero/ones cases early.
		if (AllOf(mask, scope (idx) => idx == cSentinelUndef))
			return dag.GetUndef(rootVT);
		if (AllOf(mask, scope (idx) => idx < 0))
			return GetZeroVector(rootVT, subtarget, dag, loc);
		if ((ops.Count == 1) && SDPattern.IsBuildVectorAllOnes(ops[0].mNode) && !mask.Contains(cSentinelZero))
			return GetOnesVector(rootVT, dag, loc);
		// Update the list of shuffle nodes that have been combined so far.
		let combinedNodes = scope List<SDNode>(srcNodes);
		combinedNodes.Add(op.mNode);
		// See if we can recurse into each shuffle source op (if it's a target
		// shuffle). The source op should only be generally combined if it either has
		// a single use (i.e. current Op) or all its users have already been combined,
		// if not then we can still combine but should prevent generation of variable
		// shuffles to avoid constant pool bloat.
		// Don't recurse if we already have more source ops than we can combine in
		// the remaining recursion depth.
		if (ops.Count < (maxDepth - depth))
		{
			let e = ops.Count;
			for (int i = 0; i < e; ++i)
			{
				// For empty roots, we need to resolve zeroable elements before combining
				// them with other shuffles.
				let resolvedMask = scope List<int32>(mask);
				if (emptyRoot)
					ResolveTargetShuffleFromZeroables(resolvedMask, opUndef, opZero);
				var allowCrossLaneVar = false;
				var allowPerLaneVar = false;
				if (ops[i].mNode.HasOneUse || SDNode.AreOnlyUsersOf(combinedNodes, ops[i].mNode))
				{
					allowCrossLaneVar = allowVariableCrossLaneMask;
					allowPerLaneVar = allowVariablePerLaneMask;
				}
				let res = CombineX86ShufflesRecursively(ops, i, rootOpc, rootVT, resolvedMask, combinedNodes, depth + 1, maxDepth, allowCrossLaneVar, allowPerLaneVar,
					isMaskedShuffle, dag, loc, subtarget);
				if (res.IsValid)
					return res;
			}
		}
		// Attempt to constant fold all of the constant source ops.
		let cst = CombineX86ShufflesConstants(rootVT, ops, mask, combinedNodes, dag, loc, subtarget);
		if (cst.IsValid)
			return cst;
		// If constant fold failed and we only have constants - then we have
		// multiple uses by a single non-variable shuffle - just bail.
		if ((depth == 0) && AllOf(ops, scope (op) =>
		{
			APInt undefElts = default;
			let rawBits = scope List<APInt>();
			int eltSizeInBits = rootSizeInBits / mask.Count;
			return GetTargetConstantBitsFromNode(op, eltSizeInBits, ref undefElts, rawBits, true, true);
		}))
			return default;
		// Canonicalize the combined shuffle mask chain with horizontal ops.
		// NOTE: This will update the Ops and Mask.
		let hOp = CanonicalizeShuffleMaskWithHorizOp(ops, mask, rootSizeInBits, loc, dag, subtarget);
		if (hOp.IsValid)
			return dag.GetBitcast(rootVT, hOp);
		// Try to refine our inputs given our knowledge of target shuffle mask.
		for (int opIdx < ops.Count)
		{
			var op = ref ops[opIdx];
			// What range of shuffle mask element values results in picking from Op?
			int lo = opIdx * mask.Count;
			int hi = lo + mask.Count;
			// Which elements of Op do we demand, given the mask's granularity?
			var opDemandedElts = APInt(mask.Count, 0);
			for (let maskElt in mask)
			{
				if (IsInRange(maskElt, lo, hi))
				{
					// Picks from Op?
					int opEltIdx = maskElt - lo;
					opDemandedElts.SetBit(opEltIdx);
				}
			}
			// Is the shuffle result smaller than the root?
			if (op.Bits < rootSizeInBits)
			{
				// We padded the mask with undefs. But we now need to undo that.
				let numExpectedVectorElts = mask.Count;
				int eltSizeInBits = rootSizeInBits / numExpectedVectorElts;
				int numOpVectorElts = op.Bits / eltSizeInBits;
				opDemandedElts = opDemandedElts.Trunc(numOpVectorElts);
				// NUW
			}
			// The Op itself may be of different VT, so we need to scale the mask.
			let numOpElts = op.Type.Count;
			let opScaledDemandedElts = APInt.ScaleBitMask(opDemandedElts, numOpElts);
			// Can this operand be simplified any further, given it's demanded elements?
			let newOp = tli.SimplifyMultipleUseDemandedVectorElts(op, opScaledDemandedElts, dag);
			if (newOp.IsValid)
				op = newOp;
		}
		// FIXME: should we rerun resolveTargetShuffleInputsAndMask() now?
		// Widen any subvector shuffle inputs we've collected.
		// TODO: Remove this to avoid generating temporary nodes, we should only
		// widen once combineX86ShuffleChain has found a match.
		if (AnyOf(ops, scope (op) => op.Bits < rootSizeInBits))
		{
			for (var op in ref ops)
			{
				if (op.Bits < rootSizeInBits)
					op = WidenSubVector(op, false, subtarget, dag, op, rootSizeInBits);
			}
			// Reresolve - we might have repeated subvector sources.
			ResolveTargetShuffleInputsAndMask(ops, mask);
		}
		// Handle the all undef/zero/ones cases.
		if (AllOf(mask, scope (idx) => idx == cSentinelUndef))
			return dag.GetUndef(rootVT);
		if (AllOf(mask, scope (idx) => idx < 0))
			return GetZeroVector(rootVT, subtarget, dag, loc);
		if ((ops.Count == 1) && SDPattern.IsBuildVectorAllOnes(ops[0].mNode) && !mask.Contains(cSentinelZero))
			return GetOnesVector(rootVT, dag, loc);
		// We can only combine unary and binary shuffle mask cases.
		if (ops.Count <= 2)
		{
			// Minor canonicalization of the accumulated shuffle mask to make it easier
			// to match below. All this does is detect masks with sequential pairs of
			// elements, and shrink them to the half-width mask. It does this in a loop
			// so it will reduce the size of the mask to the minimal width mask which
			// performs an equivalent shuffle.
			while (mask.Count > 1)
			{
				let widenedMask = scope List<int32>();
				if (!CanWidenShuffleElements(mask, widenedMask))
					break;
				mask..Clear().AddRange(widenedMask);
			}
			// Canonicalization of binary shuffle masks to improve pattern matching by
			// commuting the inputs.
			if ((ops.Count == 2) && CanonicalizeShuffleMaskWithCommute(mask))
			{
				ShuffleVectorSDNode.CommuteMask(mask);
				Swap!(ref ops[0], ref ops[1]);
			}
			// Try to combine into a single shuffle instruction.
			let shuffle = CombineX86ShuffleChain(ops, rootOpc, rootVT, mask, depth, combinedNodes, allowVariableCrossLaneMask, allowVariablePerLaneMask,
				isMaskedShuffle, dag, loc, subtarget);
			if (shuffle.IsValid)
				return shuffle;
			// If all the operands come from the same larger vector, fallthrough and try
			// to use combineX86ShuffleChainWithExtract.
			let lhs = SDPattern.PeekThroughBitcasts(ops.Front);
			let rhs = SDPattern.PeekThroughBitcasts(ops.Back);
			if ((ops.Count != 2) || !subtarget.HasAVX2 || (rootSizeInBits != 128) || ((rootSizeInBits / mask.Count) != 64) ||
				(lhs.Opcode != ISD.EXTRACT_SUBVECTOR) || (rhs.Opcode != ISD.EXTRACT_SUBVECTOR) || (lhs[0] != rhs[0]))
				return default;
		}
		// If that failed and any input is extracted then try to combine as a
		// shuffle with the larger type.
		return CombineX86ShuffleChainWithExtract(ops, rootOpc, rootVT, mask, depth, combinedNodes, allowVariableCrossLaneMask, allowVariablePerLaneMask,
			isMaskedShuffle, dag, loc, subtarget);
	}
}
