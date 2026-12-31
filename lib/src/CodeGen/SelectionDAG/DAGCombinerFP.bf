// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/CodeGen/SelectionDAG/DAGCombiner.cpp
using System;
using System.Collections;
using BeefLLVM.ADT;
using BeefLLVM.IR;
using BeefLLVM.Analysis;
using BeefLLVM.Support;
using static BeefLLVM.CodeGen.SDPatternMatch;

namespace BeefLLVM.CodeGen;

extension DAGCombiner
{
	/// Returns true if floating point contraction is allowed on the FMUL-SDValue
	/// `N`
	bool IsContractableFMUL(TargetOptions options, SDValue n)
	{
		return (options.mAllowFPOpFusion == FPOpFusion.Fast) || n.mNode.mFlags.Has(.AllowContract);
	}

	/// Try to perform FMA combining on a given FADD node.
	SDValue VisitFADDForFMACombine(SDNode n, bool isVP = false)
	{
		var n0 = n[0];
		var n1 = n[1];
		let type = n.GetType(0);
		SDLoc sl = n;
		let matcher = MatchContext(mDAG, n, isVP);
		let options = mDAG.mTLI.mTM.mOptions;
		let useVP = isVP;
		// Floating-point multiply-add with intermediate rounding.
		// FIXME: Make isFMADLegal have specific behavior when using VPMatchContext.
		// FIXME: Add VP_FMAD opcode.
		let hasFMAD = !useVP && (mLegalOperations && mTLI.IsFMADLegal(mDAG, n));
		// Floating-point multiply-add without intermediate rounding.
		let hasFMA = (!mLegalOperations || matcher.IsOperationLegalOrCustom(ISD.FMA, type)) && mTLI.IsFMAFasterThanFMulAndFAdd(mDAG.mMF, type);
		// No valid opcode, do not combine.
		if (!hasFMAD && !hasFMA)
			return default;
		let allowFusionGlobally = (options.mAllowFPOpFusion == FPOpFusion.Fast) || hasFMAD;
		// If the addition is not contractable, do not combine.
		if (!allowFusionGlobally && !n.mFlags.Has(.AllowContract))
			return default;
		// Folding fadd (fmul x, y), (fmul x, y) -> fma x, y, (fmul x, y) is never
		// beneficial. It does not reduce latency. It increases register pressure. It
		// replaces an fadd with an fma which is a more complex instruction, so is
		// likely to have a larger encoding, use more functional units, etc.
		if (n0 == n1)
			return default;
		if (mTLI.GenerateFMAsInMachineCombiner(type, mOptLevel))
			return default;
		// Always prefer FMAD to FMA for precision.
		int32 preferredFusedOpcode = hasFMAD ? ISD.FMAD : ISD.FMA;
		let aggressive = mTLI.EnableAggressiveFMAFusion(type);
		bool IsFusedOp(SDValue n) => matcher.Match(n, ISD.FMA) || matcher.Match(n, ISD.FMAD);
		// Is the node an FMUL and contractable either due to global flags or
		// SDNodeFlags.
		bool IsContractableFMUL(SDValue n)
		{
			if (!matcher.Match(n, ISD.FMUL))
				return false;
			return allowFusionGlobally || n.mNode.mFlags.Has(.AllowContract);
		}
		// If we have two choices trying to fold (fadd (fmul u, v), (fmul x, y)),
		// prefer to fold the multiply with fewer uses.
		if (aggressive && IsContractableFMUL(n0) && IsContractableFMUL(n1))
		{
			if (n0.mNode.UseCount > n1.mNode.UseCount)
				Swap!(n0, n1);
		}
		// fold (fadd (fmul x, y), z) -> (fma x, y, z)
		if (IsContractableFMUL(n0) && (aggressive || n0.mNode.HasOneUse))
			return matcher.GetNode(preferredFusedOpcode, sl, type, n0[0], n0[1], n1);
		// fold (fadd x, (fmul y, z)) -> (fma y, z, x)
		// Note: Commutes FADD operands.
		if (IsContractableFMUL(n1) && (aggressive || n1.mNode.HasOneUse))
			return matcher.GetNode(preferredFusedOpcode, sl, type, n1[0], n1[1], n0);
		// fadd (fma A, B, (fmul C, D)), E --> fma A, B, (fma C, D, E)
		// fadd E, (fma A, B, (fmul C, D)) --> fma A, B, (fma C, D, E)
		// This also works with nested fma instructions:
		// fadd (fma A, B, (fma (C, D, (fmul (E, F))))), G -->
		// fma A, B, (fma C, D, fma (E, F, G))
		// fadd (G, (fma A, B, (fma (C, D, (fmul (E, F)))))) -->
		// fma A, B, (fma C, D, fma (E, F, G)).
		// This requires reassociation because it changes the order of operations.
		let canReassociate = n.mFlags.Has(.AllowReassociation);
		if (canReassociate)
		{
			SDValue fma = default;
			SDValue e = default;
			if (IsFusedOp(n0) && n0.HasOneUse)
			{
				fma = n0;
				e = n1;
			}
			else if (IsFusedOp(n1) && n1.HasOneUse)
			{
				fma = n1;
				e = n0;
			}
			var tmpFMA = fma;
			while (e.IsValid && IsFusedOp(tmpFMA) && tmpFMA.HasOneUse)
			{
				let fMul = tmpFMA.mNode[2];
				if (matcher.Match(fMul, ISD.FMUL) && fMul.HasOneUse)
				{
					let c = fMul[0];
					let d = fMul[1];
					let cde = matcher.GetNode(preferredFusedOpcode, sl, type, c, d, e);
					mDAG.ReplaceAllUsesOfValueWith(fMul, cde);
					// Replacing the inner FMul could cause the outer FMA to be simplified
					// away.
					return (fma.Opcode == ISD.DELETED_NODE) ? SDValue(n, 0) : fma;
				}
				tmpFMA = tmpFMA.mNode[2];
			}
		}
		// Look through FP_EXTEND nodes to do more combining.
		// fold (fadd (fpext (fmul x, y)), z) -> (fma (fpext x), (fpext y), z)
		if (matcher.Match(n0, ISD.FP_EXTEND))
		{
			let n00 = n0[0];
			if (IsContractableFMUL(n00) && mTLI.IsFPExtFoldable(mDAG, preferredFusedOpcode, type, n00.Type))
			{
				return matcher.GetNode(preferredFusedOpcode, sl, type, matcher.GetNode(ISD.FP_EXTEND, sl, type, n00[0]), matcher.GetNode(ISD.FP_EXTEND, sl, type,
					n00[1]), n1);
			}
		}
		// fold (fadd x, (fpext (fmul y, z))) -> (fma (fpext y), (fpext z), x)
		// Note: Commutes FADD operands.
		if (matcher.Match(n1, ISD.FP_EXTEND))
		{
			let n10 = n1[0];
			if (IsContractableFMUL(n10) && mTLI.IsFPExtFoldable(mDAG, preferredFusedOpcode, type, n10.Type))
			{
				return matcher.GetNode(preferredFusedOpcode, sl, type, matcher.GetNode(ISD.FP_EXTEND, sl, type, n10[0]), matcher.GetNode(ISD.FP_EXTEND, sl, type,
					n10[1]), n0);
			}
		}
		// More folding opportunities when target permits.
		if (aggressive)
		{
			// fold (fadd (fma x, y, (fpext (fmul u, v))), z)
			//   -> (fma x, y, (fma (fpext u), (fpext v), z))
			SDValue FoldFAddFMAFPExtFMul(SDValue x, SDValue y, SDValue u, SDValue v, SDValue z) => matcher.GetNode(preferredFusedOpcode, sl, type, x, y,
				matcher.GetNode(preferredFusedOpcode, sl, type, matcher.GetNode(ISD.FP_EXTEND, sl, type, u), matcher.GetNode(ISD.FP_EXTEND, sl, type, v), z));
			if (IsFusedOp(n0))
			{
				let n02 = n0[2];
				if (matcher.Match(n02, ISD.FP_EXTEND))
				{
					let n020 = n02[0];
					if (IsContractableFMUL(n020) && mTLI.IsFPExtFoldable(mDAG, preferredFusedOpcode, type, n020.Type))
						return FoldFAddFMAFPExtFMul(n0[0], n0[1], n020[0], n020[1], n1);
				}
			}
			// fold (fadd (fpext (fma x, y, (fmul u, v))), z)
			//   -> (fma (fpext x), (fpext y), (fma (fpext u), (fpext v), z))
			// FIXME: This turns two single-precision and one double-precision
			// operation into two double-precision operations, which might not be
			// interesting for all targets, especially GPUs.
			SDValue FoldFAddFPExtFMAFMul(SDValue x, SDValue y, SDValue u, SDValue v, SDValue z) => matcher.GetNode(preferredFusedOpcode, sl, type,
				matcher.GetNode(ISD.FP_EXTEND, sl, type, x), matcher.GetNode(ISD.FP_EXTEND, sl, type, y), matcher.GetNode(preferredFusedOpcode, sl, type,
				matcher.GetNode(ISD.FP_EXTEND, sl, type, u), matcher.GetNode(ISD.FP_EXTEND, sl, type, v), z));
			if (n0.Opcode == ISD.FP_EXTEND)
			{
				let n00 = n0[0];
				if (IsFusedOp(n00))
				{
					let n002 = n00[2];
					if (IsContractableFMUL(n002) && mTLI.IsFPExtFoldable(mDAG, preferredFusedOpcode, type, n00.Type))
						return FoldFAddFPExtFMAFMul(n00[0], n00[1], n002[0], n002[1], n1);
				}
			}
			// fold (fadd x, (fma y, z, (fpext (fmul u, v)))
			//   -> (fma y, z, (fma (fpext u), (fpext v), x))
			if (IsFusedOp(n1))
			{
				let n12 = n1[2];
				if (n12.Opcode == ISD.FP_EXTEND)
				{
					let n120 = n12[0];
					if (IsContractableFMUL(n120) && mTLI.IsFPExtFoldable(mDAG, preferredFusedOpcode, type, n120.Type))
						return FoldFAddFMAFPExtFMul(n1[0], n1[1], n120[0], n120[1], n0);
				}
			}
			// fold (fadd x, (fpext (fma y, z, (fmul u, v)))
			//   -> (fma (fpext y), (fpext z), (fma (fpext u), (fpext v), x))
			// FIXME: This turns two single-precision and one double-precision
			// operation into two double-precision operations, which might not be
			// interesting for all targets, especially GPUs.
			if (n1.Opcode == ISD.FP_EXTEND)
			{
				let n10 = n1[0];
				if (IsFusedOp(n10))
				{
					let n102 = n10[2];
					if (IsContractableFMUL(n102) && mTLI.IsFPExtFoldable(mDAG, preferredFusedOpcode, type, n10.Type))
						return FoldFAddFPExtFMAFMul(n10[0], n10[1], n102[0], n102[1], n0);
				}
			}
		}
		return default;
	}

	/// Try to perform FMA combining on a given FSUB node.
	SDValue VisitFSUBForFMACombine(SDNode n, bool isVP = false)
	{
		let n0 = n[0];
		let n1 = n[1];
		let type = n.GetType(0);
		SDLoc sl = n;
		let matcher = MatchContext(mDAG, n, isVP);
		let options = mDAG.mTLI.mTM.mOptions;
		let useVP = isVP;
		// Floating-point multiply-add with intermediate rounding.
		// FIXME: Make isFMADLegal have specific behavior when using VPMatchContext.
		// FIXME: Add VP_FMAD opcode.
		let hasFMAD = !useVP && (mLegalOperations && mTLI.IsFMADLegal(mDAG, n));
		// Floating-point multiply-add without intermediate rounding.
		let hasFMA = (!mLegalOperations || matcher.IsOperationLegalOrCustom(ISD.FMA, type)) && mTLI.IsFMAFasterThanFMulAndFAdd(mDAG.mMF, type);
		// No valid opcode, do not combine.
		if (!hasFMAD && !hasFMA)
			return default;
		let flags = n.mFlags;
		let allowFusionGlobally = (options.mAllowFPOpFusion == FPOpFusion.Fast) || hasFMAD;
		// If the subtraction is not contractable, do not combine.
		if (!allowFusionGlobally && !n.mFlags.Has(.AllowContract))
			return default;
		if (mTLI.GenerateFMAsInMachineCombiner(type, mOptLevel))
			return default;
		// Always prefer FMAD to FMA for precision.
		int32 preferredFusedOpcode = hasFMAD ? ISD.FMAD : ISD.FMA;
		let aggressive = mTLI.EnableAggressiveFMAFusion(type);
		let noSignedZero = flags.Has(.NoSignedZeros);
		// Is the node an FMUL and contractable either due to global flags or
		// SDNodeFlags.
		bool IsContractableFMUL(SDValue n)
		{
			if (!matcher.Match(n, ISD.FMUL))
				return false;
			return allowFusionGlobally || n.mNode.mFlags.Has(.AllowContract);
		}
		// fold (fsub (fmul x, y), z) -> (fma x, y, (fneg z))
		SDValue TryToFoldXYSubZ(SDValue xy, SDValue z)
		{
			if (IsContractableFMUL(xy) && (aggressive || xy.mNode.HasOneUse))
				return matcher.GetNode(preferredFusedOpcode, sl, type, xy[0], xy[1], matcher.GetNode(ISD.FNEG, sl, type, z));
			return default;
		}
		// fold (fsub x, (fmul y, z)) -> (fma (fneg y), z, x)
		// Note: Commutes FSUB operands.
		SDValue TryToFoldXSubYZ(SDValue x, SDValue yz)
		{
			if (IsContractableFMUL(yz) && (aggressive || yz.mNode.HasOneUse))
				return matcher.GetNode(preferredFusedOpcode, sl, type, matcher.GetNode(ISD.FNEG, sl, type, yz[0]), yz[1], x);
			return default;
		}
		// If we have two choices trying to fold (fsub (fmul u, v), (fmul x, y)),
		// prefer to fold the multiply with fewer uses.
		if (IsContractableFMUL(n0) && IsContractableFMUL(n1) && (n0.mNode.UseCount > n1.mNode.UseCount))
		{
			// fold (fsub (fmul a, b), (fmul c, d)) -> (fma (fneg c), d, (fmul a, b))
			let v = TryToFoldXSubYZ(n0, n1);
			if (v.IsValid)
				return v;
			// fold (fsub (fmul a, b), (fmul c, d)) -> (fma a, b, (fneg (fmul c, d)))
			let v = TryToFoldXYSubZ(n0, n1);
			if (v.IsValid)
				return v;
		}
		else
		{
			// fold (fsub (fmul x, y), z) -> (fma x, y, (fneg z))
			let v = TryToFoldXYSubZ(n0, n1);
			if (v.IsValid)
				return v;
			// fold (fsub x, (fmul y, z)) -> (fma (fneg y), z, x)
			let v = TryToFoldXSubYZ(n0, n1);
			if (v.IsValid)
				return v;
		}
		// fold (fsub (fneg (fmul, x, y)), z) -> (fma (fneg x), y, (fneg z))
		if (matcher.Match(n0, ISD.FNEG) && IsContractableFMUL(n0[0]) && (aggressive || (n0.mNode.HasOneUse && n0[0].HasOneUse)))
		{
			let n00 = n0[0][0];
			let n01 = n0[0][1];
			return matcher.GetNode(preferredFusedOpcode, sl, type, matcher.GetNode(ISD.FNEG, sl, type, n00), n01, matcher.GetNode(ISD.FNEG, sl, type, n1));
		}
		// Look through FP_EXTEND nodes to do more combining.
		// fold (fsub (fpext (fmul x, y)), z)
		//   -> (fma (fpext x), (fpext y), (fneg z))
		if (matcher.Match(n0, ISD.FP_EXTEND))
		{
			let n00 = n0[0];
			if (IsContractableFMUL(n00) && mTLI.IsFPExtFoldable(mDAG, preferredFusedOpcode, type, n00.Type))
			{
				return matcher.GetNode(preferredFusedOpcode, sl, type, matcher.GetNode(ISD.FP_EXTEND, sl, type, n00[0]), matcher.GetNode(ISD.FP_EXTEND, sl, type,
					n00[1]), matcher.GetNode(ISD.FNEG, sl, type, n1));
			}
		}
		// fold (fsub x, (fpext (fmul y, z)))
		//   -> (fma (fneg (fpext y)), (fpext z), x)
		// Note: Commutes FSUB operands.
		if (matcher.Match(n1, ISD.FP_EXTEND))
		{
			let n10 = n1[0];
			if (IsContractableFMUL(n10) && mTLI.IsFPExtFoldable(mDAG, preferredFusedOpcode, type, n10.Type))
			{
				return matcher.GetNode(preferredFusedOpcode, sl, type, matcher.GetNode(ISD.FNEG, sl, type, matcher.GetNode(ISD.FP_EXTEND, sl, type, n10[0])),
					matcher.GetNode(ISD.FP_EXTEND, sl, type, n10[1]), n0);
			}
		}
		// fold (fsub (fpext (fneg (fmul, x, y))), z)
		//   -> (fneg (fma (fpext x), (fpext y), z))
		// Note: This could be removed with appropriate canonicalization of the
		// input expression into (fneg (fadd (fpext (fmul, x, y)), z)). However, the
		// command line flag -fp-contract=fast and fast-math flag contract prevent
		// from implementing the canonicalization in visitFSUB.
		if (matcher.Match(n0, ISD.FP_EXTEND))
		{
			let n00 = n0[0];
			if (matcher.Match(n00, ISD.FNEG))
			{
				let n000 = n00[0];
				if (IsContractableFMUL(n000) && mTLI.IsFPExtFoldable(mDAG, preferredFusedOpcode, type, n00.Type))
				{
					return matcher.GetNode(ISD.FNEG, sl, type, matcher.GetNode(preferredFusedOpcode, sl, type, matcher.GetNode(ISD.FP_EXTEND, sl, type, n000[0]),
						matcher.GetNode(ISD.FP_EXTEND, sl, type, n000[1]), n1));
				}
			}
		}
		// fold (fsub (fneg (fpext (fmul, x, y))), z)
		//   -> (fneg (fma (fpext x)), (fpext y), z)
		// Note: This could be removed with appropriate canonicalization of the
		// input expression into (fneg (fadd (fpext (fmul, x, y)), z). However, the
		// command line flag -fp-contract=fast and fast-math flag contract prevent
		// from implementing the canonicalization in visitFSUB.
		if (matcher.Match(n0, ISD.FNEG))
		{
			let n00 = n0[0];
			if (matcher.Match(n00, ISD.FP_EXTEND))
			{
				let n000 = n00[0];
				if (IsContractableFMUL(n000) && mTLI.IsFPExtFoldable(mDAG, preferredFusedOpcode, type, n000.Type))
				{
					return matcher.GetNode(ISD.FNEG, sl, type, matcher.GetNode(preferredFusedOpcode, sl, type, matcher.GetNode(ISD.FP_EXTEND, sl, type, n000[0]),
						matcher.GetNode(ISD.FP_EXTEND, sl, type, n000[1]), n1));
				}
			}
		}
		bool IsContractableAndReassociableFMUL(SDValue n) => IsContractableFMUL(n) && n.mNode.mFlags.Has(.AllowReassociation);
		bool IsFusedOp(SDValue n) => matcher.Match(n, ISD.FMA) || matcher.Match(n, ISD.FMAD);
		// More folding opportunities when target permits.
		if (aggressive && n.mFlags.Has(.AllowReassociation))
		{
			let canFuse = n.mFlags.Has(.AllowContract);
			// fold (fsub (fma x, y, (fmul u, v)), z)
			//   -> (fma x, y (fma u, v, (fneg z)))
			if (canFuse && IsFusedOp(n0) && IsContractableAndReassociableFMUL(n0[2]) && n0.mNode.HasOneUse && n0[2].mNode.HasOneUse)
			{
				return matcher.GetNode(preferredFusedOpcode, sl, type, n0[0], n0[1], matcher.GetNode(preferredFusedOpcode, sl, type, n0[2][0], n0[2][1],
					matcher.GetNode(ISD.FNEG, sl, type, n1)));
			}
			// fold (fsub x, (fma y, z, (fmul u, v)))
			//   -> (fma (fneg y), z, (fma (fneg u), v, x))
			if (canFuse && IsFusedOp(n1) && IsContractableAndReassociableFMUL(n1[2]) && n1.mNode.HasOneUse && noSignedZero)
			{
				let n20 = n1[2][0];
				let n21 = n1[2][1];
				return matcher.GetNode(preferredFusedOpcode, sl, type, matcher.GetNode(ISD.FNEG, sl, type, n1[0]), n1[1], matcher.GetNode(preferredFusedOpcode, sl,
					type, matcher.GetNode(ISD.FNEG, sl, type, n20), n21, n0));
			}
			// fold (fsub (fma x, y, (fpext (fmul u, v))), z)
			//   -> (fma x, y (fma (fpext u), (fpext v), (fneg z)))
			if (IsFusedOp(n0) && n0.mNode.HasOneUse)
			{
				let n02 = n0[2];
				if (matcher.Match(n02, ISD.FP_EXTEND))
				{
					let n020 = n02[0];
					if (IsContractableAndReassociableFMUL(n020) && mTLI.IsFPExtFoldable(mDAG, preferredFusedOpcode, type, n020.Type))
					{
						return matcher.GetNode(preferredFusedOpcode, sl, type, n0[0], n0[1], matcher.GetNode(preferredFusedOpcode, sl, type, matcher.GetNode(ISD.FP_EXTEND, sl,
							type, n020[0]), matcher.GetNode(ISD.FP_EXTEND, sl, type, n020[1]), matcher.GetNode(ISD.FNEG, sl, type, n1)));
					}
				}
			}
			// fold (fsub (fpext (fma x, y, (fmul u, v))), z)
			//   -> (fma (fpext x), (fpext y),
			//           (fma (fpext u), (fpext v), (fneg z)))
			// FIXME: This turns two single-precision and one double-precision
			// operation into two double-precision operations, which might not be
			// interesting for all targets, especially GPUs.
			if (matcher.Match(n0, ISD.FP_EXTEND))
			{
				let n00 = n0[0];
				if (IsFusedOp(n00))
				{
					let n002 = n00[2];
					if (IsContractableAndReassociableFMUL(n002) && mTLI.IsFPExtFoldable(mDAG, preferredFusedOpcode, type, n00.Type))
					{
						return matcher.GetNode(preferredFusedOpcode, sl, type, matcher.GetNode(ISD.FP_EXTEND, sl, type, n00[0]), matcher.GetNode(ISD.FP_EXTEND, sl, type,
							n00[1]), matcher.GetNode(preferredFusedOpcode, sl, type, matcher.GetNode(ISD.FP_EXTEND, sl, type, n002[0]), matcher.GetNode(ISD.FP_EXTEND, sl, type,
							n002[1]), matcher.GetNode(ISD.FNEG, sl, type, n1)));
					}
				}
			}
			// fold (fsub x, (fma y, z, (fpext (fmul u, v))))
			//   -> (fma (fneg y), z, (fma (fneg (fpext u)), (fpext v), x))
			if (IsFusedOp(n1) && matcher.Match(n1[2], ISD.FP_EXTEND) && n1.mNode.HasOneUse)
			{
				let n120 = n1[2][0];
				if (IsContractableAndReassociableFMUL(n120) && mTLI.IsFPExtFoldable(mDAG, preferredFusedOpcode, type, n120.Type))
				{
					let n1200 = n120[0];
					let n1201 = n120[1];
					return matcher.GetNode(preferredFusedOpcode, sl, type, matcher.GetNode(ISD.FNEG, sl, type, n1[0]), n1[1], matcher.GetNode(preferredFusedOpcode, sl,
						type, matcher.GetNode(ISD.FNEG, sl, type, matcher.GetNode(ISD.FP_EXTEND, sl, type, n1200)), matcher.GetNode(ISD.FP_EXTEND, sl, type, n1201), n0));
				}
			}
			// fold (fsub x, (fpext (fma y, z, (fmul u, v))))
			//   -> (fma (fneg (fpext y)), (fpext z),
			//           (fma (fneg (fpext u)), (fpext v), x))
			// FIXME: This turns two single-precision and one double-precision
			// operation into two double-precision operations, which might not be
			// interesting for all targets, especially GPUs.
			if (matcher.Match(n1, ISD.FP_EXTEND) && IsFusedOp(n1[0]))
			{
				let cvtSrc = n1[0];
				let n100 = cvtSrc[0];
				let n101 = cvtSrc[1];
				let n102 = cvtSrc[2];
				if (IsContractableAndReassociableFMUL(n102) && mTLI.IsFPExtFoldable(mDAG, preferredFusedOpcode, type, cvtSrc.Type))
				{
					let n1020 = n102[0];
					let n1021 = n102[1];
					return matcher.GetNode(preferredFusedOpcode, sl, type, matcher.GetNode(ISD.FNEG, sl, type, matcher.GetNode(ISD.FP_EXTEND, sl, type, n100)),
						matcher.GetNode(ISD.FP_EXTEND, sl, type, n101), matcher.GetNode(preferredFusedOpcode, sl, type, matcher.GetNode(ISD.FNEG, sl, type,
						matcher.GetNode(ISD.FP_EXTEND, sl, type, n1020)), matcher.GetNode(ISD.FP_EXTEND, sl, type, n1021), n0));
				}
			}
		}
		return default;
	}

	/// Try to perform FMA combining on a given FMUL node based on the distributive
	/// law x * (y + 1) = x * y + x and variants thereof (commuted versions,
	/// subtraction instead of addition).
	SDValue VisitFMULForFMADistributiveCombine(SDNode n)
	{
		let n0 = n[0];
		let n1 = n[1];
		let type = n.GetType(0);
		SDLoc sl = n;
		let options = mDAG.mTLI.mTM.mOptions;
		// The transforms below are incorrect when x == 0 and y == inf, because the
		// intermediate multiplication produces a nan.
		let fAdd = (n0.Opcode == ISD.FADD) ? n0 : n1;
		if (!fAdd.mNode.mFlags.Has(.NoInfs))
			return default;
		// Floating-point multiply-add without intermediate rounding.
		let hasFMA = IsContractableFMUL(options, SDValue(n, 0)) && (!mLegalOperations || mTLI.IsOperationLegalOrCustom(ISD.FMA, type)) &&
			mTLI.IsFMAFasterThanFMulAndFAdd(mDAG.mMF, type);
		// Floating-point multiply-add with intermediate rounding. This can result
		// in a less precise result due to the changed rounding order.
		let hasFMAD = mLegalOperations && mTLI.IsFMADLegal(mDAG, n);
		// No valid opcode, do not combine.
		if (!hasFMAD && !hasFMA)
			return default;
		// Always prefer FMAD to FMA for precision.
		int32 preferredFusedOpcode = hasFMAD ? ISD.FMAD : ISD.FMA;
		let aggressive = mTLI.EnableAggressiveFMAFusion(type);
		// fold (fmul (fadd x0, +1.0), y) -> (fma x0, y, y)
		// fold (fmul (fadd x0, -1.0), y) -> (fma x0, y, (fneg y))
		SDValue FuseFADD(SDValue x, SDValue y)
		{
			if ((x.Opcode == ISD.FADD) && (aggressive || x.mNode.HasOneUse))
			{
				let c = SDPattern.IsConstOrConstSplatFP(x[1], true);
				if (c != null)
				{
					if (c.IsExactlyValue(+1.0))
						return mDAG.GetNode(preferredFusedOpcode, sl, type, x[0], y, y);
					if (c.IsExactlyValue(-1.0))
						return mDAG.GetNode(preferredFusedOpcode, sl, type, x[0], y, mDAG.GetNode(ISD.FNEG, sl, type, y));
				}
			}
			return default;
		}
		let fma = FuseFADD(n0, n1);
		if (fma.IsValid)
			return fma;
		let fma = FuseFADD(n1, n0);
		if (fma.IsValid)
			return fma;
		// fold (fmul (fsub +1.0, x1), y) -> (fma (fneg x1), y, y)
		// fold (fmul (fsub -1.0, x1), y) -> (fma (fneg x1), y, (fneg y))
		// fold (fmul (fsub x0, +1.0), y) -> (fma x0, y, (fneg y))
		// fold (fmul (fsub x0, -1.0), y) -> (fma x0, y, y)
		SDValue FuseFSUB(SDValue x, SDValue y)
		{
			if ((x.Opcode == ISD.FSUB) && (aggressive || x.mNode.HasOneUse))
			{
				let c0 = SDPattern.IsConstOrConstSplatFP(x[0], true);
				if (c0 != null)
				{
					if (c0.IsExactlyValue(+1.0))
						return mDAG.GetNode(preferredFusedOpcode, sl, type, mDAG.GetNode(ISD.FNEG, sl, type, x[1]), y, y);
					if (c0.IsExactlyValue(-1.0))
						return mDAG.GetNode(preferredFusedOpcode, sl, type, mDAG.GetNode(ISD.FNEG, sl, type, x[1]), y, mDAG.GetNode(ISD.FNEG, sl, type, y));
				}
				let c1 = SDPattern.IsConstOrConstSplatFP(x[1], true);
				if (c1 != null)
				{
					if (c1.IsExactlyValue(+1.0))
						return mDAG.GetNode(preferredFusedOpcode, sl, type, x[0], y, mDAG.GetNode(ISD.FNEG, sl, type, y));
					if (c1.IsExactlyValue(-1.0))
						return mDAG.GetNode(preferredFusedOpcode, sl, type, x[0], y, y);
				}
			}
			return default;
		}
		let fma = FuseFSUB(n0, n1);
		if (fma.IsValid)
			return fma;
		let fma = FuseFSUB(n1, n0);
		if (fma.IsValid)
			return fma;
		return default;
	}

	SDValue VisitVPFADD(SDNode n)
	{
		let flagsInserter = scope SDFlagInserter(mDAG, n);
		// FADD -> FMA combines:
		let fused = VisitFADDForFMACombine(n);
		if (fused.IsValid)
		{
			if (fused.Opcode != ISD.DELETED_NODE)
				AddToWorklist(fused.mNode);
			return fused;
		}
		return default;
	}

	SDValue VisitFADD(SDNode n)
	{
		let n0 = n[0];
		let n1 = n[1];
		let n0cfp = mDAG.IsConstantFPBuildVectorOrConstantFP(n0);
		let n1cfp = mDAG.IsConstantFPBuildVectorOrConstantFP(n1);
		let type = n.GetType(0);
		SDLoc loc = n;
		let flags = n.mFlags;
		let flagsInserter = scope SDFlagInserter(mDAG, n);
		let r = mDAG.SimplifyFPBinop(n.mOpcode, n0, n1, flags);
		if (r.IsValid)
			return r;
		// fold (fadd c1, c2) -> c1 + c2
		let c = mDAG.FoldConstantArithmetic(ISD.FADD, loc, type, SDValue[?](n0, n1));
		if (c.IsValid)
			return c;
		// canonicalize constant to RHS
		if (n0cfp && !n1cfp)
			return mDAG.GetNode(ISD.FADD, loc, type, n1, n0);
		// fold vector ops
		if (type.IsVector)
		{
			let foldedVOp = SimplifyVBinOp(n, loc);
			if (foldedVOp.IsValid)
				return foldedVOp;
		}
		// N0 + -0.0 --> N0 (also allowed with +0.0 and fast-math)
		let n1c = SDPattern.IsConstOrConstSplatFP(n1, true);
		if ((n1c != null) && n1c.IsZero)
		{
			if (n1c.IsNegative || flags.Has(.NoSignedZeros) || mDAG.CanIgnoreSignBitOfZero(SDValue(n, 0)))
				return n0;
		}
		let newSel = FoldBinOpIntoSelect(n);
		if (newSel.IsValid)
			return newSel;
		// fold (fadd A, (fneg B)) -> (fsub A, B)
		if (!mLegalOperations || mTLI.IsOperationLegalOrCustom(ISD.FSUB, type))
		{
			let negN1 = mTLI.GetCheaperNegatedExpression(n1, mDAG, mLegalOperations, mForCodeSize);
			if (negN1.IsValid)
				return mDAG.GetNode(ISD.FSUB, loc, type, n0, negN1);
		}
		// fold (fadd (fneg A), B) -> (fsub B, A)
		if (!mLegalOperations || mTLI.IsOperationLegalOrCustom(ISD.FSUB, type))
		{
			let negN0 = mTLI.GetCheaperNegatedExpression(n0, mDAG, mLegalOperations, mForCodeSize);
			if (negN0.IsValid)
				return mDAG.GetNode(ISD.FSUB, loc, type, n1, negN0);
		}
		bool IsFMulNegTwo(SDValue fMul)
		{
			if (!fMul.HasOneUse || (fMul.Opcode != ISD.FMUL))
				return false;
			let c = SDPattern.IsConstOrConstSplatFP(fMul[1], true);
			return (c != null) && c.IsExactlyValue(-2.0);
		}
		// fadd (fmul B, -2.0), A --> fsub A, (fadd B, B)
		if (IsFMulNegTwo(n0))
		{
			let b = n0[0];
			let add = mDAG.GetNode(ISD.FADD, loc, type, b, b);
			return mDAG.GetNode(ISD.FSUB, loc, type, n1, add);
		}
		// fadd A, (fmul B, -2.0) --> fsub A, (fadd B, B)
		if (IsFMulNegTwo(n1))
		{
			let b = n1[0];
			let add = mDAG.GetNode(ISD.FADD, loc, type, b, b);
			return mDAG.GetNode(ISD.FSUB, loc, type, n0, add);
		}
		// No FP constant should be created after legalization as Instruction
		// Selection pass has a hard time dealing with FP constants.
		let allowNewConst = mLevel < CombineLevel.AfterLegalizeDAG;
		// If nnan is enabled, fold lots of things.
		if (flags.Has(.NoNaNs) && allowNewConst)
		{
			// If allowed, fold (fadd (fneg x), x) -> 0.0
			if ((n0.Opcode == ISD.FNEG) && (n0[0] == n1))
				return mDAG.GetConstantFP(0.0, loc, type);
			// If allowed, fold (fadd x, (fneg x)) -> 0.0
			if ((n1.Opcode == ISD.FNEG) && (n1[0] == n0))
				return mDAG.GetConstantFP(0.0, loc, type);
		}
		// If reassoc and nsz, fold lots of things.
		// TODO: break out portions of the transformations below for which Unsafe is
		//       considered and which do not require both nsz and reassoc
		if (flags.Has(.AllowReassociation) && flags.Has(.NoSignedZeros) && allowNewConst)
		{
			// fadd (fadd x, c1), c2 -> fadd x, c1 + c2
			if (n1cfp && (n0.Opcode == ISD.FADD) && mDAG.IsConstantFPBuildVectorOrConstantFP(n0[1]))
			{
				let newC = mDAG.GetNode(ISD.FADD, loc, type, n0[1], n1);
				return mDAG.GetNode(ISD.FADD, loc, type, n0[0], newC);
			}
			// We can fold chains of FADD's of the same value into multiplications.
			// This transform is not safe in general because we are reducing the number
			// of rounding steps.
			if (mTLI.IsOperationLegalOrCustom(ISD.FMUL, type) && !n0cfp && !n1cfp)
			{
				if (n0.Opcode == ISD.FMUL)
				{
					let cfp00 = mDAG.IsConstantFPBuildVectorOrConstantFP(n0[0]);
					let cfp01 = mDAG.IsConstantFPBuildVectorOrConstantFP(n0[1]);
					// (fadd (fmul x, c), x) -> (fmul x, c+1)
					if (cfp01 && !cfp00 && (n0[0] == n1))
					{
						let newCFP = mDAG.GetNode(ISD.FADD, loc, type, n0[1], mDAG.GetConstantFP(1.0, loc, type));
						return mDAG.GetNode(ISD.FMUL, loc, type, n1, newCFP);
					}
					// (fadd (fmul x, c), (fadd x, x)) -> (fmul x, c+2)
					if (cfp01 && !cfp00 && (n1.Opcode == ISD.FADD) && (n1[0] == n1[1]) && (n0[0] == n1[0]))
					{
						let newCFP = mDAG.GetNode(ISD.FADD, loc, type, n0[1], mDAG.GetConstantFP(2.0, loc, type));
						return mDAG.GetNode(ISD.FMUL, loc, type, n0[0], newCFP);
					}
				}
				if (n1.Opcode == ISD.FMUL)
				{
					let cfp10 = mDAG.IsConstantFPBuildVectorOrConstantFP(n1[0]);
					let cfp11 = mDAG.IsConstantFPBuildVectorOrConstantFP(n1[1]);
					// (fadd x, (fmul x, c)) -> (fmul x, c+1)
					if (cfp11 && !cfp10 && (n1[0] == n0))
					{
						let newCFP = mDAG.GetNode(ISD.FADD, loc, type, n1[1], mDAG.GetConstantFP(1.0, loc, type));
						return mDAG.GetNode(ISD.FMUL, loc, type, n0, newCFP);
					}
					// (fadd (fadd x, x), (fmul x, c)) -> (fmul x, c+2)
					if (cfp11 && !cfp10 && (n0.Opcode == ISD.FADD) && (n0[0] == n0[1]) && (n1[0] == n0[0]))
					{
						let newCFP = mDAG.GetNode(ISD.FADD, loc, type, n1[1], mDAG.GetConstantFP(2.0, loc, type));
						return mDAG.GetNode(ISD.FMUL, loc, type, n1[0], newCFP);
					}
				}
				if (n0.Opcode == ISD.FADD)
				{
					let cfp00 = mDAG.IsConstantFPBuildVectorOrConstantFP(n0[0]);
					// (fadd (fadd x, x), x) -> (fmul x, 3.0)
					if (!cfp00 && (n0[0] == n0[1]) && (n0[0] == n1))
						return mDAG.GetNode(ISD.FMUL, loc, type, n1, mDAG.GetConstantFP(3.0, loc, type));
				}
				if (n1.Opcode == ISD.FADD)
				{
					let cfp10 = mDAG.IsConstantFPBuildVectorOrConstantFP(n1[0]);
					// (fadd x, (fadd x, x)) -> (fmul x, 3.0)
					if (!cfp10 && (n1[0] == n1[1]) && (n1[0] == n0))
						return mDAG.GetNode(ISD.FMUL, loc, type, n0, mDAG.GetConstantFP(3.0, loc, type));
				}
				// (fadd (fadd x, x), (fadd x, x)) -> (fmul x, 4.0)
				if ((n0.Opcode == ISD.FADD) && (n1.Opcode == ISD.FADD) && (n0[0] == n0[1]) && (n1[0] == n1[1]) && (n0[0] == n1[0]))
					return mDAG.GetNode(ISD.FMUL, loc, type, n0[0], mDAG.GetConstantFP(4.0, loc, type));
			}
		}
		// reassoc && nsz && AllowNewConst
		if (flags.Has(.AllowReassociation) && flags.Has(.NoSignedZeros))
		{
			// Fold fadd(vecreduce(x), vecreduce(y)) -> vecreduce(fadd(x, y))
			let sd = ReassociateReduction(ISD.VECREDUCE_FADD, ISD.FADD, loc, type, n0, n1, flags);
			if (sd.IsValid)
				return sd;
		}
		// FADD -> FMA combines:
		let fused = VisitFADDForFMACombine(n);
		if (fused.IsValid)
		{
			if (fused.Opcode != ISD.DELETED_NODE)
				AddToWorklist(fused.mNode);
			return fused;
		}
		return default;
	}

	SDValue VisitSTRICTFADD(SDNode n)
	{
		let chain = n[0];
		let n0 = n[1];
		let n1 = n[2];
		let type = n.GetType(0);
		let chainVT = n.GetType(1);
		SDLoc loc = n;
		let flagsInserter = scope SDFlagInserter(mDAG, n);
		// fold (strict_fadd A, (fneg B)) -> (strict_fsub A, B)
		if (!mLegalOperations || mTLI.IsOperationLegalOrCustom(ISD.STRICT_FSUB, type))
		{
			let negN1 = mTLI.GetCheaperNegatedExpression(n1, mDAG, mLegalOperations, mForCodeSize);
			if (negN1.IsValid)
				return mDAG.GetNode(ISD.STRICT_FSUB, loc, mDAG.GetVTList(type, chainVT), SDValue[?](chain, n0, negN1));
		}
		// fold (strict_fadd (fneg A), B) -> (strict_fsub B, A)
		if (!mLegalOperations || mTLI.IsOperationLegalOrCustom(ISD.STRICT_FSUB, type))
		{
			let negN0 = mTLI.GetCheaperNegatedExpression(n0, mDAG, mLegalOperations, mForCodeSize);
			if (negN0.IsValid)
				return mDAG.GetNode(ISD.STRICT_FSUB, loc, mDAG.GetVTList(type, chainVT), SDValue[?](chain, n1, negN0));
		}
		return default;
	}

	SDValue VisitFSUB(SDNode n)
	{
		let n0 = n[0];
		let n1 = n[1];
		let n0cfp = SDPattern.IsConstOrConstSplatFP(n0, true);
		let n1cfp = SDPattern.IsConstOrConstSplatFP(n1, true);
		let type = n.GetType(0);
		SDLoc loc = n;
		let flags = n.mFlags;
		let flagsInserter = scope SDFlagInserter(mDAG, n);
		let r = mDAG.SimplifyFPBinop(n.mOpcode, n0, n1, flags);
		if (r.IsValid)
			return r;
		// fold (fsub c1, c2) -> c1-c2
		let c = mDAG.FoldConstantArithmetic(ISD.FSUB, loc, type, SDValue[?](n0, n1));
		if (c.IsValid)
			return c;
		// fold vector ops
		if (type.IsVector)
		{
			let foldedVOp = SimplifyVBinOp(n, loc);
			if (foldedVOp.IsValid)
				return foldedVOp;
		}
		let newSel = FoldBinOpIntoSelect(n);
		if (newSel.IsValid)
			return newSel;
		// (fsub A, 0) -> A
		if ((n1cfp != null) && n1cfp.IsZero)
		{
			if (!n1cfp.IsNegative || flags.Has(.NoSignedZeros) || mDAG.CanIgnoreSignBitOfZero(SDValue(n, 0)))
				return n0;
		}
		if (n0 == n1)
		{
			// (fsub x, x) -> 0.0
			if (flags.Has(.NoNaNs))
				return mDAG.GetConstantFP(0.0f, loc, type);
		}
		// (fsub -0.0, N1) -> -N1
		if ((n0cfp != null) && n0cfp.IsZero)
		{
			if (n0cfp.IsNegative || flags.Has(.NoSignedZeros) || mDAG.CanIgnoreSignBitOfZero(SDValue(n, 0)))
			{
				// We cannot replace an FSUB(+-0.0,X) with FNEG(X) when denormals are
				// flushed to zero, unless all users treat denorms as zero (DAZ).
				// FIXME: This transform will change the sign of a NaN and the behavior
				// of a signaling NaN. It is only valid when a NoNaN flag is present.
				let denormMode = mDAG.GetDenormalMode(type);
				if (denormMode == DenormalMode.IEEE())
				{
					let negN1 = mTLI.GetNegatedExpression(n1, mDAG, mLegalOperations, mForCodeSize);
					if (negN1.IsValid)
						return negN1;
					if (!mLegalOperations || mTLI.IsOperationLegal(ISD.FNEG, type))
						return mDAG.GetNode(ISD.FNEG, loc, type, n1);
				}
			}
		}
		if (flags.Has(.AllowReassociation) && flags.Has(.NoSignedZeros) && (n1.Opcode == ISD.FADD))
		{
			// X - (X + Y) -> -Y
			if (n0 == n1.mNode[0])
				return mDAG.GetNode(ISD.FNEG, loc, type, n1.mNode[1]);
			// X - (Y + X) -> -Y
			if (n0 == n1.mNode[1])
				return mDAG.GetNode(ISD.FNEG, loc, type, n1.mNode[0]);
		}
		// fold (fsub A, (fneg B)) -> (fadd A, B)
		let negN1 = mTLI.GetNegatedExpression(n1, mDAG, mLegalOperations, mForCodeSize);
		if (negN1.IsValid)
			return mDAG.GetNode(ISD.FADD, loc, type, n0, negN1);
		// FSUB -> FMA combines:
		let fused = VisitFSUBForFMACombine(n);
		if (fused.IsValid)
		{
			AddToWorklist(fused.mNode);
			return fused;
		}
		return default;
	}

	/// Transform IEEE Floats:
	///      (fmul C, (uitofp Pow2))
	///          -> (bitcast_to_FP (add (bitcast_to_INT C), Log2(Pow2) << mantissa))
	///      (fdiv C, (uitofp Pow2))
	///          -> (bitcast_to_FP (sub (bitcast_to_INT C), Log2(Pow2) << mantissa))
	/// The rationale is fmul/fdiv by a power of 2 is just change the exponent, so
	/// there is no need for more than an add/sub.
	/// This is valid under the following circumstances:
	/// 1) We are dealing with IEEE floats
	/// 2) C is normal
	/// 3) The fmul/fdiv add/sub will not go outside of min/max exponent bounds.
	/// TODO: Much of this could also be used for generating `ldexp` on targets the
	/// prefer it.
	SDValue CombineFMulOrFDivWithIntPow2(SDNode n)
	{
		let type = n.GetType(0);
		if (!type.FloatKind.IsIEEELike)
			return default;
		SDValue constOp = default;
		SDValue pow2Op = default;
		int? mantissa = null;
		bool GetConstAndPow2Ops(int constOpIdx)
		{
			if ((constOpIdx == 1) && (n.mOpcode == ISD.FDIV))
				return false;
			constOp = SDPattern.PeekThroughBitcasts(n[constOpIdx]);
			pow2Op = n[1 - constOpIdx];
			if ((pow2Op.Opcode != ISD.UINT_TO_FP) && ((pow2Op.Opcode != ISD.SINT_TO_FP) || !(mDAG.ComputeKnownBits(pow2Op).IsNonNegative)))
				return false;
			pow2Op = pow2Op[0];
			// `Log2(Pow2Op) < Pow2Op.getScalarSizeInBits()`.
			// TODO: We could use knownbits to make this bound more precise.
			int maxExpChange = pow2Op.Type.ScalarBits;
			bool IsFPConstValid(ConstantFPSDNode cfp)
			{
				if (cfp == null)
					return false;
				let apf = cfp.APFValue;
				// Make sure we have normal constant.
				if (!apf.IsNormal)
					return false;
				// Make sure the floats exponent is within the bounds that this transform
				// produces bitwise equals value.
				let curExp = apf.Ilogb();
				// FMul by pow2 will only increase exponent.
				int minExp = (n.mOpcode == ISD.FMUL) ? curExp : (curExp - maxExpChange);
				// FDiv by pow2 will only decrease exponent.
				int maxExp = (n.mOpcode == ISD.FDIV) ? curExp : (curExp + maxExpChange);
				if ((minExp <= apf.mKind.MinExponent) || (maxExp >= apf.mKind.MaxExponent))
					return false;
				// Finally make sure we actually know the mantissa for the float type.
				int thisMantissa = apf.mKind.Precision - 1;
				if (!mantissa.HasValue)
					mantissa = thisMantissa;
				return (mantissa.Value == thisMantissa) && (thisMantissa > 0);
			}
			// TODO: We may be able to include undefs.
			return SDPattern.MatchUnaryFPPredicate(constOp, scope => IsFPConstValid);
		}
		if (!GetConstAndPow2Ops(0) && !GetConstAndPow2Ops(1))
			return default;
		if (!mTLI.OptimizeFMulOrFDivAsShiftAddBitcast(n, constOp, pow2Op))
			return default;
		// Get log2 after all other checks have taken place. This is because
		// BuildLogBase2 may create a new node.
		SDLoc loc = n;
		// Get Log2 type with same bitwidth as the float type (VT).
		var newIntVT = type.ChangeElementType(EVT.Integer(type.ScalarBits));
		let log2 = BuildLogBase2(pow2Op, loc, mDAG.IsKnownNeverZero(pow2Op), true, newIntVT);
		if (!log2.IsValid)
			return default;
		// Perform actual transform.
		let mantissaShiftCnt = mDAG.GetShiftAmountConstant((uint64)mantissa.Value, newIntVT, loc);
		// TODO: Sometimes Log2 is of form `(X + C)`. `(X + C) << C1` should fold to
		// `(X << C1) + (C << C1)`, but that isn't always the case because of the
		// cast. We could implement that by handle here to handle the casts.
		let shift = mDAG.GetNode(ISD.SHL, loc, newIntVT, log2, mantissaShiftCnt);
		let resAsInt = mDAG.GetNode((n.mOpcode == ISD.FMUL) ? ISD.ADD : ISD.SUB, loc, newIntVT, mDAG.GetBitcast(newIntVT, constOp), shift);
		let resAsFP = mDAG.GetBitcast(type, resAsInt);
		return resAsFP;
	}

	SDValue VisitFMUL(SDNode n)
	{
		let n0 = n[0];
		let n1 = n[1];
		let n1cfp = SDPattern.IsConstOrConstSplatFP(n1, true);
		let type = n.GetType(0);
		SDLoc loc = n;
		let flags = n.mFlags;
		let flagsInserter = scope SDFlagInserter(mDAG, n);
		let r = mDAG.SimplifyFPBinop(n.mOpcode, n0, n1, flags);
		if (r.IsValid)
			return r;
		// fold (fmul c1, c2) -> c1*c2
		let c = mDAG.FoldConstantArithmetic(ISD.FMUL, loc, type, SDValue[?](n0, n1));
		if (c.IsValid)
			return c;
		// canonicalize constant to RHS
		if (mDAG.IsConstantFPBuildVectorOrConstantFP(n0) && !mDAG.IsConstantFPBuildVectorOrConstantFP(n1))
			return mDAG.GetNode(ISD.FMUL, loc, type, n1, n0);
		// fold vector ops
		if (type.IsVector)
		{
			let foldedVOp = SimplifyVBinOp(n, loc);
			if (foldedVOp.IsValid)
				return foldedVOp;
		}
		let newSel = FoldBinOpIntoSelect(n);
		if (newSel.IsValid)
			return newSel;
		if (flags.Has(.AllowReassociation))
		{
			// fmul (fmul X, C1), C2 -> fmul X, C1 * C2
			if (mDAG.IsConstantFPBuildVectorOrConstantFP(n1) && (n0.Opcode == ISD.FMUL))
			{
				let n00 = n0[0];
				let n01 = n0[1];
				// Avoid an infinite loop by making sure that N00 is not a constant
				// (the inner multiply has not been constant folded yet).
				if (mDAG.IsConstantFPBuildVectorOrConstantFP(n01) && !mDAG.IsConstantFPBuildVectorOrConstantFP(n00))
				{
					let mulConsts = mDAG.GetNode(ISD.FMUL, loc, type, n01, n1);
					return mDAG.GetNode(ISD.FMUL, loc, type, n00, mulConsts);
				}
			}
			// Match a special-case: we convert X * 2.0 into fadd.
			// fmul (fadd X, X), C -> fmul X, 2.0 * C
			if ((n0.Opcode == ISD.FADD) && n0.HasOneUse && (n0[0] == n0[1]))
			{
				let two = mDAG.GetConstantFP(2.0, loc, type);
				let mulConsts = mDAG.GetNode(ISD.FMUL, loc, type, two, n1);
				return mDAG.GetNode(ISD.FMUL, loc, type, n0[0], mulConsts);
			}
			// Fold fmul(vecreduce(x), vecreduce(y)) -> vecreduce(fmul(x, y))
			let sd = ReassociateReduction(ISD.VECREDUCE_FMUL, ISD.FMUL, loc, type, n0, n1, flags);
			if (sd.IsValid)
				return sd;
		}
		// fold (fmul X, 2.0) -> (fadd X, X)
		if ((n1cfp != null) && n1cfp.IsExactlyValue(+2.0))
			return mDAG.GetNode(ISD.FADD, loc, type, n0, n0);
		// fold (fmul X, -1.0) -> (fsub -0.0, X)
		if ((n1cfp != null) && n1cfp.IsExactlyValue(-1.0))
		{
			if (!mLegalOperations || mTLI.IsOperationLegal(ISD.FSUB, type))
				return mDAG.GetNode(ISD.FSUB, loc, type, mDAG.GetConstantFP(-0.0, loc, type), n0, flags);
		}
		// -N0 * -N1 --> N0 * N1
		var costN0 = NegatibleCost.Expensive;
		var costN1 = NegatibleCost.Expensive;
		let negN0 = mTLI.GetNegatedExpression(n0, mDAG, mLegalOperations, mForCodeSize, ref costN0);
		if (negN0.IsValid)
		{
			let negN0Handle = scope HandleSDNode(negN0);
			let negN1 = mTLI.GetNegatedExpression(n1, mDAG, mLegalOperations, mForCodeSize, ref costN1);
			if (negN1.IsValid && ((costN0 == NegatibleCost.Cheaper) || (costN1 == NegatibleCost.Cheaper)))
				return mDAG.GetNode(ISD.FMUL, loc, type, negN0, negN1);
		}
		// fold (fmul X, (select (fcmp X > 0.0), -1.0, 1.0)) -> (fneg (fabs X))
		// fold (fmul X, (select (fcmp X > 0.0), 1.0, -1.0)) -> (fabs X)
		if (flags.Has(.NoNaNs) && flags.Has(.NoSignedZeros) && ((n0.Opcode == ISD.SELECT) || (n1.Opcode == ISD.SELECT)) &&
			mTLI.IsOperationLegal(ISD.FABS, type))
		{
			var select = n0;
			var x = n1;
			if (select.Opcode != ISD.SELECT)
				Swap!(select, x);
			let cond = select[0];
			var trueOpnd = select[1].mNode as ConstantFPSDNode;
			var falseOpnd = select[2].mNode as ConstantFPSDNode;
			if ((trueOpnd != null) && (falseOpnd != null) && (cond.Opcode == ISD.SETCC) && (cond[0] == x) && (cond[1].mNode is ConstantFPSDNode) &&
				((ConstantFPSDNode)cond[1].mNode).IsExactlyValue(0.0))
			{
				let cc = ((CondCodeSDNode)cond[2].mNode).mCondition;
				switch (cc)
				{
				case CondCode.SETOLT, CondCode.SETULT, CondCode.SETOLE, CondCode.SETULE, CondCode.SETLT, CondCode.SETLE:
					Swap!(trueOpnd, falseOpnd);
					fallthrough;
				case CondCode.SETOGT, CondCode.SETUGT, CondCode.SETOGE, CondCode.SETUGE, CondCode.SETGT, CondCode.SETGE:
					if (trueOpnd.IsExactlyValue(-1.0) && falseOpnd.IsExactlyValue(1.0) && mTLI.IsOperationLegal(ISD.FNEG, type))
						return mDAG.GetNode(ISD.FNEG, loc, type, mDAG.GetNode(ISD.FABS, loc, type, x));
					if (trueOpnd.IsExactlyValue(1.0) && falseOpnd.IsExactlyValue(-1.0))
						return mDAG.GetNode(ISD.FABS, loc, type, x);
				default:
					break;
				}
			}
		}
		// FMUL -> FMA combines:
		let fused = VisitFMULForFMADistributiveCombine(n);
		if (fused.IsValid)
		{
			AddToWorklist(fused.mNode);
			return fused;
		}
		// Don't do `combineFMulOrFDivWithIntPow2` until after FMUL -> FMA has been
		// able to run.
		let r = CombineFMulOrFDivWithIntPow2(n);
		if (r.IsValid)
			return r;
		return default;
	}

	SDValue VisitFMA(SDNode n, bool isVP = false)
	{
		var n0 = n[0];
		var n1 = n[1];
		var n2 = n[2];
		let n0cfp = n0.mNode as ConstantFPSDNode;
		let n1cfp = n1.mNode as ConstantFPSDNode;
		let n2cfp = n2.mNode as ConstantFPSDNode;
		let type = n.GetType(0);
		SDLoc loc = n;
		// FMA nodes have flags that propagate to the created nodes.
		let flagsInserter = scope SDFlagInserter(mDAG, n);
		let matcher = MatchContext(mDAG, n, isVP);
		// Constant fold FMA.
		let c = mDAG.FoldConstantArithmetic(n.mOpcode, loc, type, SDValue[?](n0, n1, n2));
		if (c.IsValid)
			return c;
		// (-N0 * -N1) + N2 --> (N0 * N1) + N2
		var costN0 = NegatibleCost.Expensive;
		var costN1 = NegatibleCost.Expensive;
		let negN0 = mTLI.GetNegatedExpression(n0, mDAG, mLegalOperations, mForCodeSize, ref costN0);
		if (negN0.IsValid)
		{
			let negN0Handle = scope HandleSDNode(negN0);
			let negN1 = mTLI.GetNegatedExpression(n1, mDAG, mLegalOperations, mForCodeSize, ref costN1);
			if (negN1.IsValid && ((costN0 == NegatibleCost.Cheaper) || (costN1 == NegatibleCost.Cheaper)))
				return matcher.GetNode(ISD.FMA, loc, type, negN0, negN1, n2);
		}
		if (n.mFlags.Has(.NoNaNs) && n.mFlags.Has(.NoInfs))
		{
			if (n.mFlags.Has(.NoSignedZeros) || ((n2cfp != null) && !n2cfp.IsExactlyValue(-0.0)))
			{
				if ((n0cfp != null) && n0cfp.IsZero)
					return n2;
				if ((n1cfp != null) && n1cfp.IsZero)
					return n2;
			}
		}
		// FIXME: Support splat of constant.
		if ((n0cfp != null) && n0cfp.IsExactlyValue(1.0))
			return matcher.GetNode(ISD.FADD, loc, type, n1, n2);
		if ((n1cfp != null) && n1cfp.IsExactlyValue(1.0))
			return matcher.GetNode(ISD.FADD, loc, type, n0, n2);
		// Canonicalize (fma c, x, y) -> (fma x, c, y)
		if (mDAG.IsConstantFPBuildVectorOrConstantFP(n0) && !mDAG.IsConstantFPBuildVectorOrConstantFP(n1))
			return matcher.GetNode(ISD.FMA, loc, type, n1, n0, n2);
		let canReassociate = n.mFlags.Has(.AllowReassociation);
		if (canReassociate)
		{
			// (fma x, c1, (fmul x, c2)) -> (fmul x, c1+c2)
			if (matcher.Match(n2, ISD.FMUL) && (n0 == n2[0]) && mDAG.IsConstantFPBuildVectorOrConstantFP(n1) && mDAG.IsConstantFPBuildVectorOrConstantFP(n2[1]))
				return matcher.GetNode(ISD.FMUL, loc, type, n0, matcher.GetNode(ISD.FADD, loc, type, n1, n2[1]));
			// (fma (fmul x, c1), c2, y) -> (fma x, c1*c2, y)
			if (matcher.Match(n0, ISD.FMUL) && mDAG.IsConstantFPBuildVectorOrConstantFP(n1) && mDAG.IsConstantFPBuildVectorOrConstantFP(n0[1]))
				return matcher.GetNode(ISD.FMA, loc, type, n0[0], matcher.GetNode(ISD.FMUL, loc, type, n1, n0[1]), n2);
		}
		// (fma x, -1, y) -> (fadd (fneg x), y)
		// FIXME: Support splat of constant.
		if (n1cfp != null)
		{
			if (n1cfp.IsExactlyValue(1.0))
				return matcher.GetNode(ISD.FADD, loc, type, n0, n2);
			if (n1cfp.IsExactlyValue(-1.0) && (!mLegalOperations || mTLI.IsOperationLegal(ISD.FNEG, type)))
			{
				let rhsNeg = matcher.GetNode(ISD.FNEG, loc, type, n0);
				AddToWorklist(rhsNeg.mNode);
				return matcher.GetNode(ISD.FADD, loc, type, n2, rhsNeg);
			}
			// fma (fneg x), K, y -> fma x -K, y
			if (matcher.Match(n0, ISD.FNEG) && (mTLI.IsOperationLegal(ISD.ConstantFP, type) || (n1.HasOneUse &&
				!mTLI.IsFPImmLegal(n1cfp.APFValue))))
				return matcher.GetNode(ISD.FMA, loc, type, n0[0], matcher.GetNode(ISD.FNEG, loc, type, n1), n2);
		}
		// FIXME: Support splat of constant.
		if (canReassociate)
		{
			// (fma x, c, x) -> (fmul x, (c+1))
			if ((n1cfp != null) && (n0 == n2))
				return matcher.GetNode(ISD.FMUL, loc, type, n0, matcher.GetNode(ISD.FADD, loc, type, n1, mDAG.GetConstantFP(1.0, loc, type)));
			// (fma x, c, (fneg x)) -> (fmul x, (c-1))
			if ((n1cfp != null) && matcher.Match(n2, ISD.FNEG) && (n2[0] == n0))
				return matcher.GetNode(ISD.FMUL, loc, type, n0, matcher.GetNode(ISD.FADD, loc, type, n1, mDAG.GetConstantFP(-1.0, loc, type)));
		}
		// fold ((fma (fneg X), Y, (fneg Z)) -> fneg (fma X, Y, Z))
		// fold ((fma X, (fneg Y), (fneg Z)) -> fneg (fma X, Y, Z))
		if (!mTLI.IsFNegFree(type))
		{
			let neg = mTLI.GetCheaperNegatedExpression(SDValue(n, 0), mDAG, mLegalOperations, mForCodeSize);
			if (neg.IsValid)
				return matcher.GetNode(ISD.FNEG, loc, type, neg);
		}
		return default;
	}

	SDValue VisitFMAD(SDNode n)
	{
		let n0 = n[0];
		let n1 = n[1];
		let n2 = n[2];
		let type = n.GetType(0);
		SDLoc loc = n;
		// Constant fold FMAD.
		let c = mDAG.FoldConstantArithmetic(ISD.FMAD, loc, type, SDValue[?](n0, n1, n2));
		if (c.IsValid)
			return c;
		return default;
	}

	SDValue VisitFMULADD(SDNode n)
	{
		let n0 = n[0];
		let n1 = n[1];
		let n2 = n[2];
		let type = n.GetType(0);
		SDLoc loc = n;
		// Constant fold FMULADD.
		let c = mDAG.FoldConstantArithmetic(ISD.FMULADD, loc, type, SDValue[?](n0, n1, n2));
		if (c.IsValid)
			return c;
		return default;
	}

	/// Combine multiple FDIVs with the same divisor into multiple FMULs by the
	/// reciprocal.
	/// E.g., (a / D; b / D;) -> (recip = 1.0 / D; a * recip; b * recip)
	/// Notice that this is not always beneficial. One reason is different targets
	/// may have different costs for FDIV and FMUL, so sometimes the cost of two
	/// FDIVs may be lower than the cost of one FDIV and two FMULs. Another reason
	/// is the critical path is increased from "one FDIV" to "one FDIV + one FMUL".
	SDValue CombineRepeatedFPDivisors(SDNode n)
	{
		// TODO: Limit this transform based on optsize/minsize - it always creates at
		//       least 1 extra instruction. But the perf win may be substantial enough
		//       that only minsize should restrict this.
		let flags = n.mFlags;
		if (mLegalDAG || !flags.Has(.AllowReciprocal))
			return default;
		// Skip if current node is a reciprocal/fneg-reciprocal.
		let n0 = n[0];
		let n1 = n[1];
		let n0cfp = SDPattern.IsConstOrConstSplatFP(n0, true);
		if ((n0cfp != null) && (n0cfp.IsExactlyValue(1.0) || n0cfp.IsExactlyValue(-1.0)))
			return default;
		// Exit early if the target does not want this transform or if there can't
		// possibly be enough uses of the divisor to make the transform worthwhile.
		let minUses = mTLI.CombineRepeatedFPDivisors();
		// For splat vectors, scale the number of uses by the splat factor. If we can
		// convert the division into a scalar op, that will likely be much faster.
		int numElts = 1;
		let type = n.GetType(0);
		if (type.IsVector && mDAG.IsSplatValue(n1))
			numElts = type.Count;
		if ((minUses == 0) || ((n1.mNode.UseCount * numElts) < minUses))
			return default;
		// Find all FDIV users of the same divisor.
		// Use a set because duplicates may be present in the user list.
		let users = scope SetVector<SDNode>();
		for (let u in n1.mNode.Users)
		{
			if ((u.mOpcode == ISD.FDIV) && (u[1] == n1))
			{
				// Skip X/sqrt(X) that has not been simplified to sqrt(X) yet.
				if ((u[1].Opcode == ISD.FSQRT) && (u[0] == u[1][0]) && u.mFlags.Has(.AllowReassociation) && u.mFlags.Has(.NoSignedZeros))
					continue;
				// This division is eligible for optimization only if global unsafe math
				// is enabled or if this division allows reciprocal formation.
				if (u.mFlags.Has(.AllowReciprocal))
					users.Add(u);
			}
		}
		// Now that we have the actual number of divisor uses, make sure it meets
		// the minimum threshold specified by the target.
		if ((users.Count * numElts) < minUses)
			return default;
		SDLoc loc = n;
		let fpOne = mDAG.GetConstantFP(1.0, loc, type);
		let reciprocal = mDAG.GetNode(ISD.FDIV, loc, type, fpOne, n1, flags);
		// Dividend / Divisor -> Dividend * Reciprocal
		for (let u in users)
		{
			let dividend = u[0];
			if (dividend != fpOne)
			{
				let newNode = mDAG.GetNode(ISD.FMUL, u, type, dividend, reciprocal, flags);
				CombineTo(u, newNode);
			}
			else if (u != reciprocal.mNode)
			{
				// In the absence of fast-math-flags, this user node is always the
				// same node as Reciprocal, but with FMF they may be different nodes.
				CombineTo(u, reciprocal);
			}
		}
		return SDValue(n, 0);
		// N was replaced.
	}

	SDValue VisitFDIV(SDNode n)
	{
		let n0 = n[0];
		let n1 = n[1];
		let type = n.GetType(0);
		SDLoc loc = n;
		let flags = n.mFlags;
		let flagsInserter = scope SDFlagInserter(mDAG, n);
		let r = mDAG.SimplifyFPBinop(n.mOpcode, n0, n1, flags);
		if (r.IsValid)
			return r;
		// fold (fdiv c1, c2) -> c1/c2
		let c = mDAG.FoldConstantArithmetic(ISD.FDIV, loc, type, SDValue[?](n0, n1));
		if (c.IsValid)
			return c;
		// fold vector ops
		if (type.IsVector)
		{
			let foldedVOp = SimplifyVBinOp(n, loc);
			if (foldedVOp.IsValid)
				return foldedVOp;
		}
		let newSel = FoldBinOpIntoSelect(n);
		if (newSel.IsValid)
			return newSel;
		let v = CombineRepeatedFPDivisors(n);
		if (v.IsValid)
			return v;
		// fold (fdiv X, c2) -> (fmul X, 1/c2) if there is no loss in precision, or
		// the loss is acceptable with AllowReciprocal.
		let n1cfp = SDPattern.IsConstOrConstSplatFP(n1, true);
		if (n1cfp != null)
		{
			// Compute the reciprocal 1.0 / c2.
			let n1apf = n1cfp.APFValue;
			var recip = APFloat.One(n1apf.mKind);
			let st = recip.DivStatus(n1apf, .NearestTiesToEven);
			// Only do the transform if the reciprocal is a legal fp immediate that
			// isn't too nasty (eg NaN, denormal, ...).
			if ((((st == FloatStatus.OK) && !recip.IsDenormal) || ((st == FloatStatus.Inexact) && flags.Has(.AllowReciprocal))) &&
				(!mLegalOperations || mTLI.IsOperationLegal(ISD.ConstantFP, type) || mTLI.IsFPImmLegal(recip)))
				return mDAG.GetNode(ISD.FMUL, loc, type, n0, mDAG.GetConstantFP(recip, loc, type));
		}
		if (flags.Has(.AllowReciprocal))
		{
			// If this FDIV is part of a reciprocal square root, it may be folded
			// into a target-specific square root estimate instruction.
			let n1AllowReciprocal = n1.mNode.mFlags.Has(.AllowReciprocal);
			if (n1.Opcode == ISD.FSQRT)
			{
				let rv = BuildRsqrtEstimate(n1[0]);
				if (rv.IsValid)
					return mDAG.GetNode(ISD.FMUL, loc, type, n0, rv);
			}
			else if ((n1.Opcode == ISD.FP_EXTEND) && (n1[0].Opcode == ISD.FSQRT) && n1AllowReciprocal)
			{
				var rv = BuildRsqrtEstimate(n1[0][0]);
				if (rv.IsValid)
				{
					rv = mDAG.GetNode(ISD.FP_EXTEND, n1, type, rv);
					AddToWorklist(rv.mNode);
					return mDAG.GetNode(ISD.FMUL, loc, type, n0, rv);
				}
			}
			else if ((n1.Opcode == ISD.FP_ROUND) && (n1[0].Opcode == ISD.FSQRT))
			{
				var rv = BuildRsqrtEstimate(n1[0][0]);
				if (rv.IsValid)
				{
					rv = mDAG.GetNode(ISD.FP_ROUND, n1, type, rv, n1[1]);
					AddToWorklist(rv.mNode);
					return mDAG.GetNode(ISD.FMUL, loc, type, n0, rv);
				}
			}
			else if (n1.Opcode == ISD.FMUL)
			{
				// Look through an FMUL. Even though this won't remove the FDIV directly,
				// it's still worthwhile to get rid of the FSQRT if possible.
				SDValue sqrt = default;
				SDValue y = default;
				if (n1[0].Opcode == ISD.FSQRT)
				{
					sqrt = n1[0];
					y = n1[1];
				}
				else if (n1[1].Opcode == ISD.FSQRT)
				{
					sqrt = n1[1];
					y = n1[0];
				}
				if (sqrt.mNode != null)
				{
					// If the other multiply operand is known positive, pull it into the
					// sqrt. That will eliminate the division if we convert to an estimate.
					if (flags.Has(.AllowReassociation) && n1.HasOneUse && n1.mNode.mFlags.Has(.AllowReassociation) && sqrt.HasOneUse)
					{
						SDValue a = default;
						if ((y.Opcode == ISD.FABS) && y.HasOneUse)
							a = y[0];
						else if (y == sqrt[0])
							a = y;
						if (a.IsValid)
						{
							// X / (fabs(A) * sqrt(Z)) --> X / sqrt(A*A*Z) --> X * rsqrt(A*A*Z)
							// X / (A * sqrt(A))       --> X / sqrt(A*A*A) --> X * rsqrt(A*A*A)
							let aa = mDAG.GetNode(ISD.FMUL, loc, type, a, a);
							let aaz = mDAG.GetNode(ISD.FMUL, loc, type, aa, sqrt[0]);
							let rsqrt = BuildRsqrtEstimate(aaz);
							if (rsqrt.IsValid)
								return mDAG.GetNode(ISD.FMUL, loc, type, n0, rsqrt);
							// Estimate creation failed. Clean up speculatively created nodes.
							RecursivelyDeleteUnusedNodes(aaz.mNode);
						}
					}
					// We found a FSQRT, so try to make this fold:
					// X / (Y * sqrt(Z)) -> X * (rsqrt(Z) / Y)
					let rsqrt = BuildRsqrtEstimate(sqrt[0]);
					if (rsqrt.IsValid)
					{
						let div = mDAG.GetNode(ISD.FDIV, n1, type, rsqrt, y);
						AddToWorklist(div.mNode);
						return mDAG.GetNode(ISD.FMUL, loc, type, n0, div);
					}
				}
			}
			// Fold into a reciprocal estimate and multiply instead of a real divide.
			if (flags.Has(.NoInfs))
			{
				let rv = BuildDivEstimate(n0, n1, flags);
				if (rv.IsValid)
					return rv;
			}
		}
		// Fold X/Sqrt(X) -> Sqrt(X)
		if ((flags.Has(.NoSignedZeros) || mDAG.CanIgnoreSignBitOfZero(SDValue(n, 0))) && flags.Has(.AllowReassociation))
		{
			if ((n1.Opcode == ISD.FSQRT) && (n0 == n1[0]))
				return n1;
		}
		// (fdiv (fneg X), (fneg Y)) -> (fdiv X, Y)
		var costN0 = NegatibleCost.Expensive;
		var costN1 = NegatibleCost.Expensive;
		let negN0 = mTLI.GetNegatedExpression(n0, mDAG, mLegalOperations, mForCodeSize, ref costN0);
		if (negN0.IsValid)
		{
			let negN0Handle = scope HandleSDNode(negN0);
			let negN1 = mTLI.GetNegatedExpression(n1, mDAG, mLegalOperations, mForCodeSize, ref costN1);
			if (negN1.IsValid && ((costN0 == NegatibleCost.Cheaper) || (costN1 == NegatibleCost.Cheaper)))
				return mDAG.GetNode(ISD.FDIV, loc, type, negN0, negN1);
		}
		let r = CombineFMulOrFDivWithIntPow2(n);
		if (r.IsValid)
			return r;
		return default;
	}

	SDValue VisitFREM(SDNode n)
	{
		let n0 = n[0];
		let n1 = n[1];
		let type = n.GetType(0);
		let flags = n.mFlags;
		let flagsInserter = scope SDFlagInserter(mDAG, n);
		SDLoc loc = n;
		let r = mDAG.SimplifyFPBinop(n.mOpcode, n0, n1, flags);
		if (r.IsValid)
			return r;
		// fold (frem c1, c2) -> fmod(c1,c2)
		let c = mDAG.FoldConstantArithmetic(ISD.FREM, loc, type, SDValue[?](n0, n1));
		if (c.IsValid)
			return c;
		let newSel = FoldBinOpIntoSelect(n);
		if (newSel.IsValid)
			return newSel;
		// Lower frem N0, N1 => x - trunc(N0 / N1) * N1, providing N1 is an integer
		// power of 2.
		if (!mTLI.IsOperationLegal(ISD.FREM, type) && mTLI.IsOperationLegalOrCustom(ISD.FMUL, type) && mTLI.IsOperationLegalOrCustom(ISD.FDIV, type) &&
			mTLI.IsOperationLegalOrCustom(ISD.FTRUNC, type) && mDAG.IsKnownToBeAPowerOfTwoFP(n1))
		{
			let needsCopySign = !flags.Has(.NoSignedZeros) && !mDAG.CanIgnoreSignBitOfZero(SDValue(n, 0)) && !mDAG.CannotBeOrderedNegativeFP(n0);
			let div = mDAG.GetNode(ISD.FDIV, loc, type, n0, n1);
			let rnd = mDAG.GetNode(ISD.FTRUNC, loc, type, div);
			SDValue mla = default;
			if (mTLI.IsFMAFasterThanFMulAndFAdd(mDAG.mMF, type))
				mla = mDAG.GetNode(ISD.FMA, loc, type, mDAG.GetNode(ISD.FNEG, loc, type, rnd), n1, n0);
			else
			{
				let mul = mDAG.GetNode(ISD.FMUL, loc, type, rnd, n1);
				mla = mDAG.GetNode(ISD.FSUB, loc, type, n0, mul);
			}
			return needsCopySign ? mDAG.GetNode(ISD.FCOPYSIGN, loc, type, mla, n0) : mla;
		}
		return default;
	}

	SDValue VisitFSQRT(SDNode n)
	{
		let flags = n.mFlags;
		// Require 'ninf' flag since sqrt(+Inf) = +Inf, but the estimation goes as:
		// sqrt(+Inf) == rsqrt(+Inf) * +Inf = 0 * +Inf = NaN
		if (!flags.Has(.ApproximateFuncs) || !flags.Has(.NoInfs))
			return default;
		let n0 = n[0];
		if (mTLI.IsFsqrtCheap(n0, mDAG))
			return default;
		// FSQRT nodes have flags that propagate to the created nodes.
		let flagInserter = scope SDFlagInserter(mDAG, flags);
		// TODO: If this is N0/sqrt(N0), and we reach this node before trying to
		//       transform the fdiv, we may produce a sub-optimal estimate sequence
		//       because the reciprocal calculation may not have to filter out a
		//       0.0 input.
		return BuildSqrtEstimate(n0);
	}
}
