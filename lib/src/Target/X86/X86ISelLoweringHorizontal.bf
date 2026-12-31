// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/Target/X86/X86ISelLowering.cpp
using System;
using System.Collections;
using BeefLLVM.ADT;
using BeefLLVM.IR;
using BeefLLVM.Analysis;
using BeefLLVM.CodeGen;
using BeefLLVM.MC;
using BeefLLVM.Support;
using static BeefLLVM.CodeGen.SDPatternMatch;

namespace BeefLLVM.Target;

extension X86TargetLowering
{
	static bool IsHorizOp(int32 opcode)
	{
		switch (opcode)
		{
		case X86ISD.PACKSS, X86ISD.PACKUS, X86ISD.FHADD, X86ISD.FHSUB, X86ISD.HADD, X86ISD.HSUB, X86ISD.HADDS, X86ISD.HSUBS:
			return true;
		}
		return false;
	}

	/// This is a helper function of LowerToHorizontalOp().
	/// This function checks that the build_vector \p N in input implements a
	/// 128-bit partial horizontal operation on a 256-bit vector, but that operation
	/// may not match the layout of an x86 256-bit horizontal instruction.
	/// In other words, if this returns true, then some extraction/insertion will
	/// be required to produce a valid horizontal instruction.
	/// Parameter \p Opcode defines the kind of horizontal operation to match.
	/// For example, if \p Opcode is equal to ISD::ADD, then this function
	/// checks if \p N implements a horizontal arithmetic add; if instead \p Opcode
	/// is equal to ISD::SUB, then this function checks if this is a horizontal
	/// arithmetic sub.
	/// This function only analyzes elements of \p N whose indices are
	/// in range [BaseIdx, LastIdx).
	/// TODO: This function was originally used to match both real and fake partial
	/// horizontal operations, but the index-matching logic is incorrect for that.
	/// See the corrected implementation in isHopBuildVector(). Can we reduce this
	/// code because it is only used for partial h-op matching now?
	static bool IsHorizontalBinOpPart(BuildVectorSDNode n, int32 opcode, SDLoc loc, SelectionDAG dag, int baseIdx, int lastIdx, ref SDValue v0, ref SDValue v1)
	{
		let type = n.GetType(0);
		let isCommutable = (opcode == ISD.ADD) || (opcode == ISD.FADD);
		var canFold = true;
		var expectedVExtractIdx = baseIdx;
		int numElts = lastIdx - baseIdx;
		v0 = dag.GetUndef(type);
		v1 = dag.GetUndef(type);
		// Check if N implements a horizontal binop.
		let e = numElts;
		for (int i = 0; (i != e) && canFold; i++)
		{
			let op = n[i + baseIdx];
			// Skip UNDEFs.
			if (op.mNode.IsUndef)
			{
				// Update the expected vector extract index.
				if ((i * 2) == numElts)
					expectedVExtractIdx = baseIdx;
				expectedVExtractIdx += 2;
				continue;
			}
			canFold = (op.mNode.mOpcode == opcode) && op.mNode.HasOneUse;
			if (!canFold)
				break;
			let op0 = op[0];
			let op1 = op[1];
			// Try to match the following pattern:
			// (BINOP (extract_vector_elt A, I), (extract_vector_elt A, I+1))
			canFold = (op0.Opcode == ISD.EXTRACT_VECTOR_ELT) && (op1.Opcode == ISD.EXTRACT_VECTOR_ELT) && (op0[0] == op1[0]) && (op0[1].mNode is ConstantSDNode) &&
				(op1[1].mNode is ConstantSDNode);
			if (!canFold)
				break;
			int i0 = (int)op0.GetConstantOperand(1);
			int i1 = (int)op1.GetConstantOperand(1);
			if ((i * 2) < numElts)
			{
				if (v0.IsUndef)
				{
					v0 = op0[0];
					if (v0.Type != type)
						return false;
				}
			}
			else
			{
				if (v1.IsUndef)
				{
					v1 = op0[0];
					if (v1.Type != type)
						return false;
				}
				if ((i * 2) == numElts)
					expectedVExtractIdx = baseIdx;
			}
			let expected = ((i * 2) < numElts) ? v0 : v1;
			if (i0 == expectedVExtractIdx)
				canFold = (i1 == (i0 + 1)) && (op0[0] == expected);
			else if (isCommutable && (i1 == expectedVExtractIdx))
			{
				// Try to match the following dag sequence:
				// (BINOP (extract_vector_elt A, I+1), (extract_vector_elt A, I))
				canFold = (i0 == (i1 + 1)) && (op1[0] == expected);
			}
			else
				canFold = false;
			expectedVExtractIdx += 2;
		}
		return canFold;
	}

	/// Emit a sequence of two 128-bit horizontal add/sub followed by
	/// a concat_vector.
	/// This is a helper function of LowerToHorizontalOp().
	/// This function expects two 256-bit vectors called V0 and V1.
	/// At first, each vector is split into two separate 128-bit vectors.
	/// Then, the resulting 128-bit vectors are used to implement two
	/// horizontal binary operations.
	/// The kind of horizontal binary operation is defined by \p X86Opcode.
	/// \p Mode specifies how the 128-bit parts of V0 and V1 are passed in input to
	/// the two new horizontal binop.
	/// When Mode is set, the first horizontal binop dag node would take as input
	/// the lower 128-bit of V0 and the upper 128-bit of V0. The second
	/// horizontal binop dag node would take as input the lower 128-bit of V1
	/// and the upper 128-bit of V1.
	///   Example:
	///     HADD V0_LO, V0_HI
	///     HADD V1_LO, V1_HI
	/// Otherwise, the first horizontal binop dag node takes as input the lower
	/// 128-bit of V0 and the lower 128-bit of V1, and the second horizontal binop
	/// dag node takes the upper 128-bit of V0 and the upper 128-bit of V1.
	///   Example:
	///     HADD V0_LO, V1_LO
	///     HADD V0_HI, V1_HI
	/// If \p isUndefLO is set, then the algorithm propagates UNDEF to the lower
	/// 128-bits of the result. If \p isUndefHI is set, then UNDEF is propagated to
	/// the upper 128-bits of the result.
	static SDValue ExpandHorizontalBinOp(SDValue v0, SDValue v1, SDLoc loc, SelectionDAG dag, int32 x86Opcode, bool mode, bool isUndefLO, bool isUndefHI)
	{
		let type = v0.SimpleType;
		let numElts = type.Count;
		let v0Lo = Extract128BitVector(v0, 0, dag, loc);
		let v0Hi = Extract128BitVector(v0, numElts / 2, dag, loc);
		let v1Lo = Extract128BitVector(v1, 0, dag, loc);
		let v1Hi = Extract128BitVector(v1, numElts / 2, dag, loc);
		let newVT = v0Lo.SimpleType;
		var lo = dag.GetUndef(newVT);
		var hi = dag.GetUndef(newVT);
		if (mode)
		{
			// Don't emit a horizontal binop if the result is expected to be UNDEF.
			if (!isUndefLO && !v0.mNode.IsUndef)
				lo = dag.GetNode(x86Opcode, loc, newVT, v0Lo, v0Hi);
			if (!isUndefHI && !v1.mNode.IsUndef)
				hi = dag.GetNode(x86Opcode, loc, newVT, v1Lo, v1Hi);
		}
		else
		{
			// Don't emit a horizontal binop if the result is expected to be UNDEF.
			if (!isUndefLO && (!v0Lo.mNode.IsUndef || !v1Lo.mNode.IsUndef))
				lo = dag.GetNode(x86Opcode, loc, newVT, v0Lo, v1Lo);
			if (!isUndefHI && (!v0Hi.mNode.IsUndef || !v1Hi.mNode.IsUndef))
				hi = dag.GetNode(x86Opcode, loc, newVT, v0Hi, v1Hi);
		}
		return dag.GetNode(ISD.CONCAT_VECTORS, loc, type, lo, hi);
	}

	/// Returns true iff \p BV builds a vector with the result equivalent to
	/// the result of ADDSUB/SUBADD operation.
	/// If true is returned then the operands of ADDSUB = Opnd0 +- Opnd1
	/// (SUBADD = Opnd0 -+ Opnd1) operation are written to the parameters
	/// \p Opnd0 and \p Opnd1.
	static bool IsAddSubOrSubAdd(BuildVectorSDNode bv, X86Subtarget subtarget, SelectionDAG dag, ref SDValue opnd0, ref SDValue opnd1, ref int numExtracts,
		ref bool isSubAdd, ref bool hasAllowContract)
	{
		let type = bv.GetSimpleType(0);
		if (!subtarget.HasSSE3 || !type.IsFloatingPoint)
			return false;
		let numElts = type.Count;
		var inVec0 = dag.GetUndef(type);
		var inVec1 = dag.GetUndef(type);
		numExtracts = 0;
		hasAllowContract = numElts != 0;
		// Odd-numbered elements in the input build vector are obtained from
		// adding/subtracting two integer/float elements.
		// Even-numbered elements in the input build vector are obtained from
		// subtracting/adding two integer/float elements.
		int32[?] opc = .(0, 0);
		let e = numElts;
		for (int i = 0; i != e; i++)
		{
			let op = bv[i];
			// Skip 'undef' values.
			int32 opcode = op.Opcode;
			if (opcode == ISD.UNDEF)
				continue;
			// Early exit if we found an unexpected opcode.
			if ((opcode != ISD.FADD) && (opcode != ISD.FSUB))
				return false;
			var op0 = op[0];
			var op1 = op[1];
			// Try to match the following pattern:
			// (BINOP (extract_vector_elt A, i), (extract_vector_elt B, i))
			// Early exit if we cannot match that sequence.
			if (!SDMatch(op0, m_ExtractElt(m_SpecificVT(type), m_SpecificInt((uint64)i))) ||
				!SDMatch(op1, m_ExtractElt(m_SpecificVT(type), m_SpecificInt((uint64)i))))
				return false;
			// We found a valid add/sub node, make sure its the same opcode as previous
			// elements for this parity.
			if ((opc[i % 2] != 0) && (opc[i % 2] != opcode))
				return false;
			opc[i % 2] = opcode;
			// Update InVec0 and InVec1.
			if (inVec0.IsUndef)
				inVec0 = op0[0];
			if (inVec1.IsUndef)
				inVec1 = op1[0];
			// Make sure that operands in input to each add/sub node always
			// come from a same pair of vectors.
			if (inVec0 != op0[0])
			{
				if (opcode == ISD.FSUB)
					return false;
				// FADD is commutable. Try to commute the operands
				// and then test again.
				Swap!(op0, op1);
				if (inVec0 != op0[0])
					return false;
			}
			if (inVec1 != op1[0])
				return false;
			// Increment the number of extractions done.
			numExtracts++;
			hasAllowContract &= op.mNode.mFlags.Has(.AllowContract);
		}
		// Ensure we have found an opcode for both parities and that they are
		// different. Don't try to fold this build_vector into an ADDSUB/SUBADD if the
		// inputs are undef.
		if ((opc[0] == 0) || (opc[1] == 0) || (opc[0] == opc[1]) || inVec0.IsUndef || inVec1.IsUndef)
			return false;
		isSubAdd = opc[0] == ISD.FADD;
		opnd0 = inVec0;
		opnd1 = inVec1;
		return true;
	}

	/// Returns true if is possible to fold MUL and an idiom that has already been
	/// recognized as ADDSUB/SUBADD(\p Opnd0, \p Opnd1) into
	/// FMADDSUB/FMSUBADD(x, y, \p Opnd1). If (and only if) true is returned, the
	/// operands of FMADDSUB/FMSUBADD are written to parameters \p Opnd0, \p Opnd1, \p Opnd2.
	/// Prior to calling this function it should be known that there is some
	/// SDNode that potentially can be replaced with an X86ISD::ADDSUB operation
	/// using \p Opnd0 and \p Opnd1 as operands. Also, this method is called
	/// before replacement of such SDNode with ADDSUB operation. Thus the number
	/// of \p Opnd0 uses is expected to be equal to 2.
	/// For example, this function may be called for the following IR:
	///    %AB = fmul fast <2 x double> %A, %B
	///    %Sub = fsub fast <2 x double> %AB, %C
	///    %Add = fadd fast <2 x double> %AB, %C
	///    %Addsub = shufflevector <2 x double> %Sub, <2 x double> %Add,
	///                            <2 x i32> <i32 0, i32 3>
	/// There is a def for %Addsub here, which potentially can be replaced by
	/// X86ISD::ADDSUB operation:
	///    %Addsub = X86ISD::ADDSUB %AB, %C
	/// and such ADDSUB can further be replaced with FMADDSUB:
	///    %Addsub = FMADDSUB %A, %B, %C.
	/// The main reason why this method is called before the replacement of the
	/// recognized ADDSUB idiom with ADDSUB operation is that such replacement
	/// is illegal sometimes. E.g. 512-bit ADDSUB is not available, while 512-bit
	/// FMADDSUB is.
	static bool IsFMAddSubOrFMSubAdd(X86Subtarget subtarget, SelectionDAG dag, ref SDValue opnd0, ref SDValue opnd1, ref SDValue opnd2, int expectedUses,
		bool allowSubAddOrAddSubContract)
	{
		if ((opnd0.Opcode != ISD.FMUL) || !opnd0.mNode.HasNUsesOfValue(expectedUses, 0) || !subtarget.HasAnyFMA)
			return false;
		// FIXME: These checks must match the similar ones in
		// DAGCombiner::visitFADDForFMACombine. It would be good to have one
		// function that would answer if it is Ok to fuse MUL + ADD to FMADD
		// or MUL + ADDSUB to FMADDSUB.
		let allowFusion = allowSubAddOrAddSubContract && opnd0.mNode.mFlags.Has(.AllowContract);
		if (!allowFusion)
			return false;
		opnd2 = opnd1;
		opnd1 = opnd0[1];
		opnd0 = opnd0[0];
		return true;
	}

	/// Try to fold a build_vector that performs an 'addsub' or 'fmaddsub' or
	/// 'fsubadd' operation accordingly to X86ISD::ADDSUB or X86ISD::FMADDSUB or
	/// X86ISD::FMSUBADD node.
	static SDValue LowerToAddSubOrFMAddSub(BuildVectorSDNode bv, SDLoc loc, X86Subtarget subtarget, SelectionDAG dag)
	{
		SDValue opnd0 = default;
		SDValue opnd1 = default;
		int numExtracts = 0;
		bool isSubAdd = false;
		bool hasAllowContract = false;
		if (!IsAddSubOrSubAdd(bv, subtarget, dag, ref opnd0, ref opnd1, ref numExtracts, ref isSubAdd, ref hasAllowContract))
			return default;
		let type = bv.GetSimpleType(0);
		// Try to generate X86ISD::FMADDSUB node here.
		SDValue opnd2 = default;
		if (IsFMAddSubOrFMSubAdd(subtarget, dag, ref opnd0, ref opnd1, ref opnd2, numExtracts, hasAllowContract))
		{
			int32 opc = isSubAdd ? X86ISD.FMSUBADD : X86ISD.FMADDSUB;
			return dag.GetNode(opc, loc, type, opnd0, opnd1, opnd2);
		}
		// We only support ADDSUB.
		if (isSubAdd)
			return default;
		// There are no known X86 targets with 512-bit ADDSUB instructions!
		// Convert to blend(fsub,fadd).
		if (type.Is512BitVector)
		{
			let mask = scope List<int32>();
			let e = type.Count;
			for (int i = 0; i != e; i += 2)
			{
				mask.Add((.)i);
				mask.Add((.)((i + e) + 1));
			}
			let sub = dag.GetNode(ISD.FSUB, loc, type, opnd0, opnd1);
			let add = dag.GetNode(ISD.FADD, loc, type, opnd0, opnd1);
			return dag.GetVectorShuffle(type, loc, sub, add, mask);
		}
		return dag.GetNode(X86ISD.ADDSUB, loc, type, opnd0, opnd1);
	}

	static bool IsHopBuildVector(BuildVectorSDNode bv, SelectionDAG dag, ref int32 hOpcode, ref SDValue v0, ref SDValue v1)
	{
		// Initialize outputs to known values.
		let type = bv.GetSimpleType(0);
		hOpcode = ISD.DELETED_NODE;
		v0 = dag.GetUndef(type);
		v1 = dag.GetUndef(type);
		// x86 256-bit horizontal ops are defined in a non-obvious way. Each 128-bit
		// half of the result is calculated independently from the 128-bit halves of
		// the inputs, so that makes the index-checking logic below more complicated.
		let numElts = type.Count;
		int32 genericOpcode = ISD.DELETED_NODE;
		int num128BitChunks = type.Is256BitVector ? 2 : 1;
		int numEltsIn128Bits = numElts / num128BitChunks;
		int numEltsIn64Bits = numEltsIn128Bits / 2;
		for (int i = 0; i != num128BitChunks; i++)
		{
			for (int j = 0; j != numEltsIn128Bits; j++)
			{
				// Ignore undef elements.
				let op = bv[(i * numEltsIn128Bits) + j];
				if (op.IsUndef)
					continue;
				// If there's an opcode mismatch, we're done.
				if ((hOpcode != ISD.DELETED_NODE) && (op.Opcode != genericOpcode))
					return false;
				// Initialize horizontal opcode.
				if (hOpcode == ISD.DELETED_NODE)
				{
					genericOpcode = op.Opcode;
					switch (genericOpcode)
					{
					// clang-format off
					case ISD.ADD:
						hOpcode = X86ISD.HADD;
					case ISD.SUB:
						hOpcode = X86ISD.HSUB;
					case ISD.FADD:
						hOpcode = X86ISD.FHADD;
					case ISD.FSUB:
						hOpcode = X86ISD.FHSUB;
					default:
						return false;
					// clang-format on
					}
				}
				let op0 = op[0];
				let op1 = op[1];
				if ((op0.Opcode != ISD.EXTRACT_VECTOR_ELT) || (op1.Opcode != ISD.EXTRACT_VECTOR_ELT) || (op0[0] != op1[0]) || !(op0[1].mNode is ConstantSDNode) ||
					!(op1[1].mNode is ConstantSDNode) || !op.HasOneUse)
					return false;
				// The source vector is chosen based on which 64-bit half of the
				// destination vector is being calculated.
				if (j < numEltsIn64Bits)
				{
					if (v0.IsUndef)
						v0 = op0[0];
				}
				else
				{
					if (v1.IsUndef)
						v1 = op0[0];
				}
				let sourceVec = (j < numEltsIn64Bits) ? v0 : v1;
				if (sourceVec != op0[0])
					return false;
				// op (extract_vector_elt A, I), (extract_vector_elt A, I+1)
				int extIndex0 = (int)op0.GetConstantOperand(1);
				int extIndex1 = (int)op1.GetConstantOperand(1);
				int expectedIndex = (i * numEltsIn128Bits) + ((j % numEltsIn64Bits) * 2);
				if ((expectedIndex == extIndex0) && (extIndex1 == (extIndex0 + 1)))
					continue;
				// If this is not a commutative op, this does not match.
				if ((genericOpcode != ISD.ADD) && (genericOpcode != ISD.FADD))
					return false;
				// Addition is commutative, so try swapping the extract indexes.
				// op (extract_vector_elt A, I+1), (extract_vector_elt A, I)
				if ((expectedIndex == extIndex1) && (extIndex0 == (extIndex1 + 1)))
					continue;
				// Extract indexes do not match horizontal requirement.
				return false;
			}
		}
		// We matched. Opcode and operands are returned by reference as arguments.
		return true;
	}

	static SDValue GetHopForBuildVector(BuildVectorSDNode bv, SDLoc loc, SelectionDAG dag, int32 hOpcode, SDValue v0, SDValue v1)
	{
		var v0;
		var v1;
		// If either input vector is not the same size as the build vector,
		// extract/insert the low bits to the correct size.
		// This is free (examples: zmm --> xmm, xmm --> ymm).
		let type = bv.GetSimpleType(0);
		int width = type.Bits;
		if (v0.Bits > width)
			v0 = ExtractSubVector(v0, 0, dag, loc, width);
		else if (v0.Bits < width)
			v0 = InsertSubVector(dag.GetUndef(type), v0, 0, dag, loc, width);
		if (v1.Bits > width)
			v1 = ExtractSubVector(v1, 0, dag, loc, width);
		else if (v1.Bits < width)
			v1 = InsertSubVector(dag.GetUndef(type), v1, 0, dag, loc, width);
		let numElts = type.Count;
		var demandedElts = APInt.AllOnes(numElts);
		for (int i = 0; i != numElts; i++)
		{
			if (bv[i].IsUndef)
				demandedElts.ClearBit(i);
		}
		// If we don't need the upper xmm, then perform as a xmm hop.
		int halfNumElts = numElts / 2;
		if (type.Is256BitVector && (demandedElts.LShr(halfNumElts) == 0))
		{
			let halfVT = type.HalfCount;
			v0 = ExtractSubVector(v0, 0, dag, loc, 128);
			v1 = ExtractSubVector(v1, 0, dag, loc, 128);
			let half = dag.GetNode(hOpcode, loc, halfVT, v0, v1);
			return InsertSubVector(dag.GetUndef(type), half, 0, dag, loc, 256);
		}
		return dag.GetNode(hOpcode, loc, type, v0, v1);
	}

	/// Lower BUILD_VECTOR to a horizontal add/sub operation if possible.
	static SDValue LowerToHorizontalOp(BuildVectorSDNode bv, SDLoc loc, X86Subtarget subtarget, SelectionDAG dag)
	{
		// We need at least 2 non-undef elements to make this worthwhile by default.
		int numNonUndefs = CountDefinedOperands(bv);
		if (numNonUndefs < 2)
			return default;
		// There are 4 sets of horizontal math operations distinguished by type:
		// int/FP at 128-bit/256-bit. Each type was introduced with a different
		// subtarget feature. Try to match those "native" patterns first.
		let type = bv.GetSimpleType(0);
		if ((((type == MVT.v4f32) || (type == MVT.v2f64)) && subtarget.HasSSE3) || (((type == MVT.v8i16) || (type == MVT.v4i32)) &&
			subtarget.HasSSSE3) || (((type == MVT.v8f32) || (type == MVT.v4f64)) && subtarget.HasAVX) || (((type == MVT.v16i16) || (type == MVT.v8i32)) &&
			subtarget.HasAVX2))
		{
			int32 hOpcode = 0;
			SDValue v0 = default;
			SDValue v1 = default;
			if (IsHopBuildVector(bv, dag, ref hOpcode, ref v0, ref v1))
				return GetHopForBuildVector(bv, loc, dag, hOpcode, v0, v1);
		}
		// Try harder to match 256-bit ops by using extract/concat.
		if (!subtarget.HasAVX || !type.Is256BitVector)
			return default;
		// Count the number of UNDEF operands in the build_vector in input.
		let numElts = type.Count;
		int half = numElts / 2;
		int numUndefsLO = 0;
		int numUndefsHI = 0;
		let e = half;
		for (int i = 0; i != e; i++)
		{
			if (bv[i].mNode.IsUndef)
				numUndefsLO++;
		}
		let e = numElts;
		for (var i = half; i != e; i++)
		{
			if (bv[i].mNode.IsUndef)
				numUndefsHI++;
		}
		SDValue inVec0 = default;
		SDValue inVec1 = default;
		if ((type == MVT.v8i32) || (type == MVT.v16i16))
		{
			SDValue inVec2 = default;
			SDValue inVec3 = default;
			int32 x86Opcode = 0;
			var canFold = true;
			if (IsHorizontalBinOpPart(bv, ISD.ADD, loc, dag, 0, half, ref inVec0, ref inVec1) &&
				IsHorizontalBinOpPart(bv, ISD.ADD, loc, dag, half, numElts, ref inVec2, ref inVec3) && (inVec0.IsUndef || inVec2.IsUndef || (inVec0 == inVec2)) &&
				(inVec1.IsUndef || inVec3.IsUndef || (inVec1 == inVec3)))
				x86Opcode = X86ISD.HADD;
			else if (IsHorizontalBinOpPart(bv, ISD.SUB, loc, dag, 0, half, ref inVec0, ref inVec1) &&
				IsHorizontalBinOpPart(bv, ISD.SUB, loc, dag, half, numElts, ref inVec2, ref inVec3) && (inVec0.IsUndef || inVec2.IsUndef || (inVec0 == inVec2)) &&
				(inVec1.IsUndef || inVec3.IsUndef || (inVec1 == inVec3)))
				x86Opcode = X86ISD.HSUB;
			else
				canFold = false;
			if (canFold)
			{
				// Do not try to expand this build_vector into a pair of horizontal
				// add/sub if we can emit a pair of scalar add/sub.
				if (((numUndefsLO + 1) == half) || ((numUndefsHI + 1) == half))
					return default;
				// Convert this build_vector into a pair of horizontal binops followed by
				// a concat vector. We must adjust the outputs from the partial horizontal
				// matching calls above to account for undefined vector halves.
				let v0 = inVec0.IsUndef ? inVec2 : inVec0;
				let v1 = inVec1.IsUndef ? inVec3 : inVec1;
				let isUndefLO = numUndefsLO == half;
				let isUndefHI = numUndefsHI == half;
				return ExpandHorizontalBinOp(v0, v1, loc, dag, x86Opcode, false, isUndefLO, isUndefHI);
			}
		}
		if ((type == MVT.v8f32) || (type == MVT.v4f64) || (type == MVT.v8i32) || (type == MVT.v16i16))
		{
			int32 x86Opcode = 0;
			if (IsHorizontalBinOpPart(bv, ISD.ADD, loc, dag, 0, numElts, ref inVec0, ref inVec1))
				x86Opcode = X86ISD.HADD;
			else if (IsHorizontalBinOpPart(bv, ISD.SUB, loc, dag, 0, numElts, ref inVec0, ref inVec1))
				x86Opcode = X86ISD.HSUB;
			else if (IsHorizontalBinOpPart(bv, ISD.FADD, loc, dag, 0, numElts, ref inVec0, ref inVec1))
				x86Opcode = X86ISD.FHADD;
			else if (IsHorizontalBinOpPart(bv, ISD.FSUB, loc, dag, 0, numElts, ref inVec0, ref inVec1))
				x86Opcode = X86ISD.FHSUB;
			else
				return default;
			// Don't try to expand this build_vector into a pair of horizontal add/sub
			// if we can simply emit a pair of scalar add/sub.
			if (((numUndefsLO + 1) == half) || ((numUndefsHI + 1) == half))
				return default;
			// Convert this build_vector into two horizontal add/sub followed by
			// a concat vector.
			let isUndefLO = numUndefsLO == half;
			let isUndefHI = numUndefsHI == half;
			return ExpandHorizontalBinOp(inVec0, inVec1, loc, dag, x86Opcode, true, isUndefLO, isUndefHI);
		}
		return default;
	}
}
