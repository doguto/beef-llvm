// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/utils/TableGen/MacroFusionPredicatorEmitter.cpp
using System;
using System.Collections;
using BeefLLVM.TableGen;

namespace bltblgen;

/// Writes functions that tell whether a processor executes two instructions as one.
class MacroFusionEmitter
{
	RecordKeeper mRecords;
	CodeGenTarget mTarget ~ delete _;
	PredicateExpander mExpander ~ delete _;

	public this(RecordKeeper records)
	{
		mRecords = records;
		mTarget = new .(records);
		mExpander = new .(mTarget.Name);
		mExpander.mIsByRef = false;
	}

	[NoReturn]
	void FailPredicate(Record predicate, StringView kind) =>
		mRecords.mDiag.Fatal(predicate.mLocs, scope $"Unsupported predicate for {kind} instruction: {predicate.GetRecordTy()}");

	void EmitInstPredicate(String os, Record predicate, StringView instruction)
	{
		os.AppendF($"  {{\n    const MachineInstr *MI = {instruction};\n    if (");
		mExpander.mIsNegated = true;
		mExpander.mIndent = 3;
		mExpander.Expand(os, predicate.GetDef("Predicate"));
		os.Append(")\n      return false;\n  }\n");
	}

	/// Checks that two operands are the same register, or that they are after swapping one with another.
	static void EmitCommuted(String os, StringView indent, StringView mi, StringView access, StringView firstOperand, int64 second)
	{
		os.AppendF($" {{\n{indent}if (!{access}getDesc().isCommutable())\n{indent}  return false;\n");
		os.AppendF($"{indent}unsigned SrcOpIdx1 = {second}, SrcOpIdx2 = TargetInstrInfo::CommuteAnyOperandIndex;\n");
		os.AppendF($"{indent}if (TII.findCommutedOpIndices({mi}, SrcOpIdx1, SrcOpIdx2))\n");
		os.AppendF($"{indent}  if ({firstOperand}.getReg() != {access}getOperand(SrcOpIdx2).getReg())\n{indent}    return false;\n");
	}

	static void EmitSameRegister(String os, Record predicate, bool isCommutable, StringView mi, StringView access)
	{
		let first = predicate.GetInt("FirstOpIdx"), second = predicate.GetInt("SecondOpIdx");
		let firstOperand = scope $"{access}getOperand({first})";
		os.AppendF($"  if (!{firstOperand}.getReg().isVirtual()) {{\n    if ({firstOperand}.getReg() != {access}getOperand({second}).getReg())");
		if (isCommutable)
		{
			EmitCommuted(os, "      ", mi, access, firstOperand, second);
			os.Append("    }\n");
		}
		else
			os.Append("\n      return false;\n");
		os.Append("  }\n");
	}

	void EmitFirst(String os, Record predicate, bool isCommutable)
	{
		if (predicate.IsSubClassOf("WildcardPred"))
			os.AppendF($"  if (!FirstMI)\n    return {predicate.GetBit("ReturnValue") ? "true" : "false"};\n");
		else if (predicate.IsSubClassOf("OneUsePred"))
			os.Append("""
				  {
				    Register FirstDest = FirstMI->getOperand(0).getReg();
				    if (FirstDest.isVirtual() && !MRI.hasOneNonDBGUse(FirstDest))
				      return false;
				  }

				""");
		else if (predicate.IsSubClassOf("FirstInstHasSameReg"))
			EmitSameRegister(os, predicate, isCommutable, "FirstMI", "FirstMI->");
		else if (predicate.IsSubClassOf("FusionPredicateWithMCInstPredicate"))
			EmitInstPredicate(os, predicate, "FirstMI");
		else
			FailPredicate(predicate, "first");
	}

	void EmitSecond(String os, Record predicate, bool isCommutable)
	{
		if (predicate.IsSubClassOf("FusionPredicateWithMCInstPredicate"))
			EmitInstPredicate(os, predicate, "&SecondMI");
		else if (predicate.IsSubClassOf("SecondInstHasSameReg"))
			EmitSameRegister(os, predicate, isCommutable, "SecondMI", "SecondMI.");
		else
			FailPredicate(predicate, "second");
	}

	void EmitBoth(String os, Record predicate, bool isCommutable)
	{
		if (predicate.IsSubClassOf("FusionPredicateWithCode"))
			os.Append(predicate.GetString("Predicate"));
		else if (predicate.IsSubClassOf("BothFusionPredicateWithMCInstPredicate"))
		{
			EmitFirst(os, predicate, isCommutable);
			EmitSecond(os, predicate, isCommutable);
		}
		else if (predicate.IsSubClassOf("TieReg"))
		{
			let first = scope $"FirstMI->getOperand({predicate.GetInt("FirstOpIdx")})";
			let number = predicate.GetInt("SecondOpIdx");
			let second = scope $"SecondMI.getOperand({number})";
			os.AppendF($"  if (!({first}.isReg() &&\n        {second}.isReg() &&\n        {first}.getReg() == {second}.getReg()))");
			if (isCommutable)
			{
				EmitCommuted(os, "    ", "SecondMI", "SecondMI.", first, number);
				os.Append("  }\n");
			}
			else
				os.Append("\n    return false;\n");
		}
		else
			FailPredicate(predicate, "both");
	}

	void EmitFunction(String os, Record fusion)
	{
		let isCommutable = fusion.GetBit("IsCommutable");
		os.AppendF($"bool is{fusion.Name}(\n");
		os.Append("""
			    const TargetInstrInfo &TII,
			    const TargetSubtargetInfo &STI,
			    const MachineInstr *FirstMI,
			    const MachineInstr &SecondMI) {
			  [[maybe_unused]] auto &MRI = SecondMI.getMF()->getRegInfo();

			""");
		for (let predicate in fusion.GetListOfDefs("Predicates", .. scope .()))
		{
			let target = predicate.GetDef("Target");
			switch (target.Name)
			{
			case "first_fusion_target": EmitFirst(os, predicate, isCommutable);
			case "second_fusion_target": EmitSecond(os, predicate, isCommutable);
			case "both_fusion_target": EmitBoth(os, predicate, isCommutable);
			default: mRecords.mDiag.Fatal(target.mLocs, scope $"Unsupported 'FusionTarget': {target.Name}");
			}
		}
		os.Append("  return true;\n}\n");
	}

	public void Run(String os)
	{
		TableGenBackend.AppendSourceFileHeader(os, "Macro Fusion Predicators");
		let fusions = mRecords.GetAllDerivedDefinitions("Fusion");
		void Begin(StringView kind) =>
			os.AppendF($"#ifdef GET_{mTarget.Name}_MACRO_FUSION_PRED_{kind}\n#undef GET_{mTarget.Name}_MACRO_FUSION_PRED_{kind}\n\nnamespace llvm {{\n");
		Begin("DECL");
		for (let fusion in fusions)
			os.AppendF($"bool is{fusion.Name}(const TargetInstrInfo &, const TargetSubtargetInfo &, const MachineInstr *, const MachineInstr &);\n");
		os.Append("} // end namespace llvm\n\n#endif\n\n");
		Begin("IMPL");
		for (let fusion in fusions)
			EmitFunction(os, fusion);
		os.Append("} // end namespace llvm\n\n#endif\n");
	}
}
