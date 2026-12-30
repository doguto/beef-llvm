// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/utils/TableGen/AsmMatcherEmitter.cpp
using System;
using System.Collections;
using BeefLLVM.TableGen;

namespace bltblgen;

/// Generates the functions and tables that turn parsed operands into those of an instruction.
class AsmConverterEmitter
{
	const int cDone = 0;
	const int cReg = 1;
	const int cTied = 2;

	struct TiedOperands : this(uint8 mResult, uint8 mSource1, uint8 mSource2), IHashable
	{
		public int GetHashCode() => ((int)mResult << 16) | ((int)mSource1 << 8) | mSource2;

		public void AppendName(String strBuffer) => strBuffer.AppendF($"Tie{mResult}_{mSource1}_{mSource2}");
	}

	/// Names in the order in which they were added.
	class NameList
	{
		public List<String> mNames = new .() ~ DeleteContainerAndItems!(_);
		Dictionary<StringView, int> mNumbers = new .() ~ delete _;

		/// Returns whether the name is new.
		public bool Add(StringView name, out int number)
		{
			if (mNumbers.TryGetValue(name, out number))
				return false;
			number = mNames.Count;
			let copy = new String(name);
			mNames.Add(copy);
			mNumbers.Add(copy, number);
			return true;
		}
	}

	AsmMatcherInfo mInfo;
	CodeTemplate mTemplate;
	/// The kinds of operands and of instructions.
	NameList mOperandKinds = new .() ~ delete _;
	NameList mInstructionKinds = new .() ~ delete _;
	List<List<uint8>> mRows = new .() ~ DeleteContainerAndItems!(_);
	List<TiedOperands> mTied = new .() ~ delete _;
	/// The bodies of convertToMCInst and convertToMapAndConstraints.
	String mConvert = new .() ~ delete _;
	String mMap = new .() ~ delete _;

	public this(AsmMatcherInfo info, CodeTemplate template)
	{
		mInfo = info;
		mTemplate = template;
	}

	/// Sets the conversion of each matchable. Returns the number of conversions.
	public int Emit(String os)
	{
		mTemplate.Append(mConvert, AsmMatcherTemplates.cConvertToMCInst);
		mTemplate.Append(mMap, AsmMatcherTemplates.cConvertToMap);
		for (let name in StringView[?]("CVT_Done", "CVT_Reg", "CVT_Tied"))
			mOperandKinds.Add(name, ?);

		int width = 2;
		for (let matchable in mInfo.mMatchables)
		{
			let method = matchable.mInstruction.mDef.GetString("AsmMatchConverter");
			if (!method.IsEmpty && matchable.mUsesInstructionConverter)
			{
				AddCustom(matchable, method);
				continue;
			}
			width = Math.Max(width, matchable.mResults.Count * 2 + 1);
			let signature = matchable.mConversion;
			signature.Set("Convert");
			let row = new List<uint8>();
			for (let result in matchable.mResults)
				AddResult(matchable, result, signature, row);
			if (matchable.mResults.IsEmpty)
				signature.Append("_NoOperands");
			if (mInstructionKinds.Add(signature, ?))
				mRows.Add(row);
			else
				delete row;
		}
		mConvert.Append("    }\n  }\n}\n\n");
		mMap.Append("    }\n  }\n}\n\n");

		EmitTables(os, width);
		os.Append(mConvert);
		os.Append(mMap);
		return mRows.Count;
	}

	/// Adds a conversion by a method of the target.
	void AddCustom(MatchableInfo matchable, StringView method)
	{
		matchable.mConversion..Set("ConvertCustom_").Append(method);
		if (!mInstructionKinds.Add(matchable.mConversion, ?))
			return;
		// Upstream gives a new number even if the name of the kind is known.
		let kind = mOperandKinds.mNames.Count;
		let name = scope String("CVT_");
		AsmMatcherInfo.AppendEnumName(name, method);
		mOperandKinds.Add(name, ?);
		mRows.Add(new .() { (uint8)kind, cDone });
		mConvert.AppendF($"    case {name}:\n      {method}(Inst, Operands);\n      break;\n");
	}

	/// Adds an operand of the resulting instruction to a signature and its row of the table.
	void AddResult(MatchableInfo matchable, ResultSource result, String signature, List<uint8> row)
	{
		let skipped = mInfo.mHasMnemonicFirst ? 1 : 0;
		/// Adds a kind of operand and a value to the row. Returns whether the kind is new.
		bool AddKind(StringView name, int value)
		{
			let isNew = mOperandKinds.Add(name, let kind);
			row.Add((uint8)kind);
			row.Add((uint8)value);
			return isNew;
		}

		switch (result)
		{
		case .Render(let position, let count):
			let cls = matchable.mOperands[position].mClass;
			let render = cls.mRenderMethod;
			signature.AppendF($"__{cls.IsRegisterClass ? "Reg" : cls.mClassName}{count}_{position}");
			let rawName = scope $"CVT_{cls.IsRegisterClass ? "Reg" : render}";
			if (cls.mIsOptional)
				rawName.AppendF($"_{cls.mDefaultMethod}");
			let name = AsmMatcherInfo.AppendEnumName(.. scope .(), rawName);
			if (!AddKind(name, position + skipped))
				return;
			mConvert.AppendF($"    case {name}:\n");
			let target = mInfo.mTarget.Name;
			if (cls.mIsOptional)
			{
				mConvert.AppendF($"      if (OptionalOperandsMask[*(p + 1) - 1]) {{\n        {cls.mDefaultMethod}()->{render}(Inst, {count});\n");
				mConvert.AppendF($"      }} else {{\n        static_cast<{target}Operand &>(*Operands[OpIdx]).{render}(Inst, {count});\n      }}\n");
			}
			else
				mConvert.AppendF($"      static_cast<{target}Operand &>(*Operands[OpIdx]).{render}(Inst, {count});\n");
			mConvert.Append("      break;\n");
			mMap.AppendF($"    case {name}:\n      Operands[*(p + 1)]->setMCOperandNum(NumMCOperands);\n");
			mMap.AppendF($"      Operands[*(p + 1)]->setConstraint(\"{cls.IsRegisterClass ? "r" : "m"}\");\n      NumMCOperands += {count};\n      break;\n");
		case .Tied(let operand, let source1, let source2):
			let tied = TiedOperands((uint8)operand, (uint8)(source1 + skipped), (uint8)(source2 + skipped));
			signature.Append("__");
			tied.AppendName(signature);
			row.Add(cTied);
			row.Add(tied.mResult);
			row.Add(tied.mSource1);
			row.Add(tied.mSource2);
			if (!mTied.Contains(tied))
				mTied.Add(tied);
		case .Immediate(let value):
			let name = AsmMatcherInfo.AppendEnumName(.. scope .(), scope $"imm_{value}");
			signature.AppendF($"__{name}");
			name.Insert(0, "CVT_");
			if (AddKind(name, 0))
				AddFixed(name, scope $"Imm({value})", "");
		case .Register(let reg):
			let name = scope String("reg");
			name.Append((reg == null) ? "0" : reg.Name);
			signature.AppendF($"__{name}");
			name.Insert(0, "CVT_");
			if (!AddKind(name, 0))
				return;
			let value = scope String();
			if (reg == null)
				value.Append('0');
			else
				CodeGenTarget.AppendQualifiedName(value, reg);
			AddFixed(name, scope $"Reg({value})", "m");
		}
	}

	/// Adds the code for an operand that is always the same.
	void AddFixed(StringView name, StringView value, StringView constraint)
	{
		mConvert.AppendF($"    case {name}:\n      Inst.addOperand(MCOperand::create{value});\n      break;\n");
		mMap.AppendF($"    case {name}:\n      Operands[*(p + 1)]->setMCOperandNum(NumMCOperands);\n");
		mMap.AppendF($"      Operands[*(p + 1)]->setConstraint(\"{constraint}\");\n      ++NumMCOperands;\n      break;\n");
	}

	void EmitTables(String os, int width)
	{
		if (mTied.IsEmpty)
			os.Append("static const uint8_t TiedAsmOperandTable[][3] = { /* empty  */ {0, 0, 0} };\n\n");
		else
		{
			mTied.Sort(scope (a, b) => a.GetHashCode() <=> b.GetHashCode());
			os.Append("enum {\n");
			for (let tied in mTied)
				os.AppendF($"  {tied.AppendName(.. scope .())},\n");
			os.Append("};\n\nstatic const uint8_t TiedAsmOperandTable[][3] = {\n");
			for (let tied in mTied)
				os.AppendF($"  /* {tied.AppendName(.. scope .())} */ {{ {tied.mResult}, {tied.mSource1}, {tied.mSource2} }},\n");
			os.Append("};\n\n");
		}

		os.Append("namespace {\nenum OperatorConversionKind {\n");
		for (let name in mOperandKinds.mNames)
			os.AppendF($"  {name},\n");
		os.Append("  CVT_NUM_CONVERTERS\n};\n\nenum InstructionConversionKind {\n");
		for (let name in mInstructionKinds.mNames)
			os.AppendF($"  {name},\n");
		os.Append("  CVT_NUM_SIGNATURES\n};\n\n} // end anonymous namespace\n\n");

		os.AppendF($"static const uint8_t ConversionTable[CVT_NUM_SIGNATURES][{width}] = {{\n");
		for (let row in mRows)
		{
			os.AppendF($"  // {mInstructionKinds.mNames[@row.Index]}\n  {{ ");
			for (int i = 0; i < row.Count; i += 2)
			{
				os.AppendF($"{mOperandKinds.mNames[row[i]]}, ");
				if (row[i] == cTied)
				{
					TiedOperands(row[i + 1], row[i + 2], row[i + 3]).AppendName(os);
					os.Append(", ");
					i += 2;
				}
				else
					os.AppendF($"{row[i + 1]}, ");
			}
			os.Append("CVT_Done },\n");
		}
		os.Append("};\n\n");
	}
}
