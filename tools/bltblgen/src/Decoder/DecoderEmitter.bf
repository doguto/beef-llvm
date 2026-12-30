// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/utils/TableGen/DecoderEmitter.cpp and llvm/utils/TableGen/DisassemblerEmitter.cpp
using System;
using System.Collections;
using BeefLLVM.TableGen;

namespace bltblgen;

/// Writes the tables and functions that decode instructions.
class DecoderEmitter
{
	// Options.

	/// How far instructions that are the same in all hardware modes are kept out of the tables of single modes, from 0 to 2.
	public static int sSuppressLevel;
	/// Decodes operands with a table of functions instead of a switch statement.
	public static bool sUsesFunctionTable;
	/// Writes a function for each width of encodings.
	public static bool sSpecializesWidths;
	/// Leaves out operands that the encoding doesn't have, instead of reporting them.
	public static bool sIgnoresNonDecodable;
	/// Leaves out operands that are constant.
	public static bool sIgnoresFullyDefined;

	RecordKeeper mRecords;
	CodeGenTarget mTarget;
	/// Owns the bits of the encodings.
	BumpAllocator mAlloc = new .() ~ delete _;
	List<InstructionEncoding> mEncodings = new .() ~ DeleteContainerAndItems!(_);
	/// The numbers of the encodings in each hardware mode.
	List<List<int32>> mEncodingsOfMode = new .() ~ DeleteContainerAndItems!(_);

	public static void EmitDisassembler(RecordKeeper records, String os)
	{
		let target = scope CodeGenTarget(records);
		TableGenBackend.AppendSourceFileHeader(os, scope $" * {target.Name} Disassembler");
		if (target.Name == "X86")
		{
			let tables = scope X86DisassemblerTables();
			for (let instruction in target.Instructions)
				X86RecognizableInstr.AddTo(tables, instruction, @instruction.Index);
			if (tables.mHasConflicts)
				records.mDiag.Error(target.mDef.mLocs, "Primary decode conflict");
			else
				tables.AppendTo(os);
		}
		else if (target.Name == "WebAssembly")
			WebAssemblyDisassemblerEmitter.Run(target, os);
		else
			scope DecoderEmitter(target).Run(os);
	}

	public this(CodeGenTarget target)
	{
		mTarget = target;
		mRecords = target.mRecords;
		mTarget.ReverseLittleEndianEncodings();
		for (int i < mTarget.mModes.Count)
			mEncodingsOfMode.Add(new .());
		ReadEncodings();
	}

	static bool IsDecodable(Record instruction) => !instruction.GetBit("isAsmParserOnly") && !instruction.GetBit("isCodeGenOnly");

	/// Whether an encoding has any known bits.
	static bool IsValid(Record encoding)
	{
		let field = encoding.GetValue("Inst");
		if (field == null)
			return false;
		if (let bits = field.mValue as BitsInit)
		{
			if (encoding.GetInt("Size") == 0)
				return false;
			for (let bit in bits.Bits)
			{
				if (bit.IsComplete)
					return true;
			}
			return false;
		}
		return (field.mValue is DagInit) && !scope VarLenInst(encoding).mSegments.IsEmpty;
	}

	int32 AddEncoding(Record encoding, CodeGenInstruction instruction)
	{
		mEncodings.Add(new .(mAlloc, encoding, instruction));
		return (.)mEncodings.Count - 1;
	}

	void ReadEncodings()
	{
		// The modes with encodings of their own, for each namespace.
		let modes = scope List<int>();
		let modesOfNamespace = scope Dictionary<StringView, List<int>>();
		defer { for (let value in modesOfNamespace.Values) delete value; }
		for (let select in mTarget.mModes.mSelectRecords)
		{
			for (let item in mTarget.mModes.GetSelect(select))
			{
				if (!item.object.IsSubClassOf("InstructionEncoding"))
					continue;
				if (modesOfNamespace.TryAdd(item.object.GetString("DecoderNamespace"), ?, let list))
					*list = new .();
				if (!(*list).Contains(item.mode))
					(*list).Add(item.mode);
				if (!modes.Contains(item.mode))
					modes.Add(item.mode);
			}
		}
		if (modes.IsEmpty)
			modes.Add(0);

		for (let instruction in mTarget.NonPseudoInstructions)
		{
			let def = instruction.mDef;
			if (!IsDecodable(def))
				continue;
			if (let select = def.GetOptionalDef("EncodingInfos"))
			{
				let items = scope List<(int mode, Record object)>();
				items.AddRange(mTarget.mModes.GetSelect(select));
				items.Sort(scope (a, b) => a.mode <=> b.mode);
				for (let item in items)
				{
					if ((@item.Index > 0) && (items[@item.Index - 1].mode == item.mode))
						mRecords.mDiag.Fatal(select.mLocs, scope $"duplicate InstructionEncoding entry for HwMode {mTarget.mModes.GetName(item.mode)}: {item.object.Name}");
				}
				for (let item in items)
				{
					if (IsValid(item.object))
						mEncodingsOfMode[item.mode].Add(AddEncoding(item.object, instruction));
				}
				continue;
			}
			if (!IsValid(def))
				continue;
			let number = AddEncoding(def, instruction);
			var ownModes = modes;
			if ((sSuppressLevel == 2) || ((sSuppressLevel == 1) && !modesOfNamespace.TryGetValue(mEncodings[number].mNamespace, out ownModes)))
			{
				mEncodingsOfMode[0].Add(number);
				continue;
			}
			for (let mode in ownModes)
				mEncodingsOfMode[mode].Add(number);
		}

		for (let encoding in mRecords.GetAllDerivedDefinitions("AdditionalEncoding"))
		{
			let def = encoding.GetDef("AliasOf");
			if (IsDecodable(def) && IsValid(encoding))
				mEncodingsOfMode[0].Add(AddEncoding(encoding, mTarget.GetInstruction(def)));
		}
	}

	/// Appends functions for register classes that depend on the mode, which call the function of the class for the mode.
	void AppendModeDecoders(String os)
	{
		let classes = mRecords.GetAllDerivedDefinitions("RegClassByHwMode");
		if ((mTarget.mModes.Count == 1) || classes.IsEmpty)
			return;
		for (let cls in classes)
		{
			if (!InstructionEncoding.FindDecoderMethod(cls, scope .()))
				continue;
			os.AppendF($"[[maybe_unused]]\nstatic DecodeStatus Decode{cls.Name}RegClassByHwMode");
			os.Append("(MCInst &Inst, unsigned Imm, uint64_t Addr, const MCDisassembler *Decoder) {\n");
			os.Append("  switch (Decoder->getSubtargetInfo().getHwMode(MCSubtargetInfo::HwMode_RegInfo)) {\n");
			for (let item in mTarget.mModes.GetSelect(cls))
			{
				let method = InstructionEncoding.FindDecoderMethod(item.object, .. scope .());
				os.AppendF($"  case {item.mode}: // {mTarget.mModes.GetName(item.mode)}\n    return {method}(Inst, Imm, Addr, Decoder);\n");
			}
			os.Append("  default:\n    llvm_unreachable(\"no decoder for hwmode\");\n  }\n}\n\n");
		}
		os.Append('\n');
	}

	static void AppendHex(String os, uint64 value)
	{
		os.Append("0x");
		value.ToString(os, "x", null);
	}

	/// Appends the code that decodes an operand.
	static void AppendOperandDecoder(String os, StringView indent, InstructionEncoding encoding, OperandEncoding operand)
	{
		if (operand.mHasNoEncoding)
		{
			if (!sIgnoresNonDecodable)
				encoding.mDef.mRecords.mDiag.Error(encoding.mDef.mLocs, scope $"could not find field for operand '{operand.mName}'");
			return;
		}
		let fields = operand.mFields;
		let initValue = operand.mInitValue.GetValueOrDefault();
		if (fields.IsEmpty && !operand.mInitValue.HasValue)
		{
			// An operand without bits is left out of the call.
			os.AppendF($"{indent}if (!Check(S, {operand.mDecoder}(MI, Decoder)))\n{indent}  return MCDisassembler::Fail;\n");
			return;
		}
		if (fields.IsEmpty && sIgnoresFullyDefined)
			return;
		let hasOnlyField = (fields.Count == 1) && (initValue == 0);
		if (!hasOnlyField)
		{
			os.AppendF($"{indent}tmp = ");
			AppendHex(os, initValue);
			os.Append(";\n");
		}
		for (let field in fields)
		{
			os.AppendF($"{indent}tmp {hasOnlyField ? "=" : "|="} fieldFromInstruction(insn, {field.mBase}, {field.mWidth})");
			if (field.mOffset != 0)
				os.AppendF($" << {field.mOffset}");
			os.Append(";\n");
		}
		if (operand.mDecoder.IsEmpty)
			os.AppendF($"{indent}MI.addOperand(MCOperand::createImm(tmp));\n");
		else
			AppendCheck(os, indent, operand.mDecoder, "tmp", operand.mIsDecoderComplete);
	}

	static void AppendCheck(String os, StringView indent, StringView method, StringView value, bool isComplete)
	{
		os.AppendF($"{indent}if (!Check(S, {method}(MI, {value}, Address, Decoder))) {{ ");
		os.AppendF($"{isComplete ? "" : "DecodeComplete = false; "}return MCDisassembler::Fail; }}\n");
	}

	/// Appends the code that decodes the operands of an instruction.
	public static void AppendDecoder(String os, InstructionEncoding encoding)
	{
		let indent = sUsesFunctionTable ? "  " : "    ";
		if (!encoding.mDecoderMethod.IsEmpty)
		{
			AppendCheck(os, indent, encoding.mDecoderMethod, "insn", encoding.mIsComplete);
			return;
		}
		for (let operand in encoding.mOperands)
			AppendOperandDecoder(os, indent, encoding, operand);
	}

	/// Appends the function that runs one of the decoders. A width of 0 stands for all widths.
	static void AppendDecoderFunction(String os, List<String> decoders, int width)
	{
		const String cTmpType = "using TmpType = std::conditional_t<std::is_integral<InsnType>::value, InsnType, uint64_t>;\n";
		const String cParameters = "DecodeStatus S, InsnType insn, MCInst &MI, uint64_t Address, const MCDisassembler *Decoder, bool &DecodeComplete";
		let prefix = (width == 0) ? "decodeFn_" : scope:: $"decodeFn_{width}bit_";
		void AppendTemplate()
		{
			os.Append("template <typename InsnType>\nstatic ");
			if (width == 0)
				os.Append("DecodeStatus ");
			else
				os.AppendF($"std::enable_if_t<InsnBitWidth<InsnType> == {width}, DecodeStatus>\n");
		}

		if (sUsesFunctionTable)
		{
			for (let decoder in decoders)
			{
				AppendTemplate();
				os.AppendF($"{prefix}{@decoder.Index}({cParameters}) {{\n  {cTmpType}  [[maybe_unused]] TmpType tmp;\n{decoder}  return S;\n}}\n\n");
			}
		}
		os.AppendF($"// Handling {decoders.Count} cases.\n");
		AppendTemplate();
		os.AppendF($"decodeToMCInst(unsigned Idx, {cParameters}) {{\n  DecodeComplete = true;\n");
		if (sUsesFunctionTable)
		{
			os.AppendF($"  using DecodeFnTy = DecodeStatus (*)({cParameters});\n  static constexpr DecodeFnTy decodeFnTable[] = {{\n");
			for (int i < decoders.Count)
				os.AppendF($"    {prefix}{i},\n");
			os.AppendF($"  }};\n  if (Idx >= {decoders.Count})\n    llvm_unreachable(\"Invalid decoder index!\");\n");
			os.Append("  return decodeFnTable[Idx](S, insn, MI, Address, Decoder, DecodeComplete);\n");
		}
		else
		{
			os.AppendF($"  {cTmpType}  TmpType tmp;\n  switch (Idx) {{\n  default: llvm_unreachable(\"Invalid decoder index!\");\n");
			for (let decoder in decoders)
				os.AppendF($"  case {@decoder.Index}:\n{decoder}    return S;\n");
			os.Append("  }\n");
		}
		os.Append("}\n");
	}

	/// Appends the function that runs a table.
	static void AppendInterpreter(String os, bool isVarLen, DecoderTableEmitter tables)
	{
		os.Append("""

			template <typename InsnType>
			static DecodeStatus decodeInstruction(const uint8_t DecodeTable[], MCInst &MI,
			                                      InsnType insn, uint64_t Address,
			                                      const MCDisassembler *DisAsm,
			                                      const MCSubtargetInfo &STI
			""");
		if (isVarLen)
			os.Append(",\n                                      llvm::function_ref<void(APInt &, uint64_t)> makeUp");
		os.Append(") {\n");
		if (tables.mHasCheckPredicate)
			os.Append("  const FeatureBitset &Bits = STI.getFeatureBits();\n");
		os.Append("  const uint8_t *Ptr = DecodeTable;\n");
		if (sSpecializesWidths)
		{
			os.Append("""

			  [[maybe_unused]] uint32_t BitWidth = decodeULEB128AndIncUnsafe(Ptr);
			  assert(InsnBitWidth<InsnType> == BitWidth &&
			         "Table and instruction bitwidth mismatch");

			""");
		}
		os.Append("""

			  SmallVector<const uint8_t *, 8> ScopeStack;
			  DecodeStatus S = MCDisassembler::Success;
			  while (true) {
			    ptrdiff_t Loc = Ptr - DecodeTable;
			    const uint8_t DecoderOp = *Ptr++;
			    switch (DecoderOp) {
			    default:
			      errs() << Loc << ": Unexpected decode table opcode: "
			             << (int)DecoderOp << '\\n';
			      return MCDisassembler::Fail;
			    case OPC_Scope: {
			      unsigned NumToSkip = decodeULEB128AndIncUnsafe(Ptr);
			      const uint8_t *SkipTo = Ptr + NumToSkip;
			      ScopeStack.push_back(SkipTo);
			      LLVM_DEBUG(dbgs() << Loc << ": OPC_Scope(" << SkipTo - DecodeTable
			                        << ")\\n");
			      continue;
			    }
			    case OPC_SwitchField: {
			      // Decode the start value.
			      unsigned Start = decodeULEB128AndIncUnsafe(Ptr);
			      unsigned Len = *Ptr++;
			""");
		if (isVarLen)
			os.Append("\n      makeUp(insn, Start + Len);");
		os.Append("""

			      uint64_t FieldValue = fieldFromInstruction(insn, Start, Len);
			      uint64_t CaseValue;
			      unsigned CaseSize;
			      while (true) {
			        CaseValue = decodeULEB128AndIncUnsafe(Ptr);
			        CaseSize = decodeULEB128AndIncUnsafe(Ptr);
			        if (FieldValue == CaseValue || !CaseSize)
			          break;
			        Ptr += CaseSize;
			      }
			      if (FieldValue == CaseValue) {
			        LLVM_DEBUG(dbgs() << Loc << ": OPC_SwitchField(" << Start << ", " << Len
			                          << "): " << FieldValue << '\\n');
			        continue;
			      }
			      break;
			    }
			    case OPC_CheckField: {
			      // Decode the start value.
			      unsigned Start = decodeULEB128AndIncUnsafe(Ptr);
			      unsigned Len = *Ptr;
			""");
		if (isVarLen)
			os.Append("\n      makeUp(insn, Start + Len);");
		os.Append("""

			      uint64_t FieldValue = fieldFromInstruction(insn, Start, Len);
			      // Decode the field value.
			      unsigned PtrLen = 0;
			      uint64_t ExpectedValue = decodeULEB128(++Ptr, &PtrLen);
			      Ptr += PtrLen;
			      bool Failed = ExpectedValue != FieldValue;

			      LLVM_DEBUG(dbgs() << Loc << ": OPC_CheckField(" << Start << ", " << Len
			                        << ", " << ExpectedValue << "): FieldValue = "
			                        << FieldValue << ", ExpectedValue = " << ExpectedValue
			                        << ": " << (Failed ? "FAIL, " : "PASS\\n"););
			      if (!Failed)
			        continue;
			      break;
			    }
			""");
		if (tables.mHasCheckPredicate)
		{
			os.Append("""

			    case OPC_CheckPredicate: {
			      // Decode the Predicate Index value.
			      unsigned PIdx = decodeULEB128AndIncUnsafe(Ptr);
			      // Check the predicate.
			      bool Failed = !checkDecoderPredicate(PIdx, Bits);

			      LLVM_DEBUG(dbgs() << Loc << ": OPC_CheckPredicate(" << PIdx << "): "
			                        << (Failed ? "FAIL, " : "PASS\\n"););
			      if (!Failed)
			        continue;
			      break;
			    }
			""");
		}
		os.Append("""

			    case OPC_Decode: {
			      // Decode the Opcode value.
			      unsigned Opc = decodeULEB128AndIncUnsafe(Ptr);
			      unsigned DecodeIdx = decodeULEB128AndIncUnsafe(Ptr);

			      MI.clear();
			      MI.setOpcode(Opc);
			      bool DecodeComplete;
			""");
		if (isVarLen)
			os.Append("\n      unsigned Len = InstrLenTable[Opc];\n      makeUp(insn, Len);");
		os.Append("""

			      S = decodeToMCInst(DecodeIdx, S, insn, MI, Address, DisAsm,
			                         DecodeComplete);
			      LLVM_DEBUG(dbgs() << Loc << ": OPC_Decode: opcode " << Opc
			                        << ", using decoder " << DecodeIdx << ": "
			                        << (S ? "PASS, " : "FAIL, "));

			      if (DecodeComplete) {
			        LLVM_DEBUG(dbgs() << "decoding complete\\n");
			        return S;
			      }
			      assert(S == MCDisassembler::Fail);
			      // Reset decode status. This also drops a SoftFail status that could be
			      // set before the decode attempt.
			      S = MCDisassembler::Success;
			      break;
			    }
			""");
		if (tables.mHasSoftFail)
		{
			os.Append("""

			    case OPC_SoftFail: {
			      // Decode the mask values.
			      uint64_t PositiveMask = decodeULEB128AndIncUnsafe(Ptr);
			      uint64_t NegativeMask = decodeULEB128AndIncUnsafe(Ptr);
			      bool Failed = (insn & PositiveMask) != 0 || (~insn & NegativeMask) != 0;
			      if (Failed)
			        S = MCDisassembler::SoftFail;
			      LLVM_DEBUG(dbgs() << Loc << ": OPC_SoftFail: " << (Failed ? "FAIL\\n" : "PASS\\n"));
			      continue;
			    }
			""");
		}
		os.Append("""

			    }
			    if (ScopeStack.empty()) {
			      LLVM_DEBUG(dbgs() << "returning Fail\\n");
			      return MCDisassembler::Fail;
			    }
			    Ptr = ScopeStack.pop_back_val();
			    LLVM_DEBUG(dbgs() << "continuing at " << Ptr - DecodeTable << '\\n');
			  }
			  llvm_unreachable("bogosity detected in disassembler state machine!");
			}


			""");
	}

	public void Run(String os)
	{
		os.Append("""

			#include "llvm/MC/MCInst.h"
			#include "llvm/MC/MCSubtargetInfo.h"
			#include "llvm/Support/DataTypes.h"
			#include "llvm/Support/Debug.h"
			#include "llvm/Support/LEB128.h"
			#include "llvm/Support/raw_ostream.h"
			#include "llvm/TargetParser/SubtargetFeature.h"
			#include <assert.h>

			namespace {

			// InsnBitWidth is essentially a type trait used by the decoder emitter to query
			// the supported bitwidth for a given type. But default, the value is 0, making
			// it an invalid type for use as `InsnType` when instantiating the decoder.
			// Individual targets are expected to provide specializations for these based
			// on their usage.
			template <typename T> constexpr uint32_t InsnBitWidth = 0;


			""");
		let isVarLen = mTarget.HasVariableLengthEncodings;
		int maxWidth = 0;
		if (isVarLen)
		{
			// How long the instructions are is not part of the tables.
			let widths = scope int[mTarget.Instructions.Count];
			for (let encoding in mEncodings)
			{
				maxWidth = Math.Max(maxWidth, encoding.Width);
				widths[encoding.mInstruction.mEnumValue] = encoding.Width;
			}
			os.Append("static const uint8_t InstrLenTable[] = {\n");
			for (let width in widths)
				os.AppendF($"{width},\n");
			os.Append("};\n\n");
		}
		AppendModeDecoders(os);
		if (isVarLen && sSpecializesWidths)
			mRecords.mDiag.Fatal("Cannot specialize decoders for variable length instuctions");

		// There is a table for each width, namespace and mode.
		let groups = scope List<(int width, StringView nameSpace, int mode, List<int32> encodings)>();
		defer { for (let group in groups) delete group.encodings; }
		for (let numbers in mEncodingsOfMode)
		{
			let mode = @numbers.Index;
			let groupOfKey = scope Dictionary<StringView, Dictionary<int, List<int32>>>();
			defer { for (let value in groupOfKey.Values) delete value; }
			for (let number in numbers)
			{
				let encoding = mEncodings[number];
				let width = isVarLen ? maxWidth : encoding.Width;
				if (groupOfKey.TryAdd(encoding.mNamespace, ?, let ofWidth))
					*ofWidth = new .();
				if ((*ofWidth).TryAdd(width, ?, let list))
				{
					*list = new .();
					groups.Add((width, encoding.mNamespace, mode, *list));
				}
				(*list).Add(number);
			}
		}
		groups.Sort(scope (a, b) =>
			{
				if (a.width != b.width)
					return a.width <=> b.width;
				let order = StringView.Compare(a.nameSpace, b.nameSpace, false);
				return (order != 0) ? order : a.mode <=> b.mode;
			});

		let builder = scope DecoderTreeBuilder(mTarget.Name, mEncodings);
		let tables = scope DecoderTableEmitter(os);
		bool hasConflict = false;
		for (let group in groups)
		{
			let alloc = scope BumpAllocator();
			alloc.DestructorHandling = .Ignore;
			let tree = builder.Build(alloc, group.encodings);
			if (tree != null)
			{
				let name = scope $"DecoderTable{group.nameSpace}";
				if (group.mode != 0)
					name.AppendF($"_{mTarget.mModes.GetName(group.mode)}");
				name.AppendF($"{group.width}");
				tables.AppendTable(name, sSpecializesWidths ? group.width : 0, tree);
			}
			else
				hasConflict = true;
			let isLast = @group.Index == groups.Count - 1;
			if (sSpecializesWidths && (isLast || (groups[@group.Index + 1].width != group.width)))
			{
				AppendDecoderFunction(os, builder.mDecoders.mStrings, group.width);
				builder.mDecoders.Clear();
			}
		}
		if (hasConflict)
			mRecords.mDiag.Fatal("Decoding conflict encountered");
		if (!sSpecializesWidths)
			AppendDecoderFunction(os, builder.mDecoders.mStrings, 0);

		if (tables.mHasCheckPredicate)
		{
			os.Append("static bool checkDecoderPredicate(unsigned Idx, const FeatureBitset &FB) {\n  switch (Idx) {\n");
			os.Append("  default: llvm_unreachable(\"Invalid index!\");\n");
			for (let predicate in builder.mPredicates.mStrings)
				os.AppendF($"  case {@predicate.Index}:\n    return {predicate};\n");
			os.Append("  }\n}\n\n");
		}
		AppendInterpreter(os, isVarLen, tables);
		os.Append("\n} // namespace\n");
	}
}
