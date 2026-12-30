// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/utils/TableGen/RegisterBankEmitter.cpp
using System;
using System.Collections;
using BeefLLVM.ADT;
using BeefLLVM.TableGen;

namespace bltblgen;

/// Writes the register banks, which are sets of register classes, for GlobalISel.
class RegisterBankEmitter
{
	class Bank
	{
		public Record mDef;
		public List<CodeGenRegisterClass> mClasses = new .() ~ delete _;

		public StringView Name => mDef.Name;

		public void Add(CodeGenRegisterClass cls)
		{
			if (!mClasses.Contains(cls))
				mClasses.Add(cls);
		}
	}

	RecordKeeper mRecords;
	CodeGenTarget mTarget ~ delete _;
	CodeGenRegBank mRegBank;
	List<Bank> mBanks = new .() ~ DeleteContainerAndItems!(_);

	public this(RecordKeeper records)
	{
		mRecords = records;
		mTarget = new .(records);
		mRegBank = mTarget.RegBank;
		for (let def in records.GetAllDerivedDefinitions("RegisterBank"))
		{
			let bank = new Bank();
			bank.mDef = def;
			mBanks.Add(bank);
			let visited = scope HashSet<CodeGenRegisterClass>();
			for (let cls in def.GetListOfDefs("RegisterClasses", .. scope .()))
				AddClasses(bank, mRegBank.GetRegClass(cls), visited);
		}
	}

	/// Adds a class, its subclasses and the classes of the subregisters of all its registers.
	void AddClasses(Bank bank, CodeGenRegisterClass cls, HashSet<CodeGenRegisterClass> visited)
	{
		if (!visited.Add(cls))
			return;
		bank.Add(cls);
		for (let other in mRegBank.mRegClasses)
		{
			if ((other != cls) && cls.HasSubClass(other))
				AddClasses(bank, other, visited);
			for (let superClasses in other.mSuperRegClasses.Values)
			{
				if (superClasses.Contains(cls))
				{
					bank.Add(other);
					break;
				}
			}
		}
	}

	/// Warns about names that make MIR ambiguous.
	void CheckNames()
	{
		for (let cls in mRegBank.mRegClasses)
		{
			for (let bank in mBanks)
			{
				if (!bank.mDef.GetString("Name").Equals(cls.mName, true))
					continue;
				mRecords.mDiag.Warning(bank.mDef.mLocs, "Register bank names should be distinct from register classes to avoid ambiguous MIR");
				mRecords.mDiag.Note(bank.mDef.mLocs, "RegisterBank was declared here");
				mRecords.mDiag.Note(cls.mDef.mLocs, "RegisterClass was declared here");
			}
		}
	}

	static void AppendClassId(String strBuffer, CodeGenRegisterClass cls)
	{
		if (!cls.mNamespace.IsEmpty)
			strBuffer.AppendF($"{cls.mNamespace}::");
		strBuffer.AppendF($"{cls.mName}RegClassID");
	}

	void EmitBanks(String os)
	{
		let target = mTarget.Name;
		let classCount = mRegBank.mRegClasses.Count;
		os.AppendF($"namespace llvm {{\nnamespace {target} {{\n");
		for (let bank in mBanks)
		{
			os.AppendF($"const uint32_t {bank.Name}CoverageData[] = {{\n");
			for (int start = 0; start < classCount; start += 32)
			{
				os.AppendF($"    // {start}-{start + 31}\n");
				for (let cls in bank.mClasses)
				{
					if (cls.mEnumValue / 32 == start / 32)
						os.AppendF($"    (1u << ({AppendClassId(.. scope .(), cls)} - {start})) |\n");
				}
				os.Append("    0,\n");
			}
			os.Append("};\n");
		}
		os.Append('\n');
		for (let bank in mBanks)
		{
			os.AppendF($"constexpr RegisterBank {bank.Name}(/* ID */ {target}::{bank.Name}ID, /* Name */ \"{bank.mDef.GetString("Name")}\", ");
			os.AppendF($"/* CoveredRegClasses */ {bank.Name}CoverageData, /* NumRegClasses */ {classCount});\n");
		}
		os.AppendF($"}} // end namespace {target}\n\nconst RegisterBank *{target}GenRegisterBankInfo::RegBanks[] = {{\n");
		for (let bank in mBanks)
			os.AppendF($"    &{target}::{bank.Name},\n");
		os.AppendF($"}};\n\nconst unsigned {target}GenRegisterBankInfo::Sizes[] = {{\n");
		for (int mode < mTarget.mModes.Count)
		{
			os.AppendF($"    // Mode = {mode} ({(mode == 0) ? "Default" : mTarget.mModes.GetName(mode)})\n");
			for (let bank in mBanks)
			{
				if (bank.mClasses.IsEmpty)
					mRecords.mDiag.Fatal(bank.mDef, scope $"the register bank '{bank.Name}' has no register classes");
				int32 size = 0;
				for (let cls in bank.mClasses)
					size = Math.Max(size, cls.mSizes[mode].mSpillSize);
				os.AppendF($"    {size},\n");
			}
		}
		os.AppendF($"}};\n\n{target}GenRegisterBankInfo::{target}GenRegisterBankInfo(unsigned HwMode)\n");
		os.AppendF($"    : RegisterBankInfo(RegBanks, {target}::NumRegisterBanks, Sizes, HwMode) {{\n");
		os.Append("""
			  // Assert that RegBank indices match their ID's
			#ifndef NDEBUG
			  for (auto RB : enumerate(RegBanks))
			    assert(RB.index() == RB.value()->getID() && "Index != ID");
			#endif // NDEBUG
			}

			""");
	}

	/// Writes the function that finds the bank of a class in a table with a few bits for each class.
	void EmitBankOfClass(String os)
	{
		let target = mTarget.Name;
		int log = 0;
		while ((mBanks.Count >> (log + 1)) != 0)
			log++;
		int bitSize = 1;
		while (bitSize <= log)
			bitSize *= 2;
		let perWord = 32 / bitSize;
		let mask = ((int64)1 << bitSize) - 1;

		/// The bank of each class: -1 for none, -2 for several.
		let bankOfClass = scope List<int>();
		for (let bank in mBanks)
		{
			for (let cls in bank.mClasses)
			{
				while (bankOfClass.Count <= cls.mEnumValue)
					bankOfClass.Add(-1);
				bankOfClass[cls.mEnumValue] = (bankOfClass[cls.mEnumValue] == -1) ? @bank.Index : -2;
			}
		}
		bool hasInvalid = false;
		for (let bank in bankOfClass)
			hasInvalid |= bank < 0;

		os.AppendF($"const RegisterBank &\n{target}GenRegisterBankInfo::getRegBankFromRegClass(const TargetRegisterClass &RC, LLT) const {{\n");
		if (hasInvalid)
			os.AppendF($"  constexpr uint32_t InvalidRegBankID = uint32_t({target}::InvalidRegBankID) & {mask};\n");
		os.AppendF($"  static const uint32_t RegClass2RegBank[{(bankOfClass.Count + perWord - 1) / perWord}] = {{\n");
		let comment = scope String();
		for (let bank in bankOfClass)
		{
			let index = @bank.Index;
			if (index > 0)
				os.AppendF($"{(index % perWord == 0) ? "," : " |"}{comment}\n");
			os.Append("    (uint32_t(");
			if (bank < 0)
				os.Append("InvalidRegBankID");
			else
				os.AppendF($"{target}::{mBanks[bank].Name}ID");
			os.AppendF($") << {index % perWord * bitSize})");
			comment.Clear();
			if (bank != -1)
				comment.AppendF($" // {mRegBank.mRegClasses[index].mName}RegClassID");
		}
		os.AppendF($"{comment}\n  }};\n  const unsigned RegClassID = RC.getID();\n  if (LLVM_LIKELY(RegClassID < {bankOfClass.Count})) {{\n");
		os.AppendF($"    unsigned RegBankID = (RegClass2RegBank[RegClassID / {perWord}] >> ((RegClassID % {perWord}) * {bitSize})) & {mask};\n");
		if (hasInvalid)
			os.Append("    if (RegBankID != InvalidRegBankID)\n  ");
		os.Append("""
			    return getRegBank(RegBankID);
			  }
			  llvm_unreachable(llvm::Twine("Target needs to handle register class ID 0x").concat(llvm::Twine::utohexstr(RegClassID)).str().c_str());
			}
			} // end namespace llvm

			""");
	}

	public void Run(String os)
	{
		CheckNames();
		let target = mTarget.Name;
		TableGenBackend.AppendSourceFileHeader(os, "Register Bank Source Fragments");
		os.AppendF($"#ifdef GET_REGBANK_DECLARATIONS\n#undef GET_REGBANK_DECLARATIONS\nnamespace llvm {{\nnamespace {target} {{\n");
		os.Append("enum : unsigned {\n  InvalidRegBankID = ~0u,\n");
		for (let bank in mBanks)
			os.AppendF($"  {bank.Name}ID = {@bank.Index},\n");
		os.AppendF($"  NumRegisterBanks,\n}};\n}} // end namespace {target}\n}} // end namespace llvm\n#endif // GET_REGBANK_DECLARATIONS\n\n");
		os.Append("""
			#ifdef GET_TARGET_REGBANK_CLASS
			#undef GET_TARGET_REGBANK_CLASS
			private:
			  static const RegisterBank *RegBanks[];
			  static const unsigned Sizes[];

			public:
			  const RegisterBank &getRegBankFromRegClass(const TargetRegisterClass &RC, LLT Ty) const override;
			protected:

			""");
		os.AppendF($"  {target}GenRegisterBankInfo(unsigned HwMode = 0);\n\n#endif // GET_TARGET_REGBANK_CLASS\n\n");
		os.Append("#ifdef GET_TARGET_REGBANK_IMPL\n#undef GET_TARGET_REGBANK_IMPL\n");
		EmitBanks(os);
		EmitBankOfClass(os);
		os.Append("#endif // GET_TARGET_REGBANK_IMPL\n");
	}
}
