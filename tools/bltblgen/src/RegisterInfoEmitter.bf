// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/utils/TableGen/RegisterInfoEmitter.cpp
using System;
using System.Collections;
using BeefLLVM.ADT;
using BeefLLVM.TableGen;

namespace bltblgen;

/// Writes the registers and register classes of a target as C++ tables.
class RegisterInfoEmitter
{
	RecordKeeper mRecords;
	CodeGenTarget mTarget ~ delete _;
	CodeGenRegBank mBank;
	/// The name of the generated class.
	String mClassName = new .() ~ delete _;

	public this(RecordKeeper records)
	{
		mRecords = records;
		mTarget = new .(records);
		mBank = mTarget.RegBank;
		mBank.ComputeDerivedInfo();
		mClassName.AppendF($"{mTarget.Name}GenRegisterInfo");
	}

	/// Generates the main file, which includes the others.
	public void Run(OutputFiles files)
	{
		void Include(StringView file, StringView macro)
		{
			files.mMain.AppendF($"#ifdef {macro}\n#undef {macro}\n#include \"{files.mPrefix}{file}\"\n#endif\n\n");
		}
		Include("Enums.inc", "GET_REGINFO_ENUM");
		EmitEnums(files.Add("Enums.inc"));
		Include("MCDesc.inc", "GET_REGINFO_MC_DESC");
		// Upstream writes the files in the order of their names.
		let header = files.Add("Header.inc");
		EmitMCDesc(files.Add("MCDesc.inc"));
		Include("Header.inc", "GET_REGINFO_HEADER");
		EmitTargetHeader(header);
		Include("TargetDesc.inc", "GET_REGINFO_TARGET_DESC");
		EmitTargetDesc(files.Add("TargetDesc.inc"));
	}

	void EmitEnums(String os)
	{
		let registers = mBank.mRegisters;
		let nameSpace = registers[0].mDef.GetString("Namespace");
		void Open(StringView name)
		{
			if (!name.IsEmpty)
				os.AppendF($"namespace {name} {{\n");
		}
		void Close(StringView name, StringView end = "\n\n")
		{
			if (!name.IsEmpty)
				os.AppendF($"}} // end namespace {name}{end}");
		}

		TableGenBackend.AppendSourceFileHeader(os, "Target Register Enum Values");
		os.AppendF($"namespace llvm {{\n\nclass MCRegisterClass;\nextern const MCRegisterClass {mTarget.Name}MCRegisterClasses[];\n\n");
		Open(nameSpace);
		os.Append("enum : unsigned {\n  NoRegister,\n");
		for (let reg in registers)
			os.AppendF($"  {reg.Name} = {reg.mEnumValue},\n");
		os.AppendF($"  NUM_TARGET_REGS // {registers.Count + 1}\n}};\n");
		Close(nameSpace, "\n");

		os.Append("\n// Register classes\n\n");
		Open(nameSpace);
		os.Append("enum {\n");
		for (let cls in mBank.mRegClasses)
			os.AppendF($"  {cls.mName}RegClassID = {cls.mEnumValue},\n");
		os.Append("\n};\n");
		Close(nameSpace);

		let altNames = mRecords.GetAllDerivedDefinitions("RegAltNameIndex");
		// One name is always there, NoRegAltName.
		if (altNames.Length > 1)
		{
			os.Append("\n// Register alternate name indices\n\n");
			Open(nameSpace);
			os.Append("enum {\n");
			for (let altName in altNames)
				os.AppendF($"  {altName.Name},\t// {@altName.Index}\n");
			os.AppendF($"  NUM_TARGET_REG_ALT_NAMES = {altNames.Length}\n}};\n");
			Close(nameSpace);
		}

		if (!mBank.mSubRegIndices.IsEmpty)
		{
			os.Append("\n// Subregister indices\n\n");
			let indexNamespace = mBank.mSubRegIndices[0].mNamespace;
			Open(indexNamespace);
			os.Append("enum : uint16_t {\n  NoSubRegister,\n");
			for (let index in mBank.mSubRegIndices)
				os.AppendF($"  {index.mName},\t// {index.mEnumValue}\n");
			os.Append("  NUM_TARGET_SUBREGS\n};\n");
			Close(indexNamespace);
		}

		os.Append("// Register pressure sets enum.\n");
		Open(nameSpace);
		os.Append("enum RegisterPressureSets {\n");
		for (let index in mBank.mPressureSetOrder)
			os.AppendF($"  {mBank.mPressureSets[index].mName} = {@index.Index},\n");
		os.Append("};\n");
		Close(nameSpace, "\n");
		os.Append("\n} // end namespace llvm\n\n");
	}

	void EmitRegUnitPressure(String os)
	{
		os.AppendF($"/// Get the weight in units of pressure for this register class.\nconst RegClassWeight &{mClassName}::\n");
		os.Append("getRegClassWeight(const TargetRegisterClass *RC) const {\n  static const RegClassWeight RCWeightTable[] = {\n");
		for (let cls in mBank.mRegClasses)
		{
			int weight = 0;
			if (!cls.mMembers.IsEmpty && !cls.mIsArtificial)
				weight = mBank.GetWeight(cls.BuildRegUnitSet(mBank, .. scope .()));
			os.AppendF($"    {{{cls.GetWeight(mBank)}, {weight}}},  \t// {cls.mName}\n");
		}
		os.Append("  };\n  return RCWeightTable[RC->getID()];\n}\n\n");

		bool hasUnitWeights = true;
		for (int unit < mBank.mNativeRegUnitCount)
			hasUnitWeights &= mBank.mRegUnits[unit].mWeight <= 1;
		os.AppendF($"/// Get the weight in units of pressure for this register unit.\nunsigned {mClassName}::\ngetRegUnitWeight(MCRegUnit RegUnit) const {{\n");
		os.AppendF($"  assert(static_cast<unsigned>(RegUnit) < {mBank.mNativeRegUnitCount} && \"invalid register unit\");\n");
		if (!hasUnitWeights)
		{
			os.Append("  static const uint8_t RUWeightTable[] = {\n    ");
			for (int unit < mBank.mNativeRegUnitCount)
				os.AppendF($"{mBank.mRegUnits[unit].mWeight}, ");
			os.Append("};\n  return RUWeightTable[static_cast<unsigned>(RegUnit)];\n");
		}
		else
			os.Append("  // All register units have unit weight.\n  return 1;\n");
		os.Append("}\n\n");

		os.AppendF($"\n// Get the number of dimensions of register pressure.\nunsigned {mClassName}::getNumRegPressureSets() const {{\n  return {mBank.mPressureSets.Count};\n}}\n\n");

		os.AppendF($"// Get the name of this register unit pressure set.\nconst char *{mClassName}::\ngetRegPressureSetName(unsigned Idx) const {{\n");
		os.Append("  static const char *PressureNameTable[] = {\n");
		int maxWeight = 0;
		for (let index in mBank.mPressureSetOrder)
		{
			let set = mBank.mPressureSets[index];
			maxWeight = Math.Max(maxWeight, set.mWeight);
			os.AppendF($"    \"{set.mName}\",\n");
		}
		os.Append("  };\n  return PressureNameTable[Idx];\n}\n\n");

		os.Append("// Get the register unit pressure limit for this dimension.\n// This limit must be adjusted dynamically for reserved registers.\n");
		os.AppendF($"unsigned {mClassName}::\ngetRegPressureSetLimit(const MachineFunction &MF, unsigned Idx) const {{\n");
		os.AppendF($"  static const {CodeGenTypes.GetMinimalType((.)maxWeight)} PressureLimitTable[] = {{\n");
		for (let index in mBank.mPressureSetOrder)
			os.AppendF($"    {mBank.mPressureSets[index].mWeight},  \t// {@index.Index}: {mBank.mPressureSets[index].mName}\n");
		os.Append("  };\n  return PressureLimitTable[Idx];\n}\n\n");

		let table = scope SequenceToOffsetTable<int32>(-1);
		let lists = scope List<List<int32>>();
		defer { ClearAndDeleteItems!(lists); }
		for (let sets in mBank.mPressureSetLists)
		{
			let list = new List<int32>();
			lists.Add(list);
			for (let set in sets)
				list.Add((.)mBank.mPressureSets[set].mOrder);
			list.Sort();
			table.Add(list);
		}
		table.Layout();
		os.Append("/// Table of pressure sets per register class or unit.\nstatic const int RCSetsTable[] = {\n");
		table.Emit(os, scope => AppendInt);
		os.Append("};\n\n");

		let offsetType = CodeGenTypes.GetMinimalType((.)table.mCount - 1);
		os.Append("/// Get the dimensions of register pressure impacted by this register class.\n/// Returns a -1 terminated array of pressure set IDs\n");
		os.AppendF($"const int *{mClassName}::\ngetRegClassPressureSets(const TargetRegisterClass *RC) const {{\n  static const {offsetType} RCSetStartTable[] = {{\n    ");
		for (int i < mBank.mRegClasses.Count)
			os.AppendF($"{table.Get(lists[i])},");
		os.Append("};\n  return &RCSetsTable[RCSetStartTable[RC->getID()]];\n}\n\n");

		os.Append("/// Get the dimensions of register pressure impacted by this register unit.\n/// Returns a -1 terminated array of pressure set IDs\n");
		os.AppendF($"const int *{mClassName}::\ngetRegUnitPressureSets(MCRegUnit RegUnit) const {{\n");
		os.AppendF($"  assert(static_cast<unsigned>(RegUnit) < {mBank.mNativeRegUnitCount} && \"invalid register unit\");\n");
		os.AppendF($"  static const {offsetType} RUSetStartTable[] = {{\n    ");
		for (int unit < mBank.mNativeRegUnitCount)
			os.AppendF($"{table.Get(lists[mBank.mRegUnits[unit].mPressureSetList])},");
		os.Append("};\n  return &RCSetsTable[RUSetStartTable[static_cast<unsigned>(RegUnit)]];\n}\n\n");
	}

	static void AppendInt(String strBuffer, int32 value) => value.ToString(strBuffer);

	static void AppendMask(String strBuffer, uint64 mask) => strBuffer.AppendF($"LaneBitmask(0x{mask:X16})");

	/// The length of the longest list of DWARF numbers.
	int MaxDwarfNumbers
	{
		get
		{
			int count = 0;
			for (let reg in mBank.mRegisters)
				count = Math.Max(count, reg.mDef.GetList("DwarfNumbers").Count);
			return count;
		}
	}

	const StringView[2] cFlavours = .("DwarfFlavour", "EHFlavour");

	void EmitRegMappingTables(String os, bool isDeclaration)
	{
		let flavourCount = MaxDwarfNumbers;
		let registers = scope List<(Record def, List<int64> numbers)>();
		defer
		{
			for (let entry in registers)
				delete entry.numbers;
		}
		for (let reg in mBank.mRegisters)
			registers.Add((reg.mDef, reg.mDef.GetListOfInts("DwarfNumbers", .. new .())));
		StableSort.Sort(registers, scope (a, b) => Record.CompareRegisters(a.def, b.def));
		// Of several registers with the same name the first one counts.
		for (int i = 1; i < registers.Count;)
		{
			if (registers[i].def.Name != registers[i - 1].def.Name)
			{
				i++;
				continue;
			}
			let name = CodeGenTarget.AppendQualifiedName(.. scope .(), registers[i].def);
			mRecords.mDiag.Warning(registers[i].def.mLocs, scope $"DWARF numbers for register {name}specified multiple times");
			delete registers[i].numbers;
			registers.RemoveAt(i);
		}
		if (flavourCount == 0)
			return;
		for (let entry in registers)
		{
			while (entry.numbers.Count < flavourCount)
				entry.numbers.Add(-1);
		}

		let nameSpace = mBank.mRegisters[0].mDef.GetString("Namespace");
		os.AppendF($"// {nameSpace} Dwarf<->LLVM register mappings.\n");

		void EmitTables(StringView direction, delegate void(int flavour) emitBody)
		{
			for (int j < 2)
			{
				for (int flavour < flavourCount)
				{
					let name = scope $"{nameSpace}{cFlavours[j]}{flavour}{direction}";
					os.AppendF($"extern const MCRegisterInfo::DwarfLLVMRegPair {name}[]");
					if (isDeclaration)
					{
						os.AppendF($";\nextern const unsigned {name}Size;\n\n");
						continue;
					}
					os.Append(" = {\n");
					emitBody(flavour);
					os.AppendF($"}};\nextern const unsigned {name}Size = std::size({name});\n\n");
				}
			}
		}

		EmitTables("Dwarf2L", scope [&](flavour) =>
			{
				let regOfNumber = scope Dictionary<int32, Record>();
				let numbers = scope List<int32>();
				for (let entry in registers)
				{
					let number = (int32)entry.numbers[flavour];
					if (number < 0)
						continue;
					if (!regOfNumber.ContainsKey(number))
						numbers.Add(number);
					regOfNumber[number] = entry.def;
				}
				numbers.Sort();
				for (let number in numbers)
				{
					os.AppendF($"  {{ {number}U, ");
					CodeGenTarget.AppendQualifiedName(os, regOfNumber[number]);
					os.Append(" },\n");
				}
			});

		let positions = scope Dictionary<Record, int>();
		for (let entry in registers)
			positions.Add(entry.def, @entry.Index);
		for (let reg in mBank.mRegisters)
		{
			let alias = reg.mDef.GetValue("DwarfAlias");
			if ((alias == null) || !((*alias).mValue is DefInit))
				continue;
			let numbers = registers[positions[reg.mDef]].numbers;
			let source = registers[positions[((DefInit)(*alias).mValue).mDef]].numbers;
			if (numbers != source)
				numbers.Set(source);
		}

		EmitTables("L2Dwarf", scope [&](flavour) =>
			{
				for (let entry in registers)
				{
					let number = (int32)entry.numbers[flavour];
					if (number == -1)
						continue;
					os.Append("  { ");
					CodeGenTarget.AppendQualifiedName(os, entry.def);
					os.AppendF($", {number}U }},\n");
				}
			});
	}

	/// Emits the code that sets the tables above.
	void EmitRegMapping(String os, bool isMember)
	{
		let flavourCount = MaxDwarfNumbers;
		if (flavourCount == 0)
			return;
		let nameSpace = mBank.mRegisters[0].mDef.GetString("Namespace");
		for (let direction in StringView[?]("Dwarf2L", "L2Dwarf"))
		{
			let method = (direction == "Dwarf2L") ? "mapDwarfRegsToLLVMRegs" : "mapLLVMRegsToDwarfRegs";
			for (int j < 2)
			{
				os.AppendF($"  switch ({cFlavours[j]}) {{\n  default:\n    llvm_unreachable(\"Unknown DWARF flavour\");\n");
				for (int flavour < flavourCount)
				{
					let name = scope $"{nameSpace}{cFlavours[j]}{flavour}{direction}";
					os.AppendF($"  case {flavour}:\n    {isMember ? "" : "RI->"}{method}({name}, {name}Size, {(j == 0) ? "false" : "true"});\n    break;\n");
				}
				os.Append("  }\n");
			}
		}
	}

	/// Appends the bits as hexadecimal numbers of a width.
	static void AppendBits(String strBuffer, BitVector bits, int width)
	{
		for (int i = 0; i < bits.mCount; i += width)
		{
			uint32 value = 0;
			for (int j < width)
			{
				if (bits[i + j])
					value |= (uint32)1 << j;
			}
			if (width == 8)
				strBuffer.AppendF($"0x{value:x2}, ");
			else
				strBuffer.AppendF($"0x{value:x8}, ");
		}
	}

	/// The differences from each number to the next, which repeat more often than the numbers.
	static void EncodeDifferences(int start, List<CodeGenRegister> regs, List<int16> differences)
	{
		int last = start;
		for (let reg in regs)
		{
			differences.Add((.)(reg.mEnumValue - last));
			last = reg.mEnumValue;
		}
	}

	/// The lists in the descriptor of a register.
	class RegisterLists
	{
		public List<int16> mSubRegs = new .() ~ delete _;
		public List<int16> mSuperRegs = new .() ~ delete _;
		public List<int16> mRegUnits = new .() ~ delete _;
		public List<int32> mSubRegIndices = new .() ~ delete _;
		public List<uint64> mLaneMasks = new .() ~ delete _;
	}

	void EmitMCDesc(String os)
	{
		TableGenBackend.AppendSourceFileHeader(os, "MC Register Information");
		let registers = mBank.mRegisters;
		let classes = mBank.mRegClasses;
		let target = mTarget.Name;

		// Tables with the lists of all registers.
		let differences = scope SequenceToOffsetTable<int16>(0);
		let laneMasks = scope SequenceToOffsetTable<uint64>();
		let subRegIndices = scope SequenceToOffsetTable<int32>();
		let regNames = scope StringOffsetTable();
		let lists = scope List<RegisterLists>();
		defer { ClearAndDeleteItems!(lists); }
		for (let reg in registers)
		{
			regNames.Add(reg.Name);
			let list = new RegisterLists();
			lists.Add(list);
			let subRegs = scope SetVector<CodeGenRegister>();
			reg.AddSubRegsPreOrder(subRegs);
			EncodeDifferences(reg.mEnumValue, subRegs.mItems, list.mSubRegs);
			differences.Add(list.mSubRegs);
			for (let subReg in subRegs)
				list.mSubRegIndices.Add((.)(reg.GetSubRegIndex(subReg)?.mEnumValue ?? 0));
			subRegIndices.Add(list.mSubRegIndices);
			EncodeDifferences(reg.mEnumValue, reg.mSuperRegs, list.mSuperRegs);
			differences.Add(list.mSuperRegs);
			int last = -1;
			for (let unit in reg.mNativeRegUnits)
			{
				if (last >= 0)
					list.mRegUnits.Add((.)(unit - last));
				last = unit;
				list.mLaneMasks.Add(reg.mRegUnitLaneMasks[list.mLaneMasks.Count]);
			}
			differences.Add(list.mRegUnits);
			laneMasks.Add(list.mLaneMasks);
		}
		differences.Layout();
		laneMasks.Layout();
		subRegIndices.Layout();

		os.AppendF($"namespace llvm {{\n\nextern const int16_t {target}RegDiffLists[] = {{\n");
		differences.Emit(os, scope (strBuffer, value) => value.ToString(strBuffer));
		os.AppendF($"}};\n\nextern const LaneBitmask {target}LaneMaskLists[] = {{\n");
		laneMasks.Emit(os, scope => AppendMask);
		os.AppendF($"}};\n\nextern const uint16_t {target}SubRegIdxLists[] = {{\n");
		subRegIndices.Emit(os, scope => AppendInt);
		os.Append("};\n\n");
		regNames.Layout();
		regNames.Emit(os, scope $"extern const char {target}RegStrings[]");

		os.AppendF($"extern const MCRegisterDesc {target}RegDesc[] = {{ // Descriptors\n  {{ {regNames.Get("")}, 0, 0, 0, 0, 0, 0, 0 }},\n");
		for (let reg in registers)
		{
			let list = lists[@reg.Index];
			// MCRegisterInfo.h has the same layout.
			let units = ((uint32)differences.Get(list.mRegUnits) << 12) | (uint32)reg.mNativeRegUnits.First;
			os.AppendF($"  {{ {regNames.Get(reg.Name)}, {differences.Get(list.mSubRegs)}, {differences.Get(list.mSuperRegs)}, {subRegIndices.Get(list.mSubRegIndices)}, ");
			os.AppendF($"{units}, {laneMasks.Get(list.mLaneMasks)}, {reg.mIsConstant ? 1 : 0}, {reg.mIsArtificial ? 1 : 0} }},\n");
		}
		os.Append("};\n\n");

		os.AppendF($"extern const MCPhysReg {target}RegUnitRoots[][2] = {{\n");
		for (int i < mBank.mNativeRegUnitCount)
		{
			let unit = mBank.mRegUnits[i];
			os.Append("  { ");
			CodeGenTarget.AppendQualifiedName(os, unit.mRoot.mDef);
			if (unit.mOtherRoot != null)
			{
				os.Append(", ");
				CodeGenTarget.AppendQualifiedName(os, unit.mOtherRoot.mDef);
			}
			os.Append(" },\n");
		}
		os.Append("};\n\n");

		os.Append("namespace {     // Register classes...\n");
		let classNames = scope StringOffsetTable();
		for (let cls in classes)
		{
			classNames.Add(cls.mName);
			let order = cls.mOrders[0];
			if (order.IsEmpty)
				continue;
			os.AppendF($"  // {cls.mName} Register Class...\n  const MCPhysReg {cls.mName}[] = {{\n    ");
			let bits = scope BitVector();
			for (let def in order)
			{
				CodeGenTarget.AppendQualifiedName(os, def);
				os.Append(", ");
				bits.Resize((mBank.GetReg(def).mEnumValue / 8 + 1) * 8);
				bits.Add(mBank.GetReg(def).mEnumValue);
			}
			os.AppendF($"\n  }};\n\n  // {cls.mName} Bit set.\n  const uint8_t {cls.mName}Bits[] = {{\n    ");
			AppendBits(os, bits, 8);
			os.Append("\n  };\n\n");
		}
		os.Append("} // end anonymous namespace\n\n");
		classNames.Layout();
		classNames.Emit(os, scope $"extern const char {target}RegClassStrings[]");

		os.AppendF($"extern const MCRegisterClass {target}MCRegisterClasses[] = {{\n");
		for (let cls in classes)
		{
			let count = cls.mOrders[0].Count;
			if (count == 0)
				os.Append("  { nullptr, nullptr, ");
			else
				os.AppendF($"  {{ {cls.mName}, {cls.mName}Bits, ");
			os.AppendF($"{classNames.Get(cls.mName)}, {count}, ");
			if (count == 0)
				os.Append("0, ");
			else
				os.AppendF($"sizeof({cls.mName}Bits), ");
			cls.AppendQualifiedName(os);
			os.AppendF($"RegClassID, {cls.mSizes.IsSimple ? cls.mSizes[0].mRegSize : 0}, {cls.mCopyCost}, {cls.mIsAllocatable ? "true" : "false"}, {cls.HasBaseClassOrder ? "true" : "false"} }},\n");
		}
		os.Append("};\n\n");

		EmitRegMappingTables(os, false);

		os.AppendF($"extern const uint16_t {target}RegEncodingTable[] = {{\n  0,\n");
		for (let reg in registers)
			os.AppendF($"  {reg.mDef.GetBits("HWEncoding").KnownBits},\n");
		os.Append("};\n");

		os.AppendF($"static inline void Init{target}MCRegisterInfo(MCRegisterInfo *RI, unsigned RA, unsigned DwarfFlavour = 0, unsigned EHFlavour = 0, unsigned PC = 0) {{\n");
		os.AppendF($"  RI->InitMCRegisterInfo({target}RegDesc, {registers.Count + 1}, RA, PC, {target}MCRegisterClasses, {classes.Count}, ");
		os.AppendF($"{target}RegUnitRoots, {mBank.mNativeRegUnitCount}, {target}RegDiffLists, {target}LaneMaskLists, {target}RegStrings, ");
		os.AppendF($"{target}RegClassStrings, {target}SubRegIdxLists, {mBank.mSubRegIndices.Count + 1},\n{target}RegEncodingTable);\n\n");
		EmitRegMapping(os, false);
		os.Append("}\n\n} // end namespace llvm\n\n");
	}

	void EmitTargetHeader(String os)
	{
		TableGenBackend.AppendSourceFileHeader(os, "Register Information Header Fragment");
		let target = mTarget.Name;
		os.AppendF($"#include \"llvm/CodeGen/TargetRegisterInfo.h\"\n\nnamespace llvm {{\n\nclass {target}FrameLowering;\n\n");
		os.AppendF($"struct {mClassName} : public TargetRegisterInfo {{\n  explicit {mClassName}(unsigned RA, unsigned D = 0, unsigned E = 0,\n");
		os.Append("      unsigned PC = 0, unsigned HwMode = 0);\n");
		if (!mBank.mSubRegIndices.IsEmpty)
		{
			os.Append("""
				  unsigned composeSubRegIndicesImpl(unsigned, unsigned) const override;
				  unsigned reverseComposeSubRegIndicesImpl(unsigned, unsigned) const override;
				  LaneBitmask composeSubRegIndexLaneMaskImpl(unsigned, LaneBitmask) const override;
				  LaneBitmask reverseComposeSubRegIndexLaneMaskImpl(unsigned, LaneBitmask) const override;
				  const TargetRegisterClass *getSubClassWithSubReg(const TargetRegisterClass *, unsigned) const override;
				  const TargetRegisterClass *getSubRegisterClass(const TargetRegisterClass *, unsigned) const override;

				""");
		}
		os.Append("""
			  const RegClassWeight &getRegClassWeight(const TargetRegisterClass *RC) const override;
			  unsigned getRegUnitWeight(MCRegUnit RegUnit) const override;
			  unsigned getNumRegPressureSets() const override;
			  const char *getRegPressureSetName(unsigned Idx) const override;
			  unsigned getRegPressureSetLimit(const MachineFunction &MF, unsigned Idx) const override;
			  const int *getRegClassPressureSets(const TargetRegisterClass *RC) const override;
			  const int *getRegUnitPressureSets(MCRegUnit RegUnit) const override;
			  ArrayRef<const char *> getRegMaskNames() const override;
			  ArrayRef<const uint32_t *> getRegMasks() const override;
			  bool isGeneralPurposeRegister(const MachineFunction &, MCRegister) const override;
			  bool isGeneralPurposeRegisterClass(const TargetRegisterClass *RC) const override;
			  bool isFixedRegister(const MachineFunction &, MCRegister) const override;
			  bool isArgumentRegister(const MachineFunction &, MCRegister) const override;
			  bool isConstantPhysReg(MCRegister PhysReg) const override final;
			  /// Devirtualized TargetFrameLowering.

			""");
		os.AppendF($"  static const {target}FrameLowering *getFrameLowering(\n      const MachineFunction &MF);\n");
		for (let cls in mBank.mRegClasses)
		{
			if (cls.HasBaseClassOrder)
			{
				os.Append("  const TargetRegisterClass *getPhysRegBaseClass(MCRegister Reg) const override;\n");
				break;
			}
		}
		os.Append("};\n\n");

		let nameSpace = mBank.mRegClasses[0].mNamespace;
		os.AppendF($"namespace {nameSpace} {{ // Register classes\n");
		for (let cls in mBank.mRegClasses)
			os.AppendF($"  extern const TargetRegisterClass {cls.mName}RegClass;\n");
		os.AppendF($"}} // end namespace {nameSpace}\n\n}} // end namespace llvm\n\n");
	}
}
