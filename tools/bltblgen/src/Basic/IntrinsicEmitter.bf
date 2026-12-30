// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/utils/TableGen/Basic/IntrinsicEmitter.cpp
using System;
using System.Collections;
using BeefLLVM.TableGen;

namespace bltblgen;

/// Writes the enumeration of intrinsics and the tables for them.
class IntrinsicEmitter
{
	/// The target whose enumeration is written, or empty for the intrinsics of all targets.
	public static StringView sPrefix;

	RecordKeeper mRecords;
	CodeGenIntrinsicTable mTable ~ delete _;

	public this(RecordKeeper records)
	{
		mRecords = records;
		mTable = new .(records);
	}

	List<CodeGenIntrinsic> Intrinsics => mTable.mIntrinsics;

	public void EmitEnums(String os)
	{
		TableGenBackend.AppendSourceFileHeader(os, "Intrinsic Function Source Fragment");
		int index = 0;
		while ((index < mTable.mTargets.Count) && (mTable.mTargets[index].mName != sPrefix))
			index++;
		if (index == mTable.mTargets.Count)
		{
			let names = scope List<StringView>();
			for (int i = 1; i < mTable.mTargets.Count; i++)
				names.Add(mTable.mTargets[i].mName);
			mRecords.mDiag.Fatal(scope $"tried to generate intrinsics for unknown target {sPrefix}\nKnown targets are: {(scope String())..Join(", ", names.GetEnumerator())}");
		}
		let target = mTable.mTargets[index];
		let upper = scope String(sPrefix)..ToUpper();
		if (sPrefix.IsEmpty)
			os.Append("#ifdef GET_INTRINSIC_ENUM_VALUES\n");
		else
			os.AppendF($"#ifndef LLVM_IR_INTRINSIC_{upper}_ENUMS_H\n#define LLVM_IR_INTRINSIC_{upper}_ENUMS_H\nnamespace llvm::Intrinsic {{\nenum {upper}Intrinsics : unsigned {{\n");
		os.Append("// Enum values for intrinsics.\n");
		for (int i < target.mCount)
		{
			let intrinsic = Intrinsics[target.mOffset + i];
			os.AppendF($"    {intrinsic.mEnumName}");
			// The numbers differ from those of the other targets.
			if (i == 0)
				os.AppendF($" = {target.mOffset + 1}");
			os.Append(", ");
			os.Append(' ', Math.Max(40 - intrinsic.mEnumName.Length, 0));
			os.AppendF($" // {intrinsic.mName} ({mRecords.mDiag.mSourceMgr.AppendLocation(.. scope .(), intrinsic.mDef.mLocs[0])})\n");
		}
		if (!sPrefix.IsEmpty)
		{
			os.Append("}; // enum\n} // namespace llvm::Intrinsic\n#endif\n\n");
			return;
		}
		os.AppendF($"    num_intrinsics = {Intrinsics.Count + 1}\n#endif\n\n");

		os.Append("// llvm::Intrinsic::IITDescriptor::ArgKind.\n#ifdef GET_INTRINSIC_ARGKIND\n");
		if (let kinds = mRecords.GetDef("ArgKind"))
		{
			for (let value in kinds.mValues)
				os.AppendF($"    AK_{value.mName.AppendUnquoted(.. scope .())} = {value.mValue},\n");
		}
		else
			os.Append("#error \"ArgKind is not defined\"\n");
		os.Append("#endif\n\n");
	}

	public void EmitImplementation(String os)
	{
		TableGenBackend.AppendSourceFileHeader(os, "Intrinsic Function Source Fragment");
		EmitTypeInfo(os);
		os.Append("""
			// Target mapping.
			#ifdef GET_INTRINSIC_TARGET_DATA
			struct IntrinsicTargetInfo {
			  StringLiteral Name;
			  size_t Offset;
			  size_t Count;
			};
			static constexpr IntrinsicTargetInfo TargetInfos[] = {

			""");
		for (let target in mTable.mTargets)
			os.AppendF($"  {{\"{target.mName}\", {target.mOffset}, {target.mCount}}},\n");
		os.Append("};\n#endif\n\n");
		EmitNames(os);
		EmitBits(os, "OVERLOAD", "OTable", "Intrinsic ID to overload bitset.", scope (intrinsic) => intrinsic.mIsOverloaded);
		EmitGenerator(os);
		scope IntrinsicAttributes(mRecords, Intrinsics).Emit(os);
		EmitBits(os, "PRETTY_PRINT", "PPTable", "Intrinsic ID to pretty print bitset.", scope (intrinsic) => !intrinsic.mPrettyPrint.IsEmpty);
		EmitPrettyPrint(os);
		EmitBuiltins(os, true);
		EmitBuiltins(os, false);
	}

	void EmitTypeInfo(String os)
	{
		os.Append("#ifdef GET_INTRINSIC_IITINFO\n");
		let defs = scope List<Record>()..AddRange(mRecords.GetAllDerivedDefinitionsIfDefined("IIT_Base"));
		defs.Sort(scope (a, b) => a.GetInt("Number") <=> b.GetInt("Number"));
		for (let def in defs)
			os.AppendF($"  {def.Name} = {def.GetInt("Number")},\n");
		if (defs.IsEmpty)
			os.Append("#error \"class IIT_Base is not defined\"\n");
		os.Append("#endif\n\n");
	}

	void EmitNames(String os)
	{
		let table = scope StringToOffsetTable();
		table.Add("not_intrinsic");
		for (let intrinsic in Intrinsics)
			table.Add(intrinsic.mName);
		os.Append("// Intrinsic ID to name table.\n#ifdef GET_INTRINSIC_NAME_TABLE\n// Note that entry #0 is the invalid intrinsic!\n\n");
		table.EmitDefinition(os, "IntrinsicNameTable");
		os.AppendF($"\nstatic constexpr unsigned IntrinsicNameOffsetTable[] = {{\n  {table.Add("not_intrinsic")}, // not_intrinsic\n");
		for (let intrinsic in Intrinsics)
			os.AppendF($"  {table.Add(intrinsic.mName)}, // {intrinsic.mName}\n");
		os.Append("\n}; // IntrinsicNameOffsetTable\n\n#endif\n\n");
	}

	/// Emits a table with a bit for each intrinsic.
	void EmitBits(String os, StringView guard, StringView table, StringView comment, delegate bool(CodeGenIntrinsic) isSet)
	{
		os.AppendF($"// {comment}\n#ifdef GET_INTRINSIC_{guard}_TABLE\nstatic constexpr uint8_t {table}[] = {{\n  0\n  ");
		for (let intrinsic in Intrinsics)
		{
			// The first bit is for the invalid intrinsic.
			let bit = @intrinsic.Index + 1;
			if (bit % 8 == 0)
				os.Append(",\n  0");
			if (isSet(intrinsic))
				os.AppendF($" | (1<<{bit % 8})");
		}
		os.AppendF($"\n}};\n\nreturn ({table}[id/8] & (1 << (id%8))) != 0;\n#endif // GET_INTRINSIC_{guard}_TABLE\n\n");
	}

	static void GetTypeSignature(CodeGenIntrinsic intrinsic, List<uint8> signature)
	{
		for (let item in intrinsic.mDef.GetDef("TypeInfo").GetList("TypeSig").Elements)
			signature.Add((uint8)((IntInit)item).mValue);
	}

	/// Emits the types, packed into 16 bits each if possible, or else as a position in a second table.
	void EmitGenerator(String os)
	{
		const int cLong = 0xFFFF;
		let codes = scope List<int>();
		let longTable = scope SequenceToOffsetTable<uint8>(0);
		for (let intrinsic in Intrinsics)
		{
			let signature = GetTypeSignature(intrinsic, .. scope .());
			int code = 0;
			bool fits = signature.Count <= 4;
			for (int i = signature.Count - 1; fits && (i >= 0); i--)
			{
				fits = signature[i] <= 15;
				code = (code << 4) | signature[i];
			}
			// Longer ones fit if the rest is zero.
			if (!fits && (signature.Count > 4) && (signature.Count <= 8))
			{
				fits = true;
				code = 0;
				for (int i < signature.Count)
				{
					fits &= signature[i] <= ((i < 4) ? 15 : 0);
					if (i < 4)
						code |= (int)signature[i] << (i * 4);
				}
			}
			if (fits && (code < 0x8000))
			{
				codes.Add(code);
				continue;
			}
			longTable.Add(signature);
			codes.Add(cLong);
		}
		longTable.Layout();

		os.Append("// Global intrinsic function declaration type table.\n#ifdef GET_INTRINSIC_GENERATOR_GLOBAL\nstatic constexpr uint16_t IIT_Table[] = {\n  ");
		for (let code in codes)
		{
			if (@code.Index % 8 == 7)
				os.Append("\n  ");
			if (code != cLong)
			{
				os.AppendF($"0x{code:x}, ");
				continue;
			}
			let offset = longTable.Get(GetTypeSignature(Intrinsics[@code.Index], .. scope .()));
			if (offset >= 0x8000)
				mRecords.mDiag.Fatal("Offset of long encoding table exceeds encoding bits");
			os.AppendF($"(1U<<15) | {offset}, ");
		}
		os.Append("0\n};\n\nstatic constexpr unsigned char IIT_LongEncodingTable[] = {\n");
		if (longTable.mCount > 0)
			longTable.Emit(os, scope (strBuffer, item) => strBuffer.AppendF($"{item}"));
		os.Append("  255\n};\n#endif\n\n");
	}

	void EmitPrettyPrint(String os)
	{
		os.Append("""

			#ifdef GET_INTRINSIC_PRETTY_PRINT_ARGUMENTS
			void Intrinsic::printImmArg(ID IID, unsigned ArgIdx, raw_ostream &OS, const Constant *ImmArgVal) {
			  using namespace Intrinsic;
			  switch (IID) {

			""");
		for (let intrinsic in Intrinsics)
		{
			if (intrinsic.mPrettyPrint.IsEmpty)
				continue;
			os.AppendF($"  case {intrinsic.mEnumName}:\n    switch (ArgIdx) {{\n");
			for (let info in intrinsic.mPrettyPrint)
			{
				os.AppendF($"    case {info.mArgument}:\n      OS << \"{info.mName}=\";\n");
				if (!info.mFunction.IsEmpty)
				{
					let prefix = intrinsic.mTargetPrefix;
					os.AppendF($"      {prefix}{prefix.IsEmpty ? "" : "::"}{info.mFunction}(OS, ImmArgVal);\n");
				}
				os.Append("      return;\n");
			}
			os.Append("    }\n    break;\n");
		}
		os.Append("  default:\n    break;\n  }\n}\n#endif // GET_INTRINSIC_PRETTY_PRINT_ARGUMENTS\n");
	}

	/// The builtin functions of a compiler for one target.
	class BuiltinSet
	{
		public StringView mTarget;
		/// What all names begin with.
		public StringView mPrefix;
		public Dictionary<StringView, StringView> mEnumNames = new .() ~ delete _;
		public List<StringView> mSorted = new .() ~ delete _;
	}

	void EmitBuiltins(String os, bool isClang)
	{
		let compiler = isClang ? "Clang" : "MS", upper = isClang ? "CLANG" : "MS";
		let sets = scope List<BuiltinSet>();
		defer { ClearAndDeleteItems!(sets); }
		for (let intrinsic in Intrinsics)
		{
			let name = isClang ? intrinsic.mClangBuiltinName : intrinsic.mMSBuiltinName;
			if (name.IsEmpty)
				continue;
			var set = default(BuiltinSet);
			for (let other in sets)
			{
				if (other.mTarget == intrinsic.mTargetPrefix)
					set = other;
			}
			if (set == null)
				sets.Add(set = new .() { mTarget = intrinsic.mTargetPrefix, mPrefix = name });
			if (!set.mEnumNames.TryAdd(name, intrinsic.mEnumName))
				mRecords.mDiag.Fatal(intrinsic.mDef.mLocs, scope $"Intrinsic '{intrinsic.mDef.Name}': duplicate {compiler} builtin name!");
			int common = 0;
			while ((common < Math.Min(name.Length, set.mPrefix.Length)) && (name[common] == set.mPrefix[common]))
				common++;
			set.mPrefix = set.mPrefix.Substring(0, common);
		}
		// All lists are sorted for binary searches.
		sets.Sort(scope (a, b) => a.mTarget <=> b.mTarget);
		let table = scope StringToOffsetTable();
		for (let set in sets)
		{
			for (let name in set.mEnumNames.Keys)
				set.mSorted.Add(name);
			set.mSorted.Sort(scope (a, b) => a <=> b);
			for (let name in set.mSorted)
				table.Add(name.Substring(set.mPrefix.Length));
		}

		let template = scope CodeTemplate();
		template.Set("Upper", upper);
		template.Set("Compiler", compiler);
		// The space at the end of a line is as upstream writes it.
		template.Set("Space", " ");
		template.Append(os, """

			// Get the LLVM intrinsic that corresponds to a builtin. This is used by the
			// C front-end. The builtin name is passed in as BuiltinName, and a target
			// prefix (e.g. 'ppc') is passed in as TargetPrefix.
			#ifdef GET_LLVM_INTRINSIC_FOR_@Upper@_BUILTIN
			Intrinsic::ID
			Intrinsic::getIntrinsicFor@Compiler@Builtin(StringRef TargetPrefix,@Space@
			                                      StringRef BuiltinName) {
			  using namespace Intrinsic;

			""");
		if (sets.IsEmpty)
		{
			os.AppendF($"\n  return not_intrinsic;\n  }}\n#endif  // GET_LLVM_INTRINSIC_FOR_{upper}_BUILTIN\n");
			return;
		}
		table.EmitDefinition(os, "BuiltinNames");
		os.Append("""

			  struct BuiltinEntry {
			    ID IntrinsicID;
			    unsigned StrTabOffset;
			    const char *getName() const { return BuiltinNames[StrTabOffset].data(); }
			    bool operator<(StringRef RHS) const {
			      return strncmp(getName(), RHS.data(), RHS.size()) < 0;
			    }
			  };


			""");
		for (let set in sets)
		{
			if (set.mTarget.IsEmpty)
				os.Append("  // Target independent builtins.\n");
			else
				os.AppendF($"  // Builtins for {set.mTarget}.\n");
			os.AppendF($"  static constexpr BuiltinEntry {set.mTarget}Names[] = {{\n");
			for (let name in set.mSorted)
				os.AppendF($"    {{{set.mEnumNames[name]}, {table.Add(name.Substring(set.mPrefix.Length))}}}, // {name}\n");
			os.AppendF($"  }}; // {set.mTarget}Names\n\n");
		}
		os.Append("""

			  struct TargetEntry {
			    StringLiteral TargetPrefix;
			    ArrayRef<BuiltinEntry> Names;
			    StringLiteral CommonPrefix;
			    bool operator<(StringRef RHS) const {
			      return TargetPrefix < RHS;
			    };
			  };
			  static constexpr TargetEntry TargetTable[] = {

			""");
		for (let set in sets)
		{
			if (!set.mTarget.IsEmpty)
				os.AppendF($"    {{\"{set.mTarget}\", {set.mTarget}Names, \"{set.mPrefix}\"}},\n");
		}
		template.SetCondition("Independent", sets[0].mTarget.IsEmpty);
		template.Set("Prefix", sets[0].mPrefix);
		template.Append(os, """
			  };
			@if Independent

			  // Check if it's a target independent builtin.
			  // Copy the builtin name so we can use it in consume_front without clobbering
			  // if for the lookup in the target specific table.
			  StringRef Suffix = BuiltinName;
			  if (Suffix.consume_front("@Prefix@")) {
			    auto II = lower_bound(Names, Suffix);
			    if (II != std::end(Names) && II->getName() == Suffix)
			      return II->IntrinsicID;
			  }
			@end

			  auto TI = lower_bound(TargetTable, TargetPrefix);
			  if (TI == std::end(TargetTable) || TI->TargetPrefix != TargetPrefix)
			    return not_intrinsic;
			  // This is the last use of BuiltinName, so no need to copy before using it in
			  // consume_front.
			  if (!BuiltinName.consume_front(TI->CommonPrefix))
			    return not_intrinsic;
			  auto II = lower_bound(TI->Names, BuiltinName);
			  if (II == std::end(TI->Names) || II->getName() != BuiltinName)
			    return not_intrinsic;
			  return II->IntrinsicID;
			}
			#endif // GET_LLVM_INTRINSIC_FOR_@Upper@_BUILTIN


			""");
	}
}
