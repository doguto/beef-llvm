// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/utils/TableGen/Basic/RuntimeLibcallsEmitter.cpp and RuntimeLibcalls.cpp
using System;
using System.Collections;
using BeefLLVM.ADT;
using BeefLLVM.Support;
using BeefLLVM.TableGen;

namespace bltblgen;

/// Writes the functions that generated code calls, and which systems have them.
class RuntimeLibcallsEmitter
{
	/// A function that does what a call needs.
	class Implementation
	{
		public Record mDef;
		public StringView mFunction;
		/// The number of the call in the enumeration.
		public int mCall;
		public int mNumber;
	}

	/// When a function is available, and with which calling convention.
	struct Condition : this(Record mPredicate, Record mConvention)
	{
		public bool IsAlways => (mPredicate == null) || mPredicate.GetString("Cond").IsEmpty;

		public void AppendSuffix(String strBuffer)
		{
			if (mPredicate != null)
				strBuffer.AppendF($"_{mPredicate.Name}");
			if (mConvention != null)
				strBuffer.AppendF($"_{mConvention.Name}");
		}
	}

	class FunctionSet
	{
		public Condition mCondition;
		public List<Implementation> mFunctions = new .() ~ delete _;
	}

	class FunctionConditions
	{
		public List<Record> mPredicates = new .() ~ delete _;
		public Record mConvention;
	}

	RecordKeeper mRecords;
	Span<Record> mCalls;
	Dictionary<Record, int> mCallNumbers = new .() ~ delete _;
	/// Sorted by the names of the functions.
	List<Implementation> mImplementations = new .() ~ DeleteContainerAndItems!(_);
	Dictionary<Record, Implementation> mImplementationOf = new .() ~ delete _;

	public this(RecordKeeper records)
	{
		mRecords = records;
		mCalls = records.GetAllDerivedDefinitions("RuntimeLibcall");
		for (let call in mCalls)
			mCallNumbers.Add(call, @call.Index);
		let defs = scope List<Record>()..AddRange(records.GetAllDerivedDefinitions("RuntimeLibcallImpl"));
		defs.Sort(scope (a, b) =>
			{
				let order = a.GetString("LibCallFuncName") <=> b.GetString("LibCallFuncName");
				return (order != 0) ? order : (a.Name <=> b.Name);
			});
		for (let def in defs)
		{
			let call = def.GetDef("Provides");
			if (!mCallNumbers.TryGetValue(call, let number))
				records.mDiag.Fatal(def.mLocs, def.GetBit("IsDefault") ? "default implementations must provide a libcall" : "implementations must provide a libcall");
			// Zero stands for no function.
			let implementation = new Implementation() { mDef = def, mFunction = def.GetString("LibCallFuncName"), mCall = number, mNumber = @def.Index + 1 };
			mImplementations.Add(implementation);
			mImplementationOf.Add(def, implementation);
		}
	}

	void EmitEnums(String os)
	{
		let codeScope = CodeScope.IfDef(os, "GET_RUNTIME_LIBCALL_ENUM");
		defer delete codeScope;
		os.Append("namespace llvm {\nnamespace RTLIB {\nenum Libcall : unsigned short {\n");
		for (let call in mCalls)
			os.AppendF($"  {call.Name} = {@call.Index},\n");
		os.AppendF($"  UNKNOWN_LIBCALL = {mCalls.Length}\n}};\n\nenum LibcallImpl : unsigned short {{\n  Unsupported = 0,\n");
		for (let implementation in mImplementations)
			os.AppendF($"  impl_{implementation.mDef.Name} = {implementation.mNumber}, // {implementation.mFunction}\n");
		os.AppendF($"}};\nconstexpr size_t NumLibcallImpls = {mImplementations.Count + 1};\n}} // End namespace RTLIB\n}} // End namespace llvm\n");
	}

	void EmitNames(String os)
	{
		let codeScope = CodeScope.IfDef(os, "GET_INIT_RUNTIME_LIBCALL_NAMES");
		defer delete codeScope;
		let table = scope StringToOffsetTable();
		for (let implementation in mImplementations)
			table.Add(implementation.mFunction);
		table.EmitDefinition(os, "RuntimeLibcallImplNameTable", "RTLIB::RuntimeLibcallsInfo::");
		os.AppendF($"\nconst uint16_t RTLIB::RuntimeLibcallsInfo::RuntimeLibcallNameOffsetTable[] = {{\n  {table.Add("")}, // \n");
		for (let implementation in mImplementations)
			os.AppendF($"  {table.Add(implementation.mFunction)}, // {implementation.mFunction}\n");
		os.Append("};\n\nconst uint8_t RTLIB::RuntimeLibcallsInfo::RuntimeLibcallNameSizeTable[] = {\n  0,\n");
		for (let implementation in mImplementations)
			os.AppendF($"  {implementation.mFunction.Length},\n");
		os.Append("};\n\nconst RTLIB::Libcall llvm::RTLIB::RuntimeLibcallsInfo::ImplToLibcall[RTLIB::NumLibcallImpls] = {\n  RTLIB::UNKNOWN_LIBCALL, // RTLIB::Unsupported\n");
		for (let implementation in mImplementations)
			os.AppendF($"  RTLIB::{mCalls[implementation.mCall].GetString("Name")}, // RTLIB::impl_{implementation.mDef.Name}\n");
		os.Append("};\n\n");
	}

	/// Finds the size of a hash table and how many names share an entry at most.
	static void GetTableSize(List<uint32> hashes, out int size, out int collisionCount)
	{
		// More room makes lookups faster.
		const int cOverhead = 4;
		size = 0;
		int minSize = 1;
		while (minSize < hashes.Count)
			minSize *= 2;
		for (collisionCount = 1; ; collisionCount++)
		{
			for (size = minSize; size < cOverhead * hashes.Count; size *= 2)
			{
				let counts = scope List<int>();
				counts.Resize(size);
				bool fits = true;
				for (let hash in hashes)
				{
					if (++counts[hash % size] <= collisionCount)
						continue;
					fits = false;
					break;
				}
				if (fits)
					return;
			}
		}
	}

	void EmitLookup(String os)
	{
		let hashes = scope List<uint32>();
		let numbers = scope List<int>();
		let seen = scope HashSet<StringView>();
		int maxLength = 0;
		for (let implementation in mImplementations)
		{
			if (!seen.Add(implementation.mFunction))
				continue;
			maxLength = Math.Max(maxLength, implementation.mFunction.Length);
			numbers.Add(implementation.mNumber);
			hashes.Add((uint32)XXHash.XXH3(implementation.mFunction));
		}
		if (hashes.IsEmpty)
			mRecords.mDiag.Fatal("no runtime libcalls are implemented");
		{
			let codeScope = CodeScope.IfDef(os, "GET_LOOKUP_LIBCALL_IMPL_NAME_BODY");
			defer delete codeScope;
			os.AppendF($"  size_t Size = Name.size();\n  if (Size == 0 || Size > {maxLength})\n    return enum_seq(RTLIB::Unsupported, RTLIB::Unsupported);\n return lookupLibcallImplNameImpl(Name);\n");
		}

		GetTableSize(hashes, let size, let collisionCount);
		let table = scope List<int>();
		table.Resize(size * collisionCount);
		for (let hash in hashes)
		{
			var index = (int)(hash % size) * collisionCount;
			while (table[index] != 0)
				index++;
			table[index] = numbers[@hash.Index];
		}
		let codeScope = CodeScope.IfDef(os, "DEFINE_GET_LOOKUP_LIBCALL_IMPL_NAME");
		defer delete codeScope;
		os.Append("""
			static inline uint64_t hash(StringRef Str) {
			  return static_cast<uint32_t>(xxh3_64bits(Str));
			}

			iota_range<RTLIB::LibcallImpl> RTLIB::RuntimeLibcallsInfo::lookupLibcallImplNameImpl(StringRef Name) {

			""");
		os.AppendF($"  static constexpr uint16_t HashTableNameToEnum[{table.Count}] = {{\n");
		for (let number in table)
			os.AppendF($"    {number},\n");
		os.AppendF($"  }};\n\n  unsigned Idx = (hash(Name) % {size}) * {collisionCount};\n\n  for (int I = 0; I != {collisionCount}; ++I) {{\n");
		os.Append("""
			    const uint16_t Entry = HashTableNameToEnum[Idx + I];
			    const uint16_t StrOffset = RuntimeLibcallNameOffsetTable[Entry];
			    const uint8_t StrSize = RuntimeLibcallNameSizeTable[Entry];
			    StringRef Str(
			      &RTLIB::RuntimeLibcallsInfo::RuntimeLibcallImplNameTableStorage[StrOffset],
			      StrSize);
			    if (Str == Name)
			      return libcallImplNameHit(Entry, StrOffset);
			  }

			  return enum_seq(RTLIB::Unsupported, RTLIB::Unsupported);
			}

			""");
	}

	/// Evaluates a list of functions and notes which of them have conditions.
	void ExpandMembers(SetTheory sets, Record def, RecSet result, Dictionary<Implementation, FunctionConditions> conditions)
	{
		let members = scope RecSet();
		sets.Evaluate(def.GetValueInit("MemberList"), members, def.mLocs);
		result.AddRange(members.Items);
		let predicate = def.GetDef("AvailabilityPredicate");
		let convention = def.GetOptionalDef("CallingConv");
		if (predicate.GetString("Cond").IsEmpty && (convention == null))
			return;
		for (let member in members.Items)
		{
			if (!mImplementationOf.TryGetValue(member, let implementation))
				mRecords.mDiag.Fatal(def.mLocs, scope $"'{member.Name}' is not a RuntimeLibcallImpl");
			if (conditions.TryGetValue(implementation, let old))
				mRecords.mDiag.Error(def.mLocs, scope $"combining nested libcall set predicates currently unhandled: '{implementation.mFunction}'");
			let condition = old ?? new .();
			if (old == null)
				conditions.Add(implementation, condition);
			condition.mPredicates.Add(predicate);
			condition.mConvention = convention;
		}
	}

	void EmitLibrary(String os, Record library)
	{
		os.AppendF($"\n  if ({library.GetDef("TriplePred").GetString("Cond")}) {{\n");
		let defaultConvention = library.GetDef("DefaultLibcallCallingConv").GetString("CallingConv")..Trim();
		if (!defaultConvention.IsEmpty)
			os.AppendF($"    const CallingConv::ID DefaultCC = {defaultConvention};\n    for (CallingConv::ID &Entry : LibcallImplCallingConvs) {{\n      Entry = DefaultCC;\n    }}\n\n");

		let conditions = scope Dictionary<Implementation, FunctionConditions>();
		defer { for (let condition in conditions.Values) delete condition; }
		let sets = scope SetTheory(mRecords);
		sets.AddExpander("LibcallImpls", new (sets, def, result) => ExpandMembers(sets, def, result, conditions));
		// Those without conditions come first.
		let functionSets = scope List<FunctionSet>();
		defer { ClearAndDeleteItems!(functionSets); }
		let available = scope List<uint64>();
		available.Resize(mImplementations.Count / 64 + 1);
		void Add(Condition condition, Implementation implementation)
		{
			if (condition.IsAlways)
				available[implementation.mNumber / 64] |= (uint64)1 << (implementation.mNumber % 64);
			for (let set in functionSets)
			{
				if ((set.mCondition.mPredicate == condition.mPredicate) && (set.mCondition.mConvention == condition.mConvention))
				{
					set.mFunctions.Add(implementation);
					return;
				}
			}
			let set = new FunctionSet() { mCondition = condition };
			set.mFunctions.Add(implementation);
			functionSets.Add(set);
		}
		for (let element in sets.Expand(library.GetDef("MemberList")))
		{
			if (!mImplementationOf.TryGetValue(element, let implementation))
			{
				mRecords.mDiag.Error(library.mLocs, "entry for SystemLibrary is not a RuntimeLibcallImpl");
				mRecords.mDiag.Note(element.mLocs, scope $"invalid entry `{element.Name}`");
				continue;
			}
			if (!conditions.TryGetValue(implementation, let condition))
			{
				Add(.(null, null), implementation);
				continue;
			}
			for (let predicate in condition.mPredicates)
				Add(.(predicate, condition.mConvention), implementation);
		}

		os.Append("    static constexpr LibcallImplBitset SystemAvailableImpls({\n      ");
		for (let bits in available)
		{
			let index = @bits.Index;
			if (index > 0)
				os.Append((index % 4 == 0) ? ",\n      " : ", ");
			os.AppendF($"0x{bits:x14}");
		}
		os.Append("\n    });\n    AvailableLibcallImpls = SystemAvailableImpls;\n\n");
		UnstableSort.Sort(functionSets, scope (a, b) => (a.mCondition.mPredicate?.Name ?? "") <=> (b.mCondition.mPredicate?.Name ?? ""));
		for (let set in functionSets)
			EmitFunctionSet(os, library, set);
		os.Append("    return;\n  }\n");
	}

	void EmitFunctionSet(String os, Record library, FunctionSet set)
	{
		let indent = scope String(set.mCondition.IsAlways ? "    " : "      ");
		if (!set.mCondition.IsAlways)
			os.AppendF($"    if ({set.mCondition.mPredicate.GetString("Cond")}) {{\n");
		// Only one function is chosen for each call.
		StableSort.Sort(set.mFunctions, scope (a, b) => a.mCall <=> b.mCall);
		let functions = scope List<Implementation>();
		for (let implementation in set.mFunctions)
		{
			if (functions.IsEmpty || (functions.Back.mCall != implementation.mCall))
			{
				functions.Add(implementation);
				continue;
			}
			mRecords.mDiag.Warning(library.mLocs, scope $"conflicting implementations for libcall {mCalls[implementation.mCall].Name}: {functions.Back.mFunction}, {implementation.mFunction}");
		}
		let suffix = set.mCondition.AppendSuffix(.. scope .());
		os.AppendF($"{indent}static const RTLIB::LibcallImpl LibraryCalls{suffix}[] = {{\n");
		for (let implementation in functions)
			os.AppendF($"{indent}    RTLIB::impl_{implementation.mDef.Name}, // {implementation.mFunction}\n");
		os.AppendF($"{indent}}};\n\n{indent}for (const RTLIB::LibcallImpl Impl : LibraryCalls{suffix}) {{\n{indent}  setAvailable(Impl);\n");
		if (let convention = set.mCondition.mConvention)
			os.AppendF($"{indent}  setLibcallImplCallingConv(Impl, {convention.GetString("CallingConv")});\n");
		os.AppendF($"{indent}}}\n\n");
		if (!set.mCondition.IsAlways)
			os.Append("    }\n\n");
	}

	public void Run(String os)
	{
		TableGenBackend.AppendSourceFileHeader(os, "Runtime LibCalls Source Fragment", mRecords);
		EmitEnums(os);
		EmitNames(os);
		EmitLookup(os);
		let codeScope = CodeScope.IfDef(os, "GET_RUNTIME_LIBCALLS_INFO");
		defer delete codeScope;
		os.Append("void llvm::RTLIB::RuntimeLibcallsInfo::setTargetRuntimeLibcallSets(const llvm::Triple &TT, ExceptionHandling ExceptionModel, FloatABI::ABIType FloatABI, EABI EABIVersion, StringRef ABIName) {\n");
		for (let library in mRecords.GetAllDerivedDefinitions("SystemRuntimeLibrary"))
			EmitLibrary(os, library);
		os.Append("  LLVM_DEBUG(dbgs() << \"no system runtime library applied to target \\'\" << TT.str() << \"\\'\\n\");\n}\n\n");
	}
}
