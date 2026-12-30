// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/utils/TableGen/Basic/IntrinsicEmitter.cpp (EmitAttributes)
using System;
using System.Collections;
using BeefLLVM.TableGen;

namespace bltblgen;

/// Writes the attributes of intrinsics. Every set of attributes is written only once.
class IntrinsicAttributes
{
	typealias AttributeList = List<CodeGenIntrinsic.ArgumentAttribute>;

	struct ArgumentSet : this(uint16 mArgument, uint16 mSet)
	{
		public static int operator<=>(Self a, Self b) => (a.mArgument != b.mArgument) ? (a.mArgument <=> b.mArgument) : (a.mSet <=> b.mSet);
	}

	RecordKeeper mRecords;
	List<CodeGenIntrinsic> mIntrinsics;
	/// The numbers of the sets for one argument by a text that stands for the set.
	Dictionary<String, int> mArgumentSets = new .() ~ DeleteDictionaryAndKeys!(_);
	/// The numbers of the lists of sets for all arguments.
	Dictionary<String, int> mArgumentLists = new .() ~ DeleteDictionaryAndKeys!(_);
	Dictionary<int, int> mFunctionSets = new .() ~ delete _;

	public this(RecordKeeper records, List<CodeGenIntrinsic> intrinsics)
	{
		mRecords = records;
		mIntrinsics = intrinsics;
	}

	static void AppendKey(String strBuffer, AttributeList attributes)
	{
		for (let attribute in attributes)
			strBuffer.AppendF($"{(int)attribute.mKind},{attribute.mValue},{attribute.mSecondValue};");
	}

	/// Gets the number for a key. True if it is new.
	static bool GetNumber(Dictionary<String, int> numbers, StringView key, out int number)
	{
		if (numbers.TryGetValueAlt(key, out number))
			return false;
		number = numbers.Count;
		numbers.Add(new .(key), number);
		return true;
	}

	static IntrinsicMemory GetMemory(CodeGenIntrinsic intrinsic)
	{
		return ((intrinsic.mMemory.mBits == 0) && intrinsic.mHasSideEffects) ? .Unknown : intrinsic.mMemory;
	}

	/// The attributes of a function that are only flags.
	static void GetFunctionFlags(CodeGenIntrinsic intrinsic, List<StringView> names)
	{
		void Add(bool isSet, StringView name)
		{
			if (isSet)
				names.Add(name);
		}
		Add(!intrinsic.mCanThrow, "NoUnwind");
		Add(intrinsic.mIsNoReturn, "NoReturn");
		Add(intrinsic.mIsNoCallback, "NoCallback");
		Add(intrinsic.mIsNoSync, "NoSync");
		Add(intrinsic.mIsNoFree, "NoFree");
		Add(intrinsic.mIsWillReturn, "WillReturn");
		Add(intrinsic.mIsCold, "Cold");
		Add(intrinsic.mIsNoDuplicate, "NoDuplicate");
		Add(intrinsic.mIsNoMerge, "NoMerge");
		Add(intrinsic.mIsConvergent, "Convergent");
		Add(intrinsic.mIsSpeculatable, "Speculatable");
		Add(intrinsic.mIsStrictFP, "StrictFP");
		Add(intrinsic.mIsNoCreateUndefOrPoison, "NoCreateUndefOrPoison");
	}

	static bool HasFunctionAttributes(CodeGenIntrinsic intrinsic) => !GetMemory(intrinsic).IsUnknown || !GetFunctionFlags(intrinsic, .. scope .()).IsEmpty;

	/// Intrinsics with the same key have the same attributes.
	static int GetFunctionKey(CodeGenIntrinsic intrinsic)
	{
		int key = GetMemory(intrinsic).mBits;
		for (let flag in bool[?](intrinsic.mCanThrow, intrinsic.mIsNoDuplicate, intrinsic.mIsNoMerge, intrinsic.mIsNoReturn, intrinsic.mIsNoCallback,
			intrinsic.mIsNoSync, intrinsic.mIsNoFree, intrinsic.mIsWillReturn, intrinsic.mIsCold, intrinsic.mIsConvergent, intrinsic.mIsSpeculatable,
			intrinsic.mHasSideEffects, intrinsic.mIsStrictFP, intrinsic.mIsNoCreateUndefOrPoison))
			key = (key << 1) | (flag ? 1 : 0);
		return key;
	}

	void EmitArgumentSet(String os, int number, AttributeList attributes)
	{
		os.AppendF($"\n  case {number}:\n    return AttributeSet::get(C, {{\n");
		for (let attribute in attributes)
		{
			switch (attribute.mKind)
			{
			case .NoCapture:
				os.Append("      Attribute::getWithCaptureInfo(C, CaptureInfo::none()),\n");
			case .Alignment, .Dereferenceable:
				os.AppendF($"      Attribute::get(C, Attribute::{attribute.mKind}, {(uint64)attribute.mValue}),\n");
			case .Range:
				os.AppendF($"      Attribute::get(C, Attribute::Range, ConstantRange(APInt(BitWidth, {attribute.mValue}, /*isSigned=*/true, /*implicitTrunc=*/true), ");
				os.AppendF($"APInt(BitWidth, {attribute.mSecondValue}, /*isSigned=*/true, /*implicitTrunc=*/true))),\n");
			default:
				os.AppendF($"      Attribute::get(C, Attribute::{attribute.mKind}),\n");
			}
		}
		os.Append("    });");
	}

	static void EmitFunctionSet(String os, int number, CodeGenIntrinsic intrinsic)
	{
		os.AppendF($"\n  case {number}: // {intrinsic.mName}\n    return AttributeSet::get(C, {{\n");
		for (let name in GetFunctionFlags(intrinsic, .. scope .()))
			os.AppendF($"      Attribute::get(C, Attribute::{name}),\n");
		let memory = GetMemory(intrinsic);
		if (!memory.IsUnknown)
		{
			os.Append("      // ");
			for (int i < 6)
			{
				let access = (memory.mBits >> (i * 2)) & 3;
				os.AppendF($"{(i > 0) ? ", " : ""}{(IntrinsicMemory.Location)i}: {(access == 0) ? "NoModRef" : (access == 1) ? "Ref" : (access == 2) ? "Mod" : "ModRef"}");
			}
			os.AppendF($"\n      Attribute::getWithMemoryEffects(C, MemoryEffects::createFromIntValue({memory.mBits})),\n");
		}
		os.Append("    });");
	}

	/// The number of bits for values below a limit.
	static int GetBitCount(int limit)
	{
		int count = 0;
		while ((1 << count) < limit)
			count++;
		return count;
	}

	public void Emit(String os)
	{
		os.Append("""
			// Add parameter attributes that are not common to all intrinsics.
			#ifdef GET_INTRINSIC_ATTRIBUTES
			static AttributeSet getIntrinsicArgAttributeSet(LLVMContext &C, unsigned ID,
			                                                Type *ArgType) {
			  unsigned BitWidth = ArgType->getScalarSizeInBits();
			  switch (ID) {
			  default: llvm_unreachable("Invalid attribute set number");
			""");
		for (let intrinsic in mIntrinsics)
		{
			for (let attributes in intrinsic.mArgumentAttributes)
			{
				if (!attributes.IsEmpty && GetNumber(mArgumentSets, AppendKey(.. scope .(), attributes), let number))
					EmitArgumentSet(os, number, attributes);
			}
		}
		os.Append("""

			  }
			} // getIntrinsicArgAttributeSet

			static AttributeSet getIntrinsicFnAttributeSet(LLVMContext &C, unsigned ID) {
			  switch (ID) {
			    default: llvm_unreachable("Invalid attribute set number");
			""");
		for (let intrinsic in mIntrinsics)
		{
			let number = mFunctionSets.Count;
			if (HasFunctionAttributes(intrinsic) && mFunctionSets.TryAdd(GetFunctionKey(intrinsic), number))
				EmitFunctionSet(os, number, intrinsic);
		}
		os.Append("\n  }\n} // getIntrinsicFnAttributeSet");
		EmitTables(os);
	}

	void EmitTables(String os)
	{
		// The first intrinsic with each list of attributes
		let examples = scope List<CodeGenIntrinsic>();
		let listNumbers = scope List<int>();
		for (let intrinsic in mIntrinsics)
		{
			let key = scope String();
			for (let attributes in intrinsic.mArgumentAttributes)
			{
				AppendKey(key, attributes);
				key.Append('|');
			}
			if (GetNumber(mArgumentLists, key, let number))
				examples.Add(intrinsic);
			listNumbers.Add(number);
		}

		let listBits = GetBitCount(examples.Count);
		let functionBits = GetBitCount(mFunctionSets.Count + 1);
		// The highest value stands for no attributes.
		let noFunctionSet = (1 << functionBits) - 1;
		let bits = Math.Max(1 << GetBitCount(listBits + functionBits), 8);
		if (bits > 64)
			mRecords.mDiag.Fatal("Packed ID of IntrinsicsToAttributesMap exceeds 64b!");
		else if (bits > 16)
			mRecords.mDiag.Warning("Packed ID of IntrinsicsToAttributesMap exceeds 16b, this may cause performance drop (pr106809), please consider redesigning intrinsic sets!");
		os.AppendF($"\nstatic constexpr uint{bits}_t IntrinsicsToAttributesMap[] = {{");
		for (let intrinsic in mIntrinsics)
		{
			let functionSet = HasFunctionAttributes(intrinsic) ? mFunctionSets[GetFunctionKey(intrinsic)] : noFunctionSet;
			os.AppendF($"\n    {functionSet} << {listBits} | {listNumbers[@intrinsic.Index]}, // {intrinsic.mName}");
		}
		os.Append("\n}; // IntrinsicsToAttributesMap\n");

		let table = scope SequenceToOffsetTable<ArgumentSet>();
		let sequences = scope List<List<ArgumentSet>>();
		defer { ClearAndDeleteItems!(sequences); }
		int maxCount = 0;
		for (let intrinsic in examples)
		{
			let sequence = new List<ArgumentSet>();
			sequences.Add(sequence);
			for (let attributes in intrinsic.mArgumentAttributes)
			{
				if (!attributes.IsEmpty)
					sequence.Add(.((uint16)@attributes.Index, (uint16)mArgumentSets.GetValueAlt(AppendKey(.. scope String(), attributes)).Value));
			}
			if (!sequence.IsEmpty)
				table.Add(sequence);
			maxCount = Math.Max(maxCount, sequence.Count + (HasFunctionAttributes(intrinsic) ? 1 : 0));
		}
		table.Layout();
		if (table.mCount >= 0xFFFF)
			mRecords.mDiag.Fatal("Size of ArgAttrIdTable exceeds supported limit");
		os.AppendF($"\nnamespace {{\nstruct ArgNoAttrIDPair {{\n  uint16_t ArgNo, ArgAttrID;\n}};\n}} // namespace\n\n// Number of entries: {table.mCount}\n");
		os.Append("static constexpr ArgNoAttrIDPair ArgAttrIdTable[] = {\n");
		table.Emit(os, scope (strBuffer, item) => strBuffer.AppendF($"{{{item.mArgument}, {item.mSet}}}"));
		os.Append("}; // ArgAttrIdTable\n\nnamespace {\nstruct ArgAttributesInfo {\n  uint16_t StartIndex;\n  uint16_t NumAttrs;\n};\n} // namespace\n\n");
		os.AppendF($"// Number of entries: {sequences.Count}\nstatic constexpr ArgAttributesInfo ArgAttributesInfoTable[] = {{\n");
		for (let sequence in sequences)
			os.AppendF($"  {{{sequence.IsEmpty ? 0 : table.Get(sequence)}, {sequence.Count}}},\n");
		os.Append("}; // ArgAttributesInfoTable\n");

		let template = scope CodeTemplate();
		template.Set("ListBits", listBits);
		template.Set("MaxCount", maxCount);
		template.Set("None", noFunctionSet);
		template.Append(os, """


			template <typename IDTy>
			inline std::pair<uint32_t, uint32_t> unpackID(const IDTy PackedID) {
			  constexpr uint8_t UniqAttributesBitSize = @ListBits@;
			  const uint32_t FnAttrID = PackedID >> UniqAttributesBitSize;
			  const uint32_t ArgAttrID = PackedID &
			    maskTrailingOnes<uint32_t>(UniqAttributesBitSize);
			  return {FnAttrID, ArgAttrID};
			}

			AttributeList Intrinsic::getAttributes(LLVMContext &C, ID id,
			                                       FunctionType *FT) {
			  if (id == 0)
			    return AttributeList();
			  auto [FnAttrID, ArgAttrID] = unpackID(IntrinsicsToAttributesMap[id - 1]);
			  using PairTy = std::pair<unsigned, AttributeSet>;
			  alignas(PairTy) char ASStorage[sizeof(PairTy) * @MaxCount@];
			  PairTy *AS = reinterpret_cast<PairTy *>(ASStorage);

			  // Construct an ArrayRef for easier range checking.
			  ArrayRef<ArgAttributesInfo> ArgAttributesInfoTableAR(ArgAttributesInfoTable);
			  if (ArgAttrID >= ArgAttributesInfoTableAR.size())
			    llvm_unreachable("Invalid arguments attribute ID");

			  auto [StartIndex, NumAttrs] = ArgAttributesInfoTableAR[ArgAttrID];
			  for (unsigned Idx = 0; Idx < NumAttrs; ++Idx) {
			    auto [ArgNo, ArgAttrID] = ArgAttrIdTable[StartIndex + Idx];
			    AS[Idx] = {ArgNo,
			        getIntrinsicArgAttributeSet(C, ArgAttrID, FT->getContainedType(ArgNo))};
			  }
			  if (FnAttrID != @None@) {
			    AS[NumAttrs++] = {AttributeList::FunctionIndex,
			                      getIntrinsicFnAttributeSet(C, FnAttrID)};
			  }
			  return AttributeList::get(C, ArrayRef(AS, NumAttrs));
			}

			AttributeSet Intrinsic::getFnAttributes(LLVMContext &C, ID id) {
			  if (id == 0)
			    return AttributeSet();
			  auto [FnAttrID, _] = unpackID(IntrinsicsToAttributesMap[id - 1]);
			  if (FnAttrID == @None@)
			    return AttributeSet();
			  return getIntrinsicFnAttributeSet(C, FnAttrID);
			}
			#endif // GET_INTRINSIC_ATTRIBUTES


			""");
	}
}
