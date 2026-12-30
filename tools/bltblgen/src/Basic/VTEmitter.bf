// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/utils/TableGen/Basic/VTEmitter.cpp
using System;
using System.Collections;
using BeefLLVM.TableGen;

namespace bltblgen;

/// Writes the list of machine value types.
static class VTEmitter
{
	struct Range
	{
		public StringView mFirst;
		public StringView mLast;
		public bool mIsClosed;
	}

	[NoReturn]
	static void FailType(Record type) => type.mRecords.mDiag.Fatal(type.mLocs, scope $"no IR type is known for '{type.Name}'");

	/// Appends C++ code that makes the IR type.
	static void AppendIRType(String os, Record type)
	{
		if (type.GetBit("isRISCVVecTuple"))
		{
			let fieldCount = type.GetInt("NF");
			os.AppendF($"TargetExtType::get(Context, \"riscv.vector.tuple\", ScalableVectorType::get(Type::getInt8Ty(Context), {type.GetInt("Size") / (fieldCount * 8)}), {fieldCount})");
			return;
		}
		let isVector = type.GetBit("isVector");
		if (isVector)
			os.AppendF($"{type.GetBit("isScalable") ? "Scalable" : "Fixed"}VectorType::get(");
		let element = isVector ? type.GetDef("ElementType") : type;
		let size = element.GetInt("Size");
		if (element.GetBit("isFP"))
		{
			let name = element.GetString("LLVMName");
			StringView ir;
			switch (size)
			{
			case 16: ir = (name == "bf16") ? "BFloatTy" : "HalfTy";
			case 32: ir = "FloatTy";
			case 64: ir = "DoubleTy";
			case 80: ir = "X86_FP80Ty";
			case 128: ir = (name == "ppcf128") ? "PPC_FP128Ty" : "FP128Ty";
			default: FailType(element);
			}
			os.AppendF($"Type::get{ir}(Context)");
		}
		else if (!element.GetBit("isInteger"))
			FailType(element);
		else if ((size == 1) || (size == 8) || (size == 16) || (size == 32) || (size == 64) || (size == 128))
			os.AppendF($"Type::getInt{size}Ty(Context)");
		else
			os.AppendF($"Type::getIntNTy(Context, {size})");
		if (isVector)
			os.AppendF($", {type.GetInt("nElem")})");
	}

	public static void Emit(RecordKeeper records, String os)
	{
		TableGenBackend.AppendSourceFileHeader(os, "ValueTypes Source Fragment", records);
		// The order of the definitions keeps ranges of types together.
		let types = scope List<Record>()..AddRange(records.GetAllDerivedDefinitions("ValueType"));
		types.Sort(scope (a, b) => a.mId <=> b.mId);
		let ranges = scope Dictionary<StringView, Range>();
		void UpdateRange(StringView key, StringView name, bool isPart)
		{
			if (!isPart)
			{
				if (ranges.ContainsKey(key))
					ranges[key].mIsClosed = true;
				return;
			}
			if (!ranges.ContainsKey(key))
				ranges.Add(key, .() { mFirst = name });
			if (ranges[key].mIsClosed)
				records.mDiag.Fatal(scope $"the types of {key} do not follow each other: '{name}'");
			ranges[key].mLast = name;
		}

		os.Append("#ifdef GET_VT_ATTR // (Ty, sz, Any, Int, FP, Vec, Sc, Tup, NF, NElem, EltTy)\n");
		for (let type in types)
		{
			let name = type.GetString("LLVMName");
			let isInteger = type.GetBit("isInteger"), isFP = type.GetBit("isFP"), isVector = type.GetBit("isVector");
			let isScalable = type.GetBit("isScalable"), isTuple = type.GetBit("isRISCVVecTuple");
			UpdateRange("INTEGER_FIXEDLEN_VECTOR_VALUETYPE", name, isInteger && isVector && !isScalable);
			UpdateRange("INTEGER_SCALABLE_VECTOR_VALUETYPE", name, isInteger && isScalable);
			UpdateRange("FP_FIXEDLEN_VECTOR_VALUETYPE", name, isFP && isVector && !isScalable);
			UpdateRange("FP_SCALABLE_VECTOR_VALUETYPE", name, isFP && isScalable);
			UpdateRange("FIXEDLEN_VECTOR_VALUETYPE", name, isVector && !isScalable);
			UpdateRange("SCALABLE_VECTOR_VALUETYPE", name, isScalable);
			UpdateRange("RISCV_VECTOR_TUPLE_VALUETYPE", name, isTuple);
			UpdateRange("VECTOR_VALUETYPE", name, isVector);
			UpdateRange("INTEGER_VALUETYPE", name, isInteger && !isVector);
			UpdateRange("FP_VALUETYPE", name, isFP && !isVector);
			UpdateRange("VALUETYPE", name, type.GetBit("isNormalValueType"));
			UpdateRange("CHERI_CAPABILITY_VALUETYPE", name, type.GetBit("isCheriCapability"));

			int Flag(bool value) => value ? 1 : 0;
			// Types that have the usual names get 3.
			int Kind(bool isKind, char8 letter) => !isKind ? 0 : name.StartsWith(letter) ? 3 : 1;
			os.AppendF($"  GET_VT_ATTR({name}, {type.GetInt("Size")}, {Flag(type.GetBit("isOverloaded"))}, {Kind(isInteger, 'i')}, {Kind(isFP, 'f')}, ");
			os.AppendF($"{Flag(isVector)}, {Flag(isScalable)}, {Flag(isTuple)}, {type.GetInt("NF")}, {isVector ? type.GetInt("nElem") : 0}, ");
			os.AppendF($"{isVector ? type.GetDef("ElementType").Name : "INVALID_SIMPLE_VALUE_TYPE"})\n");
		}
		os.Append("#endif\n\n#ifdef GET_VT_RANGES\n");
		let keys = scope List<StringView>(ranges.Keys);
		keys.Sort(scope (a, b) => StringView.Compare(a, b, false));
		for (let key in keys)
			os.AppendF($"  FIRST_{key} = {ranges[key].mFirst},\n  LAST_{key} = {ranges[key].mLast},\n");
		os.Append("#endif\n\n#ifdef GET_VT_VECATTR // (Ty, Sc, Tup, nElem, ElTy)\n");
		for (let type in types)
		{
			if (type.GetBit("isVector"))
				os.AppendF($"  GET_VT_VECATTR({type.GetString("LLVMName")}, {type.GetBit("isScalable") ? 1 : 0}, {type.GetBit("isRISCVVecTuple") ? 1 : 0}, {type.GetInt("nElem")}, {type.GetDef("ElementType").Name})\n");
		}
		os.Append("#endif\n\n#ifdef GET_VT_EVT\n");
		for (let type in types)
		{
			if (!type.GetBit("isInteger") && !type.GetBit("isVector") && !type.GetBit("isFP") && !type.GetBit("isRISCVVecTuple"))
				continue;
			os.AppendF($"  GET_VT_EVT({type.GetString("LLVMName")}, ");
			AppendIRType(os, type);
			os.Append(")\n");
		}
		os.Append("#endif\n\n");
	}
}
