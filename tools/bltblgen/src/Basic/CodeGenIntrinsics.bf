// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/utils/TableGen/Basic/CodeGenIntrinsics.cpp
using System;
using System.Collections;
using BeefLLVM.TableGen;

namespace bltblgen;

/// What an intrinsic does to memory: two bits for each kind of memory.
struct IntrinsicMemory
{
	public enum Location { ArgMem, InaccessibleMem, ErrnoMem, Other, TargetMem0, TargetMem1 }
	const int cAll = 0xFFF;
	const int cRead = 0x555;
	const int cWrite = 0xAAA;

	public int mBits;

	public this(int bits)
	{
		mBits = bits;
	}

	public static Self Unknown => .(cAll);
	public static Self None => .(0);
	public static Self ReadOnly => .(cRead);
	public static Self WriteOnly => .(cWrite);
	public static Self Only(Location location) => .(3 << ((int)location * 2));

	public bool MayRead => (mBits & cRead) != 0;
	public bool MayWrite => (mBits & cWrite) != 0;
	public bool IsUnknown => mBits == cAll;

	public static Self operator&(Self a, Self b) => .(a.mBits & b.mBits);
	public static Self operator|(Self a, Self b) => .(a.mBits | b.mBits);
}

class CodeGenIntrinsic
{
	public enum ArgumentAttributeKind
	{
		NoCapture,
		NoAlias,
		NoUndef,
		NonNull,
		Returned,
		ReadOnly,
		WriteOnly,
		ReadNone,
		ImmArg,
		Alignment,
		Dereferenceable,
		Range
	}

	public struct ArgumentAttribute : this(ArgumentAttributeKind mKind, int64 mValue, int64 mSecondValue)
	{
		public static int operator<=>(Self a, Self b)
		{
			if (a.mKind != b.mKind)
				return a.mKind <=> b.mKind;
			if (a.mValue != b.mValue)
				return (uint64)a.mValue <=> (uint64)b.mValue;
			return (uint64)a.mSecondValue <=> (uint64)b.mSecondValue;
		}
	}

	/// How to print an argument in a comment.
	public struct PrettyPrintInfo : this(int mArgument, StringView mName, StringView mFunction);

	public Record mDef;
	/// The name in IR, like llvm.bswap.
	public String mName = new .() ~ delete _;
	/// The name in the enumeration of all intrinsics.
	public StringView mEnumName;
	public StringView mClangBuiltinName;
	public StringView mMSBuiltinName;
	/// The target that has the intrinsic, or empty.
	public StringView mTargetPrefix;
	/// The LLVMType records.
	public List<Record> mReturnTypes = new .() ~ delete _;
	public List<Record> mParameterTypes = new .() ~ delete _;
	public IntrinsicMemory mMemory = .Unknown;
	public SDNodeProperties mProperties;
	public bool mIsOverloaded;
	public bool mIsCommutative;
	public bool mCanThrow;
	public bool mIsNoDuplicate;
	public bool mIsNoMerge;
	public bool mIsNoReturn;
	public bool mIsNoCallback;
	public bool mIsNoSync;
	public bool mIsNoFree;
	public bool mIsWillReturn;
	public bool mIsCold;
	public bool mIsConvergent;
	public bool mHasSideEffects;
	public bool mIsSpeculatable;
	public bool mIsStrictFP;
	public bool mIsNoCreateUndefOrPoison;
	/// The attributes of the return value and then of each parameter.
	public List<List<ArgumentAttribute>> mArgumentAttributes = new .() ~ DeleteContainerAndItems!(_);
	public List<PrettyPrintInfo> mPrettyPrint = new .() ~ delete _;

	public this(Record def, Span<Record> defaultProperties)
	{
		mDef = def;
		let diag = def.mRecords.mDiag;
		let defName = def.Name;
		if (!defName.StartsWith("int_"))
			diag.Fatal(def.mLocs, scope $"Intrinsic '{defName}' does not start with 'int_'!");
		mEnumName = defName.Substring(4);
		mClangBuiltinName = GetOptionalString("ClangBuiltinName");
		mMSBuiltinName = GetOptionalString("MSBuiltinName");
		mTargetPrefix = def.GetString("TargetPrefix");
		mName.Append(def.GetString("LLVMName"));

		let defaultName = scope $"llvm.{mEnumName}";
		defaultName.Replace('_', '.');
		if (mName.IsEmpty)
			mName.Set(defaultName);
		else
		{
			if (!mName.StartsWith("llvm."))
				diag.Fatal(def.mLocs, scope $"Intrinsic '{defName}'s name does not start with 'llvm.'!");
			if (mName == defaultName)
				diag.Note(def.mLocs, "Explicitly specified name matches default name, consider dropping it");
		}
		if (!mTargetPrefix.IsEmpty && !mName.StartsWith(scope $"llvm.{mTargetPrefix}."))
			diag.Fatal(def.mLocs, scope $"Intrinsic '{defName}' does not start with 'llvm.{mTargetPrefix}.'!");

		const int cMaxReturnCount = 257;
		let returnCount = def.GetList("RetTypes").Elements.Length;
		if (returnCount > cMaxReturnCount)
			diag.Fatal(def.mLocs, scope $"intrinsics can only return upto {cMaxReturnCount} values, '{defName}' returns {returnCount} values");
		let typeInfo = def.GetDef("TypeInfo");
		if (!typeInfo.IsSubClassOf("TypeInfoGen"))
			diag.Fatal(def.mLocs, scope $"TypeInfo field in {defName} should be of subclass of TypeInfoGen!");
		mIsOverloaded = typeInfo.GetBit("isOverloaded");
		// The types of the results are followed by those of the parameters.
		for (let type in typeInfo.GetListOfDefs("Types", .. scope .()))
			((@type.Index < returnCount) ? mReturnTypes : mParameterTypes).Add(type);

		for (let property in def.GetListOfDefs("IntrProperties", .. scope .()))
			SetProperty(property);
		if (!def.GetBit("DisableDefaultAttributes"))
		{
			for (let property in defaultProperties)
				SetProperty(property);
		}
		mProperties = .Parse(def);
		for (let attributes in mArgumentAttributes)
			attributes.Sort(scope (a, b) => a <=> b);
	}

	StringView GetOptionalString(StringView field)
	{
		if ((mDef.GetValue(field) == null) || mDef.IsUnset(field))
			return "";
		return mDef.GetString(field);
	}

	void SetProperty(Record property)
	{
		[NoReturn]
		void Fail(StringView message) => mDef.mRecords.mDiag.Fatal(mDef.mLocs, message);
		void AddAttribute(ArgumentAttributeKind kind, StringView first = "", StringView second = "")
		{
			let argument = property.GetInt("ArgNo");
			while (mArgumentAttributes.Count <= argument)
				mArgumentAttributes.Add(new .());
			mArgumentAttributes[argument].Add(.(kind, first.IsEmpty ? 0 : property.GetInt(first), second.IsEmpty ? 0 : property.GetInt(second)));
		}
		IntrinsicMemory GetMask(IntrinsicMemory start)
		{
			var mask = start;
			for (let location in property.GetListOfDefs("MemLoc", .. scope .()))
			{
				switch (location.Name)
				{
				case "TargetMem0": mask |= .Only(.TargetMem0);
				case "TargetMem1": mask |= .Only(.TargetMem1);
				case "InaccessibleMem": mask |= .Only(.InaccessibleMem);
				default: mDef.mRecords.mDiag.Fatal(location.mLocs, scope $"unknown IRMemLocation: {location.Name}");
				}
			}
			return mask;
		}

		switch (property.Name)
		{
		case "IntrNoMem":
			mMemory = .None;
			return;
		case "IntrReadMem":
			if (!mMemory.MayRead)
				Fail("IntrReadMem cannot be used after IntrNoMem or IntrWriteMem. Default is ReadWrite");
			mMemory &= .ReadOnly;
			return;
		case "IntrWriteMem":
			if (!mMemory.MayWrite)
				Fail("IntrWriteMem cannot be used after IntrNoMem or IntrReadMem. Default is ReadWrite");
			mMemory &= .WriteOnly;
			return;
		case "IntrArgMemOnly":
			mMemory &= .Only(.ArgMem);
			return;
		case "IntrInaccessibleMemOnly":
			mMemory &= .Only(.InaccessibleMem);
			return;
		case "IntrInaccessibleMemOrArgMemOnly":
			mMemory &= IntrinsicMemory.Only(.InaccessibleMem) | IntrinsicMemory.Only(.ArgMem);
			return;
		case "Commutative":
			mIsCommutative = true;
			return;
		case "Throws":
			mCanThrow = true;
			return;
		case "IntrNoDuplicate":
			mIsNoDuplicate = true;
			return;
		case "IntrNoMerge":
			mIsNoMerge = true;
			return;
		case "IntrConvergent":
			mIsConvergent = true;
			return;
		case "IntrNoReturn":
			mIsNoReturn = true;
			return;
		case "IntrNoCallback":
			mIsNoCallback = true;
			return;
		case "IntrNoSync":
			mIsNoSync = true;
			return;
		case "IntrNoFree":
			mIsNoFree = true;
			return;
		case "IntrWillReturn":
			mIsWillReturn = !mIsNoReturn;
			return;
		case "IntrCold":
			mIsCold = true;
			return;
		case "IntrSpeculatable":
			mIsSpeculatable = true;
			return;
		case "IntrHasSideEffects":
			mHasSideEffects = true;
			return;
		case "IntrStrictFP":
			mIsStrictFP = true;
			return;
		case "IntrNoCreateUndefOrPoison":
			mIsNoCreateUndefOrPoison = true;
			return;
		default:
		}

		if (property.IsSubClassOf("IntrRead"))
			mMemory &= GetMask(.WriteOnly);
		else if (property.IsSubClassOf("IntrWrite"))
			mMemory &= GetMask(.ReadOnly);
		else if (property.IsSubClassOf("NoCapture"))
			AddAttribute(.NoCapture);
		else if (property.IsSubClassOf("NoAlias"))
			AddAttribute(.NoAlias);
		else if (property.IsSubClassOf("NoUndef"))
			AddAttribute(.NoUndef);
		else if (property.IsSubClassOf("NonNull"))
			AddAttribute(.NonNull);
		else if (property.IsSubClassOf("Returned"))
			AddAttribute(.Returned);
		else if (property.IsSubClassOf("ReadOnly"))
			AddAttribute(.ReadOnly);
		else if (property.IsSubClassOf("WriteOnly"))
			AddAttribute(.WriteOnly);
		else if (property.IsSubClassOf("ReadNone"))
			AddAttribute(.ReadNone);
		else if (property.IsSubClassOf("ImmArg"))
			AddAttribute(.ImmArg);
		else if (property.IsSubClassOf("Align"))
			AddAttribute(.Alignment, "Align");
		else if (property.IsSubClassOf("Dereferenceable"))
			AddAttribute(.Dereferenceable, "Bytes");
		else if (property.IsSubClassOf("Range"))
			AddAttribute(.Range, "Lower", "Upper");
		else if (property.IsSubClassOf("ArgInfo"))
			ReadArgumentInfo(property);
		else
			Fail(scope $"Unknown property '{property.Name}'!");
	}

	void ReadArgumentInfo(Record info)
	{
		let diag = mDef.mRecords.mDiag;
		let argument = info.GetInt("ArgNo") - 1;
		if (argument < 0)
			diag.Fatal(info.mLocs, "ArgInfo requires ArgNo >= 1 (0 is return value)");
		StringView name = "", functionName = "";
		for (let property in info.GetListOfDefs("Properties", .. scope .()))
		{
			if (property.IsSubClassOf("ArgName"))
				name = property.GetString("Name");
			else if (property.IsSubClassOf("ImmArgPrinter"))
				functionName = property.GetString("FuncName");
			else
				diag.Fatal(property.mLocs, scope $"Unknown ArgProperty type: {property.Name}");
		}
		for (let other in mPrettyPrint)
		{
			if (other.mArgument == argument)
				diag.Fatal(mDef.mLocs, scope $"ArgInfo for argument {argument} is already defined as '{other.mFunction}'");
		}
		mPrettyPrint.Add(.(argument, name, functionName));
	}

	public bool IsPointerParameter(int index)
	{
		return (index < mParameterTypes.Count) && (mParameterTypes[index].IsSubClassOf("LLVMQualPointerType") || mParameterTypes[index].IsSubClassOf("LLVMAnyPointerType"));
	}

	public bool IsImmediateParameter(int index)
	{
		return (index + 1 < mArgumentAttributes.Count) && mArgumentAttributes[index + 1].Contains(.(.ImmArg, 0, 0));
	}
}

/// All intrinsics, those without a target first, then by their names.
class CodeGenIntrinsicTable
{
	/// The intrinsics of a target.
	public struct TargetSet : this(StringView mName, int mOffset, int mCount);

	public List<CodeGenIntrinsic> mIntrinsics = new .() ~ DeleteContainerAndItems!(_);
	/// The first one is for the intrinsics without a target.
	public List<TargetSet> mTargets = new .() ~ delete _;

	public this(RecordKeeper records)
	{
		let defaultProperties = scope List<Record>();
		for (let property in records.GetAllDerivedDefinitions("IntrinsicProperty"))
		{
			if (property.GetBit("IsDefault"))
				defaultProperties.Add(property);
		}
		for (let def in records.GetAllDerivedDefinitions("Intrinsic"))
			mIntrinsics.Add(new .(def, defaultProperties));
		mIntrinsics.Sort(scope (a, b) =>
			{
				if (a.mTargetPrefix.IsEmpty != b.mTargetPrefix.IsEmpty)
					return a.mTargetPrefix.IsEmpty ? -1 : 1;
				let order = StringView.Compare(a.mName, b.mName, false);
				return (order != 0) ? order : (a.mDef.mId <=> b.mDef.mId);
			});

		mTargets.Add(.("", 0, 0));
		for (let intrinsic in mIntrinsics)
		{
			if (intrinsic.mTargetPrefix != mTargets.Back.mName)
				mTargets.Add(.(intrinsic.mTargetPrefix, @intrinsic.Index, 0));
			mTargets.Back.mCount++;
		}
		CheckDuplicates(records);
		CheckTargetIndependentNames(records);
		CheckOverloadSuffixes(records);
	}

	void CheckDuplicates(RecordKeeper records)
	{
		for (int i = 1; i < mIntrinsics.Count; i++)
		{
			if (mIntrinsics[i].mName != mIntrinsics[i - 1].mName)
				continue;
			records.mDiag.Error(mIntrinsics[i].mDef.mLocs, scope $"Intrinsic `{mIntrinsics[i].mName}` is already defined");
			records.mDiag.FatalNote(mIntrinsics[i - 1].mDef.mLocs, "Previous definition here");
		}
	}

	/// Intrinsics without a target must not look as if they belonged to one.
	void CheckTargetIndependentNames(RecordKeeper records)
	{
		let targets = scope HashSet<StringView>();
		for (let target in mTargets)
		{
			if (@target.Index > 0)
				targets.Add(target.mName);
		}
		for (int i < mTargets[0].mCount)
		{
			let intrinsic = mIntrinsics[i];
			let prefix = FirstPart(intrinsic.mName.Substring(5));
			if (targets.Contains(prefix))
				records.mDiag.Fatal(intrinsic.mDef.mLocs, scope $"target independent intrinsic `{intrinsic.mName}' has prefix `llvm.{prefix}` that conflicts with intrinsics for target `{prefix}`");
		}
	}

	static StringView FirstPart(StringView name)
	{
		let dot = name.IndexOf('.');
		return (dot < 0) ? name : name.Substring(0, dot);
	}

	/// Whether a part of a name could stand for a type. This may say so for some that cannot.
	static bool LooksLikeType(StringView suffix)
	{
		if (suffix.Contains('_'))
			return true;
		if ((suffix.Length >= 2) && ((suffix[0] == 'a') || (suffix[0] == 'v')) && suffix[1].IsDigit)
			return true;
		if ((suffix.Length >= 4) && suffix.StartsWith("nxv") && suffix[3].IsDigit)
			return true;
		if ((suffix.Length > 1) && suffix.StartsWith('t'))
			return false;
		if ((suffix.Length > 1) && ((suffix[0] == 'p') || (suffix[0] == 'i')))
		{
			bool isNumber = true;
			for (let c in suffix.Substring(1).RawChars)
				isNumber &= c.IsDigit;
			if (isNumber)
				return true;
		}
		switch (suffix)
		{
		case "isVoid", "Metadata", "f16", "f32", "f64", "f80", "f128", "bf16", "ppcf128", "x86amx": return true;
		default: return false;
		}
	}

	/// The name of an intrinsic must not be that of an overloaded one with types behind it.
	void CheckOverloadSuffixes(RecordKeeper records)
	{
		for (let target in mTargets)
		{
			CodeGenIntrinsic overloaded = null;
			for (int i < target.mCount)
			{
				let intrinsic = mIntrinsics[target.mOffset + i];
				if (overloaded == null)
				{
					if (intrinsic.mIsOverloaded)
						overloaded = intrinsic;
					continue;
				}
				StringView name = intrinsic.mName, prefix = overloaded.mName;
				if (!name.StartsWith(prefix) || (name[prefix.Length] != '.'))
				{
					overloaded = null;
					continue;
				}
				let suffix = FirstPart(name.Substring(prefix.Length + 1));
				if (!LooksLikeType(suffix))
					continue;
				records.mDiag.Error(intrinsic.mDef.mLocs, scope $"intrinsic `{name}` cannot share prefix `{name.Substring(0, prefix.Length + 1 + suffix.Length)}` with another overloaded intrinsic `{prefix}`");
				records.mDiag.Note(overloaded.mDef.mLocs, scope $"Overloaded intrinsic `{prefix}` defined here");
			}
		}
	}
}
