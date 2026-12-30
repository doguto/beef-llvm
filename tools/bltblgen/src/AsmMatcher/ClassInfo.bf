// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/utils/TableGen/AsmMatcherEmitter.cpp
using System;
using System.Collections;
using BeefLLVM.ADT;
using BeefLLVM.TableGen;

namespace bltblgen;

enum ClassKind
{
	/// One token.
	case Token;
	case RegisterClass;
	case RegisterClassByHwMode;
	/// A class that the target defines.
	case User;
}

/// A class of operands that can be matched.
class ClassInfo
{
	public ClassKind mKind;
	/// The number among the classes of its kind.
	public int mIndex;
	/// For users' classes only the direct ones, for registers all.
	public List<ClassInfo> mSuperClasses = new .() ~ delete _;
	/// The name in the enumeration.
	public String mName = new .() ~ delete _;
	public String mClassName = new .() ~ delete _;
	/// The token, or the name of the TableGen class, or empty for derived classes.
	public String mValueName = new .() ~ delete _;
	/// The method that tells whether an operand is in the class.
	public String mPredicateMethod = new .() ~ delete _;
	/// The method that adds an operand to an instruction.
	public String mRenderMethod = new .() ~ delete _;
	/// The method that parses an operand, or empty.
	public StringView mParserMethod;
	/// The registers, or null. Their positions follow the numbers of their records.
	public BitVector mRegisters;
	/// The kind and text of the message if the predicate fails, or empty.
	public StringView mDiagnosticType;
	public StringView mDiagnosticString;
	public bool mIsOptional;
	/// The method that gives the operand if it is left out.
	public String mDefaultMethod = new .() ~ delete _;
	/// The place in the order of classes. It is the same for classes that no order separates.
	public int mRank;

	public bool IsRegisterClass => mKind == .RegisterClass;
	public bool IsUserClass => mKind == .User;

	public void SetName(StringView className)
	{
		mClassName.Set(className);
		mName..Set("MCK_").Append(className);
	}

	ClassInfo GetRoot(out int depth)
	{
		depth = 0;
		var root = this;
		for (; !root.mSuperClasses.IsEmpty; depth++)
			root = root.mSuperClasses[0];
		return root;
	}

	/// Orders classes so that each comes before those that contain it.
	public static int Compare(ClassInfo a, ClassInfo b)
	{
		if (a === b)
			return 0;
		if (a.mKind != b.mKind)
			return a.mKind.Underlying <=> b.mKind.Underlying;
		switch (a.mKind)
		{
		case .Token, .User:
			let rootA = a.GetRoot(let depthA);
			let rootB = b.GetRoot(let depthB);
			// All tokens count as related.
			if ((rootA !== rootB) && (a.mKind == .User))
				return CompareStrings(rootA.mValueName, rootB.mValueName);
			if (depthA != depthB)
				return depthB <=> depthA;
		case .RegisterClass:
			let countA = a.mRegisters.SetCount;
			let countB = b.mRegisters.SetCount;
			if (countA != countB)
				return countA <=> countB;
		case .RegisterClassByHwMode:
			return a.mIndex <=> b.mIndex;
		}
		return CompareStrings(a.mValueName, b.mValueName);
	}

	static int CompareStrings(StringView a, StringView b) => StringView.Compare(a, b, false);

	/// Adds the classes that contain this one.
	public void GetAllSuperClasses(HashSet<ClassInfo> classes)
	{
		for (let cls in mSuperClasses)
		{
			if (classes.Add(cls))
				cls.GetAllSuperClasses(classes);
		}
	}
}
