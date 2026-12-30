// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/utils/TableGen/CallingConvEmitter.cpp
using System;
using System.Collections;
using BeefLLVM.TableGen;

namespace bltblgen;

/// Writes the functions that assign arguments to registers and to the stack.
class CallingConvEmitter
{
	/// The registers that a calling convention can use, by name.
	class RegisterList
	{
		public StringView mName;
		public List<String> mRegisters = new .() ~ DeleteContainerAndItems!(_);

		public void Add(StringView name)
		{
			int position = 0;
			for (; position < mRegisters.Count; position++)
			{
				let order = StringView.Compare(mRegisters[position], name, false);
				if (order == 0)
					return;
				if (order > 0)
					break;
			}
			mRegisters.Insert(position, new String(name));
		}
	}

	RecordKeeper mRecords;
	CodeGenTarget mTarget ~ delete _;
	Dictionary<StringView, Record> mRegisterOfName = new .() ~ delete _;
	List<RegisterList> mAssigned = new .() ~ DeleteContainerAndItems!(_);
	List<RegisterList> mAssignedForSwift = new .() ~ DeleteContainerAndItems!(_);
	/// Numbers the variables within a function.
	int mCounter;
	bool mIsSwiftAction;

	public this(RecordKeeper records)
	{
		mRecords = records;
		mTarget = new .(records);
		for (let reg in mTarget.RegBank.mRegisters)
			mRegisterOfName.TryAdd(reg.mDef.Name, reg.mDef);
	}

	static void AppendHeader(String os, Record convention)
	{
		var padding = convention.Name.Length;
		if (convention.GetBit("Entry"))
		{
			os.Append("bool llvm::");
			padding += 12;
		}
		else
		{
			os.Append("static bool ");
			padding += 13;
		}
		os.AppendF($"{convention.Name}(unsigned ValNo, MVT ValVT,\n");
		os.Append(' ', padding);
		os.Append("MVT LocVT, CCValAssign::LocInfo LocInfo,\n");
		os.Append(' ', padding);
		os.Append("ISD::ArgFlagsTy ArgFlags, Type *OrigTy, CCState &State)");
	}

	public void Run(String os)
	{
		TableGenBackend.AppendSourceFileHeader(os, "Calling Convention Implementation Fragment");
		let conventions = mRecords.GetAllDerivedDefinitions("CallingConv");
		let guard = CodeScope.If(os, "!defined(GET_CC_REGISTER_LISTS)");
		defer delete guard;
		// Declare them first, as they can refer to each other.
		for (let convention in conventions)
		{
			if (convention.GetBit("Custom"))
				continue;
			AppendHeader(os, convention);
			os.Append(";\n");
		}
		for (let convention in conventions)
		{
			if (!convention.GetBit("Custom"))
				AppendConvention(os, convention);
		}
		AppendRegisterLists(os);
	}

	void AppendConvention(String os, Record convention)
	{
		mCounter = 0;
		mAssigned.Add(new .() { mName = convention.Name });
		os.Append("\n\n");
		AppendHeader(os, convention);
		os.Append(" {\n");
		let superClasses = scope List<Record>();
		for (let action in convention.GetListOfDefs("Actions", .. scope .()))
		{
			mIsSwiftAction = false;
			superClasses.Clear();
			action.GetSuperClasses(superClasses);
			for (let cls in superClasses)
				mIsSwiftAction |= cls.Name.StartsWith("CCIfSwift");
			os.Append('\n');
			AppendAction(os, action, "  ");
		}
		os.Append("\n  return true; // CC didn't match.\n}\n");
	}

	/// Appends the name of a register that is given by its definition or by its name.
	void AppendRegister(String strBuffer, Init init)
	{
		if (let def = init as DefInit)
		{
			CodeGenTarget.AppendQualifiedName(strBuffer, def.mDef);
			return;
		}
		if (let name = init as StringInit)
		{
			if (mRegisterOfName.TryGetValue(name.mValue, let def))
			{
				CodeGenTarget.AppendQualifiedName(strBuffer, def);
				return;
			}
		}
		mRecords.mDiag.Fatal(scope $"register not defined: {init}");
	}

	void AppendAllocateReg(String os, StringView indent, Span<ListInit> lists)
	{
		let parameters = scope String();
		if (lists[0].Count == 1)
		{
			for (let list in lists)
			{
				if (@list.Index > 0)
					parameters.Append(", ");
				if (list.Elements.IsEmpty)
					mRecords.mDiag.Fatal(scope $"no shadow register for {lists[0].Elements[0]}");
				AppendRegister(parameters, list.Elements[0]);
			}
		}
		else
		{
			for (let list in lists)
			{
				let name = scope $"RegList{++mCounter}";
				if (@list.Index > 0)
					parameters.Append(", ");
				parameters.Append(name);
				AppendRegList(os, indent, list, name);
			}
		}
		os.AppendF($"{indent}if (MCRegister Reg = State.AllocateReg({parameters})) {{\n");
		os.AppendF($"{indent}  State.addLoc(CCValAssign::getReg(ValNo, ValVT, Reg, LocVT, LocInfo));\n");
	}

	void AppendRegList(String os, StringView indent, ListInit list, StringView name)
	{
		os.AppendF($"{indent}static const MCPhysReg {name}[] = {{\n{indent}  ");
		for (let reg in list.Elements)
		{
			if (@reg.Index > 0)
				os.Append(", ");
			AppendRegister(os, reg);
		}
		os.AppendF($"\n{indent}}};\n");
	}

	void AppendAllocateStack(String os, StringView indent, Record action, bool namesOffset)
	{
		let size = action.GetInt("Size"), alignment = action.GetInt("Align");
		if (namesOffset)
			os.AppendF($"{indent}int64_t Offset{++mCounter} = ");
		else
			os.AppendF($"{indent}  (void)");
		os.Append("State.AllocateStack(");
		void AppendFromType(StringView getter)
		{
			os.AppendF($"\n{indent}  State.getMachineFunction().getDataLayout().{getter}(EVT(LocVT).getTypeForEVT(State.getContext()))");
		}
		if (size != 0)
			os.AppendF($"{size}");
		else
			AppendFromType("getTypeAllocSize");
		os.Append(", ");
		if (alignment != 0)
			os.AppendF($"Align({alignment})");
		else
			AppendFromType("getABITypeAlign");
		os.Append(");\n");
	}

	/// Appends the choice of how to extend an argument.
	static void AppendExtension(String os, StringView indent, StringView suffix)
	{
		os.AppendF($"{indent}if (ArgFlags.isSExt())\n{indent}  LocInfo = CCValAssign::SExt{suffix};\n");
		os.AppendF($"{indent}else if (ArgFlags.isZExt())\n{indent}  LocInfo = CCValAssign::ZExt{suffix};\n");
		os.AppendF($"{indent}else\n{indent}  LocInfo = CCValAssign::AExt{suffix};\n");
	}

	[NoReturn]
	void FailUnknown(Record action, StringView kind)
	{
		Console.Error.Write(action.ToString(.. scope .()));
		mRecords.mDiag.Fatal(action.mLocs, scope $"Unknown {kind}!");
	}

	void AppendPredicate(String os, Record action, StringView indent)
	{
		os.AppendF($"{indent}if (");
		if (action.IsSubClassOf("CCIfType"))
		{
			for (let type in action.GetListOfDefs("VTs", .. scope .()))
			{
				if (@type.Index > 0)
					os.AppendF($" ||\n    {indent}");
				os.AppendF($"LocVT == MVT::{GetTypeName(type)}");
			}
		}
		else if (action.IsSubClassOf("CCIf"))
			os.Append(action.GetString("Predicate"));
		else
			FailUnknown(action, "CCPredicateAction");
		os.Append(") {\n");
		AppendAction(os, action.GetDef("SubAction"), scope $"{indent}  ");
		os.AppendF($"{indent}}}\n");
	}

	StringView GetTypeName(Record type) => mTarget.mValueTypes.GetName(mTarget.mValueTypes.GetNumber(type));

	void AppendAction(String os, Record action, StringView indent)
	{
		if (action.IsSubClassOf("CCPredicateAction"))
			AppendPredicate(os, action, indent);
		else if (action.IsSubClassOf("CCDelegateTo"))
		{
			os.AppendF($"{indent}if (!{action.GetDef("CC").Name}(ValNo, ValVT, LocVT, LocInfo, ArgFlags, OrigTy, State))\n");
			os.AppendF($"{indent}  return false;\n");
		}
		else if (action.IsSubClassOf("CCAssignToReg") || action.IsSubClassOf("CCAssignToRegTuple") || action.IsSubClassOf("CCAssignToRegAndStack"))
		{
			let registers = action.GetList("RegList");
			if (!registers.Elements.IsEmpty)
			{
				if (mIsSwiftAction && (mAssignedForSwift.IsEmpty || (mAssignedForSwift.Back.mName != mAssigned.Back.mName)))
					mAssignedForSwift.Add(new .() { mName = mAssigned.Back.mName });
				let list = mIsSwiftAction ? mAssignedForSwift.Back : mAssigned.Back;
				for (let reg in registers.Elements)
					list.Add(AppendRegister(.. scope .(), reg));
			}
			AppendAllocateReg(os, indent, scope ListInit[](registers));
			if (action.IsSubClassOf("CCAssignToRegAndStack"))
				AppendAllocateStack(os, indent, action, false);
			os.AppendF($"{indent}  return false;\n{indent}}}\n");
		}
		else if (action.IsSubClassOf("CCAssignToRegWithShadow"))
		{
			let registers = action.GetList("RegList"), shadows = action.GetList("ShadowRegList");
			if (!shadows.Elements.IsEmpty && (shadows.Count != registers.Count))
				mRecords.mDiag.Fatal(action.mLocs, "Invalid length of list of shadowed registers");
			AppendAllocateReg(os, indent, scope ListInit[](registers, shadows));
			os.AppendF($"{indent}  return false;\n{indent}}}\n");
		}
		else if (action.IsSubClassOf("CCAssignToStack"))
		{
			AppendAllocateStack(os, indent, action, true);
			os.AppendF($"{indent}State.addLoc(CCValAssign::getMem(ValNo, ValVT, Offset{mCounter}, LocVT, LocInfo));\n{indent}return false;\n");
		}
		else if (action.IsSubClassOf("CCAssignToStackWithShadow"))
		{
			let shadowName = scope $"ShadowRegList{++mCounter}";
			AppendRegList(os, indent, action.GetList("ShadowRegList"), shadowName);
			os.AppendF($"{indent}int64_t Offset{++mCounter} = State.AllocateStack({action.GetInt("Size")}, Align({action.GetInt("Align")}), {shadowName});\n");
			os.AppendF($"{indent}State.addLoc(CCValAssign::getMem(ValNo, ValVT, Offset{mCounter}, LocVT, LocInfo));\n{indent}return false;\n");
		}
		else if (action.IsSubClassOf("CCPromoteToType"))
		{
			let type = action.GetDef("DestTy");
			os.AppendF($"{indent}LocVT = MVT::{GetTypeName(type)};\n");
			if (mTarget.mValueTypes.mFloats[mTarget.mValueTypes.GetNumber(type)])
				os.AppendF($"{indent}LocInfo = CCValAssign::FPExt;\n");
			else
				AppendExtension(os, indent, "");
		}
		else if (action.IsSubClassOf("CCPromoteToUpperBitsInType"))
		{
			let type = action.GetDef("DestTy");
			if (mTarget.mValueTypes.mFloats[mTarget.mValueTypes.GetNumber(type)])
				mRecords.mDiag.Fatal(action.mLocs, "CCPromoteToUpperBitsInType does not handle floating point");
			os.AppendF($"{indent}LocVT = MVT::{GetTypeName(type)};\n");
			AppendExtension(os, indent, "Upper");
		}
		else if (action.IsSubClassOf("CCBitConvertToType"))
			AppendConversion(os, action, indent, "BCvt");
		else if (action.IsSubClassOf("CCTruncToType"))
			AppendConversion(os, action, indent, "Trunc");
		else if (action.IsSubClassOf("CCPassIndirect"))
			AppendConversion(os, action, indent, "Indirect");
		else if (action.IsSubClassOf("CCPassByVal"))
		{
			os.AppendF($"{indent}State.HandleByVal(ValNo, ValVT, LocVT, LocInfo, {action.GetInt("Size")}, Align({action.GetInt("Align")}), ArgFlags);\n");
			os.AppendF($"{indent}return false;\n");
		}
		else if (action.IsSubClassOf("CCCustom"))
			os.AppendF($"{indent}if ({action.GetString("FuncName")}(ValNo, ValVT, LocVT, LocInfo, ArgFlags, State))\n{indent}  return false;\n");
		else
			FailUnknown(action, "CCAction");
	}

	void AppendConversion(String os, Record action, StringView indent, StringView info)
	{
		os.AppendF($"{indent}LocVT = MVT::{GetTypeName(action.GetDef("DestTy"))};\n{indent}LocInfo = CCValAssign::{info};\n");
	}

	/// Upstream means to add the registers of conventions that another one delegates to, but its loop never does so.
	void AppendRegisterLists(String os)
	{
		if (mAssigned.IsEmpty)
			return;
		int CompareNames(RegisterList a, RegisterList b) => StringView.Compare(a.mName, b.mName, false);
		mAssigned.Sort(scope => CompareNames);
		mAssignedForSwift.Sort(scope => CompareNames);
		os.Append("\n#else\n\n");
		for (let list in mAssigned)
			AppendRegisterList(os, list, "_ArgRegs");
		if (mAssignedForSwift.IsEmpty)
			return;
		os.Append("\n// Registers used by Swift.\n");
		for (let list in mAssignedForSwift)
			AppendRegisterList(os, list, "_Swift_ArgRegs");
	}

	static void AppendRegisterList(String os, RegisterList list, StringView suffix)
	{
		os.AppendF($"const MCRegister {list.mName}{suffix}[] = {{ ");
		if (list.mRegisters.IsEmpty)
			os.Append('0');
		for (let reg in list.mRegisters)
		{
			if (@reg.Index > 0)
				os.Append(", ");
			os.Append(reg);
		}
		os.Append(" };\n");
	}
}
