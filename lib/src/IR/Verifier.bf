// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/IR/Verifier.cpp: the driver, globals, module flags and generic metadata
using System;
using System.Collections;
using BeefLLVM.ADT;
using BeefLLVM.TargetParser;

namespace BeefLLVM.IR;

/// Checks that a module follows the rules of the IR.
///
/// The other parts of the class are in VerifierAttributes, VerifierConvergence, VerifierDebugInfo, VerifierEH,
/// VerifierFunctions, VerifierInstructions, VerifierIntrinsics and VerifierMetadata.
/// Unlike upstream there is no check that llvm.dbg.cu lists every compile unit, which does not apply when types are
/// merged by identifier.
class Verifier
{
	readonly Module mModule;
	readonly Context mContext;
	readonly DataLayout mLayout;
	readonly Triple mTriple;
	/// One line per violated rule, followed by an indented line with the offending value.
	String mText;
	bool mBroken;
	/// Broken debug info can be recovered from by removing it.
	bool mBrokenDebugInfo;

	HashSet<Metadata> mVisitedMetadata = new .() ~ delete _;
	List<MDNode> mCompileUnits = new .() ~ delete _;
	HashSet<Constant> mVisitedConstants = new .() ~ delete _;
	/// The function each subprogram is attached to.
	Dictionary<MDNode, IRFunction> mSubprograms = new .() ~ delete _;

	this(Module module, String text)
	{
		mModule = module;
		mContext = module.mContext;
		mLayout = module.mDataLayout;
		mTriple = .(module.mTargetTriple);
		mText = text;
	}

	/// Returns whether the module is valid apart from its debug info. Appends a description of all problems.
	public static bool Verify(Module module, String text, out bool brokenDebugInfo)
	{
		let verifier = scope Verifier(module, text);
		for (let func in module.mFunctions)
			verifier.VerifyFunction(func);
		verifier.VerifyModule();
		brokenDebugInfo = verifier.mBrokenDebugInfo;
		return !verifier.mBroken;
	}

	/// Checks one function only.
	public static bool Verify(IRFunction func, String text)
	{
		let verifier = scope Verifier(func.mModule, text);
		verifier.VerifyFunction(func);
		return !verifier.mBroken && !verifier.mBrokenDebugInfo;
	}

	void Describe(StringView message, Value subject)
	{
		mText.Append(message);
		mText.Append('\n');
		if (subject == null)
			return;
		if (let inst = subject as Instruction)
			AsmWriter.PrintInstruction(inst, mText);
		else
		{
			mText.Append("  ");
			AsmWriter.PrintOperand(subject, mText, true);
		}
		if (!mText.EndsWith('\n'))
			mText.Append('\n');
	}

	void Fail(StringView message, Value subject = null)
	{
		Describe(message, subject);
		mBroken = true;
	}

	void FailDebugInfo(StringView message, Value subject = null)
	{
		Describe(message, subject);
		mBrokenDebugInfo = true;
	}

	/// Reports a violated rule and leaves the calling method.
	mixin Check(bool condition, StringView message, Value subject)
	{
		if (!condition)
		{
			Fail(message, subject);
			return;
		}
	}

	mixin Check(bool condition, StringView message)
	{
		if (!condition)
		{
			Fail(message);
			return;
		}
	}

	mixin CheckDI(bool condition, StringView message, Value subject)
	{
		if (!condition)
		{
			FailDebugInfo(message, subject);
			return;
		}
	}

	mixin CheckDI(bool condition, StringView message)
	{
		if (!condition)
		{
			FailDebugInfo(message);
			return;
		}
	}

	void VerifyModule()
	{
		VerifyFrameRecoverIndices();
		for (let global in mModule.mGlobals)
			VisitGlobalVariable(global);
		for (let alias in mModule.mAliases)
			VisitAlias(alias);
		for (let ifunc in mModule.mIFuncs)
			VisitIFunc(ifunc);
		for (let named in mModule.mNamedMetadata)
			VisitNamedMetadata(named);
		if (mTriple.IsWindows)
		{
			for (let comdat in mModule.mComdats)
			{
				let global = mModule.GetNamed(comdat.mName);
				if ((global != null) && (global.mLinkage == .Private))
					Fail("comdat global value has private linkage", global);
			}
		}
		VisitModuleFlags();
		VisitStringList("llvm.ident");
		VisitStringList("llvm.commandline");
		VisitErrnoTBAA();
		VerifyCompileUnits();
		VerifyDeoptimizeCallingConvs();
	}

	/// Where equal types of several modules are merged, they may refer to units of other modules.
	void VerifyCompileUnits()
	{
		if (mContext.mMergesDebugTypes)
			return;
		let listed = scope HashSet<Metadata>();
		for (let named in mModule.mNamedMetadata)
		{
			if (named.mName != "llvm.dbg.cu")
				continue;
			for (let unit in named.mOperands)
				listed.Add(unit);
		}
		for (let unit in mCompileUnits)
			CheckDI!(listed.Contains(unit), "DICompileUnit not listed in llvm.dbg.cu");
	}

	// Helpers

	static ConstantInt GetConstantInt(Metadata metadata) =>
		(metadata is ValueAsMetadata) ? ((ValueAsMetadata)metadata).Value as ConstantInt : null;

	static bool IsConstantMetadata(Metadata metadata) => (metadata is ValueAsMetadata) && (((ValueAsMetadata)metadata).Value is Constant);

	static MDNode GetTuple(Metadata metadata)
	{
		let node = metadata as MDNode;
		return ((node != null) && (node.mKind == null)) ? node : null;
	}

	/// The kind of a specialized node, or an empty string.
	static StringView KindOf(Metadata metadata)
	{
		let node = metadata as MDNode;
		return ((node != null) && (node.mKind != null)) ? node.mKind.mName : "";
	}

	NamedMDNode GetNamedMetadata(StringView name)
	{
		for (let named in mModule.mNamedMetadata)
		{
			if (named.mName == name)
				return named;
		}
		return null;
	}

	static Opcode? OpcodeOf(Value value)
	{
		if (let inst = value as Instruction)
			return inst.mOpcode;
		if (let expr = value as ConstantExpr)
			return expr.mOpcode;
		return null;
	}

	/// Looks through casts and address calculations that do not move the pointer.
	static Value StripPointerCasts(Value value, bool throughAliases = false)
	{
		var current = value;
		let visited = scope HashSet<Value>();
		while (visited.Add(current))
		{
			Value next = null;
			if (let alias = current as GlobalIndirect)
			{
				if (throughAliases && !alias.mIsIFunc)
					next = alias.Target;
			}
			else if (let call = current as CallBase)
			{
				for (int i < call.mNumArgs)
				{
					if (call.mAttributes.HasParam(i, .Returned) || ((call.CalledFunction != null) && call.CalledFunction.mAttributes.HasParam(i, .Returned)))
						next = call.GetOperand(i);
				}
			}
			else
			{
				let opcode = OpcodeOf(current);
				let user = current as User;
				if ((opcode == .BitCast) || (opcode == .AddrSpaceCast))
					next = user.GetOperand(0).mType.IsPtrOrPtrVector ? user.GetOperand(0) : null;
				else if (opcode == .GetElementPtr)
				{
					next = user.GetOperand(0);
					for (int i = 1; i < user.NumOperands; i++)
					{
						let index = user.GetOperand(i) as ConstantInt;
						if ((index == null) || !index.mValue.IsZero)
							next = null;
					}
				}
			}
			if (next == null)
				break;
			current = next;
		}
		return current;
	}

	static bool IsDeclarationForLinker(GlobalValue global) => (global.mLinkage == .AvailableExternally) || global.IsDeclaration;

	/// The global object an address refers to, or null.
	public static GlobalObject FindBaseObject(Constant constant, HashSet<Constant> visited)
	{
		if (let alias = constant as GlobalIndirect)
		{
			if (!alias.mIsIFunc)
				return visited.Add(alias) ? FindBaseObject(alias.Target, visited) : null;
		}
		if (let object = constant as GlobalObject)
			return object;
		if (let expr = constant as ConstantExpr)
		{
			switch (expr.mOpcode)
			{
			case .Add:
				let left = FindBaseObject((Constant)expr.GetOperand(0), visited);
				let right = FindBaseObject((Constant)expr.GetOperand(1), visited);
				return ((left != null) && (right != null)) ? null : (left != null) ? left : right;
			case .Sub:
				if (FindBaseObject((Constant)expr.GetOperand(1), visited) != null)
					return null;
				return FindBaseObject((Constant)expr.GetOperand(0), visited);
			case .IntToPtr, .PtrToAddr, .PtrToInt, .BitCast, .GetElementPtr, .AddrSpaceCast:
				return FindBaseObject((Constant)expr.GetOperand(0), visited);
			default:
			}
		}
		return null;
	}

	static bool ContainsTargetExt(IRType type, delegate bool(IRType) predicate, HashSet<IRType> visited)
	{
		if (type.IsArray)
			return ContainsTargetExt(type.ElementType, predicate, visited);
		if (type.IsStruct && visited.Add(type))
		{
			for (let field in type.mContained)
			{
				if (ContainsTargetExt(field, predicate, visited))
					return true;
			}
		}
		return type.IsTargetExt && predicate(type);
	}

	static bool CanBeGlobal(IRType target)
	{
		let name = target.mName;
		if ((name == "spirv.IntegralConstant") || (name == "spirv.Literal"))
			return false;
		return name.StartsWith("spirv.") || name.StartsWith("dx.") || (name == "amdgcn.named.barrier");
	}

	static bool CanBeLocal(IRType target)
	{
		let name = target.mName;
		if ((name == "spirv.IntegralConstant") || (name == "spirv.Literal") || (name == "spirv.Padding") || (name == "dx.Padding"))
			return false;
		return name.StartsWith("spirv.") || name.StartsWith("dx.") || (name == "aarch64.svcount") || (name == "riscv.vector.tuple") ||
			(name == "llvm.test.vectorelement");
	}

	// Globals

	const uint64 cMaxAlign = (uint64)1 << 32;

	void VisitGlobalValue(GlobalValue global)
	{
		let object = (global is GlobalIndirect) ? null : global as GlobalObject;
		Check!(!global.IsDeclaration || (global.mLinkage == .External) || (global.mLinkage == .ExternalWeak),
			"Global is external, but doesn't have external or weak linkage!", global);
		if ((object != null) && (object.mMetadata != null))
		{
			for (let attachment in object.mMetadata)
			{
				let node = attachment.mNode;
				switch ((MDKind)attachment.mKind)
				{
				case .Associated:
					Check!(node.mOperands.Count == 1, "associated metadata must have one operand", global);
					Check!(node.mOperands[0] != null, "associated metadata must have a global value", global);
					let metadata = node.mOperands[0] as ValueAsMetadata;
					Check!(metadata != null, "associated metadata must be ValueAsMetadata", global);
					Check!(metadata.Value.mType.IsPointer, "associated value must be pointer typed", global);
					let stripped = StripPointerCasts(metadata.Value, true);
					Check!(stripped is Constant, "associated metadata must point to a GlobalObject", global);
					Check!(stripped != object, "global values should not associate to themselves", global);
				case .AbsoluteSymbol:
					VerifyRangeLike(node, mLayout.GetIntPtrType(global.mType), .AbsoluteSymbol, global);
				case .ImplicitRef:
					Check!(!object.IsDeclaration, "ref metadata must not be placed on a declaration", global);
					Check!(node.mOperands.Count == 1, "ref metadata must have one operand", global);
					let metadata = node.mOperands[0] as ValueAsMetadata;
					Check!(metadata != null, "ref metadata must be ValueAsMetadata", global);
					Check!(metadata.Value.mType.IsPointer, "ref value must be pointer typed", global);
					let stripped = StripPointerCasts(metadata.Value, true);
					Check!(stripped is Constant, "ref metadata must point to a GlobalObject", global);
					Check!(stripped != object, "values should not reference themselves", global);
				default:
				}
			}
		}
		if (global.mLinkage == .Appending)
		{
			Check!(global is GlobalVariable, "Only global variables can have appending linkage!", global);
			Check!(global.mValueType.IsArray, "Only global arrays can have appending linkage!", global);
		}
		if (IsDeclarationForLinker(global))
		{
			let owner = (object != null) ? object : FindBaseObject(global, scope .());
			Check!((owner == null) || (owner.mComdat == null), "Declaration may not be in a Comdat!", global);
		}
		if (global.mDLLStorage == .Export)
			Check!(global.mVisibility != .Hidden, "dllexport GlobalValue must have default or protected visibility", global);
		if (global.mDLLStorage == .Import)
		{
			Check!(global.mVisibility == .Default, "dllimport GlobalValue must have default visibility", global);
			Check!(!global.mDSOLocal, "GlobalValue with DLLImport Storage is dso_local!", global);
			Check!((global.IsDeclaration && ((global.mLinkage == .External) || (global.mLinkage == .ExternalWeak))) ||
				(global.mLinkage == .AvailableExternally), "Global is marked as dllimport, but not external", global);
		}
	}

	void VisitGlobalVariable(GlobalVariable global)
	{
		let type = global.mValueType;
		let initializer = global.Initializer;
		Check!(global.mAlign <= cMaxAlign, "huge alignment values are unsupported", global);
		if (initializer != null)
		{
			Check!(initializer.mType == type, "Global variable initializer type does not match global variable type!", global);
			Check!(type.IsSized, "Global variable initializer must be sized", global);
			VisitConstantsRecursively(initializer);
			if (global.mLinkage == .Common)
			{
				Check!(initializer.IsNullValue, "'common' global must have a zero initializer!", global);
				Check!(!global.mIsConstant, "'common' global may not be marked constant!", global);
				Check!(global.mComdat == null, "'common' global may not be in a Comdat!", global);
			}
		}
		let name = global.Name;
		if ((name == "llvm.global_ctors") || (name == "llvm.global_dtors"))
		{
			Check!((initializer == null) || (global.mLinkage == .Appending), "invalid linkage for intrinsic global variable", global);
			Check!(!global.HasUses, "invalid uses of intrinsic global variable", global);
			if (type.IsArray)
			{
				let entry = type.ElementType;
				Check!(entry.IsStruct && ((entry.mContained.Count == 2) || (entry.mContained.Count == 3)) && entry.mContained[0].IsIntegerOf(32) &&
					(entry.mContained[1] == mContext.GetPointer(mLayout.mProgramAddressSpace)), "wrong type for intrinsic global variable", global);
				Check!(entry.mContained.Count == 3,
					"the third field of the element type is mandatory, specify ptr null to migrate from the obsoleted 2-field form");
				Check!(entry.mContained[2].IsPointer, "wrong type for intrinsic global variable", global);
			}
		}
		if ((name == "llvm.used") || (name == "llvm.compiler.used"))
		{
			Check!((initializer == null) || (global.mLinkage == .Appending), "invalid linkage for intrinsic global variable", global);
			Check!(!global.HasUses, "invalid uses of intrinsic global variable", global);
			if (type.IsArray)
			{
				Check!(type.ElementType.IsPointer, "wrong type for intrinsic global variable", global);
				if (initializer != null)
				{
					Check!((initializer is ConstantAggregate) || (initializer is ConstantSplat), "wrong initializer for intrinsic global variable", initializer);
					let user = (User)initializer;
					for (int i < user.NumOperands)
					{
						let member = StripPointerCasts(user.GetOperand(i));
						let isGlobal = (member is GlobalValue) && (!(member is GlobalIndirect) || !((GlobalIndirect)member).mIsIFunc);
						if (!isGlobal)
						{
							Fail(scope $"invalid {name} member", member);
							return;
						}
						if (!member.HasName)
						{
							Fail(scope $"members of {name} must be named", member);
							return;
						}
					}
				}
			}
		}
		if (global.mMetadata != null)
		{
			for (let attachment in global.mMetadata)
			{
				if (attachment.mKind != (.)MDKind.Dbg)
					continue;
				CheckDI!(KindOf(attachment.mNode) == "DIGlobalVariableExpression", "!dbg attachment of global variable must be a DIGlobalVariableExpression");
				VisitDINode(attachment.mNode);
			}
		}
		Check!(!type.IsScalable, "Globals cannot contain scalable types", global);
		if (ContainsTargetExt(type, scope (target) => !CanBeGlobal(target), scope .()))
		{
			Fail(scope $"Global @{name} has illegal target extension type");
			return;
		}
		VisitGlobalValue(global);
	}

	void VisitAliasee(GlobalIndirect alias, Constant constant, HashSet<Constant> visited)
	{
		let global = constant as GlobalValue;
		if (alias.mLinkage == .AvailableExternally)
			Check!((global != null) && (global.mLinkage == .AvailableExternally),
				"available_externally alias must point to available_externally global value", alias);
		if (global != null)
		{
			if (alias.mLinkage != .AvailableExternally)
				Check!(!IsDeclarationForLinker(global), "Alias must point to a definition", alias);
			let other = global as GlobalIndirect;
			if ((other == null) || other.mIsIFunc)
				return;
			Check!(visited.Add(other), "Aliases cannot form a cycle", alias);
			Check!(!other.IsInterposable, "Alias cannot point to an interposable alias", alias);
		}
		if (constant is ConstantExpr)
			VisitConstantsRecursively(constant);
		for (int i < constant.NumOperands)
		{
			let operand = constant.GetOperand(i) as Constant;
			let other = operand as GlobalIndirect;
			if ((other != null) && !other.mIsIFunc)
				VisitAliasee(alias, other.Target, visited);
			else if (operand != null)
				VisitAliasee(alias, operand, visited);
		}
	}

	void VisitAlias(GlobalIndirect alias)
	{
		Check!((alias.mLinkage != .Appending) && (alias.mLinkage != .Common) && (alias.mLinkage != .ExternalWeak),
			"Alias should have private, internal, linkonce, weak, linkonce_odr, weak_odr, external, or available_externally linkage!", alias);
		let target = alias.Target;
		Check!(alias.mType == target.mType, "Alias and aliasee types should match!", alias);
		Check!((target is GlobalValue) || (target is ConstantExpr), "Aliasee should be either GlobalValue or ConstantExpr", alias);
		let visited = scope HashSet<Constant>();
		visited.Add(alias);
		VisitAliasee(alias, target, visited);
		VisitGlobalValue(alias);
	}

	void VisitIFunc(GlobalIndirect ifunc)
	{
		VisitGlobalValue(ifunc);
		if (ifunc.mMetadata != null)
		{
			for (let attachment in ifunc.mMetadata)
			{
				CheckDI!(attachment.mKind != (.)MDKind.Dbg, "an ifunc may not have a !dbg attachment", ifunc);
				Check!(attachment.mKind != (.)MDKind.Prof, "an ifunc may not have a !prof attachment", ifunc);
				VisitNode(attachment.mNode, false);
			}
		}
		Check!((ifunc.mLinkage != .Appending) && (ifunc.mLinkage != .Common) && (ifunc.mLinkage != .ExternalWeak) && (ifunc.mLinkage != .AvailableExternally),
			"IFunc should have private, internal, linkonce, weak, linkonce_odr, weak_odr, or external linkage!", ifunc);
		let resolver = StripPointerCasts(ifunc.Target, true) as IRFunction;
		Check!(resolver != null, "IFunc must have a Function resolver", ifunc);
		Check!(!IsDeclarationForLinker(resolver), "IFunc resolver must be a definition", ifunc);
		Check!(resolver.ReturnType.IsPointer, "IFunc resolver must return a pointer", ifunc);
		Check!(ifunc.Target.mType == mContext.GetPointer(ifunc.mType.AddressSpace), "IFunc resolver has incorrect type", ifunc);
	}

	// Metadata

	void VisitNamedMetadata(NamedMDNode named)
	{
		if (named.mName.StartsWith("llvm.dbg."))
			CheckDI!(named.mName == "llvm.dbg.cu", "unrecognized named metadata node in the llvm.dbg namespace");
		for (let node in named.mOperands)
		{
			if (named.mName == "llvm.dbg.cu")
				CheckDI!(KindOf(node) == "DICompileUnit", "invalid compile unit");
			if (node != null)
				VisitNode(node, true);
		}
	}

	/// Checks a node and everything it refers to, once.
	void VisitNode(MDNode node, bool allowLocations)
	{
		if (!mVisitedMetadata.Add(node))
			return;
		if (node.mKind != null)
			VisitDINode(node);
		let references = scope List<Metadata>();
		node.GetReferences(references);
		for (let operand in references)
		{
			if (operand == null)
				continue;
			let value = operand as ValueAsMetadata;
			Check!((value == null) || (value.Value is Constant), "Invalid operand for global metadata!");
			CheckDI!((KindOf(operand) != "DILocation") || allowLocations, "DILocation not allowed within this metadata node");
			if (let child = operand as MDNode)
				VisitNode(child, allowLocations);
			else if (value != null)
				VisitValueAsMetadata(value, null);
		}
		if (!node.mOperands.IsEmpty && (node.mOperands[0] is MDString) && (((MDString)node.mOperands[0]).mString == "llvm.loop.estimated_trip_count"))
		{
			Check!(node.mOperands.Count == 2, "Expected two operands");
			Check!(IsConstantMetadata(node.mOperands[1]) && ((ValueAsMetadata)node.mOperands[1]).Value.mType.IsInteger &&
				(((ValueAsMetadata)node.mOperands[1]).Value.mType.BitWidth <= 32),
				"Expected second operand to be an integer constant of type i32 or smaller");
		}
	}

	void VisitValueAsMetadata(ValueAsMetadata metadata, IRFunction func)
	{
		let value = metadata.Value;
		Check!(value != null, "Expected valid value");
		Check!(!value.mType.IsMetadata, "Unexpected metadata round-trip through values", value);
		if (value is Constant)
			return;
		Check!(func != null, "function-local metadata used outside a function", value);
		IRFunction actual = null;
		if (let inst = value as Instruction)
		{
			Check!(inst.mParent != null, "function-local metadata not in basic block", value);
			actual = inst.Func;
		}
		else if (let block = value as BasicBlock)
			actual = block.mFunc;
		else if (let argument = value as Argument)
			actual = argument.mFunc;
		Check!(actual == func, "function-local metadata used in wrong function", value);
	}

	void VisitMetadataAsValue(MetadataAsValue value, IRFunction func)
	{
		let metadata = value.mMetadata;
		if (let node = metadata as MDNode)
		{
			VisitNode(node, false);
			return;
		}
		if (!mVisitedMetadata.Add(metadata))
			return;
		if (let wrapped = metadata as ValueAsMetadata)
			VisitValueAsMetadata(wrapped, func);
		if (let list = metadata as DIArgList)
		{
			for (let wrapped in list.mArgs)
				VisitValueAsMetadata(wrapped, func);
		}
	}

	/// llvm.ident and llvm.commandline: each entry is one string.
	void VisitStringList(StringView name)
	{
		let named = GetNamedMetadata(name);
		if (named == null)
			return;
		for (let node in named.mOperands)
		{
			if (node.mOperands.Count != 1)
			{
				Fail(scope $"incorrect number of operands in {name} metadata");
				return;
			}
			if (!(node.mOperands[0] is MDString))
			{
				Fail(scope $"invalid value for {name} metadata entry operand(the operand should be a string)");
				return;
			}
		}
	}

	void VisitErrnoTBAA()
	{
		let named = GetNamedMetadata("llvm.errno.tbaa");
		if (named == null)
			return;
		Check!(!named.mOperands.IsEmpty, "llvm.errno.tbaa must have at least one operand");
		for (let node in named.mOperands)
			VisitTBAA(null, node);
	}

	// Module flags

	void VisitModuleFlags()
	{
		let flags = GetNamedMetadata("llvm.module.flags");
		if (flags == null)
			return;
		let seen = scope Dictionary<MDString, MDNode>();
		let requirements = scope List<MDNode>();
		uint64 platform = uint64.MaxValue, version = uint64.MaxValue;
		for (let flag in flags.mOperands)
		{
			VisitModuleFlag(flag, seen, requirements);
			if (flag.mOperands.Count != 3)
				continue;
			let name = flag.mOperands[1] as MDString;
			let value = GetConstantInt(flag.mOperands[2]);
			if ((name == null) || (value == null))
				continue;
			if (name.mString == "aarch64-elf-pauthabi-platform")
				platform = value.ZExtValue;
			else if (name.mString == "aarch64-elf-pauthabi-version")
				version = value.ZExtValue;
		}
		if ((platform == uint64.MaxValue) != (version == uint64.MaxValue))
			Fail("either both or no 'aarch64-elf-pauthabi-platform' and 'aarch64-elf-pauthabi-version' module flags must be present");
		for (let requirement in requirements)
		{
			if (!seen.TryGetValue((MDString)requirement.mOperands[0], let flag))
				Fail("invalid requirement on flag, flag is not present in module");
			else if (flag.mOperands[2] != requirement.mOperands[1])
				Fail("invalid requirement on flag, flag does not have the required value");
		}
	}

	const uint64 cFlagRequire = 3, cFlagAppend = 5, cFlagAppendUnique = 6, cFlagMax = 7, cFlagMin = 8;

	void VisitModuleFlag(MDNode flag, Dictionary<MDString, MDNode> seen, List<MDNode> requirements)
	{
		Check!(flag.mOperands.Count == 3, "incorrect number of operands in module flag");
		let behaviorValue = GetConstantInt(flag.mOperands[0]);
		Check!(behaviorValue != null, "invalid behavior operand in module flag (expected constant integer)");
		let behavior = behaviorValue.mValue.LimitedValue();
		Check!((behavior >= 1) && (behavior <= cFlagMin), "invalid behavior operand in module flag (unexpected constant)");
		let name = flag.mOperands[1] as MDString;
		Check!(name != null, "invalid ID operand in module flag (expected metadata string)");
		let operand = flag.mOperands[2];
		let number = GetConstantInt(operand);
		switch (behavior)
		{
		case cFlagMin:
			Check!((number != null) && !number.mValue.IsNegative, "invalid value for 'min' module flag (expected constant non-negative integer)");
		case cFlagMax:
			Check!(number != null, "invalid value for 'max' module flag (expected constant integer)");
		case cFlagRequire:
			let value = operand as MDNode;
			Check!((value != null) && (value.mOperands.Count == 2), "invalid value for 'require' module flag (expected metadata pair)");
			Check!(value.mOperands[0] is MDString, "invalid value for 'require' module flag (first value operand should be a string)");
			requirements.Add(value);
		case cFlagAppend, cFlagAppendUnique:
			Check!(operand is MDNode, "invalid value for 'append'-type module flag (expected a metadata node)");
		default:
		}
		if (behavior != cFlagRequire)
			Check!(seen.TryAdd(name, flag), "module flag identifiers must be unique (or of 'require' type)");
		switch (name.mString)
		{
		case "wchar_size": Check!(number != null, "wchar_size metadata requires constant integer argument");
		case "Linker Options":
			Check!(GetNamedMetadata("llvm.linker.options") != null, "'Linker Options' named metadata no longer supported");
		case "SemanticInterposition": Check!(number != null, "SemanticInterposition metadata requires constant integer argument");
		case "CG Profile":
			for (let entry in ((MDNode)operand).mOperands)
				VisitCGProfileEntry(entry);
		default:
		}
	}

	void VisitCGProfileEntry(Metadata metadata)
	{
		let node = metadata as MDNode;
		Check!((node != null) && (node.mOperands.Count == 3), "expected a MDNode triple");
		for (int i < 2)
		{
			let func = node.mOperands[i];
			if (func == null)
				continue;
			let value = func as ValueAsMetadata;
			if ((value == null) || !(StripPointerCasts(value.Value) is IRFunction))
				Fail("expected a Function or null");
		}
		Check!(IsConstantMetadata(node.mOperands[2]) && ((ValueAsMetadata)node.mOperands[2]).Value.mType.IsInteger, "expected an integer constant");
	}
}
