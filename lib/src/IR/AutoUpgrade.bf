// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/IR/AutoUpgrade.cpp and of StripDebugInfo in llvm/lib/IR/DebugInfo.cpp
//
// The intrinsics of X86 are in AutoUpgradeX86.bf, those of other targets in AutoUpgradeTargets.bf, and the rest in AutoUpgradeRuntime.bf.
// What is not ported yet ends in an error, see Unsupported.
using System;
using System.Collections;
using BeefLLVM.TargetParser;

namespace BeefLLVM.IR;

/// Brings modules written for older versions up to date.
class AutoUpgrade
{
	public readonly Module mModule;
	readonly Context mContext;
	/// The first thing that could not be upgraded, or empty.
	public String mError = new .() ~ delete _;
	/// Describes what was dropped from the module.
	public String mWarning = new .() ~ delete _;

	public this(Module module)
	{
		mModule = module;
		mContext = module.mContext;
	}

	void Unsupported(StringView what)
	{
		if (mError.IsEmpty)
			mError.AppendF($"{what} is not supported yet");
	}

	// Intrinsic declarations

	const (StringView mOld, StringView mNew)[?] cExperimentalVector = .(
		("extract.last.active.", ""), ("extract.", "extract"), ("insert.", "insert"), ("reverse.", "reverse"), ("interleave2.", "interleave2"),
		("deinterleave2.", "deinterleave2"), ("partial.reduce.add", "partial.reduce.add"));
	const StringView[?] cReductions = .("add", "mul", "and", "or", "xor", "smax", "smin", "umax", "umin", "fmax", "fmin");

	/// Renames func out of the way and declares its replacement.
	IRFunction Replace(IRFunction func, StringView name, params Span<IRType> overloads)
	{
		mModule.mSymbols.SetName(func, scope $"{func.Name}.old");
		return Intrinsic.Get(name).Declare(mModule, params overloads);
	}

	/// Length of the digits at the start of text.
	static int CountDigits(StringView text)
	{
		int count = 0;
		while ((count < text.Length) && text[count].IsDigit)
			count++;
		return count;
	}

	/// Matches "name.<letter in kinds><digits>" and returns the name, or an empty string.
	static StringView MatchReduction(StringView text, StringView kinds)
	{
		let dot = text.IndexOf('.');
		if ((dot <= 0) || (dot + 2 >= text.Length) || !kinds.Contains(text[dot + 1]) || (CountDigits(text.Substring(dot + 2)) == 0))
			return "";
		return text.Substring(0, dot);
	}

	IRFunction UpgradeExperimentalVector(IRFunction func, StringView name)
	{
		let type = func.mValueType;
		for (let (old, current) in cExperimentalVector)
		{
			if (!name.StartsWith(old))
				continue;
			if (current.IsEmpty)
				return null;
			let types = scope List<IRType>();
			if ((current == "extract") || (current == "interleave2"))
				types.Add(type.ReturnType);
			if (current != "interleave2")
				types.Add(type.GetParam(0));
			if ((current == "insert") || current.StartsWith("partial"))
				types.Add(type.GetParam(1));
			return Replace(func, scope $"llvm.vector.{current}", params types);
		}
		if (!name.StartsWith("reduce."))
			return null;
		let rest = name.Substring(7);
		let operation = MatchReduction(rest, "abcdefghijklmnopqrstuvwxyz");
		for (let candidate in cReductions)
		{
			if (operation == candidate)
				return Replace(func, scope $"llvm.vector.reduce.{candidate}", type.GetParam(0));
		}
		if (rest.StartsWith("v2."))
		{
			let second = MatchReduction(rest.Substring(3), "fi");
			if ((second == "fadd") || (second == "fmul"))
				return Replace(func, scope $"llvm.vector.reduce.{second}", type.GetParam(1));
		}
		return null;
	}

	IRFunction FindReplacement(IRFunction func, StringView name)
	{
		let type = func.mValueType;
		let count = type.NumParams;
		if (count == 1)
		{
			if (name.StartsWith("ctlz."))
				return Replace(func, "llvm.ctlz", type.GetParam(0));
			if (name.StartsWith("cttz."))
				return Replace(func, "llvm.cttz", type.GetParam(0));
		}
		if ((count == 2) && (name == "coro.end"))
			return Replace(func, "llvm.coro.end");
		if (name.StartsWith("experimental.vector."))
			return UpgradeExperimentalVector(func, name.Substring(20));
		if (name.StartsWith("experimental.stepvector."))
			return Replace(func, "llvm.stepvector", type.ReturnType);
		if (name.StartsWith("flt.rounds"))
			return Replace(func, "llvm.get.rounding");
		if (name.StartsWith("invariant.group.barrier"))
			return Replace(func, "llvm.launder.invariant.group", type.GetParam(0));
		if (count == 2)
		{
			// The type of the size operand was the overloaded one.
			if (name.StartsWith("lifetime.start"))
				return Replace(func, "llvm.lifetime.start", type.GetParam(0));
			if (name.StartsWith("lifetime.end"))
				return Replace(func, "llvm.lifetime.end", type.GetParam(0));
		}
		if (count == 5)
		{
			if (name.StartsWith("memcpy."))
				return Replace(func, "llvm.memcpy", type.GetParam(0), type.GetParam(1), type.GetParam(2));
			if (name.StartsWith("memmove."))
				return Replace(func, "llvm.memmove", type.GetParam(0), type.GetParam(1), type.GetParam(2));
			if (name.StartsWith("memset."))
				return Replace(func, "llvm.memset", type.GetParam(0), type.GetParam(2));
		}
		if (count == 4)
		{
			if (name.StartsWith("masked.load"))
				return Replace(func, "llvm.masked.load", type.ReturnType, type.GetParam(0));
			if (name.StartsWith("masked.gather"))
				return Replace(func, "llvm.masked.gather", type.ReturnType, type.GetParam(0));
			if (name.StartsWith("masked.store"))
				return Replace(func, "llvm.masked.store", type.GetParam(0), type.GetParam(1));
			if (name.StartsWith("masked.scatter"))
				return Replace(func, "llvm.masked.scatter", type.GetParam(0), type.GetParam(1));
			if (name.StartsWith("ptr.annotation."))
				return Replace(func, "llvm.ptr.annotation", type.GetParam(0), type.GetParam(1));
			if (name == "var.annotation")
				return Replace(func, "llvm.var.annotation", type.GetParam(0), type.GetParam(1));
		}
		if (name.StartsWith("objectsize.") && ((count == 2) || (count == 3)))
			return Replace(func, "llvm.objectsize", type.ReturnType, type.GetParam(0));
		if (name == "thread.pointer")
			return Intrinsic.Get("llvm.thread.pointer").Declare(mModule, type.ReturnType);
		return null;
	}

	static bool IsOldSplice(StringView name)
	{
		let rest = name.StartsWith("experimental.vector.splice") ? name.Substring(26) : name.StartsWith("vector.splice") ? name.Substring(13) : "-";
		return (rest != "-") && !rest.StartsWith(".left") && !rest.StartsWith(".right");
	}

	static bool IsDebugIntrinsic(StringView name) =>
		(name == "dbg.addr") || (name == "dbg.value") || (name == "dbg.assign") || (name == "dbg.declare") || (name == "dbg.label");

	/// Returns whether calls of the function must be upgraded, to use replacement if there is one.
	public bool UpgradeDeclaration(IRFunction func, out IRFunction replacement)
	{
		replacement = null;
		let upgraded = FindUpgrade(func, ref replacement);
		let result = replacement ?? func;
		if ((result.mIntrinsic != null) && result.mIntrinsic.MatchSignature(result.mValueType, scope .()))
			result.mIntrinsic.SetAttributes(result.mAttributes, result.mValueType);
		return upgraded;
	}

	bool FindUpgrade(IRFunction func, ref IRFunction replacement)
	{
		if (!func.IsIntrinsic || (func.Name.Length == 5))
			return false;
		let name = func.Name.Substring(5);
		let type = func.mValueType;
		if (IsDebugIntrinsic(name) || IsOldSplice(name) || (name == "stackprotectorcheck"))
			return true;
		if (name.StartsWith("x86.") && FindX86Upgrade(func, name.Substring(4), ref replacement))
			return true;
		if (FindTargetUpgrade(func, name, ref replacement))
			return true;
		replacement = FindReplacement(func, name);
		if (replacement != null)
			return true;

		let result = type.ReturnType;
		if ((func.mIntrinsic != null) && result.IsStruct && (!result.mLiteral || result.mPacked) && func.mIntrinsic.ReturnsStruct)
		{
			// Intrinsics return literal structs now.
			let parameters = scope List<IRType>();
			for (int i < type.NumParams)
				parameters.Add(type.GetParam(i));
			let literal = mContext.GetFunction(mContext.GetStruct(result.mContained), parameters, type.mVarArg);
			let wanted = scope String(func.Name);
			mModule.mSymbols.SetName(func, scope $"{wanted}.old");
			replacement = mModule.AddFunction(wanted, literal, func.mLinkage, func.mType.AddressSpace);
			let remangled = Intrinsic.Remangle(replacement);
			if (remangled != null)
				replacement = remangled;
			return true;
		}
		replacement = Intrinsic.Remangle(func);
		return replacement != null;
	}

	/// Upgrades the declaration and all its calls.
	public void UpgradeCallsOf(IRFunction func)
	{
		if (!UpgradeDeclaration(func, let replacement))
			return;
		let calls = scope List<CallBase>();
		for (let use in func.Uses)
		{
			let call = use.mUser as CallBase;
			if ((call != null) && !calls.Contains(call))
				calls.Add(call);
		}
		for (let call in calls)
			UpgradeCall(call, replacement);
		if (func == replacement)
			return;
		if (func.HasUses)
			Unsupported(scope $"upgrading '{func.Name}', which is not only called,");
		else
			mModule.Erase(func);
	}

	// Calls

	/// Adds instructions that take over the call's debug location.
	class Builder : IRBuilder
	{
		public MDNode mLocation;

		public this(Instruction before) : base(before)
		{
			mLocation = before.GetMetadata((.)MDKind.Dbg);
		}

		public CallBase CallLike(IRFunction func, params Span<Value> args)
		{
			let call = Call(func, args);
			Locate(call);
			return call;
		}

		public T Locate<T>(T inst) where T : Instruction
		{
			if (mLocation != null)
				inst.SetMetadata((.)MDKind.Dbg, mLocation);
			return inst;
		}
	}

	/// Puts value in place of the call, which must have a type that fits.
	void ReplaceCall(CallBase call, Value value, bool takeName = true)
	{
		if (call.HasUses)
		{
			if (value.mType != call.mType)
			{
				Unsupported(scope $"changing the type of a call of '{call.Callee.Name}'");
				return;
			}
			call.ReplaceAllUsesWith(value);
		}
		if (takeName && call.HasName && !value.mType.IsVoid)
		{
			let name = scope String(call.Name);
			let symbols = call.Func.mSymbols;
			symbols.Remove(call);
			symbols.SetName(value, name);
		}
		call.EraseFromParent();
	}

	void SetAlignment(CallBase call, int argument, uint64 align)
	{
		let builder = scope AttrBuilder();
		builder.AddAll(call.mAttributes.GetParam(argument));
		builder.Remove(.Alignment);
		if (align != 0)
			builder.Add(new .(.Alignment, align));
		call.mAttributes.SetParam(argument, builder.Build(mContext));
	}

	/// The alignment given by a constant operand. Null after an error.
	static uint64? GetAlignment(Value value)
	{
		let constant = value as ConstantInt;
		if (constant == null)
			return null;
		let align = constant.ZExtValue;
		return ((align & (align - 1)) == 0) ? align : null;
	}

	static Value StripPointerCasts(Value value)
	{
		var current = value;
		while (true)
		{
			Value next = null;
			let user = current as User;
			let inst = current as Instruction;
			let expr = current as ConstantExpr;
			let opcode = (inst != null) ? inst.mOpcode : (expr != null) ? expr.mOpcode : Opcode.Ret;
			if ((opcode == .BitCast) || (opcode == .AddrSpaceCast))
				next = user.GetOperand(0);
			else if (opcode == .GetElementPtr)
			{
				next = user.GetOperand(0);
				for (int i = 1; i < user.NumOperands; i++)
				{
					let index = user.GetOperand(i) as Constant;
					if ((index == null) || !index.IsNullValue)
						next = null;
				}
			}
			else if (let call = current as CallBase)
			{
				for (int i < call.mNumArgs)
				{
					if (call.mAttributes.HasParam(i, .Returned) || ((call.CalledFunction != null) && call.CalledFunction.mAttributes.HasParam(i, .Returned)))
						next = call.GetOperand(i);
				}
			}
			if ((next == null) || !next.mType.IsPtrOrPtrVector)
				return current;
			current = next;
		}
	}

	/// Changes a call of an old intrinsic. Without replacement, the call becomes something else than a call.
	public void UpgradeCall(CallBase call, IRFunction replacement)
	{
		let func = call.Callee as IRFunction;
		if ((func == null) || !mError.IsEmpty)
			return;
		let builder = scope Builder(call);
		if (replacement == null)
		{
			let name = func.Name.Substring(5);
			if (name.StartsWith("dbg."))
			{
				AddDebugRecord(name.Substring(4), call);
				call.EraseFromParent();
			}
			else if (IsOldSplice(name))
			{
				let offset = call.GetOperand(2) as ConstantInt;
				if (offset == null)
				{
					mError.Set("Invalid llvm.vector.splice offset argument");
					return;
				}
				let value = offset.SExtValue;
				let splice = Intrinsic.Get((value >= 0) ? "llvm.vector.splice.left" : "llvm.vector.splice.right").Declare(mModule, call.mType);
				ReplaceCall(call, builder.CallLike(splice, call.GetOperand(0), call.GetOperand(1),
					mContext.GetInt(mContext.Int32Type, (uint64)Math.Abs(value))), false);
			}
			else if (name == "stackprotectorcheck")
				call.EraseFromParent();
			else
			{
				let value = name.StartsWith("x86.") ? scope X86CallUpgrade(this, call).Upgrade() : UpgradeTargetCall(call, name);
				if (!mError.IsEmpty)
					return;
				// The value does not get the name of the call.
				if (value != null)
					ReplaceCall(call, value, false);
				else if (call.HasUses)
					Unsupported(scope $"upgrading a call of '{func.Name}' with this signature");
				else
					call.EraseFromParent();
			}
			return;
		}

		let args = scope List<Value>();
		for (int i < call.mNumArgs)
			args.Add(call.GetOperand(i));
		let no = mContext.GetBool(false);
		let name = (replacement.mIntrinsic != null) ? replacement.mIntrinsic.mName : "";
		CallBase result = null;
		let isRebuilt = replacement.mValueType.ReturnType.IsStruct && call.mType.IsStruct;
		if (name.StartsWith("llvm.x86.") && (call.mFunctionType != replacement.mValueType) && !isRebuilt && UpgradeX86Call(call, replacement))
			return;
		if (!name.IsEmpty && UpgradeTargetReplacement(call, replacement, name))
			return;
		switch (name)
		{
		case "llvm.coro.end":
			args.Add(mContext.GetNull(mContext.TokenType));
			result = builder.CallLike(replacement, params args);
		case "llvm.ctlz", "llvm.cttz":
			if (args.Count == 1)
				result = builder.CallLike(replacement, args[0], no);
		case "llvm.objectsize":
			result = builder.CallLike(replacement, args[0], args[1], (args.Count == 2) ? no : args[2], (args.Count < 4) ? no : args[3]);
		case "llvm.ptr.annotation", "llvm.var.annotation":
			if (args.Count == 4)
				result = builder.CallLike(replacement, args[0], args[1], args[2], args[3], mContext.GetNull(mContext.GetPointer()));
		case "llvm.thread.pointer":
			result = builder.CallLike(replacement);
		case "llvm.memcpy", "llvm.memmove", "llvm.memset":
			if (args.Count == 5)
			{
				result = builder.CallLike(replacement, args[0], args[1], args[2], args[4]);
				let old = call.mAttributes;
				let attributes = result.mAttributes;
				attributes.mFn = old.mFn;
				attributes.mRet = old.mRet;
				for (int i < 4)
					attributes.SetParam(i, old.GetParam((i == 3) ? 4 : i));
				let align = GetAlignment(args[3]);
				if (align == null)
				{
					mError.Set("invalid alignment argument");
					return;
				}
				SetAlignment(result, 0, align.Value);
				if (name != "llvm.memset")
					SetAlignment(result, 1, align.Value);
			}
		case "llvm.masked.load", "llvm.masked.gather", "llvm.masked.store", "llvm.masked.scatter":
			if (args.Count == 4)
			{
				let isLoad = (name == "llvm.masked.load") || (name == "llvm.masked.gather");
				let isVectorOfPointers = (name == "llvm.masked.gather") || (name == "llvm.masked.scatter");
				let alignIndex = isLoad ? 1 : 2;
				var align = GetAlignment(args[alignIndex]) ?? uint64.MaxValue;
				if (align == uint64.MaxValue)
				{
					mError.Set("Invalid alignment argument");
					return;
				}
				if (align == 0)
				{
					if (!isVectorOfPointers)
					{
						mError.Set("Invalid zero alignment argument");
						return;
					}
					align = mModule.mDataLayout.ABIAlign((isLoad ? call.mType : args[0].mType).ScalarType);
				}
				args.RemoveAt(alignIndex);
				result = builder.CallLike(replacement, params args);
				SetAlignment(result, isLoad ? 0 : 1, align);
				if (call.mMetadata != null)
				{
					for (let attachment in call.mMetadata)
						result.SetMetadata(attachment.mKind, attachment.mNode);
				}
				result.mTailKind = call.mTailKind;
			}
		case "llvm.lifetime.start", "llvm.lifetime.end":
			if (args.Count == 2)
			{
				let pointer = StripPointerCasts(args[1]);
				if (pointer is AllocaInst)
					result = builder.CallLike(Intrinsic.Get(name).Declare(mModule, pointer.mType), pointer);
				else
				{
					call.EraseFromParent();
					return;
				}
			}
		default:
		}
		if (result != null)
		{
			ReplaceCall(call, result);
			return;
		}

		if (func == replacement)
			return;
		if (call.mFunctionType == replacement.mValueType)
		{
			call.SetOperand(call.NumOperands - 1, replacement);
			return;
		}
		if (!isRebuilt || (call.mType.mContained.Count != replacement.mValueType.ReturnType.mContained.Count))
		{
			// This is not valid. As in upstream, the verifier says why.
			call.SetOperand(call.NumOperands - 1, replacement);
			return;
		}
		if (call.mOpcode != .Call)
		{
			Unsupported(scope $"upgrading a call of '{func.Name}' with this signature");
			return;
		}
		// The replacement returns a literal struct.
		result = builder.CallLike(replacement, params args);
		result.mAttributes.CopyFrom(call.mAttributes);
		Value rebuilt = mContext.GetPoison(call.mType);
		for (int i < call.mType.mContained.Count)
		{
			let element = builder.Locate(builder.ExtractValue(result, scope uint32[](uint32(i))));
			rebuilt = builder.Locate(builder.InsertValue(rebuilt, element, scope uint32[](uint32(i))));
		}
		ReplaceCall(call, rebuilt, false);
	}

	// Debug intrinsics

	static Metadata GetMetadataArg(CallBase call, int index)
	{
		let value = (index < call.mNumArgs) ? call.GetOperand(index) as MetadataAsValue : null;
		return value?.mMetadata;
	}

	static MDNode GetNodeArg(CallBase call, int index) => GetMetadataArg(call, index) as MDNode;

	/// Adds a dereference at the end of an expression, in front of its stack value or fragment operation.
	MDNode AppendDeref(MDNode expression)
	{
		if ((expression == null) || (expression.mKind == null) || (expression.mKind.mName != "DIExpression"))
			return expression;
		let text = scope String();
		if (expression.mFields != null)
			text.Append(expression.mFields[0].mText);
		if (text.Contains("DW_OP_constu") || text.Contains("DW_OP_lit"))
			Unsupported("upgrading llvm.dbg.addr with constants in its expression");
		var index = text.Length;
		for (let operation in StringView[?]("DW_OP_stack_value", "DW_OP_LLVM_fragment"))
		{
			let found = text.IndexOf(operation);
			if ((found >= 0) && (found < index))
				index = found;
		}
		if (index < text.Length)
			text.Insert(index, "DW_OP_deref, ");
		else
			text.Append(text.IsEmpty ? "DW_OP_deref" : ", DW_OP_deref");
		let node = mContext.CreateNode();
		node.mKind = expression.mKind;
		node.mFields = new .();
		node.mFields.Add(new DIField() { mName = "", mText = new .(text) });
		return mContext.UniqueNode(node);
	}

	void AddDebugRecord(StringView name, CallBase call)
	{
		let record = new DbgRecord();
		record.mKind = new String((name == "addr") ? "value" : name);
		let args = record.mArgs;
		switch (name)
		{
		case "label":
			args.Add(GetNodeArg(call, 0));
		case "assign":
			args.Add(GetMetadataArg(call, 0));
			for (int i = 1; i < 4; i++)
				args.Add(GetNodeArg(call, i));
			args.Add(GetMetadataArg(call, 4));
			args.Add(GetNodeArg(call, 5));
		case "addr":
			args.Add(GetMetadataArg(call, 0));
			args.Add(GetNodeArg(call, 1));
			args.Add(AppendDeref(GetNodeArg(call, 2)));
		default:
			// An old version of dbg.value had an extra offset argument.
			int variable = 1;
			if ((name == "value") && (call.mNumArgs == 4))
			{
				let offset = call.GetOperand(1) as Constant;
				if ((offset == null) || !offset.IsNullValue)
				{
					delete record;
					return;
				}
				variable = 2;
			}
			args.Add(GetMetadataArg(call, 0));
			args.Add(GetNodeArg(call, variable));
			args.Add(GetNodeArg(call, variable + 1));
		}
		args.Add(call.GetMetadata((.)MDKind.Dbg));

		// Records stand in front of an instruction: here, the one after the call.
		let next = call.mNext;
		if (next.mDbgRecords == null)
			next.mDbgRecords = new .();
		int index = 0;
		if (call.mDbgRecords != null)
		{
			for (let earlier in call.mDbgRecords)
				next.mDbgRecords.Insert(index++, earlier);
			call.mDbgRecords.Clear();
		}
		next.mDbgRecords.Insert(index, record);
	}

	// Metadata

	/// Access tags are {base type, access type, offset}; they used to be single types.
	public MDNode UpgradeTBAA(MDNode node)
	{
		let operands = node.mOperands;
		if (operands.IsEmpty || ((operands[0] is MDNode) && (operands.Count >= 3)))
			return node;
		let zero = mContext.GetValueMetadata(mContext.GetInt(mContext.Int64Type, 0));
		if (operands.Count != 3)
			return mContext.GetTuple(node, node, zero);
		let scalar = mContext.GetTuple(operands[0], operands[1]);
		return mContext.GetTuple(scalar, scalar, zero, operands[2]);
	}

	NamedMDNode ModuleFlags
	{
		get
		{
			for (let named in mModule.mNamedMetadata)
			{
				if (named.mName == "llvm.module.flags")
					return named;
			}
			return null;
		}
	}

	static StringView GetText(Metadata metadata) => (metadata is MDString) ? ((MDString)metadata).mString : "";
	static ConstantInt GetConstant(Metadata metadata) => (metadata is ValueAsMetadata) ? ((ValueAsMetadata)metadata).Value as ConstantInt : null;
	Metadata MakeInt(IRType type, uint64 value) => mContext.GetValueMetadata(mContext.GetInt(type, value));

	const int cDebugMetadataVersion = 3;

	/// Removes debug info that is invalid or of another version.
	public void UpgradeDebugInfo()
	{
		uint64 version = 0;
		let flags = ModuleFlags;
		if (flags != null)
		{
			for (let flag in flags.mOperands)
			{
				if ((flag.mOperands.Count >= 3) && (GetText(flag.mOperands[1]) == "Debug Info Version"))
				{
					let value = GetConstant(flag.mOperands[2]);
					if (value != null)
						version = value.ZExtValue;
					break;
				}
			}
		}
		if (version == cDebugMetadataVersion)
		{
			let problems = scope String();
			if (!Verifier.Verify(mModule, problems, let brokenDebugInfo))
			{
				mError.AppendF($"{problems}Broken module found, compilation aborted!");
				return;
			}
			if (!brokenDebugInfo)
				return;
			mWarning.AppendF($"{problems}warning: ignoring invalid debug info in {mModule.mIdentifier}");
		}
		StripDebugInfo();
	}

	static void RemoveAttachment(List<MDAttachment> attachments, int kind)
	{
		if (attachments != null)
			attachments.RemoveAll(scope (attachment) => attachment.mKind == kind);
	}

	public void StripDebugInfo()
	{
		mModule.mNamedMetadata.RemoveAll(scope (named) =>
			{
				if (!named.mName.StartsWith("llvm.dbg.") && (named.mName != "llvm.gcov"))
					return false;
				delete named;
				return true;
			});
		let loops = scope Dictionary<MDNode, MDNode>();
		for (let func in mModule.mFunctions)
		{
			RemoveAttachment(func.mMetadata, (.)MDKind.Dbg);
			for (let block in func.Blocks)
			{
				for (let inst in block.Instructions)
				{
					inst.SetMetadata((.)MDKind.Dbg, null);
					let loop = inst.GetMetadata((.)MDKind.Loop);
					if (loop != null)
					{
						if (!loops.TryGetValue(loop, var stripped))
						{
							stripped = StripLoop(loop);
							loops[loop] = stripped;
						}
						inst.SetMetadata((.)MDKind.Loop, stripped);
					}
					if ((inst.mMetadata != null) && !inst.mMetadata.IsEmpty)
					{
						inst.SetMetadata(mContext.GetMDKind("heapallocsite"), null);
						inst.SetMetadata((.)MDKind.DIAssignID, null);
					}
					if (inst.mDbgRecords != null)
						inst.DropDbgRecords();
				}
			}
		}
		for (let global in mModule.mGlobals)
			RemoveAttachment(global.mMetadata, (.)MDKind.Dbg);
	}

	static bool IsLocation(MDNode node) => (node.mKind != null) && (node.mKind.mName == "DILocation");

	/// Collects the nodes that refer to a location, directly or not.
	static bool ReachesLocation(Metadata metadata, HashSet<Metadata> visited, HashSet<Metadata> reaching)
	{
		let node = metadata as MDNode;
		if (node == null)
			return false;
		if (IsLocation(node) || reaching.Contains(node))
			return true;
		if (!visited.Add(node))
			return false;
		for (let operand in node.mOperands)
		{
			if (ReachesLocation(operand, visited, reaching))
				reaching.Add(node);
		}
		return reaching.Contains(node);
	}

	static bool IsOnlyLocations(Metadata metadata, HashSet<Metadata> visited, HashSet<Metadata> reaching, HashSet<Metadata> onlyLocations)
	{
		let node = metadata as MDNode;
		if (node == null)
			return false;
		if (IsLocation(node) || onlyLocations.Contains(node))
			return true;
		if (!reaching.Contains(node) || !visited.Add(node))
			return false;
		for (let operand in node.mOperands)
		{
			if ((operand != node) && !IsOnlyLocations(operand, visited, reaching, onlyLocations))
				return false;
		}
		onlyLocations.Add(node);
		return true;
	}

	Metadata StripLocations(Metadata metadata, HashSet<Metadata> reaching, HashSet<Metadata> onlyLocations)
	{
		let node = metadata as MDNode;
		if ((node != null) && (IsLocation(node) || onlyLocations.Contains(node)))
			return null;
		if ((node == null) || !reaching.Contains(node))
			return metadata;
		let operands = scope List<Metadata>();
		bool hasSelf = false;
		for (let operand in node.mOperands)
		{
			hasSelf |= operand == node;
			let kept = ((operand == null) || (operand == node)) ? null : StripLocations(operand, reaching, onlyLocations);
			if ((kept != null) || (operand == null) || (operand == node))
				operands.Add(kept);
		}
		if (operands.IsEmpty || (hasSelf && (operands.Count == 1)))
			return null;
		if (!node.mDistinct && !hasSelf)
			return mContext.GetTuple(params operands);
		let result = mContext.CreateNode();
		result.mDistinct = true;
		result.mOperands.AddRange(operands);
		if (hasSelf)
			result.mOperands[0] = result;
		return result;
	}

	/// The loop's node without debug locations, or null if nothing else is in it.
	MDNode StripLoop(MDNode loop)
	{
		let visited = scope HashSet<Metadata>();
		let reaching = scope HashSet<Metadata>();
		let onlyLocations = scope HashSet<Metadata>();
		visited.Add(loop);
		bool found = false;
		for (int i = 1; i < loop.mOperands.Count; i++)
			found |= ReachesLocation(loop.mOperands[i], visited, reaching);
		if (!found)
			return loop;
		visited.Clear();
		bool isEmpty = true;
		for (int i = 1; isEmpty && (i < loop.mOperands.Count); i++)
			isEmpty = IsOnlyLocations(loop.mOperands[i], visited, reaching, onlyLocations);
		if (isEmpty)
			return null;
		let result = mContext.CreateNode();
		result.mDistinct = true;
		result.mOperands.Add(result);
		for (int i = 1; i < loop.mOperands.Count; i++)
		{
			let kept = StripLocations(loop.mOperands[i], reaching, onlyLocations);
			if (kept != null)
				result.mOperands.Add(kept);
		}
		return result;
	}

	// Module flags

	enum FlagBehavior
	{
		case Error = 1, Override = 4, Max = 7, Min = 8;
	}

	Metadata MakeBehavior(FlagBehavior behavior) => MakeInt(mContext.Int32Type, (.)behavior);

	void AddFlag(NamedMDNode flags, FlagBehavior behavior, StringView name, Metadata value) =>
		flags.mOperands.Add(mContext.GetTuple(MakeBehavior(behavior), mContext.GetMDString(name), value));

	public void UpgradeModuleFlags()
	{
		let flags = ModuleFlags;
		if (flags == null)
			return;
		bool hasObjCVersion = false, hasClassProperties = false, hasSwift = false;
		uint64 swift = 0;
		for (var flag in ref flags.mOperands)
		{
			if (flag.mOperands.Count != 3)
				continue;
			var behavior = flag.mOperands[0];
			var id = flag.mOperands[1];
			var value = flag.mOperands[2];
			let name = GetText(id);
			let behaviorConstant = GetConstant(behavior);
			let oldBehavior = (behaviorConstant != null) ? behaviorConstant.ZExtValue : 0;
			let isError = oldBehavior == (.)FlagBehavior.Error;
			if ((name == "branch-target-enforcement") || name.StartsWith("sign-return-address"))
			{
				if (isError)
					behavior = MakeBehavior(.Min);
			}
			switch (name)
			{
			case "Objective-C Image Info Version": hasObjCVersion = true;
			case "Objective-C Class Properties": hasClassProperties = true;
			case "PIC Level":
				if (isError || (oldBehavior == (.)FlagBehavior.Max))
					behavior = MakeBehavior(.Min);
			case "PIE Level":
				if (isError)
					behavior = MakeBehavior(.Max);
			case "Objective-C Image Info Section":
				if (value is MDString)
				{
					let text = scope String(GetText(value));
					text.Replace(" ", "");
					value = mContext.GetMDString(text);
				}
			case "Objective-C Garbage Collection":
				let constant = GetConstant(value);
				if ((constant != null) && (constant.mType != mContext.Int8Type))
				{
					let bits = constant.ZExtValue;
					if ((bits & 0xFF) != bits)
					{
						hasSwift = true;
						swift = bits;
					}
					behavior = MakeBehavior(.Error);
					value = MakeInt(mContext.Int8Type, bits & 0xFF);
				}
			case "amdgpu_code_object_version": id = mContext.GetMDString("amdhsa_code_object_version");
			default:
			}
			if ((behavior != flag.mOperands[0]) || (id != flag.mOperands[1]) || (value != flag.mOperands[2]))
				flag = mContext.GetTuple(behavior, id, value);
		}
		if (hasObjCVersion && !hasClassProperties)
			AddFlag(flags, .Override, "Objective-C Class Properties", MakeInt(mContext.Int32Type, 0));
		if (hasSwift)
		{
			AddFlag(flags, .Error, "Swift ABI Version", MakeInt(mContext.Int32Type, (swift >> 8) & 0xFF));
			AddFlag(flags, .Error, "Swift Major Version", MakeInt(mContext.Int8Type, (swift >> 24) & 0xFF));
			AddFlag(flags, .Error, "Swift Minor Version", MakeInt(mContext.Int8Type, (swift >> 16) & 0xFF));
		}
	}

	public void UpgradeSections()
	{
		for (let global in mModule.mGlobals)
		{
			if ((global.mSection == null) || !global.mSection.StartsWith("__DATA, __objc_catlist"))
				continue;
			let section = scope String();
			for (var part in global.mSection.Split(','))
			{
				part.Trim();
				if (@part.MatchIndex > 0)
					section.Append(',');
				section.Append(part);
			}
			global.mSection.Set(section);
		}
	}

	/// Moves branch protection from module flags to the functions of ARM modules.
	public void CopyFlagsToFunctions()
	{
		let triple = Triple(mModule.mTargetTriple);
		if (!triple.IsARM && !triple.IsThumb && !triple.IsAArch64)
			return;
		const StringView[6] names = .("branch-target-enforcement", "branch-protection-pauth-lr", "guarded-control-stack", "sign-return-address",
			"sign-return-address-all", "sign-return-address-with-bkey");
		bool[6] isSet = default;
		let flags = ModuleFlags;
		if (flags != null)
		{
			for (let flag in flags.mOperands)
			{
				if (flag.mOperands.Count != 3)
					continue;
				let value = GetConstant(flag.mOperands[2]);
				if (value == null)
					continue;
				for (int i < names.Count)
				{
					if (GetText(flag.mOperands[1]) != names[i])
						continue;
					// 2 means that the functions have the attributes already.
					if (value.ZExtValue == 2)
						return;
					isSet[i] = value.ZExtValue == 1;
				}
			}
		}
		let isSigned = isSet[3];
		for (let func in mModule.mFunctions)
		{
			if (func.IsDeclaration)
				continue;
			let builder = scope AttrBuilder();
			builder.AddAll(func.mAttributes.mFn);
			if (isSigned)
			{
				if (builder.Get("sign-return-address") == null)
					builder.Add(new .("sign-return-address", isSet[4] ? "all" : "non-leaf"));
				if (builder.Get("sign-return-address-key") == null)
					builder.Add(new .("sign-return-address-key", isSet[5] ? "b_key" : "a_key"));
			}
			else if (builder.Get("sign-return-address")?.mString == "none")
			{
				builder.Remove("sign-return-address");
				builder.Remove("sign-return-address-key");
			}
			for (int i < 3)
			{
				let attr = builder.Get(names[i]);
				if (attr == null)
				{
					if (isSet[i])
						builder.Add(new .(names[i], ""));
				}
				else if (attr.mString == "false")
					builder.Remove(names[i]);
				else if (attr.mString == "true")
					attr.mString.Clear();
			}
			func.mAttributes.mFn = builder.Build(mContext);
		}
		for (int i < names.Count)
		{
			if (!isSet[i] || ((i > 3) && !isSigned))
				continue;
			for (var flag in ref flags.mOperands)
			{
				if ((flag.mOperands.Count == 3) && (GetText(flag.mOperands[1]) == names[i]))
					flag = mContext.GetTuple(MakeBehavior(.Min), flag.mOperands[1], MakeInt(mContext.Int32Type, 2));
			}
		}
	}

	// Data layouts

	static bool HasLayoutPart(StringView layout, StringView start) => layout.StartsWith(start) || layout.Contains(scope $"-{start}");

	/// Adds the address spaces of 32-bit and 64-bit pointers to a layout that starts with byte order and mangling.
	static void AddPointerSpaces(String layout)
	{
		const String spaces = "-p270:32:32-p271:32:32-p272:64:64";
		if (layout.Contains(spaces) || (layout.Length < 5) || !(layout.StartsWith("e-m:") || layout.StartsWith("E-m:")))
			return;
		var index = 5;
		if (StringView(layout, index).StartsWith("-p:32:32"))
			index += 8;
		if ((index < layout.Length) && (layout[index] == '-'))
			layout.Insert(index, spaces);
	}

	/// Inserts the alignment of i128 after the mangling, pointer and integer parts, if those come first.
	static void AddInt128(String layout)
	{
		const String part = "-i128:128";
		if (layout.Contains(part) || !layout.StartsWith("e"))
			return;
		int index = -1;
		for (let group in layout.Split('-'))
		{
			if (@group.MatchIndex == 0)
			{
				if (group != "e")
					return;
				continue;
			}
			if (group.IsEmpty)
				return;
			let comesFirst = (group[0] == 'm') || (group[0] == 'p') || (group[0] == 'i');
			if (comesFirst && (index >= 0))
				return;
			if (!comesFirst && (index < 0))
				index = group.Ptr - layout.Ptr - 1;
		}
		layout.Insert((index >= 0) ? index : layout.Length, part);
	}

	/// Changes the data layout to the one the target uses now.
	public static void UpgradeDataLayout(StringView targetTriple, String layout)
	{
		let triple = Triple(targetTriple);
		if ((triple.IsSPIR || triple.IsPhysicalSPIRV) && !HasLayoutPart(layout, "G"))
		{
			layout.Append(layout.IsEmpty ? "G1" : "-G1");
			return;
		}
		if (triple.IsLoongArch64 || triple.IsRISCV64)
		{
			layout.Replace("-n64-", "-n32:64-");
			return;
		}
		if (triple.IsAMDGPU)
		{
			let old = scope String(layout);
			if (!HasLayoutPart(old, "G"))
				layout.Append(layout.IsEmpty ? "G1" : "-G1");
			if (triple.IsAMDGCN)
			{
				if (!HasLayoutPart(old, "ni"))
					layout.Append("-ni:7:8:9");
				if (old.EndsWith("ni:7"))
					layout.Append(":8:9");
				if (old.EndsWith("ni:7:8"))
					layout.Append(":9");
				if (!HasLayoutPart(old, "p7"))
					layout.Append("-p7:160:256:256:32");
				if (!HasLayoutPart(old, "p8"))
					layout.Append("-p8:128:128:128:48");
				layout.Replace("-p8:128:128-", "-p8:128:128:128:48-");
				if (!HasLayoutPart(old, "p9"))
					layout.Append("-p9:192:256:256:32");
			}
			if (!old.Contains("m:e"))
				layout.Insert(0, layout.IsEmpty ? "m:e" : "m:e-");
			return;
		}
		if (triple.IsAArch64)
		{
			if (!layout.IsEmpty && !layout.Contains("-Fn32"))
				layout.Append("-Fn32");
			AddPointerSpaces(layout);
			return;
		}
		if ((triple.IsSPARC || (triple.IsMIPS64 && !layout.Contains("m:m")) || triple.IsPPC64 || triple.IsWasm) && !layout.Contains("-i128:128"))
		{
			let index = layout.IndexOf("-i64:64");
			if (index >= 0)
				layout.Insert(index + 7, "-i128:128");
		}
		if (triple.IsPPC && triple.IsAIX && !layout.Contains("f64:32:64") && !layout.IsEmpty)
		{
			let index = layout.IndexOf("-S128");
			layout.Insert((index >= 0) ? index : layout.Length, "-f64:32:64");
		}
		if (!triple.IsX86)
			return;
		AddPointerSpaces(layout);
		if (!triple.IsIAMCU)
			AddInt128(layout);
		if (triple.IsWindowsMSVC && !triple.IsX86_64)
		{
			let index = layout.IndexOf("-f80:32-");
			if (index >= 0)
			{
				layout.Remove(index, 8);
				layout.Insert(index, "-f80:128-");
			}
		}
	}

	/// Cases from llvm/unittests/Bitcode/DataLayoutUpgradeTest.cpp.
	[Test]
	static void TestDataLayout()
	{
		void Check(StringView layout, StringView triple, StringView expected)
		{
			let text = scope String(layout);
			UpgradeDataLayout(triple, text);
			Test.Assert(text == expected);
		}
		Check("e-m:e-p:32:32-i64:64-f80:128-n8:16:32:64-S128", "x86_64-unknown-linux-gnu",
			"e-m:e-p:32:32-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128");
		Check("e-m:e-p:32:32-i64:64-f80:128-n8:16:32:64-S128", "i686-unknown-linux-gnu",
			"e-m:e-p:32:32-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128");
		Check("e-m:o-i64:64-i128:128-n32:64-S128", "aarch64-apple-macosx",
			"e-m:o-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-n32:64-S128-Fn32");
		Check("e-p:32:32", "", "e-p:32:32");
		Check("", "x86_64-unknown-linux-gnu", "");
		Check("e-m:e-p:64:64-i64:64-i128:128-n64-S128", "riscv64", "e-m:e-p:64:64-i64:64-i128:128-n32:64-S128");
		Check("", "spir64", "G1");
		Check("E-m:e-i64:64-n32:64", "powerpc64-unknown-linux-gnu", "E-m:e-i64:64-i128:128-n32:64");
	}

	/// Gives the entries of llvm.global_ctors and llvm.global_dtors their third field.
	public void UpgradeGlobalVariables()
	{
		for (let name in StringView[?]("llvm.global_ctors", "llvm.global_dtors"))
		{
			let old = mModule.GetNamed(name) as GlobalVariable;
			if ((old?.Initializer == null) || !old.mValueType.IsArray)
				continue;
			let entryType = old.mValueType.ElementType;
			if (!entryType.IsStruct || (entryType.mContained.Count != 2))
				continue;
			let pointerType = mContext.GetPointer();
			let newType = mContext.GetStruct(scope IRType[](entryType.mContained[0], entryType.mContained[1], pointerType));
			let entries = scope List<Constant>();
			// As upstream does, a list that is all zero ends up empty.
			for (int i < old.Initializer.NumOperands)
			{
				let entry = (Constant)old.Initializer.GetOperand(i);
				entries.Add(mContext.GetAggregate(newType, scope Constant[](entry.GetElement(0), entry.GetElement(1), mContext.GetNull(pointerType))));
			}
			let arrayType = mContext.GetArray(newType, (uint64)entries.Count);
			let global = mModule.AddGlobal("", arrayType, false, old.mLinkage, mContext.GetAggregate(arrayType, entries));
			old.ReplaceAllUsesWith(global);
			mModule.Erase(old);
			mModule.mSymbols.SetName(global, name);
		}
	}

	/// Everything that is done after a module was read. As upstream does, some things are only looked for in bitcode.
	public void UpgradeModule(bool isBitcode = false)
	{
		// Declarations that are added meanwhile get their turn too, but not those that the last one of the module adds.
		int index = 0;
		while (index < mModule.mFunctions.Count)
		{
			let next = (index + 1 < mModule.mFunctions.Count) ? mModule.mFunctions[index + 1] : null;
			UpgradeCallsOf(mModule.mFunctions[index]);
			if (next == null)
				break;
			if (mModule.mFunctions[index] != next)
				index++;
		}
		if (isBitcode)
		{
			for (let func in mModule.mFunctions)
				UpgradeUnsafeAtomics(func);
		}
		UpgradeDebugInfo();
		UpgradeModuleFlags();
		UpgradeNVVMAnnotations();
		if (isBitcode)
			UpgradeARCRuntime();
		UpgradeSections();
		CopyFlagsToFunctions();
	}
}
