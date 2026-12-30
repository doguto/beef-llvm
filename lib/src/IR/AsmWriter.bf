// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/IR/{AsmWriter,TypeFinder}.cpp
using System;
using System.Collections;
using BeefLLVM.ADT;
using BeefLLVM.Support;

namespace BeefLLVM.IR;

/// Writes types. Unnamed identified structs print as numbers once the module's types have been collected.
class TypePrinter
{
	public Dictionary<IRType, int> mNumbers = new .() ~ delete _;

	public void Print(IRType type, String strBuffer)
	{
		switch (type.mKind)
		{
		case .Void: strBuffer.Append("void");
		case .Half: strBuffer.Append("half");
		case .BFloat: strBuffer.Append("bfloat");
		case .Float: strBuffer.Append("float");
		case .Double: strBuffer.Append("double");
		case .X86FP80: strBuffer.Append("x86_fp80");
		case .FP128: strBuffer.Append("fp128");
		case .PPCFP128: strBuffer.Append("ppc_fp128");
		case .Label: strBuffer.Append("label");
		case .Metadata: strBuffer.Append("metadata");
		case .X86AMX: strBuffer.Append("x86_amx");
		case .Token: strBuffer.Append("token");
		case .Integer: strBuffer.AppendF($"i{type.mNumber}");
		case .Pointer:
			strBuffer.Append("ptr");
			if (type.mNumber != 0)
				strBuffer.AppendF($" addrspace({type.mNumber})");
		case .Function:
			Print(type.ReturnType, strBuffer);
			strBuffer.Append(" (");
			for (int i < type.NumParams)
			{
				if (i > 0)
					strBuffer.Append(", ");
				Print(type.GetParam(i), strBuffer);
			}
			if (type.mVarArg)
				strBuffer.Append((type.NumParams > 0) ? ", ..." : "...");
			strBuffer.Append(')');
		case .Struct:
			if (type.mLiteral)
				PrintStructBody(type, strBuffer);
			else if (type.mName != null)
			{
				strBuffer.Append('%');
				AsmWriter.AppendName(type.mName, strBuffer);
			}
			else if (mNumbers.TryGetValue(type, let number))
				strBuffer.AppendF($"%{number}");
			else
				strBuffer.AppendF($"%\"type {type.mId}\"");
		case .Array:
			strBuffer.AppendF($"[{type.mNumber} x ");
			Print(type.ElementType, strBuffer);
			strBuffer.Append(']');
		case .FixedVector, .ScalableVector:
			strBuffer.AppendF($"<{type.IsScalableVector ? "vscale x " : ""}{type.mNumber} x ");
			Print(type.ElementType, strBuffer);
			strBuffer.Append('>');
		case .TargetExt:
			strBuffer.Append("target(\"");
			StringExtras.AppendEscaped(strBuffer, type.mName);
			strBuffer.Append('"');
			for (let param in type.mContained)
			{
				strBuffer.Append(", ");
				Print(param, strBuffer);
			}
			for (let param in type.mIntParams)
				strBuffer.AppendF($", {param}");
			strBuffer.Append(')');
		}
	}

	public void PrintStructBody(IRType type, String strBuffer)
	{
		if (type.mOpaque)
		{
			strBuffer.Append("opaque");
			return;
		}
		if (type.mPacked)
			strBuffer.Append('<');
		strBuffer.Append(type.mContained.IsEmpty ? "{" : "{ ");
		for (let field in type.mContained)
		{
			if (@field.Index > 0)
				strBuffer.Append(", ");
			Print(field, strBuffer);
		}
		strBuffer.Append(type.mContained.IsEmpty ? "}" : " }");
		if (type.mPacked)
			strBuffer.Append('>');
	}
}

/// Collects the identified structs a module uses, in the order they are printed.
class TypeFinder
{
	public List<IRType> mStructs = new .() ~ delete _;
	HashSet<Object> mVisited = new .() ~ delete _;

	public void Run(Module module)
	{
		for (let global in module.mGlobals)
		{
			AddType(global.mValueType);
			if (global.Initializer != null)
				AddValue(global.Initializer);
		}
		for (let alias in module.mAliases)
		{
			AddType(alias.mValueType);
			AddValue(alias.Target);
		}
		for (let ifunc in module.mIFuncs)
			AddType(ifunc.mValueType);
		for (let func in module.mFunctions)
		{
			AddType(func.mValueType);
			AddAttributes(func.mAttributes);
			if (func.Personality != null)
				AddValue(func.Personality);
			if (func.PrefixData != null)
				AddValue(func.PrefixData);
			if (func.PrologueData != null)
				AddValue(func.PrologueData);
			for (let block in func.Blocks)
			{
				for (let inst in block.Instructions)
				{
					AddType(inst.mType);
					for (int i < inst.NumOperands)
						AddValue(inst.GetOperand(i));
					if (let gep = inst as GetElementPtrInst)
						AddType(gep.mSourceType);
					else if (let alloca = inst as AllocaInst)
						AddType(alloca.mAllocatedType);
					else if (let call = inst as CallBase)
						AddAttributes(call.mAttributes);
					if (inst.mMetadata != null)
					{
						for (let attachment in inst.mMetadata)
						{
							if (attachment.mKind != (int)MDKind.Dbg)
								AddMetadata(attachment.mNode);
						}
					}
					if (inst.mDbgRecords != null)
					{
						for (let record in inst.mDbgRecords)
						{
							for (let arg in record.mArgs)
							{
								if (!(arg is MDNode))
									AddMetadata(arg);
							}
						}
					}
				}
			}
		}
		for (let named in module.mNamedMetadata)
		{
			for (let node in named.mOperands)
				AddMetadata(node);
		}
	}

	void AddType(IRType type)
	{
		if (!mVisited.Add(type))
			return;
		let stack = scope List<IRType>();
		stack.Add(type);
		while (!stack.IsEmpty)
		{
			let current = stack.PopBack();
			if (current.IsStruct && !current.mLiteral)
				mStructs.Add(current);
			// What a type contains counts as visited from here on, even while something nested deeper in it comes first.
			for (int i = current.mContained.Count - 1; i >= 0; i--)
			{
				if (mVisited.Add(current.mContained[i]))
					stack.Add(current.mContained[i]);
			}
		}
	}

	void AddValue(Value value)
	{
		if (let wrapper = value as MetadataAsValue)
		{
			AddMetadata(wrapper.mMetadata);
			return;
		}
		let constant = value as Constant;
		if ((constant == null) || (constant is GlobalValue) || !mVisited.Add(constant))
			return;
		AddType(constant.mType);
		if (let expr = constant as ConstantExpr)
		{
			if (expr.mSourceType != null)
				AddType(expr.mSourceType);
		}
		for (int i < constant.NumOperands)
			AddValue(constant.GetOperand(i));
	}

	void AddMetadata(Metadata metadata)
	{
		if (metadata == null)
			return;
		if (let value = metadata as ValueAsMetadata)
			AddValue(value.Value);
		else if (let list = metadata as DIArgList)
		{
			for (let arg in list.mArgs)
				AddValue(arg.Value);
		}
		else if (let node = metadata as MDNode)
		{
			if (!mVisited.Add(node))
				return;
			let references = scope List<Metadata>();
			node.GetReferences(references);
			for (let reference in references)
				AddMetadata(reference);
		}
	}

	void AddAttributes(AttributeList attributes)
	{
		void AddSet(AttributeSet set)
		{
			if (set == null)
				return;
			for (let attr in set.mAttrs)
			{
				if (attr.mType != null)
					AddType(attr.mType);
			}
		}
		AddSet(attributes.mRet);
		AddSet(attributes.mFn);
		for (let set in attributes.mParams)
			AddSet(set);
	}
}

/// Adds comment lines to a printed function, in front of what they describe.
interface IAsmNotes
{
	void OnBlock(BasicBlock block, String text);
	void OnInstruction(Instruction inst, String text);
}

/// Writes IR as text. Numbers for unnamed values, metadata and attribute groups are assigned as printing proceeds.
class AsmWriter
{
	Module mModule;
	String mOut;
	TypePrinter mTypes = new .() ~ delete _;
	List<IRType> mNumberedTypes = new .() ~ delete _;
	List<IRType> mNamedTypes = new .() ~ delete _;
	Dictionary<Value, int> mGlobalSlots = new .() ~ delete _;
	Dictionary<Value, int> mLocalSlots = new .() ~ delete _;
	Dictionary<MDNode, int> mNodeSlots = new .() ~ delete _;
	List<MDNode> mNodes = new .() ~ delete _;
	Dictionary<AttributeSet, int> mGroupSlots = new .() ~ delete _;
	List<AttributeSet> mGroups = new .() ~ delete _;

	IAsmNotes mNotes;

	/// Module may be null when printing a single value.
	public this(Module module, String strBuffer)
	{
		mModule = module;
		mOut = strBuffer;
		if (module == null)
			return;
		let finder = scope TypeFinder();
		finder.Run(module);
		for (let type in finder.mStructs)
		{
			if (type.mName != null)
				mNamedTypes.Add(type);
			else
			{
				mTypes.mNumbers[type] = mNumberedTypes.Count;
				mNumberedTypes.Add(type);
			}
		}
		AssignModuleSlots();
	}

	static bool IsNameChar(char8 c) => c.IsLetterOrDigit || (c == '-') || (c == '.') || (c == '_');

	/// Appends a name without its sigil, quoted when it needs to be.
	public static void AppendName(StringView name, String strBuffer)
	{
		bool isPlain = !name.IsEmpty && !name[0].IsDigit;
		for (let c in name.RawChars)
			isPlain &= IsNameChar(c);
		if (isPlain)
		{
			strBuffer.Append(name);
			return;
		}
		strBuffer.Append('"');
		StringExtras.AppendEscaped(strBuffer, name);
		strBuffer.Append('"');
	}

	/// Appends a value as it appears in an operand list. Unnamed locals are numbered as in their function.
	public static void PrintOperand(Value value, String strBuffer, bool withType)
	{
		if (!withType && value.HasName && !(value is Constant))
		{
			strBuffer.Append('%');
			AppendName(value.Name, strBuffer);
			return;
		}
		IRFunction func = null;
		if (let inst = value as Instruction)
			func = inst.Func;
		else if (let arg = value as Argument)
			func = arg.mFunc;
		else if (let block = value as BasicBlock)
			func = block.mFunc;
		Module module = func?.mModule;
		if (let global = value as GlobalValue)
			module = global.mModule;
		let writer = scope AsmWriter(module, strBuffer);
		if (func != null)
			writer.AssignLocalSlots(func);
		writer.WriteOperand(value, withType);
	}

	/// Prints parts of one function with the numbers they have there. Metadata of other functions is not numbered.
	public static AsmWriter ForFunction(IRFunction func, String strBuffer)
	{
		let writer = new AsmWriter(func.mModule, strBuffer);
		writer.AssignMetadataSlots(func);
		writer.AssignLocalSlots(func);
		return writer;
	}

	/// Appends one function on its own, with the comments that notes adds.
	public static void PrintFunction(IRFunction func, String strBuffer, IAsmNotes notes = null)
	{
		let writer = ForFunction(func, strBuffer);
		defer delete writer;
		writer.mNotes = notes;
		writer.WriteFunction(func);
	}

	/// Appends one instruction the way it appears in its function.
	public static void PrintInstruction(Instruction inst, String strBuffer)
	{
		let writer = scope AsmWriter(inst.Module, strBuffer);
		if (inst.Func != null)
			writer.AssignLocalSlots(inst.Func);
		writer.WriteInstruction(inst);
	}

	// Slots

	void AssignModuleSlots()
	{
		void Global(Value value)
		{
			if (!value.HasName)
				mGlobalSlots[value] = mGlobalSlots.Count;
		}
		for (let global in mModule.mGlobals)
		{
			Global(global);
			AddNodes(global.mMetadata);
			if (global.mAttributes != null)
				AddGroup(global.mAttributes);
		}
		for (let alias in mModule.mAliases)
			Global(alias);
		for (let ifunc in mModule.mIFuncs)
		{
			Global(ifunc);
			AddNodes(ifunc.mMetadata);
		}
		for (let named in mModule.mNamedMetadata)
		{
			for (let node in named.mOperands)
				AddNode(node);
		}
		for (let func in mModule.mFunctions)
		{
			Global(func);
			if (func.mAttributes.mFn != null)
				AddGroup(func.mAttributes.mFn);
		}
	}

	void AddGroup(AttributeSet set)
	{
		if (mGroupSlots.TryAdd(set, mGroups.Count))
			mGroups.Add(set);
	}

	void AddNode(MDNode node)
	{
		if ((node == null) || ((node.mKind != null) && node.mKind.IsInline) || !mNodeSlots.TryAdd(node, mNodes.Count))
			return;
		mNodes.Add(node);
		let references = scope List<Metadata>();
		node.GetReferences(references);
		for (let reference in references)
			AddNode(reference as MDNode);
	}

	/// Copies attachments in printing order.
	static void SortAttachments(List<MDAttachment> attachments, List<MDAttachment> sorted)
	{
		if (attachments == null)
			return;
		for (let attachment in attachments)
		{
			int index = sorted.Count;
			while ((index > 0) && (sorted[index - 1].mKind > attachment.mKind))
				index--;
			sorted.Insert(index, attachment);
		}
	}

	void AddNodes(List<MDAttachment> attachments)
	{
		let sorted = scope List<MDAttachment>();
		SortAttachments(attachments, sorted);
		for (let attachment in sorted)
			AddNode(attachment.mNode);
	}

	void AssignMetadataSlots(IRFunction func)
	{
		AddNodes(func.mMetadata);
		for (let block in func.Blocks)
		{
			for (let inst in block.Instructions)
			{
				if (inst.mDbgRecords != null)
				{
					for (let record in inst.mDbgRecords)
					{
						for (let arg in record.mArgs)
							AddNode(arg as MDNode);
					}
				}
				if (let call = inst as CallBase)
				{
					if ((inst.mOpcode == .Call) && !call.IntrinsicName.IsEmpty)
					{
						for (int i < inst.NumOperands)
						{
							if (let metadata = inst.GetOperand(i) as MetadataAsValue)
								AddNode(metadata.mMetadata as MDNode);
						}
					}
				}
				AddNodes(inst.mMetadata);
			}
		}
	}

	void AssignLocalSlots(IRFunction func)
	{
		mLocalSlots.Clear();
		void Local(Value value)
		{
			if (!value.HasName)
				mLocalSlots[value] = mLocalSlots.Count;
		}
		for (let arg in func.mArgs)
			Local(arg);
		for (let block in func.Blocks)
		{
			Local(block);
			for (let inst in block.Instructions)
			{
				if (!inst.mType.IsVoid)
					Local(inst);
				if (let call = inst as CallBase)
				{
					if (call.mAttributes.mFn != null)
						AddGroup(call.mAttributes.mFn);
				}
			}
		}
	}

	// Values

	void WriteType(IRType type) => mTypes.Print(type, mOut);

	void WriteQuoted(StringView str)
	{
		mOut.Append('"');
		StringExtras.AppendEscaped(mOut, str);
		mOut.Append('"');
	}

	public void WriteOperand(Value value, bool withType)
	{
		if (value == null)
		{
			mOut.Append("<null operand!>");
			return;
		}
		if (withType)
		{
			WriteType(value.mType);
			mOut.Append(' ');
		}
		let isGlobal = value is GlobalValue;
		if (value.HasName)
		{
			mOut.Append(isGlobal ? '@' : '%');
			AppendName(value.mName, mOut);
			return;
		}
		if (!isGlobal)
		{
			if (let constant = value as Constant)
			{
				WriteConstant(constant);
				return;
			}
		}
		if (let inlineAsm = value as InlineAsm)
		{
			mOut.Append("asm ");
			if (inlineAsm.mSideEffect)
				mOut.Append("sideeffect ");
			if (inlineAsm.mAlignStack)
				mOut.Append("alignstack ");
			if (inlineAsm.mIntelDialect)
				mOut.Append("inteldialect ");
			if (inlineAsm.mCanThrow)
				mOut.Append("unwind ");
			WriteQuoted(inlineAsm.mAsm);
			mOut.Append(", ");
			WriteQuoted(inlineAsm.mConstraints);
			return;
		}
		if (let metadata = value as MetadataAsValue)
		{
			WriteMetadata(metadata.mMetadata);
			return;
		}
		if ((isGlobal ? mGlobalSlots : mLocalSlots).TryGetValue(value, let slot))
		{
			mOut.AppendF($"{isGlobal ? "@" : "%"}{slot}");
			return;
		}
		if (let block = value as BasicBlock)
		{
			// A block of another function, named by a block address.
			if (block.mFunc != null)
			{
				int number = 0;
				for (let arg in block.mFunc.mArgs)
					number += arg.HasName ? 0 : 1;
				for (let current in block.mFunc.Blocks)
				{
					if (current == block)
						break;
					number += current.HasName ? 0 : 1;
					for (let inst in current.Instructions)
						number += (inst.HasName || inst.mType.IsVoid) ? 0 : 1;
				}
				mOut.AppendF($"%{number}");
				return;
			}
		}
		mOut.Append("<badref>");
	}

	void WriteConstants(Constant constant, int count)
	{
		for (int i < count)
		{
			if (i > 0)
				mOut.Append(", ");
			WriteOperand(constant.GetElement(i), true);
		}
	}

	void WriteConstant(Constant constant)
	{
		if (let value = constant as ConstantInt)
		{
			if (value.mType.IsIntegerOf(1))
				mOut.Append(value.mValue.IsZero ? "false" : "true");
			else
				value.mValue.ToString(mOut, 10, true);
		}
		else if (let value = constant as ConstantFP)
			value.mValue.ToIRString(mOut);
		else if (constant is ConstantAggregateZero)
			mOut.Append("zeroinitializer");
		else if (constant is ConstantPointerNull)
			mOut.Append("null");
		else if (constant is ConstantTokenNone)
			mOut.Append("none");
		else if (constant is PoisonValue)
			mOut.Append("poison");
		else if (constant is UndefValue)
			mOut.Append("undef");
		else if (let bytes = constant as ConstantString)
		{
			mOut.Append('c');
			WriteQuoted(bytes.mBytes);
		}
		else if (let splat = constant as ConstantSplat)
		{
			let element = splat.Element;
			if (!(element is ConstantInt) && !(element is ConstantFP))
			{
				// Not a real expression, but this is how other splats are written.
				let poison = scope String()..AppendF($"{constant.mType} poison");
				mOut.AppendF($"shufflevector ({constant.mType} insertelement ({poison}, ");
				WriteOperand(element, true);
				mOut.AppendF($", i64 0), {poison}, <vscale x {constant.mType.NumElements} x i32> zeroinitializer)");
				return;
			}
			mOut.Append("splat (");
			WriteOperand(element, true);
			mOut.Append(')');
		}
		else if (constant is ConstantAggregate)
		{
			let type = constant.mType;
			let count = constant.NumOperands;
			if (type.IsArray)
			{
				mOut.Append('[');
				WriteConstants(constant, count);
				mOut.Append(']');
			}
			else if (type.IsStruct)
			{
				mOut.Append(type.mPacked ? "<{" : "{");
				if (count > 0)
				{
					mOut.Append(' ');
					WriteConstants(constant, count);
					mOut.Append(' ');
				}
				mOut.Append(type.mPacked ? "}>" : "}");
			}
			else
			{
				let splat = constant.SplatValue;
				if ((splat is ConstantInt) || (splat is ConstantFP))
				{
					mOut.Append("splat (");
					WriteOperand(splat, true);
					mOut.Append(')');
				}
				else
				{
					mOut.Append('<');
					WriteConstants(constant, count);
					mOut.Append('>');
				}
			}
		}
		else if (let address = constant as BlockAddress)
		{
			mOut.Append("blockaddress(");
			WriteOperand(address.Func, false);
			mOut.Append(", ");
			WriteOperand(address.Block, false);
			mOut.Append(')');
		}
		else if (let wrapper = constant as GlobalWrapper)
		{
			mOut.Append((wrapper.mKind == .NoCFI) ? "no_cfi " : "dso_local_equivalent ");
			WriteOperand(wrapper.GetOperand(0), false);
		}
		else if (let auth = constant as ConstantPtrAuth)
		{
			int count = 5;
			while ((count > 2) && ((Constant)auth.GetOperand(count - 1)).IsNullValue)
				count--;
			mOut.Append("ptrauth (");
			for (int i < count)
			{
				if (i > 0)
					mOut.Append(", ");
				WriteOperand(auth.GetOperand(i), true);
			}
			mOut.Append(')');
		}
		else if (let expr = constant as ConstantExpr)
		{
			let splat = (expr.mOpcode == .ShuffleVector) ? expr.SplatValue : null;
			if ((splat is ConstantInt) || (splat is ConstantFP))
			{
				mOut.Append("splat (");
				WriteOperand(splat, true);
				mOut.Append(')');
				return;
			}
			mOut.Append(expr.mOpcode.Name);
			WriteFlags(expr.mOpcode, expr.mFlags, false);
			if (expr.mHasInRange)
			{
				mOut.Append(" inrange(");
				expr.mInRangeLow.ToString(mOut, 10, true);
				mOut.Append(", ");
				expr.mInRangeHigh.ToString(mOut, 10, true);
				mOut.Append(')');
			}
			mOut.Append(" (");
			if (expr.mSourceType != null)
			{
				WriteType(expr.mSourceType);
				mOut.Append(", ");
			}
			for (int i < expr.NumOperands)
			{
				if (i > 0)
					mOut.Append(", ");
				WriteOperand(expr.GetOperand(i), true);
			}
			if (expr.mOpcode.IsCast)
			{
				mOut.Append(" to ");
				WriteType(expr.mType);
			}
			if (expr.mMask != null)
				WriteShuffleMask(expr.mType, expr.mMask);
			mOut.Append(')');
		}
		else
			Runtime.FatalError("constant without a printed form");
	}

	void WriteShuffleMask(IRType type, List<int32> mask)
	{
		mOut.AppendF($", <{type.IsScalableVector ? "vscale x " : ""}{mask.Count} x i32> ");
		bool allZero = true, allPoison = true;
		for (let lane in mask)
		{
			allZero &= lane == 0;
			allPoison &= lane == ShuffleVectorInst.cPoison;
		}
		if (allZero || allPoison)
		{
			mOut.Append(allZero ? "zeroinitializer" : "poison");
			return;
		}
		mOut.Append('<');
		for (let lane in mask)
		{
			if (@lane.Index > 0)
				mOut.Append(", ");
			mOut.Append("i32 ");
			if (lane == ShuffleVectorInst.cPoison)
				mOut.Append("poison");
			else
				lane.ToString(mOut);
		}
		mOut.Append('>');
	}

	static void AppendFastMath(InstFlags flags, String strBuffer)
	{
		if ((flags & .FastMath) == .FastMath)
		{
			strBuffer.Append(" fast");
			return;
		}
		if (flags.HasFlag(.Reassoc))
			strBuffer.Append(" reassoc");
		if (flags.HasFlag(.NoNaNs))
			strBuffer.Append(" nnan");
		if (flags.HasFlag(.NoInfs))
			strBuffer.Append(" ninf");
		if (flags.HasFlag(.NoSignedZeros))
			strBuffer.Append(" nsz");
		if (flags.HasFlag(.AllowReciprocal))
			strBuffer.Append(" arcp");
		if (flags.HasFlag(.AllowContract))
			strBuffer.Append(" contract");
		if (flags.HasFlag(.ApproxFunc))
			strBuffer.Append(" afn");
	}

	void WriteFlags(Opcode opcode, InstFlags flags, bool isFPMath)
	{
		if (isFPMath)
			AppendFastMath(flags, mOut);
		if (opcode == .GetElementPtr)
		{
			if (flags.HasFlag(.InBounds))
				mOut.Append(" inbounds");
			else if (flags.HasFlag(.NUSW))
				mOut.Append(" nusw");
			if (flags.HasFlag(.NUW))
				mOut.Append(" nuw");
			return;
		}
		if (flags.HasFlag(.NUW))
			mOut.Append(" nuw");
		if (flags.HasFlag(.NSW))
			mOut.Append(" nsw");
		if (flags.HasFlag(.Exact))
			mOut.Append(" exact");
		if (flags.HasFlag(.Disjoint))
			mOut.Append(" disjoint");
		if (flags.HasFlag(.NonNeg))
			mOut.Append(" nneg");
		if (flags.HasFlag(.SameSign))
			mOut.Append(" samesign");
	}

	// Metadata

	void WriteMetadata(Metadata metadata)
	{
		if (metadata == null)
			mOut.Append("null");
		else if (let str = metadata as MDString)
		{
			mOut.Append('!');
			WriteQuoted(str.mString);
		}
		else if (let value = metadata as ValueAsMetadata)
			WriteOperand(value.Value, true);
		else if (let list = metadata as DIArgList)
		{
			mOut.Append("!DIArgList(");
			for (let arg in list.mArgs)
			{
				if (@arg.Index > 0)
					mOut.Append(", ");
				WriteOperand(arg.Value, true);
			}
			mOut.Append(')');
		}
		else
		{
			let node = (MDNode)metadata;
			if (mNodeSlots.TryGetValue(node, let slot))
				mOut.AppendF($"!{slot}");
			else if ((node.mKind != null) && (node.mKind.IsInline || (node.mKind.mName == "DILocation")))
				WriteNodeBody(node);
			else
				mOut.AppendF($"<{node.mId}>");
		}
	}

	void WriteNodeBody(MDNode node)
	{
		if (node.mKind == null)
		{
			mOut.Append("!{");
			WriteNodeOperands(node);
			mOut.Append('}');
			return;
		}
		mOut.AppendF($"!{node.mKind.mName}(");
		bool isFirst = true;
		if (node.mFields != null)
		{
			for (let field in node.mFields)
			{
				if (field.mHidden)
					continue;
				if (!isFirst)
					mOut.Append(", ");
				isFirst = false;
				if (!field.mName.IsEmpty)
					mOut.AppendF($"{field.mName}: ");
				if (field.mText != null)
					mOut.Append(field.mText);
				else
					WriteMetadata(field.mNode);
			}
		}
		if (!node.mOperands.IsEmpty)
		{
			mOut.Append(isFirst ? "operands: {" : ", operands: {");
			WriteNodeOperands(node);
			mOut.Append('}');
		}
		mOut.Append(')');
	}

	void WriteNodeOperands(MDNode node)
	{
		for (let operand in node.mOperands)
		{
			if (@operand.Index > 0)
				mOut.Append(", ");
			WriteMetadata(operand);
		}
	}

	void WriteMetadataName(StringView name)
	{
		for (int i < name.Length)
		{
			let c = name[i];
			if (((i == 0) ? c.IsLetter : c.IsLetterOrDigit) || (c == '-') || (c == '$') || (c == '.') || (c == '_'))
				mOut.Append(c);
			else
			{
				mOut.Append('\\');
				((int)c).ToString(mOut, "X2", null);
			}
		}
	}

	void WriteAttachments(List<MDAttachment> attachments, StringView separator)
	{
		let sorted = scope List<MDAttachment>();
		SortAttachments(attachments, sorted);
		for (let attachment in sorted)
		{
			mOut.Append(separator, "!");
			WriteMetadataName(mModule.mContext.GetMDKindName(attachment.mKind));
			mOut.Append(' ');
			WriteMetadata(attachment.mNode);
		}
	}

	// Module level

	public void PrintModule()
	{
		if (!mModule.mIdentifier.IsEmpty && !mModule.mIdentifier.Contains('\n'))
			mOut.AppendF($"; ModuleID = '{mModule.mIdentifier}'\n");
		if (!mModule.mSourceFileName.IsEmpty)
		{
			mOut.Append("source_filename = ");
			WriteQuoted(mModule.mSourceFileName);
			mOut.Append('\n');
		}
		if (!mModule.mDataLayout.mText.IsEmpty)
			mOut.AppendF($"target datalayout = \"{mModule.mDataLayout.mText}\"\n");
		if (!mModule.mTargetTriple.IsEmpty)
			mOut.AppendF($"target triple = \"{mModule.mTargetTriple}\"\n");
		if (!mModule.mInlineAsm.IsEmpty)
		{
			mOut.Append('\n');
			var text = StringView(mModule.mInlineAsm);
			if (text.EndsWith('\n'))
				text.RemoveFromEnd(1);
			for (let line in text.Split('\n'))
			{
				mOut.Append("module asm ");
				WriteQuoted(line);
				mOut.Append('\n');
			}
		}
		if (!mNumberedTypes.IsEmpty || !mNamedTypes.IsEmpty)
			mOut.Append('\n');
		for (let type in mNumberedTypes)
			WriteTypeDefinition(type);
		for (let type in mNamedTypes)
			WriteTypeDefinition(type);

		// Only comdats in use survive, in the order of their first use.
		let comdats = scope List<Comdat>();
		let used = scope HashSet<Comdat>();
		void Use(GlobalObject global)
		{
			if ((global.mComdat != null) && used.Add(global.mComdat))
				comdats.Add(global.mComdat);
		}
		for (let func in mModule.mFunctions)
			Use(func);
		for (let global in mModule.mGlobals)
			Use(global);
		for (let comdat in comdats)
		{
			mOut.Append("\n$");
			AppendName(comdat.mName, mOut);
			mOut.AppendF($" = comdat {comdat.mSelection}\n");
		}

		if (!mModule.mGlobals.IsEmpty)
			mOut.Append('\n');
		for (let global in mModule.mGlobals)
			WriteGlobal(global);
		if (!mModule.mAliases.IsEmpty)
			mOut.Append('\n');
		for (let alias in mModule.mAliases)
			WriteIndirect(alias);
		if (!mModule.mIFuncs.IsEmpty)
			mOut.Append('\n');
		for (let ifunc in mModule.mIFuncs)
			WriteIndirect(ifunc);
		for (let func in mModule.mFunctions)
		{
			mOut.Append('\n');
			WriteFunction(func);
		}
		if (!mGroups.IsEmpty)
			mOut.Append('\n');
		for (let group in mGroups)
		{
			mOut.AppendF($"attributes #{@group.Index} = {{ ");
			group.Print(mOut, true, mTypes);
			mOut.Append(" }\n");
		}
		if (!mModule.mNamedMetadata.IsEmpty)
			mOut.Append('\n');
		for (let named in mModule.mNamedMetadata)
		{
			mOut.Append('!');
			WriteMetadataName(named.mName);
			mOut.Append(" = !{");
			for (let node in named.mOperands)
			{
				if (@node.Index > 0)
					mOut.Append(", ");
				WriteMetadata(node);
			}
			mOut.Append("}\n");
		}
		if (!mNodes.IsEmpty)
			mOut.Append('\n');
		for (let node in mNodes)
		{
			mOut.AppendF($"!{@node.Index} = {node.mDistinct ? "distinct " : ""}");
			WriteNodeBody(node);
			mOut.Append('\n');
		}
	}

	void WriteTypeDefinition(IRType type)
	{
		WriteType(type);
		mOut.Append(" = type ");
		mTypes.PrintStructBody(type, mOut);
		mOut.Append('\n');
	}

	void WriteLinkage(GlobalValue global)
	{
		if (global.mLinkage != .External)
			mOut.Append(global.mLinkage.Name, " ");
		if (global.mDSOLocal && !global.ImpliesDSOLocal)
			mOut.Append("dso_local ");
		if (global.mVisibility != .Default)
			mOut.Append((global.mVisibility == .Hidden) ? "hidden " : "protected ");
		if (global.mDLLStorage != .Default)
			mOut.Append((global.mDLLStorage == .Import) ? "dllimport " : "dllexport ");
	}

	void WriteThreadLocal(GlobalValue global)
	{
		switch (global.mThreadLocal)
		{
		case .None:
		case .GeneralDynamic: mOut.Append("thread_local ");
		case .LocalDynamic: mOut.Append("thread_local(localdynamic) ");
		case .InitialExec: mOut.Append("thread_local(initialexec) ");
		case .LocalExec: mOut.Append("thread_local(localexec) ");
		}
	}

	static StringView UnnamedAddrName(UnnamedAddr unnamed) => (unnamed == .Global) ? "unnamed_addr" : "local_unnamed_addr";

	void WriteStringProperty(StringView prefix, String value)
	{
		if (value == null)
			return;
		mOut.Append(prefix);
		WriteQuoted(value);
	}

	void WriteComdat(GlobalObject global)
	{
		if (global.mComdat == null)
			return;
		mOut.Append((global is GlobalVariable) ? ", comdat" : " comdat");
		if (global.Name == global.mComdat.mName)
			return;
		mOut.Append("($");
		AppendName(global.mComdat.mName, mOut);
		mOut.Append(')');
	}

	void WriteGlobal(GlobalVariable global)
	{
		WriteOperand(global, false);
		mOut.Append(" = ");
		if (global.IsDeclaration && (global.mLinkage == .External))
			mOut.Append("external ");
		WriteLinkage(global);
		WriteThreadLocal(global);
		if (global.mUnnamedAddr != .None)
			mOut.Append(UnnamedAddrName(global.mUnnamedAddr), " ");
		if (global.mType.AddressSpace != 0)
			mOut.AppendF($"addrspace({global.mType.AddressSpace}) ");
		if (global.mExternallyInitialized)
			mOut.Append("externally_initialized ");
		mOut.Append(global.mIsConstant ? "constant " : "global ");
		WriteType(global.mValueType);
		if (!global.IsDeclaration)
		{
			mOut.Append(' ');
			WriteOperand(global.Initializer, false);
		}
		WriteStringProperty(", section ", global.mSection);
		WriteStringProperty(", partition ", global.mPartition);
		WriteStringProperty(", code_model ", global.mCodeModel);
		if (global.mNoSanitizeAddress)
			mOut.Append(", no_sanitize_address");
		if (global.mNoSanitizeHWAddress)
			mOut.Append(", no_sanitize_hwaddress");
		if (global.mSanitizeMemtag)
			mOut.Append(", sanitize_memtag");
		if (global.mSanitizeAddressDynInit)
			mOut.Append(", sanitize_address_dyninit");
		WriteComdat(global);
		if (global.mAlign != 0)
			mOut.AppendF($", align {global.mAlign}");
		WriteAttachments(global.mMetadata, ", ");
		if (global.mAttributes != null)
			mOut.AppendF($" #{mGroupSlots[global.mAttributes]}");
		mOut.Append('\n');
	}

	void WriteIndirect(GlobalIndirect global)
	{
		WriteOperand(global, false);
		mOut.Append(" = ");
		WriteLinkage(global);
		if (!global.mIsIFunc)
		{
			WriteThreadLocal(global);
			if (global.mUnnamedAddr != .None)
				mOut.Append(UnnamedAddrName(global.mUnnamedAddr), " ");
		}
		mOut.Append(global.mIsIFunc ? "ifunc " : "alias ");
		WriteType(global.mValueType);
		mOut.Append(", ");
		WriteOperand(global.Target, !(global.Target is ConstantExpr));
		WriteStringProperty(", partition ", global.mPartition);
		WriteAttachments(global.mMetadata, ", ");
		mOut.Append('\n');
	}

	void WriteAttributes(AttributeSet set)
	{
		if (set == null)
			return;
		mOut.Append(' ');
		set.Print(mOut, false, mTypes);
	}

	void WriteFunction(IRFunction func)
	{
		if (func.mAttributes.mFn != null)
		{
			bool isFirst = true;
			for (let attr in func.mAttributes.mFn.mAttrs)
			{
				if (attr.mKind == .String)
					continue;
				mOut.Append(isFirst ? "; Function Attrs: " : " ");
				isFirst = false;
				attr.Print(mOut, false, mTypes);
			}
			if (!isFirst)
				mOut.Append('\n');
		}
		if (func.IsIntrinsic && (func.mIntrinsic == null))
			mOut.Append("; Unknown intrinsic\n");
		AssignMetadataSlots(func);
		AssignLocalSlots(func);
		if (func.IsDeclaration)
		{
			mOut.Append("declare");
			WriteAttachments(func.mMetadata, " ");
			mOut.Append(' ');
		}
		else
			mOut.Append("define ");
		WriteLinkage(func);
		if (func.mCallingConv != CallingConv.cC)
		{
			CallingConv.Print(func.mCallingConv, mOut);
			mOut.Append(' ');
		}
		if (func.mAttributes.mRet != null)
		{
			func.mAttributes.mRet.Print(mOut, false, mTypes);
			mOut.Append(' ');
		}
		WriteType(func.ReturnType);
		mOut.Append(' ');
		WriteOperand(func, false);
		mOut.Append('(');
		for (let arg in func.mArgs)
		{
			if (@arg.Index > 0)
				mOut.Append(", ");
			WriteType(arg.mType);
			WriteAttributes(func.mAttributes.GetParam(arg.mIndex));
			if (!func.IsDeclaration)
			{
				mOut.Append(' ');
				WriteOperand(arg, false);
			}
		}
		if (func.mValueType.mVarArg)
			mOut.Append(func.mArgs.IsEmpty ? "..." : ", ...");
		mOut.Append(')');
		if (func.mUnnamedAddr != .None)
			mOut.Append(" ", UnnamedAddrName(func.mUnnamedAddr));
		if ((func.mType.AddressSpace != 0) || (mModule.mDataLayout.mProgramAddressSpace != 0))
			mOut.AppendF($" addrspace({func.mType.AddressSpace})");
		if (func.mAttributes.mFn != null)
			mOut.AppendF($" #{mGroupSlots[func.mAttributes.mFn]}");
		WriteStringProperty(" section ", func.mSection);
		WriteStringProperty(" partition ", func.mPartition);
		WriteComdat(func);
		if (func.mAlign != 0)
			mOut.AppendF($" align {func.mAlign}");
		if (func.mGC != null)
			mOut.AppendF($" gc \"{func.mGC}\"");
		if (func.PrefixData != null)
		{
			mOut.Append(" prefix ");
			WriteOperand(func.PrefixData, true);
		}
		if (func.PrologueData != null)
		{
			mOut.Append(" prologue ");
			WriteOperand(func.PrologueData, true);
		}
		if (func.Personality != null)
		{
			mOut.Append(" personality ");
			WriteOperand(func.Personality, true);
		}
		if (func.IsDeclaration)
		{
			mOut.Append('\n');
			return;
		}
		WriteAttachments(func.mMetadata, " ");
		mOut.Append(" {");
		for (let block in func.Blocks)
			WriteBlock(block);
		mOut.Append("}\n");
	}

	void WriteBlock(BasicBlock block)
	{
		let lineStart = mOut.Length + 1;
		if (block.HasName)
		{
			mOut.Append('\n');
			AppendName(block.mName, mOut);
			mOut.Append(':');
		}
		else if (!block.IsEntry)
			mOut.AppendF($"\n{mLocalSlots[block]}:");
		if (!block.IsEntry)
		{
			mOut.Append(' ', Math.Max(50 - (mOut.Length - lineStart), 1));
			let preds = scope List<BasicBlock>();
			block.GetPredecessors(preds);
			mOut.Append(preds.IsEmpty ? "; No predecessors!" : "; preds = ");
			for (let pred in preds)
			{
				if (@pred.Index > 0)
					mOut.Append(", ");
				WriteOperand(pred, false);
			}
		}
		mOut.Append('\n');
		mNotes?.OnBlock(block, mOut);
		for (let inst in block.Instructions)
		{
			if (inst.mDbgRecords != null)
			{
				for (let record in inst.mDbgRecords)
				{
					mOut.AppendF($"    #dbg_{record.mKind}(");
					for (let arg in record.mArgs)
					{
						if (@arg.Index > 0)
							mOut.Append(", ");
						WriteMetadata(arg);
					}
					mOut.Append(")\n");
				}
			}
			mNotes?.OnInstruction(inst, mOut);
			WriteInstruction(inst);
			if (let call = inst as CallBase)
			{
				if (call.CalledFunction?.mIntrinsic?.mName == "llvm.experimental.gc.relocate")
					WriteRelocatedPointers(call);
			}
			mOut.Append('\n');
		}
	}

	// Instructions

	void WriteAtomicity(MemoryInst inst)
	{
		if (inst.mSyncScope != null)
		{
			mOut.Append(" syncscope(");
			WriteQuoted(inst.mSyncScope);
			mOut.Append(')');
		}
		mOut.Append(" ", inst.mOrdering.Name);
		if (inst.mOpcode == .AtomicCmpXchg)
			mOut.Append(" ", inst.mFailureOrdering.Name);
	}

	void WriteOperands(Instruction inst, int begin, int end, bool withType)
	{
		for (int i = begin; i < end; i++)
		{
			if (i > begin)
				mOut.Append(", ");
			WriteOperand(inst.GetOperand(i), withType);
		}
	}

	void WriteIndices(ValueIndexInst inst)
	{
		for (let index in inst.mIndices)
			mOut.AppendF($", {index}");
	}

	void WriteCall(CallBase call)
	{
		let attributes = call.mAttributes;
		if (call.mCallingConv != CallingConv.cC)
		{
			mOut.Append(' ');
			CallingConv.Print(call.mCallingConv, mOut);
		}
		WriteAttributes(attributes.mRet);
		let space = call.Callee.mType.AddressSpace;
		if ((call.mOpcode != .CallBr) && ((space != 0) || (mModule == null) || (mModule.mDataLayout.mProgramAddressSpace != 0)))
			mOut.AppendF($" addrspace({space})");
		mOut.Append(' ');
		WriteType(call.mFunctionType.mVarArg ? call.mFunctionType : call.mFunctionType.ReturnType);
		mOut.Append(' ');
		WriteOperand(call.Callee, false);
		mOut.Append('(');
		for (int i < call.mNumArgs)
		{
			if (i > 0)
				mOut.Append(", ");
			let arg = call.GetOperand(i);
			WriteType(arg.mType);
			WriteAttributes(attributes.GetParam(i));
			mOut.Append(' ');
			WriteOperand(arg, false);
		}
		if ((call.mTailKind == .MustTail) && (call.Func != null) && call.Func.mValueType.mVarArg)
			mOut.Append((call.mNumArgs > 0) ? ", ..." : "...");
		mOut.Append(')');
		if (attributes.mFn != null)
		{
			AddGroup(attributes.mFn);
			mOut.AppendF($" #{mGroupSlots[attributes.mFn]}");
		}
		if (call.mBundles != null)
		{
			mOut.Append(" [ ");
			for (let bundle in call.mBundles)
			{
				if (@bundle.Index > 0)
					mOut.Append(", ");
				WriteQuoted(bundle.mTag);
				mOut.Append('(');
				WriteOperands(call, bundle.mBegin, bundle.mBegin + bundle.mCount, true);
				mOut.Append(')');
			}
			mOut.Append(" ]");
		}
		if (call.mOpcode == .Call)
			return;
		int dest = call.NumOperands - 1 - call.NumSuccessors;
		mOut.Append("\n          to ");
		WriteOperand(call.GetOperand(dest), true);
		if (call.mOpcode == .Invoke)
		{
			mOut.Append(" unwind ");
			WriteOperand(call.GetOperand(dest + 1), true);
		}
		else
		{
			mOut.Append(" [");
			WriteOperands(call, dest + 1, call.NumOperands - 1, true);
			mOut.Append(']');
		}
	}

	/// The base and derived pointer behind a call of llvm.experimental.gc.relocate, as a comment.
	void WriteRelocatedPointers(CallBase relocate)
	{
		let token = relocate.GetOperand(0);
		var statepoint = token as CallBase;
		if (let landingPad = token as LandingPadInst)
			statepoint = landingPad.mParent.SinglePredecessor?.Terminator as CallBase;
		mOut.Append(" ; (");
		for (int i = 1; i < 3; i++)
		{
			if (i > 1)
				mOut.Append(", ");
			let index = relocate.GetOperand(i) as ConstantInt;
			if ((statepoint == null) || (index == null))
			{
				mOut.Append("undef");
				continue;
			}
			int first = 0;
			int count = statepoint.mNumArgs;
			if (statepoint.mBundles != null)
			{
				for (let bundle in statepoint.mBundles)
				{
					if (bundle.mTag == "gc-live")
					{
						first = bundle.mBegin;
						count = bundle.mCount;
					}
				}
			}
			let offset = (int)index.ZExtValue;
			if (offset < count)
				WriteOperand(statepoint.GetOperand(first + offset), false);
			else
				mOut.Append("undef");
		}
		mOut.Append(')');
	}

	public void WriteInstruction(Instruction inst)
	{
		mOut.Append("  ");
		if (inst.HasName || !inst.mType.IsVoid)
		{
			WriteOperand(inst, false);
			mOut.Append(" = ");
		}
		let memory = inst as MemoryInst;
		if (inst.mOpcode == .Call)
		{
			switch (((CallBase)inst).mTailKind)
			{
			case .None:
			case .Tail: mOut.Append("tail ");
			case .MustTail: mOut.Append("musttail ");
			case .NoTail: mOut.Append("notail ");
			}
		}
		mOut.Append(inst.mOpcode.Name);
		if (((inst.mOpcode == .Load) || (inst.mOpcode == .Store)) && memory.IsAtomic)
			mOut.Append(" atomic");
		if ((memory != null) && memory.mWeak)
			mOut.Append(" weak");
		if (inst.IsVolatile)
			mOut.Append(" volatile");
		WriteFlags(inst.mOpcode, inst.mFlags, inst.IsFPMathOperator);
		if (let compare = inst as CmpInst)
			mOut.Append(" ", compare.mPredicate.Name);
		if (inst.mOpcode == .AtomicRMW)
			mOut.Append(" ", memory.mOperation.Name);

		let count = inst.NumOperands;
		switch (inst.mOpcode)
		{
		case .Switch:
			mOut.Append(' ');
			WriteOperands(inst, 0, 2, true);
			mOut.Append(" [");
			for (int i = 2; i < count; i += 2)
			{
				mOut.Append("\n    ");
				WriteOperands(inst, i, i + 2, true);
			}
			mOut.Append("\n  ]");
		case .IndirectBr:
			mOut.Append(' ');
			WriteOperand(inst.GetOperand(0), true);
			mOut.Append(", [");
			WriteOperands(inst, 1, count, true);
			mOut.Append(']');
		case .PHI:
			let phi = (PHINode)inst;
			mOut.Append(' ');
			WriteType(inst.mType);
			mOut.Append(' ');
			for (int i < phi.NumIncoming)
			{
				mOut.Append((i > 0) ? ", [ " : "[ ");
				WriteOperand(phi.GetIncomingValue(i), false);
				mOut.Append(", ");
				WriteOperand(phi.GetIncomingBlock(i), false);
				mOut.Append(" ]");
			}
		case .ExtractValue, .InsertValue:
			mOut.Append(' ');
			WriteOperands(inst, 0, count, true);
			WriteIndices((ValueIndexInst)inst);
		case .LandingPad:
			mOut.Append(' ');
			WriteType(inst.mType);
			if (((LandingPadInst)inst).mCleanup)
				mOut.Append("\n          cleanup");
			for (int i < count)
			{
				let clause = inst.GetOperand(i);
				mOut.Append(clause.mType.IsArray ? "\n          filter " : "\n          catch ");
				WriteOperand(clause, true);
			}
		case .CatchSwitch:
			let pad = (CatchSwitchInst)inst;
			mOut.Append(" within ");
			WriteOperand(inst.GetOperand(0), false);
			mOut.Append(" [");
			WriteOperands(inst, 1, 1 + pad.NumHandlers, true);
			mOut.Append("] unwind ");
			if (pad.mHasUnwindDest)
				WriteOperand(inst.GetOperand(count - 1), true);
			else
				mOut.Append("to caller");
		case .CleanupPad, .CatchPad:
			mOut.Append(" within ");
			WriteOperand(inst.GetOperand(0), false);
			mOut.Append(" [");
			WriteOperands(inst, 1, count, true);
			mOut.Append(']');
		case .CatchRet:
			mOut.Append(" from ");
			WriteOperand(inst.GetOperand(0), false);
			mOut.Append(" to ");
			WriteOperand(inst.GetOperand(1), true);
		case .CleanupRet:
			mOut.Append(" from ");
			WriteOperand(inst.GetOperand(0), false);
			mOut.Append(" unwind ");
			if (count > 1)
				WriteOperand(inst.GetOperand(1), true);
			else
				mOut.Append("to caller");
		case .Call, .Invoke, .CallBr:
			WriteCall((CallBase)inst);
		case .Alloca:
			let alloca = (AllocaInst)inst;
			mOut.Append(' ');
			if (alloca.mInAlloca)
				mOut.Append("inalloca ");
			if (alloca.mSwiftError)
				mOut.Append("swifterror ");
			WriteType(alloca.mAllocatedType);
			if (alloca.IsArrayAllocation || !inst.GetOperand(0).mType.IsIntegerOf(32))
			{
				mOut.Append(", ");
				WriteOperand(inst.GetOperand(0), true);
			}
			if (alloca.mAlign != 0)
				mOut.AppendF($", align {alloca.mAlign}");
			if (inst.mType.AddressSpace != 0)
				mOut.AppendF($", addrspace({inst.mType.AddressSpace})");
		case .VAArg:
			mOut.Append(' ');
			WriteOperand(inst.GetOperand(0), true);
			mOut.Append(", ");
			WriteType(inst.mType);
		case .Ret when count == 0:
			mOut.Append(" void");
		case .Unreachable, .Fence:
		default:
			if (inst.mOpcode.IsCast)
			{
				mOut.Append(' ');
				WriteOperand(inst.GetOperand(0), true);
				mOut.Append(" to ");
				WriteType(inst.mType);
				break;
			}
			if (let gep = inst as GetElementPtrInst)
			{
				mOut.Append(' ');
				WriteType(gep.mSourceType);
				mOut.Append(',');
			}
			else if (inst.mOpcode == .Load)
			{
				mOut.Append(' ');
				WriteType(inst.mType);
				mOut.Append(',');
			}
			bool allTypes = (inst.mOpcode == .Select) || (inst.mOpcode == .Store) || (inst.mOpcode == .ShuffleVector) || (inst.mOpcode == .Ret) ||
				(inst.mOpcode == .AtomicCmpXchg) || (inst.mOpcode == .AtomicRMW);
			for (int i = 1; i < count; i++)
				allTypes |= inst.GetOperand(i).mType != inst.GetOperand(0).mType;
			mOut.Append(' ');
			if (!allTypes)
			{
				WriteType(inst.GetOperand(0).mType);
				mOut.Append(' ');
			}
			WriteOperands(inst, 0, count, allTypes);
		}

		if (memory != null)
		{
			if (memory.IsAtomic)
				WriteAtomicity(memory);
			if (memory.mAlign != 0)
				mOut.AppendF($", align {memory.mAlign}");
		}
		else if (let shuffle = inst as ShuffleVectorInst)
			WriteShuffleMask(inst.mType, shuffle.mMask);
		WriteAttachments(inst.mMetadata, ", ");
	}
}
