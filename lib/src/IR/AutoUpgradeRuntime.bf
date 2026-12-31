// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/IR/AutoUpgrade.cpp: annotations of NVVM, the runtime for reference counting, and what only bitcode has in an old form
using System;
using System.Collections;

namespace BeefLLVM.IR;

extension AutoUpgrade
{
	/// llvm::CallingConv::PTX_Kernel
	const uint32 cKernelCallingConv = 71;

	NamedMDNode GetNamedMetadata(StringView name)
	{
		for (let named in mModule.mNamedMetadata)
		{
			if (named.mName == name)
				return named;
		}
		return null;
	}

	static ConstantInt GetConstant(Metadata metadata) => (metadata as ValueAsMetadata)?.Value as ConstantInt;

	/// Changes one element of an attribute "x,y,z", in which missing elements are 1.
	static void SetDimension(IRFunction func, StringView attribute, char8 dimension, uint64 value)
	{
		let parts = scope List<String>();
		let old = func.GetFnAttribute(attribute);
		if (old != null)
		{
			for (var part in old.mString.Split(','))
			{
				part.Trim();
				if (parts.Count < 3)
					parts.Add(scope:: .(part));
			}
		}
		let index = dimension - 'x';
		while (parts.Count <= index)
			parts.Add(scope:: .("1"));
		parts[index].Clear();
		value.ToString(parts[index]);
		let text = scope String();
		for (let part in parts)
		{
			if (!text.IsEmpty)
				text.Append(',');
			text.Append(part);
		}
		func.AddFnAttr(attribute, text);
	}

	/// Makes an attribute or a calling convention of an annotation. False if it is to stay.
	bool UpgradeAnnotation(GlobalValue global, StringView key, Metadata value)
	{
		if (!IsOneOf(key, "kernel align maxclusterrank cluster_max_blocks minctasm maxnreg maxntidx maxntidy maxntidz reqntidx reqntidy reqntidz cluster_dim_x cluster_dim_y cluster_dim_z grid_constant"))
			return false;
		let func = global as IRFunction;
		let constant = GetConstant(value);
		let indices = value as MDNode;
		if ((func == null) || ((key == "grid_constant") ? (indices == null) : (constant == null)))
		{
			if (mError.IsEmpty)
				mError.AppendF($"invalid nvvm annotation '{key}'");
			return true;
		}
		if (key == "grid_constant")
		{
			for (let operand in indices.mOperands)
			{
				let index = GetConstant(operand);
				if ((index == null) || (index.ZExtValue == 0) || (index.ZExtValue > (.)func.mArgs.Count))
				{
					mError.Set("invalid nvvm annotation 'grid_constant'");
					return true;
				}
				// The first argument has the number 1.
				let argument = (int)index.ZExtValue - 1;
				let builder = scope AttrBuilder();
				builder.AddAll(func.mAttributes.GetParam(argument));
				builder.Add(new IRAttribute("nvvm.grid_constant", ""));
				func.mAttributes.SetParam(argument, builder.Build(mContext));
			}
			return true;
		}
		let number = constant.ZExtValue;
		switch (key)
		{
		case "kernel":
			if (number != 0)
				func.mCallingConv = cKernelCallingConv;
		case "align":
			// Bits from 16 on have the index, in which 0 stands for the result.
			let align = number & 0xFFFF;
			let index = (int)(number >> 16);
			if ((align == 0) || ((align & (align - 1)) != 0) || (index > func.mArgs.Count))
				mError.Set("invalid nvvm annotation 'align'");
			else if (index == 0)
				func.AddRetAttr(.StackAlignment, align);
			else
				func.AddParamAttr(index - 1, .StackAlignment, align);
		case "maxclusterrank", "cluster_max_blocks": func.AddFnAttr("nvvm.maxclusterrank", number.ToString(.. scope .()));
		case "minctasm", "maxnreg": func.AddFnAttr(scope $"nvvm.{key}", number.ToString(.. scope .()));
		default:
			let attribute = key.StartsWith("max") ? "nvvm.maxntid" : key.StartsWith("req") ? "nvvm.reqntid" : "nvvm.cluster_dim";
			SetDimension(func, attribute, key[key.Length - 1], number);
		}
		return true;
	}

	public void UpgradeNVVMAnnotations()
	{
		let named = GetNamedMetadata("nvvm.annotations");
		if (named == null)
			return;
		let kept = scope List<MDNode>();
		let seen = scope HashSet<MDNode>();
		for (let node in named.mOperands)
		{
			if (!seen.Add(node) || (node.mOperands.Count == 0))
				continue;
			let global = (node.mOperands[0] as ValueAsMetadata)?.Value as GlobalValue;
			if (global == null)
				continue;
			// Pairs of a name and a value follow.
			let operands = scope List<Metadata>();
			operands.Add(node.mOperands[0]);
			for (int i = 1; i + 1 < node.mOperands.Count; i += 2)
			{
				if (UpgradeAnnotation(global, GetText(node.mOperands[i]), node.mOperands[i + 1]))
					continue;
				operands.Add(node.mOperands[i]);
				operands.Add(node.mOperands[i + 1]);
			}
			if (operands.Count > 1)
				kept.Add(mContext.GetTuple(params operands));
		}
		named.mOperands.Clear();
		named.mOperands.AddRange(kept);
	}

	// Automatic reference counting

	/// Names of functions that are intrinsics with the prefix "llvm." now.
	const String cRuntimeFunctions = "objc_autorelease objc_autoreleasePoolPop objc_autoreleasePoolPush objc_autoreleaseReturnValue objc_copyWeak objc_destroyWeak objc_initWeak objc_loadWeak objc_loadWeakRetained objc_moveWeak objc_release objc_retain objc_retainAutorelease objc_retainAutoreleaseReturnValue objc_retainAutoreleasedReturnValue objc_retainBlock objc_storeStrong objc_storeWeak objc_unsafeClaimAutoreleasedReturnValue objc_retainedObject objc_unretainedObject objc_unretainedPointer objc_retain_autorelease objc_sync_enter objc_sync_exit objc_arc_annotation_topdown_bbstart objc_arc_annotation_topdown_bbend objc_arc_annotation_bottomup_bbstart objc_arc_annotation_bottomup_bbend";

	/// Calls the intrinsic instead of the function wherever the types are compatible.
	void ReplaceRuntimeFunction(StringView oldName, StringView intrinsicName)
	{
		let func = mModule.GetNamed(oldName) as IRFunction;
		if (func == null)
			return;
		let intrinsic = Intrinsic.Lookup(intrinsicName);
		if (intrinsic == null)
		{
			Unsupported(scope $"upgrading '{oldName}'");
			return;
		}
		let replacement = intrinsic.Declare(mModule);
		let type = replacement.mValueType;
		let calls = scope List<CallBase>();
		for (let use in func.Uses)
		{
			let call = use.mUser as CallBase;
			if ((call != null) && (call.mOpcode == .Call) && (call.Callee == func) && (call.mFunctionType == func.mValueType) && !calls.Contains(call))
				calls.Add(call);
		}
		Calls: for (let call in calls)
		{
			if ((type.ReturnType != call.mType) && !ConstantFold.CastIsValid(.BitCast, call.mType, type.ReturnType))
				continue;
			for (int i < Math.Min(call.mNumArgs, type.NumParams))
			{
				if (!ConstantFold.CastIsValid(.BitCast, call.GetOperand(i).mType, type.GetParam(i)))
					continue Calls;
			}
			let builder = scope FoldingBuilder(call);
			let args = scope List<Value>();
			for (int i < call.mNumArgs)
				args.Add((i < type.NumParams) ? builder.CreateBitCast(call.GetOperand(i), type.GetParam(i)) : call.GetOperand(i));
			let result = builder.CreateCall(replacement, args);
			result.mTailKind = call.mTailKind;
			result.TakeName(call);
			ReplaceCall(call, builder.CreateBitCast(result, call.mType), false);
		}
		if (!func.HasUses)
			mModule.Erase(func);
	}

	/// The marker for the runtime was a named metadata node, and is a module flag now. Returns whether there was an old one.
	bool UpgradeRetainReleaseMarker()
	{
		let key = "clang.arc.retainAutoreleasedReturnValueMarker";
		let named = GetNamedMetadata(key);
		if ((named == null) || named.mOperands.IsEmpty || (named.mOperands[0].mOperands.Count == 0))
			return false;
		var marker = named.mOperands[0].mOperands[0] as MDString;
		if (marker == null)
			return false;
		let text = scope String(marker.mString);
		if (text.IndexOf('#') == text.LastIndexOf('#'))
			marker = mContext.GetMDString(text..Replace('#', ';'));
		var flags = ModuleFlags;
		if (flags == null)
		{
			flags = new NamedMDNode() { mName = new .("llvm.module.flags") };
			mModule.mNamedMetadata.Add(flags);
		}
		AddFlag(flags, .Error, key, marker);
		mModule.mNamedMetadata.Remove(named);
		delete named;
		return true;
	}

	public void UpgradeARCRuntime()
	{
		ReplaceRuntimeFunction("clang.arc.use", "llvm.objc.clang.arc.use");
		// Without an old marker, the module has the intrinsics already, or none of this.
		if (!UpgradeRetainReleaseMarker())
			return;
		for (let name in cRuntimeFunctions.Split(' '))
		{
			// The intrinsics have dots instead of the underscores between words.
			let intrinsic = scope String("llvm.")..Append(name)..Replace('_', '.');
			ReplaceRuntimeFunction(name, intrinsic);
		}
	}

	/// Changes the comment character of the marker in inline assembly.
	public static void UpgradeInlineAsm(String text)
	{
		if (!text.StartsWith("mov\tfp") || !text.Contains("objc_retainAutoreleaseReturnValue"))
			return;
		let position = text.IndexOf("# marker");
		if (position >= 0)
			text[position] = ';';
	}

	// Attachments and attributes

	static bool IsOldLoopArgument(Metadata metadata)
	{
		let node = metadata as MDNode;
		return (node != null) && (node.mKind == null) && (node.mOperands.Count > 0) && GetText(node.mOperands[0]).StartsWith("llvm.vectorizer.");
	}

	/// Renames the properties of a loop that start with "llvm.vectorizer.".
	public MDNode UpgradeLoop(MDNode loop)
	{
		if ((loop == null) || (loop.mKind != null))
			return loop;
		bool isOld = false;
		let operands = scope List<Metadata>();
		for (let operand in loop.mOperands)
		{
			if (!IsOldLoopArgument(operand))
			{
				operands.Add(operand);
				continue;
			}
			isOld = true;
			let node = (MDNode)operand;
			let property = scope List<Metadata>();
			let tag = GetText(node.mOperands[0]);
			property.Add(mContext.GetMDString((tag == "llvm.vectorizer.unroll") ? "llvm.loop.interleave.count" :
				scope:: $"llvm.loop.vectorize.{tag.Substring("llvm.vectorizer.".Length)}"));
			for (int i = 1; i < node.mOperands.Count; i++)
				property.Add(node.mOperands[i]);
			operands.Add(mContext.GetTuple(params property));
		}
		return isOld ? mContext.GetTuple(params operands) : loop;
	}

	/// Turns the attribute amdgpu-unsafe-fp-atomics into metadata of the instructions.
	public void UpgradeUnsafeAtomics(IRFunction func)
	{
		let attribute = func.GetFnAttribute("amdgpu-unsafe-fp-atomics");
		if ((attribute == null) || func.IsDeclaration)
			return;
		if (attribute.mString == "true")
		{
			for (let block in func.Blocks)
			{
				for (let inst in block.Instructions)
				{
					let access = inst as MemoryInst;
					if ((access == null) || (access.mOpcode != .AtomicRMW) || !access.mOperation.IsFloat)
						continue;
					for (let kind in StringView[?]("amdgpu.no.fine.grained.host.memory", "amdgpu.no.remote.memory.access", "amdgpu.ignore.denormal.mode"))
						inst.SetMetadata(mContext.GetMDKind(kind), mContext.GetTuple());
				}
			}
		}
		let builder = scope AttrBuilder();
		builder.AddAll(func.mAttributes.mFn);
		builder.Remove("amdgpu-unsafe-fp-atomics");
		func.mAttributes.mFn = builder.Build(mContext);
	}

	/// Whether the cast changes the address space, which takes two casts now, or an addrspacecast.
	public static bool IsOldBitCast(Opcode opcode, IRType from, IRType to) =>
		(opcode == .BitCast) && from.IsPtrOrPtrVector && to.IsPtrOrPtrVector && (from.ScalarType.AddressSpace != to.ScalarType.AddressSpace);

	[Test]
	static void TestInlineAsm()
	{
		let text = scope String("mov\tfp, fp\t\t# marker for objc_retainAutoreleaseReturnValue");
		UpgradeInlineAsm(text);
		Test.Assert(text == "mov\tfp, fp\t\t; marker for objc_retainAutoreleaseReturnValue");
		text.Set("nop # marker for objc_retainAutoreleaseReturnValue");
		UpgradeInlineAsm(text);
		Test.Assert(text.StartsWith("nop #"));
	}
}
