// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/Transforms/Utils/InlineFunction.cpp
using System;
using System.Collections;
using BeefLLVM.ADT;
using BeefLLVM.Analysis;
using BeefLLVM.IR;

namespace BeefLLVM.Transforms.Utils;

/// What the inliner gets and what it finds out.
class InlineFunctionInfo
{
	/// Null if there is none to keep up to date.
	public AssumptionCache mAssumptions;
	public List<AllocaInst> mStaticAllocas = new .() ~ delete _;
	/// Calls that came with the inlined code, except those of intrinsics.
	public List<CallBase> mInlinedCalls = new .() ~ delete _;
	public Value mConvergenceToken;
	/// Null if the profile has no summary.
	public ProfileSummaryInfo mSummary;
	/// Both null, or the frequencies of blocks to keep up to date.
	public BlockFrequencyInfo mCallerFrequencies, mCalleeFrequencies;
	public bool mUpdateProfile = true;
	/// Null stands for the default ones.
	public MemProfOptions mMemProf;
}

/// Replaces a call by the body of the called function.
class InlineFunction
{
	const int cMaxThrowScan = 4;

	CallBase mCall;
	IRFunction mCaller, mCallee;
	Context mContext;
	DataLayout mLayout;
	InlineFunctionInfo mInfo;
	AAResults mAliases;
	BasicBlock mFirst;
	TrackingValueMap mMap = new .() ~ delete _;
	ClonedCodeInfo mCode = new .() ~ delete _;
	List<Instruction> mReturns = new .() ~ delete _;
	bool mHasDeoptimize;

	/// Returns why the call cannot be inlined, or null when it was. The aliases are those of the called function.
	public static StringView? Run(CallBase call, InlineFunctionInfo info, bool mergeAttributes = false, AAResults aliases = null, bool insertLifetime = true)
	{
		let reason = GetObstacle(call, info);
		if (reason.HasValue)
			return reason;
		let inliner = scope Self();
		inliner.mCall = call;
		inliner.mCaller = call.Func;
		inliner.mCallee = call.CalledFunction;
		inliner.mContext = call.Context;
		inliner.mLayout = call.Module.mDataLayout;
		inliner.mInfo = info;
		inliner.mAliases = aliases;
		inliner.Inline(mergeAttributes, insertLifetime);
		return null;
	}

	static void Unsupported(StringView what, IRFunction callee)
	{
		Runtime.FatalError(scope $"inlining '{callee.Name}' {what} is not supported yet");
	}

	public static StringView? GetObstacle(CallBase call, InlineFunctionInfo info)
	{
		if (call.mOpcode == .CallBr)
			return "We don't inline callbr yet.";
		info.mStaticAllocas.Clear();
		info.mInlinedCalls.Clear();
		info.mConvergenceToken = null;
		let callee = call.CalledFunction, caller = call.Func;
		if ((callee == null) || callee.IsDeclaration)
			return "external or indirect";
		for (int i < call.NumOperandBundles)
		{
			let bundle = call.GetOperandBundleAt(i);
			switch (bundle.mTag)
			{
			case "deopt", "funclet", "clang.arc.attachedcall", "kcfi":
			case "convergencectrl": info.mConvergenceToken = call.GetBundleInput(bundle, 0);
			default: return "unsupported operand bundle";
			}
		}
		if (call.HasFnAttr(.Convergent) && (info.mConvergenceToken == null) && (GetConvergenceEntry(callee.mFirst) != null))
			return "convergent call needs convergencectrl operand";
		if ((callee.mGC != null) && (caller.mGC != null) && (callee.mGC != caller.mGC))
			return "incompatible GC";
		let calleePersonality = callee.Personality?.StripPointerCasts(), callerPersonality = caller.Personality?.StripPointerCasts();
		if ((calleePersonality != null) && (callerPersonality != null) && (calleePersonality != callerPersonality))
			return "incompatible personality";
		return GetFuncletObstacle(call, callee, caller);
	}

	static CallBase GetConvergenceEntry(BasicBlock block)
	{
		for (let inst in block.Instructions)
		{
			let call = inst as CallBase;
			if ((call != null) && (call.IntrinsicID == .ExperimentalConvergenceEntry))
				return call;
		}
		return null;
	}

	void CheckSupported()
	{
		for (let block in mCallee.Blocks)
		{
			for (let inst in block.Instructions)
			{
			}
		}
	}

	void Inline(bool mergeAttributes, bool insertLifetime)
	{
		CheckSupported();
		let sitePad = GetCallSitePad(mCall);
		bool unwindsLocally = false;
		if ((sitePad != null) && (mCall.mOpcode == .Call))
		{
			let dest = scope UnwindDests().Get(sitePad);
			unwindsLocally = (dest != null) && !(dest is ConstantTokenNone);
		}
		if ((mCallee.mGC != null) && (mCaller.mGC == null))
			mCaller.mGC = new .(mCallee.mGC);
		if ((mCallee.Personality != null) && (mCaller.Personality == null))
			mCaller.Personality = (Constant)mCallee.Personality.StripPointerCasts();

		let last = mCaller.mLast;
		let copies = scope List<(AllocaInst dst, Value src, uint64 srcAlign, IRType type)>();
		for (let argument in mCallee.mArgs)
		{
			let i = argument.mIndex;
			var actual = mCall.GetOperand(i);
			if (mCall.ParamHasAttr(i, .ByVal))
			{
				let type = (mCall.mAttributes.GetParam(i)?.Get(.ByVal) ?? mCallee.mAttributes.GetParam(i).Get(.ByVal)).mType;
				let alloca = CopyByVal(type, actual, mCallee.mAttributes.GetParam(i)?.Get(.Alignment)?.mInt ?? 0);
				if (alloca != null)
				{
					copies.Add((alloca, actual, mCall.mAttributes.GetParam(i)?.Get(.Alignment)?.mInt ?? 0, type));
					actual = alloca;
				}
			}
			mMap.Set(argument, actual);
		}

		// Scopes are collected first: the caller's calls to a recursive function would add to them.
		let scopes = scope ScopeCloner(mCallee);
		CloneFunction.CloneAndPruneInto(mCaller, mCallee, mMap, mReturns, ".i", mCode);
		mFirst = last.mNext;
		if (mCall.GetOperandBundle("clang.arc.attachedcall").HasValue)
			InlineAttachedCall();
		if (mInfo.mUpdateProfile)
			UpdateProfile();

		for (let copy in copies)
		{
			let builder = scope FoldingBuilder(mContext) { mNoFolding = true };
			builder.SetInsertPoint(mFirst, mFirst.mFirst, true);
			let call = builder.CreateMemCpy(copy.dst, copy.dst.mAlign, copy.src, copy.srcAlign, builder.GetInt64(mLayout.StoreSize(copy.type)));
			if ((call.DebugLoc == null) && (mCaller.Subprogram != null) && (mCallee.Subprogram != null))
				call.DebugLoc = DebugInfo.GetLocation(mContext, 0, 0, mCallee.Subprogram, null);
		}
		MergeDeoptBundles();
		FixLineNumbers();
		if (DebugInfo.IsAssignmentTrackingEnabled(mCaller.mModule))
		{
			// Interpret inlined stores to caller-local variables as assignments.
			AssignmentTracking.TrackEscaped(mCall, mFirst, mLayout);
			// Update DIAssignID metadata attachments and uses so that they are unique to this inlined instance.
			RenewAssignIDs();
		}
		scopes.Remap(mFirst);
		AddAliasScopes();
		AddReturnAttributes();
		AddParamAttributes();
		UpdateMemProf();
		if (mCallee.mMetadata != null)
		{
			for (let attachment in mCallee.mMetadata)
			{
				if (attachment.mKind == (.)MDKind.ImplicitRef)
					mCaller.AddMetadata(attachment.mKind, attachment.mNode);
			}
		}
		PropagateCallMetadata();
		if (mInfo.mAssumptions != null)
		{
			for (var block = mFirst; block != null; block = block.mNext)
			{
				for (let inst in block.Instructions)
				{
					if ((inst as CallBase)?.IntrinsicID == .Assume)
						mInfo.mAssumptions.Register((CallBase)inst);
				}
			}
		}
		if (mInfo.mConvergenceToken != null)
		{
			if (let entry = GetConvergenceEntry(mFirst))
			{
				entry.ReplaceAllUsesWith(mInfo.mConvergenceToken);
				entry.EraseFromParent();
			}
		}

		HoistAllocas();
		let hasMustTail = AdaptCalls();
		if (insertLifetime || mCaller.IsPresplitCoroutine)
			AddLifetimeMarkers(hasMustTail);
		if (mCode.mContainsDynamicAllocas)
			SaveStack(hasMustTail);
		if (mCall.mOpcode == .Invoke)
		{
			if (mCall.UnwindDest.FirstNonPhi is LandingPadInst)
				RedirectUnwinding();
			else
				RedirectFunclets();
		}
		if (sitePad != null)
			EnterFunclet(sitePad, unwindsLocally);
		if (mHasDeoptimize)
			AdaptDeoptimize();
		if (hasMustTail)
			mReturns.RemoveAll(scope (ret) => ret.mParent.TerminatingMustTailCall != null);
		if (mCode.mContainsCalls)
		{
			for (var block = mFirst; block != null; block = block.mNext)
			{
				for (let inst in block.Instructions)
				{
					let call = inst as CallBase;
					if ((call != null) && !(call.CalledFunction?.IsIntrinsic ?? false))
						mInfo.mInlinedCalls.Add(call);
				}
			}
		}
		let callee = mCallee, caller = mCaller;
		if ((mReturns.Count == 1) && (mFirst.mNext == null))
			SpliceSingleBlock();
		else
			ConnectBlocks(hasMustTail);
		if (mergeAttributes)
			InlineAttributes.Merge(caller, callee);
	}

	void UpdateProfile()
	{
		if ((mInfo.mCallerFrequencies != null) && (mInfo.mCalleeFrequencies != null))
			InlineProfile.UpdateFrequencies(mCall.mParent, mMap, mCallee, mInfo.mCallerFrequencies, mInfo.mCalleeFrequencies);
		let entry = mCallee.EntryCount;
		if ((entry == null) || entry.mValue.IsZero)
			return;
		let count = InlineProfile.GetCallCount(mInfo.mSummary, mCall, mInfo.mCallerFrequencies) ?? 0;
		InlineProfile.UpdateCallee(mCallee, -(int64)Math.Min(count, entry.mValue.ZExtValue), mMap);
	}

	/// The deoptimization in front of a return, or null.
	static CallBase GetDeoptimize(Instruction ret)
	{
		let call = ret.mPrev as CallBase;
		return (call?.IntrinsicID == .ExperimentalDeoptimize) ? call : null;
	}

	/// Such a call returns for the caller, so it has to have its type.
	void AdaptDeoptimize()
	{
		if (mCaller.ReturnType != mCall.mType)
		{
			let func = Intrinsic.Get(.ExperimentalDeoptimize).Declare(mCaller.mModule, mCaller.ReturnType);
			for (let ret in mReturns)
			{
				let old = GetDeoptimize(ret);
				if (old == null)
					continue;
				let block = ret.mParent;
				func.mCallingConv = old.CalledFunction.mCallingConv;
				ret.EraseFromParent();
				let args = scope:: List<Value>();
				for (int i < old.mNumArgs)
					args.Add(old.GetOperand(i));
				let call = new CallBase(.Call, func.FunctionType, func, args);
				call.CopyBundles(old);
				call.mCallingConv = func.mCallingConv;
				call.SetAttributes(old.mAttributes);
				old.EraseFromParent();
				block.Insert(call);
				let isVoid = call.mType.IsVoid;
				block.Insert(isVoid ? new Instruction(.Ret, mContext.VoidType) : new Instruction(.Ret, mContext.VoidType, call));
				call.mAttributes.mRet = Verifier.WithoutTypeIncompatible(call.mAttributes.mRet, call.mType, true, mContext);
				@ret.Remove();
			}
		}
		else
			mReturns.RemoveAll(scope (ret) => GetDeoptimize(ret) != null);
	}

	// Arguments

	/// A place in the caller for a copy, or null if the callee can use the original.
	AllocaInst CopyByVal(IRType type, Value argument, uint64 align)
	{
		if (mCallee.OnlyReadsMemory)
		{
			if ((align <= 1) || (Local.GetOrEnforceKnownAlignment(argument, align, mLayout, mCall, mInfo.mAssumptions) >= align))
				return null;
		}
		let alloca = new AllocaInst(argument.mType, type, mContext.GetInt32(1), Math.Max(mLayout.PreferredAlign(type), align));
		mCaller.mFirst.Insert(alloca, mCaller.mFirst.mFirst, true);
		if (argument.HasName)
			mCaller.mSymbols.SetName(alloca, scope $"{argument.Name}");
		mInfo.mStaticAllocas.Add(alloca);
		return alloca;
	}

	/// What an Objective-C pointer refers to, behind calls that return their argument (GetRCIdentityRoot)
	static Value GetRCIdentityRoot(Value value)
	{
		var result = value;
		while (true)
		{
			result = result.StripPointerCasts();
			let call = result as CallBase;
			if ((call == null) || (call.mOpcode != .Call))
				return result;
			switch (call.IntrinsicID)
			{
			case .ObjcRetain, .ObjcRetainAutoreleasedReturnValue, .ObjcUnsafeClaimAutoreleasedReturnValue, .ObjcAutorelease, .ObjcAutoreleaseReturnValue,
				.ObjcRetainedObject, .ObjcUnretainedObject, .ObjcUnretainedPointer: result = call.GetOperand(0);
			default: return result;
			}
		}
	}

	/// An operand bundle "clang.arc.attachedcall" on a call indicates the call result is implicitly consumed by a call to retainRV or claimRV immediately after
	/// the call. This function inlines the retainRV/claimRV calls.
	///
	/// There are three cases to consider:
	///
	/// 1. If there is a call to autoreleaseRV that takes a pointer to the returned object in the callee return block, the autoreleaseRV call and the
	///    retainRV/claimRV call in the caller cancel out. If the call in the caller is a claimRV call, a call to objc_release is emitted.
	///
	/// 2. If there is a call in the callee return block that doesn't have operand bundle "clang.arc.attachedcall", the operand bundle on the original call is
	///    transferred to the call in the callee.
	///
	/// 3. Otherwise, a call to objc_retain is inserted if the call in the caller is a retainRV call.
	void InlineAttachedCall()
	{
		let attached = mCall.GetBundleInput(mCall.GetOperandBundle("clang.arc.attachedcall").Value, 0);
		let name = attached.Name;
		bool isRetain = false;
		switch (name)
		{
		case "llvm.objc.retainAutoreleasedReturnValue", "objc_retainAutoreleasedReturnValue": isRetain = true;
		case "llvm.objc.unsafeClaimAutoreleasedReturnValue", "objc_unsafeClaimAutoreleasedReturnValue":
		default: Unsupported(scope $"at a call with '{name}' attached", mCallee);
		}
		for (let ret in mReturns)
		{
			let operand = GetRCIdentityRoot(ret.GetOperand(0));
			bool insertsRetain = isRetain;
			let builder = scope FoldingBuilder(mContext) { mNoFolding = true };
			// Walk backwards through the basic block looking for either a matching autoreleaseRV call or an unannotated call.
			for (var inst = ret.mPrev; inst != null; inst = inst.mPrev)
			{
				if (inst.IsCast)
					continue;
				let call = inst as CallBase;
				if ((call == null) || (call.mOpcode != .Call))
					break;
				if (call.CalledFunction?.IsIntrinsic ?? false)
				{
					if ((call.IntrinsicID != .ObjcAutoreleaseReturnValue) || call.HasUses || (GetRCIdentityRoot(call.GetOperand(0)) != operand))
						break;
					// If we've found a matching authoreleaseRV call: if claimRV is attached to the call, insert a call to objc_release and erase the autoreleaseRV
					// call. If retainRV is attached to the call, just erase the autoreleaseRV call.
					if (!isRetain)
					{
						builder.SetInsertPoint(call);
						builder.CreateIntrinsic(.ObjcRelease, default, scope Value[](operand));
					}
					call.EraseFromParent();
					insertsRetain = false;
					break;
				}
				if ((GetRCIdentityRoot(call) != operand) || (!call.mType.IsVoid && call.GetOperandBundle("clang.arc.attachedcall").HasValue))
					break;
				// If we've found an unannotated call that defines RetOpnd, add a "clang.arc.attachedcall" operand bundle.
				let copy = call.CloneWithoutBundles();
				copy.CopyBundles(call);
				copy.AddBundle("clang.arc.attachedcall", scope Value[](attached));
				copy.CopyMetadata(call);
				copy.InsertBefore(call);
				if (call.HasName)
					mCaller.mSymbols.SetName(copy, scope:: $"{call.Name}");
				call.ReplaceAllUsesWith(copy);
				call.EraseFromParent();
				insertsRetain = false;
				break;
			}
			if (insertsRetain)
			{
				// The retainRV is attached to the call and we've failed to find a matching autoreleaseRV or an annotated call in the callee. Emit a call to
				// objc_retain.
				builder.SetInsertPoint(ret);
				builder.CreateIntrinsic(.ObjcRetain, default, scope Value[](operand));
			}
		}
	}

	/// Calls with deoptimization state get that of the call site in front.
	void MergeDeoptBundles()
	{
		let parent = mCall.GetOperandBundle("deopt");
		if (!parent.HasValue)
			return;
		for (let handle in mCode.mBundleCalls)
		{
			let call = handle.Value as CallBase;
			if (call == null)
				continue;
			let copy = call.CloneWithoutBundles();
			for (int i < call.NumOperandBundles)
			{
				let bundle = call.GetOperandBundleAt(i);
				let inputs = scope:: List<Value>();
				if (bundle.mTag == "deopt")
				{
					for (int j < parent.Value.mCount)
						inputs.Add(mCall.GetBundleInput(parent.Value, j));
				}
				for (int j < bundle.mCount)
					inputs.Add(call.GetBundleInput(bundle, j));
				copy.AddBundle(bundle.mTag, inputs);
			}
			copy.InsertBefore(call);
			if (call.HasName)
				mCaller.mSymbols.SetName(copy, scope:: $"{call.Name}");
			handle.Set(null);
			call.ReplaceAllUsesWith(copy);
			call.EraseFromParent();
		}
	}

	// Debug info

	/// A location that is never shared, for a place where something was inlined.
	MDNode GetDistinct(MDNode location, MDNode inlinedAt)
	{
		let model = DebugInfo.GetLocation(mContext, DebugInfo.GetNumber(location, "line"), DebugInfo.GetNumber(location, "column"),
			DebugInfo.GetNode(location, "scope"), inlinedAt);
		let node = mContext.CreateNode();
		node.mKind = model.mKind;
		node.mDistinct = true;
		node.mFields = new .();
		for (let field in model.mFields)
			node.mFields.Add(new DIField() { mName = field.mName, mNode = field.mNode, mText = (field.mText != null) ? new .(field.mText) : null });
		return node;
	}

	MDNode InlineLocation(MDNode location, MDNode inlinedAt, Dictionary<MDNode, MDNode> cache)
	{
		let chain = scope List<MDNode>();
		var last = inlinedAt;
		for (var at = DebugInfo.GetNode(location, "inlinedAt"); at != null; at = DebugInfo.GetNode(at, "inlinedAt"))
		{
			if (cache.TryGetValue(at, let known))
			{
				last = known;
				break;
			}
			chain.Add(at);
		}
		for (int i = chain.Count - 1; i >= 0; i--)
			cache[chain[i]] = last = GetDistinct(chain[i], last);
		return DebugInfo.GetLocation(mContext, DebugInfo.GetNumber(location, "line"), DebugInfo.GetNumber(location, "column"),
			DebugInfo.GetNode(location, "scope"), last, location.GetField("isImplicitCode") != null, DebugInfo.GetNumber(location, "atomGroup"),
			DebugInfo.GetNumber(location, "atomRank"));
	}

	void FixLineNumbers()
	{
		if (mCall.DebugLoc == null)
			return;
		let location = BasicBlockUtils.WithoutAtom(mCall.DebugLoc);
		let inlinedAt = GetDistinct(location, DebugInfo.GetNode(location, "inlinedAt"));
		let cache = scope Dictionary<MDNode, MDNode>();
		let noLineTables = mCaller.HasFnAttribute("no-inline-line-tables");
		let hasDebugInfo = mCallee.Subprogram != null;

		Metadata Update(Metadata metadata)
		{
			let node = metadata as MDNode;
			return DebugInfo.IsKind(node, "DILocation") ? InlineLocation(node, inlinedAt, cache) : metadata;
		}
		Metadata UpdateOption(Metadata metadata)
		{
			let node = metadata as MDNode;
			if ((node == null) || (node.mKind != null) || node.mOperands.IsEmpty || !(node.mOperands[0] is MDString))
				return metadata;
			bool changed = false;
			let operands = scope List<Metadata>();
			operands.Add(node.mOperands[0]);
			for (int i = 1; i < node.mOperands.Count; i++)
			{
				let old = node.mOperands[i];
				let updated = (old != null) ? Update(UpdateOption(old)) : null;
				operands.Add(updated);
				changed |= updated != old;
			}
			return changed ? mContext.GetTuple(params operands) : metadata;
		}

		for (var block = mFirst; block != null; block = block.mNext)
		{
			for (let inst in block.Instructions)
			{
				if (let loop = inst.GetMetadata((.)MDKind.Loop))
				{
					let copy = mContext.CreateNode();
					copy.mDistinct = true;
					copy.mOperands.Add(copy);
					for (int i = 1; i < loop.mOperands.Count; i++)
						copy.mOperands.Add((loop.mOperands[i] != null) ? Update(UpdateOption(loop.mOperands[i])) : null);
					inst.SetMetadata((.)MDKind.Loop, copy);
				}
				if (!noLineTables && (inst.DebugLoc != null))
					inst.DebugLoc = InlineLocation(inst.DebugLoc, inlinedAt, cache);
				else if (noLineTables || !hasDebugInfo)
				{
					// Allocas go to the entry block, where the location of the call makes no sense.
					let alloca = inst as AllocaInst;
					if (((alloca == null) || !IsStaticInEntry(alloca)) && ((inst as CallBase)?.IntrinsicID != .Pseudoprobe))
						inst.DebugLoc = location;
				}
				if (noLineTables)
				{
					inst.DropDbgRecords();
					continue;
				}
				if (inst.mDbgRecords == null)
					continue;
				for (let record in inst.mDbgRecords)
					record.SetArg(record.mArgs.Count - 1, InlineLocation(record.DebugLoc, inlinedAt, cache));
			}
		}
	}

	/// Assignments of the copy are not those of the original.
	void RenewAssignIDs()
	{
		let ids = scope Dictionary<MDNode, MDNode>();
		MDNode Renew(MDNode id)
		{
			if (ids.TryAdd(id, ?, var renewed))
				*renewed = DebugInfo.CreateAssignID(mContext);
			return *renewed;
		}
		for (var block = mFirst; block != null; block = block.mNext)
		{
			for (let inst in block.Instructions)
			{
				if (inst.mDbgRecords != null)
				{
					for (let record in inst.mDbgRecords)
					{
						if (record.IsAssign)
							record.SetAssignID(Renew(record.AssignID));
					}
				}
				if (let id = inst.GetMetadata((.)MDKind.DIAssignID))
					inst.SetMetadata((.)MDKind.DIAssignID, Renew(id));
			}
		}
	}

	// Metadata

	/// Two copies of a function in one caller must not share the scopes that the function declares.
	class ScopeCloner
	{
		Context mContext;
		Dictionary<MDNode, MDNode> mNodes = new .() ~ delete _;

		public this(IRFunction func)
		{
			mContext = func.mModule.mContext;
			for (let block in func.Blocks)
			{
				for (let inst in block.Instructions)
				{
					Clone(inst.GetMetadata((.)MDKind.AliasScope));
					Clone(inst.GetMetadata((.)MDKind.NoAlias));
					if (Cloning.IsScopeDeclaration(inst))
						Clone(Cloning.GetScopeList(inst));
				}
			}
		}

		MDNode Clone(MDNode node)
		{
			if (node == null)
				return null;
			if (mNodes.TryGetValue(node, let known))
				return known;
			// Scopes and domains refer to themselves.
			if (node.mOperands.Contains(node))
			{
				let copy = mContext.CreateNode();
				copy.mDistinct = true;
				mNodes[node] = copy;
				for (let operand in node.mOperands)
					copy.mOperands.Add((operand is MDNode) ? Clone((MDNode)operand) : operand);
				return copy;
			}
			let operands = scope List<Metadata>();
			for (let operand in node.mOperands)
				operands.Add((operand is MDNode) ? Clone((MDNode)operand) : operand);
			let copy = mContext.GetTuple(params operands);
			mNodes[node] = copy;
			return copy;
		}

		public void Remap(BasicBlock first)
		{
			if (mNodes.IsEmpty)
				return;
			for (var block = first; block != null; block = block.mNext)
			{
				for (let inst in block.Instructions)
				{
					for (let kind in MDKind[?](.AliasScope, .NoAlias))
					{
						let node = inst.GetMetadata((.)kind);
						if ((node != null) && mNodes.TryGetValue(node, let copy))
							inst.SetMetadata((.)kind, copy);
					}
					if (Cloning.IsScopeDeclaration(inst) && mNodes.TryGetValue(Cloning.GetScopeList(inst), let list))
						inst.SetOperand(0, mContext.GetMetadataValue(list));
				}
			}
		}
	}

	MDNode CreateScope(StringView name, MDNode domain = null)
	{
		let node = mContext.CreateNode();
		node.mDistinct = true;
		node.mOperands.Add(node);
		if (domain != null)
			node.mOperands.Add(domain);
		node.mOperands.Add(mContext.GetMDString(name));
		return node;
	}

	/// What noalias on parameters says about accesses in the copy becomes metadata.
	void AddAliasScopes()
	{
		let arguments = scope List<Argument>();
		for (let argument in mCallee.mArgs)
		{
			if (mCall.ParamHasAttr(argument.mIndex, .NoAlias) && argument.HasUses)
				arguments.Add(argument);
		}
		if (arguments.IsEmpty)
			return;
		let tree = scope DominatorTree(mCallee);
		let domain = CreateScope(mCallee.Name);
		let scopes = scope Dictionary<Argument, MDNode>();
		for (let argument in arguments)
		{
			let name = scope String(mCallee.Name);
			if (argument.HasName)
				name.AppendF($": %{argument.Name}");
			else
				name.AppendF($": argument {argument.mIndex}");
			let node = CreateScope(name, domain);
			scopes[argument] = node;
			let builder = scope FoldingBuilder(mCall) { mNoFolding = true };
			builder.CreateIntrinsic(.ExperimentalNoaliasScopeDecl, default, scope Value[](mContext.GetMetadataValue(mContext.GetTuple(node))));
		}

		for (let block in mCallee.Blocks)
		{
			for (let inst in block.Instructions)
			{
				let copy = mMap.Find(inst) as Instruction;
				if ((copy != null) && !mCode.IsSimplified(inst, copy))
					AddAliasScopes(inst, copy, arguments, scopes, tree);
			}
		}
	}

	void AddAliasScopes(Instruction inst, Instruction copy, List<Argument> arguments, Dictionary<Argument, MDNode> scopes, DominatorTree tree)
	{
		let pointers = scope List<Value>();
		let call = inst as CallBase;
		bool onlyArguments = false;
		switch (inst.mOpcode)
		{
		case .Load, .Store, .AtomicCmpXchg, .AtomicRMW: pointers.Add(((MemoryInst)inst).Pointer);
		case .VAArg: pointers.Add(inst.GetOperand(0));
		case .Call, .Invoke, .CallBr:
			if (call.DoesNotAccessMemory)
				return;
			if (mAliases != null)
			{
				let effects = mAliases.GetEffects(call);
				if (effects.OnlyAccessesInaccessibleMem)
					return;
				onlyArguments = effects.OnlyAccessesArgPointees;
			}
			for (int i < call.mNumArgs)
			{
				if (call.GetOperand(i).mType.IsPointer)
					pointers.Add(call.GetOperand(i));
			}
		default: return;
		}

		let objects = scope List<Value>();
		for (let pointer in pointers)
			ValueTracking.GetUnderlyingObjects(pointer, objects);
		bool needsNoCapture = false, usesAliasing = false;
		for (let object in objects)
		{
			if ((object is ConstantInt) || (object is ConstantFP) || (object is ConstantPointerNull) || (object is UndefValue))
				continue;
			let argument = object as Argument;
			if ((argument == null) || !mCall.ParamHasAttr(argument.mIndex, .NoAlias))
				usesAliasing = true;
			if (AAResults.IsEscapeSource(object))
				needsNoCapture = true;
			else if ((argument == null) && !AAResults.IsIdentifiedObject(object))
				return;
		}
		if ((call != null) && !onlyArguments)
			needsNoCapture = true;

		let noAlias = scope List<Metadata>(), based = scope List<Metadata>();
		for (let argument in arguments)
		{
			if (objects.Contains(argument))
			{
				based.Add(scopes[argument]);
				continue;
			}
			if (!needsNoCapture || (CaptureTracking.MayBeCapturedBefore(argument, false, inst, tree, false, .Provenance) == .None))
				noAlias.Add(scopes[argument]);
		}
		if (!noAlias.IsEmpty)
			copy.SetMetadata((.)MDKind.NoAlias, MetadataMerge.Concatenate(copy.GetMetadata((.)MDKind.NoAlias), mContext.GetTuple(params noAlias)));
		if (!usesAliasing && ((call == null) || onlyArguments) && !based.IsEmpty)
			copy.SetMetadata((.)MDKind.AliasScope, MetadataMerge.Concatenate(copy.GetMetadata((.)MDKind.AliasScope), mContext.GetTuple(params based)));
	}

	/// The stacks of an allocation that go through this call
	void UpdateAllocation(CallBase copy, MDNode profile)
	{
		let stack = copy.GetMetadata((.)MDKind.CallSite);
		let entries = scope List<MDNode>();
		for (let operand in profile.mOperands)
		{
			let entry = (MDNode)operand;
			let other = (MDNode)entry.mOperands[0];
			bool isMatching = true;
			for (int i < Math.Min(other.mOperands.Count, stack.mOperands.Count))
				isMatching &= MDConst.Extract(other.mOperands[i]).ZExtValue == MDConst.Extract(stack.mOperands[i]).ZExtValue;
			if (isMatching)
				entries.Add(entry);
		}
		if (entries.Count == profile.mOperands.Count)
			return;
		copy.SetMetadata((.)MDKind.MemProf, null);
		if (!entries.IsEmpty)
		{
			let tree = scope CallStackTree(mContext, mInfo.mMemProf ?? scope .());
			for (let entry in entries)
				tree.Add(entry);
			if (tree.Attach(copy))
				return;
		}
		copy.SetMetadata((.)MDKind.CallSite, null);
	}

	/// Without a context for the call site, the profile of allocations in the copy means nothing.
	void UpdateMemProf()
	{
		let site = mCall.GetMetadata((.)MDKind.CallSite);
		if ((site == null) && !mCode.mContainsMemProfMetadata)
			return;
		for (let entry in mMap.mValues)
		{
			let copy = entry.value as CallBase;
			if ((copy == null) || !(entry.key is CallBase))
				continue;
			if (site == null)
			{
				copy.SetMetadata((.)MDKind.MemProf, null);
				copy.SetMetadata((.)MDKind.CallSite, null);
			}
			else if (let own = copy.GetMetadata((.)MDKind.CallSite))
			{
				let operands = scope List<Metadata>(own.mOperands.GetEnumerator());
				operands.AddRange(site.mOperands);
				copy.SetMetadata((.)MDKind.CallSite, mContext.GetTuple(params operands));
				if (let profile = copy.GetMetadata((.)MDKind.MemProf))
					UpdateAllocation(copy, profile);
			}
		}
	}

	void PropagateCallMetadata()
	{
		var parallel = mCall.GetMetadata((.)MDKind.MemParallelLoopAccess);
		let group = mCall.GetMetadata((.)MDKind.AccessGroup);
		let aliasScope = mCall.GetMetadata((.)MDKind.AliasScope), noAlias = mCall.GetMetadata((.)MDKind.NoAlias);
		if ((parallel == null) && (group == null) && (aliasScope == null) && (noAlias == null))
			return;
		for (var block = mFirst; block != null; block = block.mNext)
		{
			for (let inst in block.Instructions)
			{
				if (!inst.MayReadOrWriteMemory)
					continue;
				if (parallel != null)
				{
					parallel = MetadataMerge.Concatenate(inst.GetMetadata((.)MDKind.MemParallelLoopAccess), parallel);
					inst.SetMetadata((.)MDKind.MemParallelLoopAccess, parallel);
				}
				if (group != null)
					inst.SetMetadata((.)MDKind.AccessGroup, UniteAccessGroups(inst.GetMetadata((.)MDKind.AccessGroup), group));
				if (aliasScope != null)
					inst.SetMetadata((.)MDKind.AliasScope, MetadataMerge.Concatenate(inst.GetMetadata((.)MDKind.AliasScope), aliasScope));
				if (noAlias != null)
					inst.SetMetadata((.)MDKind.NoAlias, MetadataMerge.Concatenate(inst.GetMetadata((.)MDKind.NoAlias), noAlias));
			}
		}
	}

	MDNode UniteAccessGroups(MDNode a, MDNode b)
	{
		if ((a == null) || (b == null) || (a == b))
			return a ?? b;
		let groups = scope SetVector<Metadata>();
		for (let node in MDNode[?](a, b))
		{
			// A node without operands is a group itself.
			if (node.mOperands.IsEmpty)
				groups.Add(node);
			for (let group in node.mOperands)
				groups.Add(group);
		}
		return (groups.Count == 1) ? (MDNode)groups[0] : mContext.GetTuple(params groups.mItems);
	}

	// Attributes

	static uint64 GetInt(AttributeSet set, AttrKind kind) => set?.Get(kind)?.mInt ?? 0;

	static ConstantRange GetRange(IRAttribute attr) => ConstantRange(attr.mBounds[0], attr.mBounds[1]);

	static IRAttribute IntersectRanges(IRAttribute a, IRAttribute b) => .MakeRange(a.mType, GetRange(a).IntersectWith(GetRange(b)));

	AttributeSet Merge(AttributeSet set, AttrBuilder added)
	{
		let builder = scope AttrBuilder();
		builder.AddAll(set);
		for (let attr in added.mAttrs)
		{
			builder.Remove(attr.mKind);
			builder.AddCopy(attr);
		}
		return builder.Build(mContext);
	}

	/// What the call site says about the result holds for calls whose result is returned right away.
	void AddReturnAttributes()
	{
		let undefined = scope AttrBuilder(), poison = scope AttrBuilder();
		for (let kind in AttrKind[?](.Dereferenceable, .DereferenceableOrNull, .NoAlias, .NoUndef))
		{
			if (let attr = mCall.GetRetAttr(kind))
				undefined.AddCopy(attr);
		}
		for (let kind in AttrKind[?](.NonNull, .Alignment, .Range))
		{
			if (let attr = mCall.GetRetAttr(kind))
				poison.AddCopy(attr);
		}
		if (undefined.IsEmpty && poison.IsEmpty)
			return;
		for (let block in mCallee.Blocks)
		{
			let ret = block.Terminator;
			let value = (ret.mOpcode == .Ret) ? ret.GetOperand(0) as CallBase : null;
			let copy = (value != null) ? mMap.Find(value) as CallBase : null;
			if ((copy == null) || mCode.IsSimplified(value, copy) || (value.mParent != block))
				continue;
			if (!ValueTracking.IsGuaranteedToTransferExecutionToSuccessor(InstRange(value.mNext, ret), cMaxThrowScan + 1))
				continue;
			let old = copy.mAttributes.mRet;
			for (let kind in AttrKind[?](.Dereferenceable, .DereferenceableOrNull))
			{
				if ((undefined.Get(kind)?.mInt ?? 0) < GetInt(old, kind))
					undefined.Remove(kind);
			}
			var merged = Merge(old, undefined);
			if (Math.Max(poison.Get(.Alignment)?.mInt ?? 0, 1) < Math.Max(GetInt(old, .Alignment), 1))
				poison.Remove(.Alignment);
			if (!poison.IsEmpty)
			{
				let range = poison.Get(.Range), other = old?.Get(.Range);
				if ((range != null) && (other != null))
				{
					let both = IntersectRanges(range, other);
					poison.Remove(.Range);
					poison.Add(both);
				}
				// Poison may only become possible where it was undefined behavior before, or where nobody else looks.
				if ((mCall.GetRetAttr(.NoUndef) != null) || (value.HasOneUse && (value.GetRetAttr(.NoUndef) == null)))
					merged = Merge(merged, poison);
			}
			copy.mAttributes.mRet = merged;
		}
	}

	/// What the call site says about arguments holds where the copy passes them on.
	void AddParamAttributes()
	{
		let count = mCall.mNumArgs;
		let objects = scope AttrBuilder[count], exact = scope AttrBuilder[count];
		bool found = false;
		for (int i < count)
		{
			objects[i] = scope:: AttrBuilder();
			exact[i] = scope:: AttrBuilder();
			for (let kind in AttrKind[?](.ReadNone, .ReadOnly))
			{
				if (mCall.ParamHasAttr(i, kind))
					objects[i].Add(new .(kind));
			}
			for (let kind in AttrKind[?](.Dereferenceable, .DereferenceableOrNull, .NonNull, .NoFPClass, .Alignment, .Range))
			{
				if (let attr = mCall.GetParamAttr(i, kind))
					exact[i].AddCopy(attr);
			}
			found |= !objects[i].IsEmpty || !exact[i].IsEmpty;
		}
		if (!found)
			return;
		for (let block in mCallee.Blocks)
		{
			for (let inst in block.Instructions)
			{
				let call = inst as CallBase;
				let copy = (call != null) ? mMap.Find(call) as CallBase : null;
				if ((copy == null) || mCode.IsSimplified(call, copy))
					continue;
				for (int i < call.mNumArgs)
				{
					let passed = copy.GetOperand(i);
					if (copy.ParamHasAttr(i, .ByVal) || PatternMatch.Match(passed, PatternMatch.m_ImmConstant()))
						continue;
					var argument = call.GetOperand(i) as Argument;
					let old = copy.mAttributes.GetParam(i);
					if (argument != null)
					{
						let added = scope AttrBuilder();
						for (let attr in exact[argument.mIndex].mAttrs)
						{
							let other = old?.Get(attr.mKind);
							switch (attr.mKind)
							{
							case .Dereferenceable, .DereferenceableOrNull, .Alignment:
								if ((other != null) && (other.mInt > attr.mInt))
									continue;
								added.AddCopy(attr);
							case .Range:
								if (other != null)
									added.Add(IntersectRanges(other, attr));
								else
									added.AddCopy(attr);
							case .NoFPClass: added.Add(new .(.NoFPClass, attr.mInt | (other?.mInt ?? 0)));
							default: added.AddCopy(attr);
							}
						}
						copy.mAttributes.SetParam(i, Merge(old, added));
					}
					else
					{
						if (!passed.mType.IsPointer)
							continue;
						argument = ValueTracking.GetUnderlyingObject(call.GetOperand(i)) as Argument;
						if (argument == null)
							continue;
					}
					copy.mAttributes.SetParam(i, Merge(copy.mAttributes.GetParam(i), objects[argument.mIndex]));
					bool Has(AttrKind kind) => copy.mAttributes.HasParam(i, kind);
					void Remove(AttrKind kind) => copy.mAttributes.SetParam(i, AttributeSet.Without(mContext, copy.mAttributes.GetParam(i), kind));
					if (Has(.ReadOnly) && Has(.WriteOnly))
						copy.AddParamAttr(i, .ReadNone);
					if (Has(.ReadNone))
					{
						Remove(.ReadOnly);
						Remove(.WriteOnly);
					}
					if ((Has(.ReadOnly) || Has(.ReadNone)) && Has(.Writable))
						Remove(.Writable);
				}
			}
		}
	}

	// Stack

	static bool IsStaticInEntry(AllocaInst alloca) => (alloca.GetOperand(0) is Constant) && !alloca.mInAlloca;

	void HoistAllocas()
	{
		let entry = mCaller.mFirst, point = entry.mFirst;
		for (var inst = mFirst.mFirst; inst != null; )
		{
			let alloca = inst as AllocaInst;
			inst = inst.mNext;
			if (alloca == null)
				continue;
			if (!alloca.HasUses)
			{
				alloca.EraseFromParent();
				continue;
			}
			if (!IsStaticInEntry(alloca))
				continue;
			mInfo.mStaticAllocas.Add(alloca);
			let group = scope:: List<AllocaInst>();
			while ((inst is AllocaInst) && inst.HasUses && IsStaticInEntry((AllocaInst)inst))
			{
				mInfo.mStaticAllocas.Add((AllocaInst)inst);
				group.Add((AllocaInst)inst);
				inst = inst.mNext;
			}
			// Records in front of the first one stay, others move along.
			let records = alloca.mDbgRecords;
			alloca.mDbgRecords = null;
			alloca.MoveTo(entry, point, true, true);
			for (let next in group)
				next.MoveTo(entry, point, true, true);
			if (records != null)
			{
				inst.AbsorbDbgRecords(records, true);
				DeleteContainerAndItems!(records);
			}
		}
	}

	/// Nothing can go between a return and what ends the function in front of it.
	bool LeavesBefore(Instruction ret, bool hasMustTail) => (hasMustTail && (ret.mParent.TerminatingMustTailCall != null)) ||
		(mHasDeoptimize && (GetDeoptimize(ret) != null));

	static bool HasLifetimeMarkers(AllocaInst alloca)
	{
		for (let use in alloca.Uses)
		{
			if ((use.mUser as CallBase)?.IsLifetimeMarker ?? false)
				return true;
		}
		return false;
	}

	void AddLifetimeMarkers(bool hasMustTail)
	{
		if (mInfo.mStaticAllocas.IsEmpty)
			return;
		let start = scope FoldingBuilder(mContext) { mNoFolding = true };
		start.SetInsertPoint(mFirst, mFirst.mFirst, true);
		for (let alloca in mInfo.mStaticAllocas)
		{
			// Values with swifterror are no memory.
			if (alloca.mSwiftError || HasLifetimeMarkers(alloca))
				continue;
			if (alloca.GetAllocationSize(mLayout, let size) && (size == 0))
				continue;
			start.CreateIntrinsic(.LifetimeStart, scope IRType[](alloca.mType), scope Value[](alloca));
			for (let ret in mReturns)
			{
				// Such a call already ends the lifetime.
				if (LeavesBefore(ret, hasMustTail))
					continue;
				let end = scope:: FoldingBuilder(ret) { mNoFolding = true };
				end.CreateIntrinsic(.LifetimeEnd, scope:: IRType[](alloca.mType), scope:: Value[](alloca));
			}
		}
	}

	/// Memory that the callee allocates goes when it returns.
	void SaveStack(bool hasMustTail)
	{
		let type = mContext.GetPointer(mLayout.mAllocaAddressSpace);
		let start = scope FoldingBuilder(mContext) { mNoFolding = true };
		start.SetInsertPoint(mFirst, mFirst.mFirst, true);
		let saved = start.CreateIntrinsic(.Stacksave, scope IRType[](type), default, .(), "savedstack");
		for (let ret in mReturns)
		{
			if (LeavesBefore(ret, hasMustTail))
				continue;
			let end = scope:: FoldingBuilder(ret) { mNoFolding = true };
			end.CreateIntrinsic(.Stackrestore, scope:: IRType[](type), scope:: Value[](saved));
		}
	}

	// Calls

	/// Calls in the copy promise no more than the call that is replaced. Returns whether one has to be a tail call.
	bool AdaptCalls()
	{
		if (!mCode.mContainsCalls)
			return false;
		let numParams = mCallee.mArgs.Count;
		var siteKind = (mCall.mOpcode == .Call) ? mCall.mTailKind : TailCallKind.None;
		if (siteKind == .NoTail)
			siteKind = .None;
		let isNoUnwind = mCall.DoesNotThrow;
		bool hasMustTail = false;
		for (var block = mFirst; block != null; block = block.mNext)
		{
			for (var inst = block.mFirst; inst != null; inst = inst.mNext)
			{
				if (inst.mOpcode != .Call)
					continue;
				var call = (CallBase)inst;
				if ((mCall.mNumArgs > numParams) && call.IsMustTailCall)
				{
					call = ForwardVarArgs(call, numParams);
					inst = call;
				}
				if (call.mTailKind != .NoTail)
					call.mTailKind = (siteKind < call.mTailKind) ? siteKind : call.mTailKind;
				hasMustTail |= call.IsMustTailCall;
				mHasDeoptimize |= call.IntrinsicID == .ExperimentalDeoptimize;
				// The unwind edges of invokes go when the calls are known not to throw.
				if (isNoUnwind && !call.DoesNotThrow)
					call.AddFnAttr(.NoUnwind);
			}
		}
		return hasMustTail;
	}

	CallBase ForwardVarArgs(CallBase call, int numParams)
	{
		let args = scope List<Value>();
		for (int i < call.mNumArgs)
			args.Add(call.GetOperand(i));
		for (int i = numParams; i < mCall.mNumArgs; i++)
			args.Add(mCall.GetOperand(i));
		let copy = new CallBase(.Call, call.mFunctionType, call.Callee, args);
		copy.mCallingConv = call.mCallingConv;
		copy.mAttributes.mFn = call.mAttributes.mFn;
		copy.mAttributes.mRet = call.mAttributes.mRet;
		let own = call.mFunctionType.NumParams;
		for (int i < own)
			copy.mAttributes.SetParam(i, call.mAttributes.GetParam(i));
		for (int i = numParams; i < mCall.mNumArgs; i++)
			copy.mAttributes.SetParam(own + i - numParams, mCall.mAttributes.GetParam(i));
		copy.InsertBefore(call);
		copy.DebugLoc = call.DebugLoc;
		copy.mTailKind = call.mTailKind;
		call.ReplaceAllUsesWith(copy);
		call.EraseFromParent();
		return copy;
	}

	// Exceptions

	/// Exceptions that leave the copy go to where the invoke unwinds.
	void RedirectUnwinding()
	{
		let outer = mCall.UnwindDest, site = mCall.mParent;
		let values = scope List<Value>();
		for (var inst = outer.mFirst; inst.mOpcode == .PHI; inst = inst.mNext)
			values.Add(((PHINode)inst).GetValueFor(site));
		let pad = outer.LandingPad;

		void AddIncoming(BasicBlock from, BasicBlock to)
		{
			var inst = to.mFirst;
			for (let value in values)
			{
				((PHINode)inst).AddIncoming(value, from);
				inst = inst.mNext;
			}
		}

		// Landing pads in the copy also have to catch what the outer one does.
		let pads = scope List<LandingPadInst>();
		for (var block = mFirst; block != null; block = block.mNext)
		{
			if (block.Terminator.mOpcode != .Invoke)
				continue;
			let inner = ((CallBase)block.Terminator).UnwindDest.LandingPad;
			if (!pads.Contains(inner))
				pads.Add(inner);
		}
		for (let inner in pads)
		{
			for (int i < pad.NumOperands)
				inner.AddOperand(pad.GetOperand(i));
			inner.mCleanup |= pad.mCleanup;
		}

		BasicBlock body = null;
		PHINode exception = null;
		for (var block = mFirst; block != null; block = block.mNext)
		{
			if (mCode.mContainsCalls && SplitAtThrowingCall(block, outer))
				AddIncoming(block, outer);
			let resume = block.Terminator;
			if (resume.mOpcode != .Resume)
				continue;
			if (body == null)
			{
				// What is behind the landing pad gets a block of its own, which resumes can jump to.
				body = BasicBlockUtils.SplitBasicBlock(pad.mNext, scope:: $"{outer.Name}.body");
				let point = body.mFirst;
				var inst = outer.mFirst;
				PHINode AddPhi(Instruction from, StringView name)
				{
					let phi = new PHINode(from.mType, 2);
					body.Insert(phi, point);
					mCaller.mSymbols.SetName(phi, name);
					from.ReplaceAllUsesWith(phi);
					phi.AddIncoming(from, outer);
					return phi;
				}
				for (int i < values.Count)
				{
					AddPhi(inst, scope:: $"{inst.Name}.lpad-body");
					inst = inst.mNext;
				}
				exception = AddPhi(pad, "eh.lpad-body");
			}
			let jump = new Instruction(.Br, mContext.VoidType, body);
			block.Insert(jump);
			jump.DebugLoc = resume.DebugLoc;
			AddIncoming(block, body);
			exception.AddIncoming(resume.GetOperand(0), block);
			resume.EraseFromParent();
		}
		outer.RemovePredecessor(site, true);
	}

	/// Turns the first call that may throw into an invoke that ends the block.
	bool SplitAtThrowingCall(BasicBlock block, BasicBlock unwind, UnwindDests dests = null)
	{
		for (let inst in block.Instructions)
		{
			if (inst.mOpcode != .Call)
				continue;
			let call = (CallBase)inst;
			// Neither unwinds to the caller of the function it is in.
			if (call.DoesNotThrow || (call.IntrinsicID == .ExperimentalDeoptimize) || (call.IntrinsicID == .ExperimentalGuard))
				continue;
			if (let bundle = call.GetOperandBundle("funclet"))
			{
				// The call stays one if its funclet unwinds to within the copy.
				let dest = dests.Get((Instruction)call.GetBundleInput(bundle, 0));
				if ((dest != null) && !(dest is ConstantTokenNone))
					continue;
			}
			let rest = BasicBlockUtils.SplitBlock(block, call, null, null, scope $"{call.Name}.noexc");
			block.mLast.EraseFromParent();
			let args = scope List<Value>();
			for (int i < call.mNumArgs)
				args.Add(call.GetOperand(i));
			let invoke = new CallBase(.Invoke, call.mFunctionType, call.Callee, args);
			invoke.AddDestinations(rest, unwind);
			invoke.CopyBundles(call);
			block.Insert(invoke);
			if (call.HasName)
				mCaller.mSymbols.SetName(invoke, scope $"{call.Name}");
			invoke.DebugLoc = call.DebugLoc;
			invoke.mCallingConv = call.mCallingConv;
			invoke.mAttributes.CopyFrom(call.mAttributes);
			invoke.SetMetadata((.)MDKind.Prof, call.GetMetadata((.)MDKind.Prof));
			call.ReplaceAllUsesWith(invoke);
			call.EraseFromParent();
			return true;
		}
		return false;
	}

	// Control flow

	/// Moves a block's instructions in front of another one, but behind that one's debug records.
	static void Splice(BasicBlock block, Instruction before)
	{
		if ((before.mDbgRecords != null) && (block.mFirst != null))
			block.mFirst.AbsorbDbgRecords(before.mDbgRecords, true);
		block.SpliceBefore(before);
	}

	void ReplaceCall(Instruction ret)
	{
		if (!mCall.HasUses)
			return;
		let value = ret.GetOperand(0);
		mCall.ReplaceAllUsesWith((value == mCall) ? mContext.GetPoison(mCall.mType) : value);
	}

	void SpliceSingleBlock()
	{
		let ret = mReturns[0];
		Splice(mFirst, mCall);
		mFirst.EraseFromParent();
		if (mCall.mOpcode == .Invoke)
		{
			let jump = new Instruction(.Br, mContext.VoidType, mCall.NormalDest);
			jump.InsertBefore(mCall);
			jump.DebugLoc = ret.DebugLoc;
		}
		ReplaceCall(ret);
		mCall.EraseFromParent();
		ret.EraseFromParent();
	}

	void ConnectBlocks(bool hasMustTail)
	{
		let site = mCall.mParent;
		Instruction toNormal = null;
		BasicBlock after;
		if (mCall.mOpcode == .Invoke)
		{
			toNormal = new Instruction(.Br, mContext.VoidType, mCall.NormalDest);
			toNormal.InsertBefore(mCall);
			// The invoke stays in front.
			after = BasicBlockUtils.SplitBasicBlock(toNormal, scope:: $"{mCallee.Name}.exit");
		}
		else
			after = BasicBlockUtils.SplitBasicBlock(mCall, scope:: $"{mCallee.Name}.exit");
		if (mInfo.mCallerFrequencies != null)
			mInfo.mCallerFrequencies[after] = mInfo.mCallerFrequencies[site];
		let jump = site.Terminator;
		jump.SetOperand(0, mFirst);
		let blocks = scope List<BasicBlock>();
		for (var block = mFirst; block != null; block = block.mNext)
			blocks.Add(block);
		for (let block in blocks)
			BasicBlockUtils.MoveBefore(block, after);

		PHINode phi = null;
		if (mReturns.Count > 1)
		{
			if (mCall.HasUses)
			{
				phi = new PHINode(mCallee.ReturnType, mReturns.Count);
				after.Insert(phi, after.mFirst, true);
				if (mCall.HasName)
					mCaller.mSymbols.SetName(phi, scope:: $"{mCall.Name}");
				mCall.ReplaceAllUsesWith(phi);
				for (let ret in mReturns)
					phi.AddIncoming(ret.GetOperand(0), ret.mParent);
			}
			MDNode location = null;
			for (let ret in mReturns)
			{
				let back = new Instruction(.Br, mContext.VoidType, after);
				back.InsertBefore(ret);
				location = ret.DebugLoc;
				back.DebugLoc = location;
				ret.EraseFromParent();
			}
			if (toNormal != null)
				toNormal.DebugLoc = location;
		}
		else if (mReturns.Count == 1)
		{
			let ret = mReturns[0];
			ReplaceCall(ret);
			let block = ret.mParent;
			block.ReplaceAllUsesWith(after);
			block.SpliceBefore(after.mFirst);
			if (toNormal != null)
				toNormal.DebugLoc = ret.DebugLoc;
			ret.EraseFromParent();
			block.EraseFromParent();
		}
		else if (mCall.HasUses)
			mCall.ReplaceAllUsesWith(mContext.GetPoison(mCall.mType));
		mCall.EraseFromParent();
		if (hasMustTail && !after.HasUses)
			after.EraseFromParent();

		let entry = jump.GetSuccessor(0);
		entry.ReplaceAllUsesWith(site);
		Splice(entry, jump);
		jump.EraseFromParent();
		entry.EraseFromParent();

		if (phi != null)
		{
			let value = InstructionSimplify.Simplify(phi, SimplifyQuery(mLayout, null, mInfo.mAssumptions));
			if (value != null)
			{
				phi.ReplaceAllUsesWith(value);
				phi.EraseFromParent();
			}
		}
	}
}
