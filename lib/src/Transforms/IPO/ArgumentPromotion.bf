// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/Transforms/IPO/ArgumentPromotion.cpp
using System;
using System.Collections;
using BeefLLVM.ADT;
using BeefLLVM.Analysis;
using BeefLLVM.IR;
using BeefLLVM.Passes;
using BeefLLVM.Transforms.Utils;

namespace BeefLLVM.Transforms.IPO;

/// argpromotion: passes what a pointer argument points to instead of the pointer, when the function only reads it.
class ArgumentPromotionPass : CGSCCPass
{
	/// Of one argument.
	const int cMaxElements = 2;

	class Part
	{
		public int64 mOffset;
		public IRType mType;
		public uint64 mAlign;
		/// Reads the memory in any case, or null.
		public MemoryInst mMustExecute;
	}

	AnalysisManager mAnalyses;
	int mMaxElements;

	public this(int maxElements = cMaxElements)
	{
		mMaxElements = maxElements;
	}

	static Value ByteOffset(FoldingBuilder builder, DataLayout layout, Value pointer, int64 offset)
	{
		if (offset == 0)
			return pointer;
		let type = builder.mContext.GetInt(layout.IndexBits(pointer.mType.AddressSpace));
		return builder.Insert(GetElementPtrInst.Create(builder.mContext.Int8Type, pointer, scope Value[](ConstantInt.Get(type, offset, true))));
	}

	/// "min-legal-vector-width" says how wide the vectors in the arguments are.
	public static void UpdateMinLegalVectorWidth(IRFunction func, uint64 width)
	{
		let attr = func.GetFnAttribute("min-legal-vector-width");
		if (attr == null)
			return;
		if ((uint64.Parse(attr.mString) case .Ok(let old)) && (width > old))
			func.mAttributes.mFn = AttributeSet.With(func.mModule.mContext, func.mAttributes.mFn, new .("min-legal-vector-width", scope $"{width}"));
	}

	IRFunction DoPromotion(IRFunction func, Dictionary<Argument, List<Part>> promoted)
	{
		let context = func.mModule.mContext;
		let layout = func.mModule.mDataLayout;
		let types = scope List<IRType>();
		let attrs = scope AttributeList();
		let newIndices = scope List<int>();
		attrs.mFn = func.mAttributes.mFn;
		attrs.mRet = func.mAttributes.mRet;
		uint64 vectorWidth = 0;
		for (let arg in func.mArgs)
		{
			newIndices.Add(types.Count);
			if (!promoted.TryGetValue(arg, let parts))
			{
				attrs.SetParam(types.Count, func.mAttributes.GetParam(arg.mIndex));
				types.Add(arg.mType);
			}
			else if (arg.HasUses)
			{
				for (let part in parts)
					types.Add(part.mType);
			}
		}
		for (let type in types)
		{
			if (type.IsVector)
				vectorWidth = Math.Max(vectorWidth, (.)type.PrimitiveSizeInBits);
		}
		if (let allocSize = attrs.mFn?.Get(.AllocSize))
		{
			// Holds the indices of arguments.
			let first = newIndices[(int)(allocSize.mInt >> 32)];
			let second = (uint32)allocSize.mInt;
			let value = IRAttribute.PackPair((.)first, (second == IRAttribute.cAbsent) ? second : (.)newIndices[second]);
			attrs.mFn = AttributeSet.With(context, attrs.mFn, new .(.AllocSize, value));
		}
		let replacement = func.CreateReplacement(context.GetFunction(func.ReturnType, types, false), attrs);
		UpdateMinLegalVectorWidth(replacement, vectorWidth);

		while (func.HasUses)
		{
			let call = (CallBase)func.mUseList.mUser;
			let builder = scope FoldingBuilder(call) { mNoFolding = true };
			let args = scope List<Value>();
			let argAttrs = scope List<AttributeSet>();
			let dead = scope List<Instruction>();
			for (let arg in func.mArgs)
			{
				let value = call.GetOperand(arg.mIndex);
				if (!promoted.TryGetValue(arg, let parts))
				{
					args.Add(value);
					argAttrs.Add(call.mAttributes.GetParam(arg.mIndex));
					continue;
				}
				if (!arg.HasUses)
				{
					if ((let inst = value as Instruction) && !dead.Contains(inst))
						dead.Add(inst);
					continue;
				}
				for (let part in parts)
				{
					let load = MemoryInst.CreateLoad(part.mType, ByteOffset(builder, layout, value, part.mOffset), "", false, part.mAlign);
					builder.Insert(load, scope $"{value.Name}.val");
					if (part.mMustExecute != null)
					{
						AAMDNodes(part.mMustExecute).ApplyTo(load);
						load.CopyMetadata(part.mMustExecute, .Dereferenceable, .DereferenceableOrNull, .NoUndef, .NonTemporal);
						if (load.HasMetadataOf((.)MDKind.NoUndef))
							load.CopyMetadata(part.mMustExecute, .Range, .NonNull, .Align);
					}
					args.Add(load);
					argAttrs.Add(null);
				}
			}
			let newCall = DeadArgumentEliminationPass.ReplaceCall(call, replacement, args, call.mAttributes.mFn, call.mAttributes.mRet, argAttrs);
			UpdateMinLegalVectorWidth(call.Func, vectorWidth);
			if (call.HasUses)
			{
				call.ReplaceAllUsesWith(newCall);
				newCall.TakeName(call);
			}
			call.EraseFromParent();
			for (int i = dead.Count - 1; i >= 0; i--)
			{
				if (!Local.IsTriviallyDead(dead[i]))
					dead.RemoveAt(i);
			}
			Local.RecursivelyDeleteTriviallyDeadInstructions(dead);
		}

		func.MoveBodyTo(replacement);
		let allocas = scope List<AllocaInst>();
		int newIndex = 0;
		for (let arg in func.mArgs)
		{
			if (!promoted.TryGetValue(arg, let parts))
			{
				func.ReplaceArgument(arg.mIndex, replacement, newIndex++);
				continue;
			}
			let name = scope String(arg.Name);
			replacement.mSymbols.SetName(arg, "");
			if (!arg.HasUses)
			{
				arg.ReplaceAllUsesWith(context.GetPoison(arg.mType));
				continue;
			}
			// The parts are in memory first, where loads and stores find them. Then they are promoted to values.
			let builder = scope FoldingBuilder(replacement.mFirst.mFirst) { mNoFolding = true };
			builder.mLocation = null;
			let slots = scope Dictionary<int64, AllocaInst>();
			for (let part in parts)
			{
				let newArg = replacement.mArgs[newIndex++];
				replacement.mSymbols.SetName(newArg, scope $"{name}.{part.mOffset}.val");
				let slot = new AllocaInst(context.GetPointer(layout.mAllocaAddressSpace), part.mType, builder.GetInt32(1), part.mAlign);
				builder.Insert(slot, scope $"{name}.{part.mOffset}.allc");
				builder.Insert(MemoryInst.CreateStore(newArg, slot, false, part.mAlign));
				slots[part.mOffset] = slot;
				allocas.Add(slot);
			}
			AllocaInst GetSlot(Value pointer)
			{
				var offset = APInt(layout.IndexBits(pointer.mType.AddressSpace), 0);
				pointer.StripAndAccumulateConstantOffsets(layout, ref offset, true);
				return slots[offset.SExtValue];
			}
			let work = scope List<Instruction>();
			for (let user in arg.Users)
				work.Add((.)user);
			let geps = scope List<Instruction>();
			while (!work.IsEmpty)
			{
				let inst = work.PopBack();
				if (inst.mOpcode == .GetElementPtr)
				{
					geps.Add(inst);
					for (let user in inst.Users)
						work.Add((.)user);
					continue;
				}
				let index = (inst.mOpcode == .Store) ? 1 : 0;
				inst.SetOperand(index, GetSlot(inst.GetOperand(index)));
			}
			for (let gep in geps)
			{
				gep.ReplaceAllUsesWith(context.GetPoison(gep.mType));
				gep.EraseFromParent();
			}
			arg.ReplaceAllUsesWith(context.GetPoison(arg.mType));
		}
		if (!allocas.IsEmpty)
			PromoteMem2Reg.Promote(allocas, mAnalyses.Get<DominatorTree>(replacement), mAnalyses.Get<AssumptionCache>(replacement));
		return replacement;
	}

	/// Finds what the function reads through the argument. Returns false if anything else happens to it.
	bool FindParts(Argument arg, bool isRecursive, List<Part> parts)
	{
		if (!arg.HasUses)
			return true;
		let func = arg.mFunc;
		let layout = func.mModule.mDataLayout;
		uint64 neededAlign = 1;
		uint64 neededBytes = 0;
		// A copy of its own can be written to.
		let allowsStores = arg.HasByValAttr && (arg.ParamAlign != 0);

		bool? HandleAccess(MemoryInst inst, bool isGuaranteed)
		{
			if (!inst.IsSimpleAccess)
				return false;
			var offset = APInt(layout.IndexBits(inst.Pointer.mType.AddressSpace), 0);
			if (inst.Pointer.StripAndAccumulateConstantOffsets(layout, ref offset, true) != arg)
				return null;
			let type = inst.AccessType;
			if ((offset.SignificantBits >= 64) || type.IsScalable)
				return false;
			// Could go on forever for a list.
			if (isRecursive && type.IsPointer)
				return false;
			let position = offset.SExtValue;
			Part part = null;
			for (let known in parts)
			{
				if (known.mOffset == position)
					part = known;
			}
			let isNew = part == null;
			if (isNew)
			{
				part = new .() { mOffset = position, mType = type, mAlign = inst.mAlign, mMustExecute = isGuaranteed ? inst : null };
				parts.Add(part);
			}
			if (((mMaxElements > 0) && (parts.Count > mMaxElements)) || (part.mType != type))
				return false;
			// The load would happen before the call in any case.
			if (!isGuaranteed && (isNew || (part.mAlign < inst.mAlign)))
			{
				if ((position < 0) || ((uint64)position % inst.mAlign != 0))
					return false;
				neededBytes = Math.Max(neededBytes, (uint64)position + layout.StoreSize(type));
				neededAlign = Math.Max(neededAlign, inst.mAlign);
			}
			part.mAlign = Math.Max(part.mAlign, inst.mAlign);
			return true;
		}

		for (let inst in func.mFirst.Instructions)
		{
			if ((inst.mOpcode == .Load) || (inst.mOpcode == .Store))
			{
				let result = HandleAccess((MemoryInst)inst, true);
				if (result.HasValue && !result.Value)
					return false;
			}
			if (!ValueTracking.IsGuaranteedToTransferExecutionToSuccessor(inst))
				break;
		}

		let work = scope List<Use*>();
		let visited = scope HashSet<Use*>();
		let loads = scope List<Instruction>();
		let recursiveCalls = scope HashSet<CallBase>();
		void AddUses(Value value)
		{
			for (let use in value.Uses)
			{
				if (visited.Add(use))
					work.Add(use);
			}
		}
		AddUses(arg);
		while (!work.IsEmpty)
		{
			let use = work.PopBack();
			let user = use.mUser as Instruction;
			if (user == null)
				return false;
			if (user.mOpcode == .GetElementPtr)
			{
				if (!user.HasAllConstantIndices)
					return false;
				AddUses(user);
				continue;
			}
			if ((user.mOpcode == .Load) || (allowsStores && (user.mOpcode == .Store) && (use.OperandIndex == 1)))
			{
				if (!HandleAccess((MemoryInst)user, false).Value)
					return false;
				if (user.mOpcode == .Load)
					loads.Add(user);
				continue;
			}
			// A recursive call may pass the argument on.
			let call = user as CallBase;
			if ((call == null) || (call.CalledFunction != func) || (use.mValue != arg) || (use.OperandIndex != arg.mIndex)
				|| ((mMaxElements > 0) && (parts.Count > mMaxElements)))
				return false;
			recursiveCalls.Add(call);
		}

		if (((neededBytes != 0) || (neededAlign > 1)) && !Loads.IsDereferenceableAndAligned(arg, neededAlign, APInt(64, neededBytes), layout))
		{
			for (let user in func.Users)
			{
				let call = (CallBase)user;
				if (!recursiveCalls.Contains(call) && !Loads.IsDereferenceableAndAligned(call.GetOperand(arg.mIndex), neededAlign, APInt(64, neededBytes), layout))
					return false;
			}
		}
		if (parts.IsEmpty)
			return true;
		parts.Sort(scope (a, b) => a.mOffset <=> b.mOffset);
		int64 end = parts[0].mOffset;
		for (let part in parts)
		{
			if (part.mOffset < end)
				return false;
			end = part.mOffset + (.)layout.StoreSize(part.mType);
		}
		if (allowsStores)
			return true;

		// The memory must not change before the loads.
		bool isUnmodified = true;
		for (let user in func.Users)
		{
			let call = (CallBase)user;
			if (mAnalyses.Get<AAResults>(call.Func).GetModRefInfo(call, MemoryLocation.GetForArgument(call, arg.mIndex, null)).IsMod)
			{
				isUnmodified = false;
				break;
			}
		}
		if (isUnmodified)
			return true;
		let aliases = mAnalyses.Get<AAResults>(func);
		for (let load in loads)
		{
			let location = MemoryLocation.Get(load);
			if (aliases.CanRangeModRef(load.mParent.mFirst, load, location, .Mod))
				return false;
			let before = scope List<BasicBlock>();
			let seen = scope HashSet<BasicBlock>();
			void AddPredecessors(BasicBlock block)
			{
				for (let pred in block.GetPredecessors(.. scope .()))
				{
					if (seen.Add(pred))
						before.Add(pred);
				}
			}
			AddPredecessors(load.mParent);
			while (!before.IsEmpty)
			{
				let block = before.PopBack();
				if (aliases.CanModify(block, location))
					return false;
				AddPredecessors(block);
			}
		}
		return true;
	}

	/// Returns the function that takes the place of this one, or null.
	IRFunction Promote(IRFunction func, bool isMember)
	{
		var isRecursive = isMember;
		if (func.HasFnAttribute(.Naked) || !func.mLinkage.IsLocal || func.IsVarArg || func.mAttributes.HasAnyParam(.InAlloca, ?))
			return null;
		let pointers = scope List<Argument>();
		for (let arg in func.mArgs)
		{
			if (arg.mType.IsPointer)
				pointers.Add(arg);
		}
		if (pointers.IsEmpty)
			return null;
		for (let use in func.Uses)
		{
			let call = use.mUser as CallBase;
			if ((call == null) || !call.IsCallee(use) || (call.mFunctionType != func.FunctionType) || call.IsMustTailCall)
				return null;
			isRecursive |= call.Func == func;
		}
		for (let block in func.Blocks)
		{
			if (block.TerminatingMustTailCall != null)
				return null;
		}

		let costs = mAnalyses.Get<TargetTransformInfo>(func);
		let promoted = scope Dictionary<Argument, List<Part>>();
		defer
		{
			for (let parts in promoted.Values)
				DeleteContainerAndItems!(parts);
		}
		for (let arg in pointers)
		{
			// The result need not come back in a register.
			if (arg.HasStructRetAttr)
			{
				func.RemoveParamAttr(arg.mIndex, .StructRet);
				func.AddParamAttr(arg.mIndex, .NoAlias);
				for (let user in func.Users)
				{
					let call = (CallBase)user;
					call.RemoveParamAttr(arg.mIndex, .StructRet);
					call.AddParamAttr(arg.mIndex, .NoAlias);
				}
			}
			let parts = new List<Part>();
			bool isPromotable = FindParts(arg, isRecursive, parts);
			if (isPromotable)
			{
				let types = scope List<IRType>();
				for (let part in parts)
					types.Add(part.mType);
				for (let user in func.Users)
				{
					if (!costs.AreTypesABICompatible(((CallBase)user).Func, func, types))
					{
						isPromotable = false;
						break;
					}
				}
			}
			if (isPromotable)
				promoted[arg] = parts;
			else
				DeleteContainerAndItems!(parts);
		}
		return promoted.IsEmpty ? null : DoPromotion(func, promoted);
	}

	public override PreservedAnalyses Run(CallSCC scc, AnalysisManager analyses, LazyCallGraph graph, CGSCCUpdateResult update)
	{
		mAnalyses = analyses;
		bool changed = false;
		bool isAgain;
		repeat
		{
			// What is passed now may be a pointer again.
			isAgain = false;
			for (let node in scc.mNodes)
			{
				let old = node.mFunc;
				let func = Promote(old, scc.mNodes.Count > 1);
				if (func == null)
					continue;
				isAgain = true;
				scc.mOuter.ReplaceNodeFunction(node, func);
				analyses.Clear(old);
				old.mModule.Erase(old);
				let preserved = PreservedAnalyses.CFG();
				for (let user in func.Users)
					analyses.Invalidate(((CallBase)user).Func, preserved);
				delete preserved;
			}
			changed |= isAgain;
		}
		while (isAgain);
		return .AllFunctions(changed);
	}
}
