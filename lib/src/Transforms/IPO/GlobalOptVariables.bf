// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/Transforms/IPO/GlobalOpt.cpp: variables
using System;
using System.Collections;
using BeefLLVM.ADT;
using BeefLLVM.Analysis;
using BeefLLVM.IR;
using BeefLLVM.Transforms.Utils;

namespace BeefLLVM.Transforms.IPO;

extension GlobalOpt
{
	/// A place in a variable that loads and stores of one type use.
	class Part
	{
		public uint64 mOffset;
		public IRType mType;
		public Constant mInitializer;
		public bool mIsLoaded, mIsStored;
		public GlobalVariable mGlobal;
	}

	/// The variable may be all that keeps memory reachable for a leak checker.
	static bool IsLeakCheckerRoot(GlobalVariable global)
	{
		if (global.mLinkage == .Private)
			return false;
		let types = scope List<IRType>()..Add(global.mValueType);
		int limit = 20;
		while (!types.IsEmpty)
		{
			let type = types.PopBack();
			if (type.IsPointer || (type.IsVector && type.ElementType.IsPointer))
				return true;
			if (type.IsArray)
				types.Add(type.ElementType);
			else if (type.IsStruct)
			{
				if (type.mOpaque)
					return true;
				for (let inner in type.mContained)
				{
					if (inner.IsPointer)
						return true;
					if (inner.IsStruct || inner.IsArray || inner.IsVector)
						types.Add(inner);
				}
			}
			if (--limit == 0)
				return true;
		}
		return false;
	}

	bool IsAllocation(Value value)
	{
		let call = value as CallBase;
		return (call != null) && MemoryBuiltins.IsAllocation(call, LibraryOf(call.Func));
	}

	/// The value is only computed to be stored, and removing that does no harm.
	bool IsSafeComputationToRemove(Value start)
	{
		var value = start;
		while (true)
		{
			if (value is Constant)
				return true;
			if (!value.HasOneUse || !(value is Instruction))
				return false;
			let inst = (Instruction)value;
			if ((inst.mOpcode == .Load) || (inst.mOpcode == .Invoke))
				return false;
			if (IsAllocation(inst))
				return true;
			if (inst.MayHaveSideEffects)
				return false;
			if (GEPOperator.Match(inst, let gep))
			{
				if (!gep.HasAllConstantIndices)
					return false;
			}
			else if (inst.NumOperands != 1)
				return false;
			value = inst.GetOperand(0);
		}
	}

	/// Removes stores of values that are not allocated memory, or that nothing else uses.
	bool CleanUpPointerRoot(GlobalVariable global)
	{
		bool changed = false;
		let dead = scope List<(Instruction mValue, Instruction mStore)>();
		let work = scope List<User>();
		for (let user in global.Users)
			work.Add(user);
		while (!work.IsEmpty)
		{
			let user = work.PopBack();
			if (GEPOperator.Match(user, ?) && (user is Constant))
			{
				for (let inner in user.Users)
					work.Add(inner);
				continue;
			}
			let inst = user as Instruction;
			if (inst == null)
				continue;
			Value value;
			bool isRemovable;
			if (inst.mOpcode == .Store)
			{
				value = inst.GetOperand(0);
				isRemovable = value is Constant;
			}
			else if (InstCast.IsMemSetInst(inst))
			{
				value = inst.GetOperand(1);
				isRemovable = value is Constant;
			}
			else if (InstCast.IsMemTransferInst(inst))
			{
				value = inst.GetOperand(1);
				let source = value as GlobalVariable;
				isRemovable = (source != null) && source.mIsConstant;
			}
			else
				continue;
			if (isRemovable)
			{
				inst.EraseFromParent();
				changed = true;
			}
			else if ((value is Instruction) && value.HasOneUse)
				dead.Add(((Instruction)value, inst));
		}
		for (let pair in dead)
		{
			if (!IsSafeComputationToRemove(pair.mValue))
				continue;
			pair.mStore.EraseFromParent();
			var inst = pair.mValue;
			while (!IsAllocation(inst))
			{
				let source = inst.GetOperand(0) as Instruction;
				if (source == null)
					break;
				inst.EraseFromParent();
				inst = source;
			}
			inst.EraseFromParent();
			changed = true;
		}
		global.RemoveDeadConstantUsers();
		return changed;
	}

	/// Folds loads and removes stores of a variable that never changes.
	bool CleanUpConstant(GlobalVariable global)
	{
		let initializer = global.Initializer;
		bool changed = false;
		let work = scope List<User>();
		let visited = scope HashSet<User>();
		let maybeDead = scope WeakValueList();
		void AddUsers(Value value)
		{
			for (let user in value.Users)
				work.Add(user);
		}
		void Remove(Instruction inst)
		{
			for (let operand in inst.Operands)
			{
				if (operand is Instruction)
					maybeDead.Add(operand);
			}
			inst.EraseFromParent();
			changed = true;
		}
		AddUsers(global);
		while (!work.IsEmpty)
		{
			let user = work.PopBack();
			if (!visited.Add(user))
				continue;
			let opcode = user.OperatorOpcode;
			if (!opcode.HasValue)
				continue;
			switch (opcode.Value)
			{
			case .BitCast, .AddrSpaceCast, .GetElementPtr: AddUsers(user);
			case .Load:
				let load = (Instruction)user;
				var result = ConstantFolding.ConstantFoldLoadFromUniformValue(initializer, load.mType, mLayout);
				if (result == null)
				{
					var pointer = load.GetOperand(0);
					var offset = APInt(mLayout.IndexBits(pointer.mType.AddressSpace), 0);
					pointer = pointer.StripAndAccumulateConstantOffsets(mLayout, ref offset, true);
					if ((pointer is CallBase) && (pointer.IntrinsicID == .ThreadlocalAddress))
						pointer = ((User)pointer).GetOperand(0);
					if (pointer == global)
						result = ConstantFolding.ConstantFoldLoadFromConst(initializer, load.mType, offset, mLayout);
				}
				if (result != null)
				{
					load.ReplaceAllUsesWith(result);
					Remove(load);
				}
			case .Store: Remove((Instruction)user);
			case .Call:
				let call = (CallBase)user;
				if (call.IsMemSet || call.IsMemTransfer)
				{
					if (ValueTracking.GetUnderlyingObject(call.GetOperand(0)) == global)
						Remove(call);
				}
				else if (call.IntrinsicID == .ThreadlocalAddress)
					AddUsers(call);
			default:
			}
		}
		while (!maybeDead.IsEmpty)
		{
			if (let inst = maybeDead.PopBack() as Instruction)
				changed |= Local.RecursivelyDeleteTriviallyDeadInstructions(inst);
		}
		global.RemoveDeadConstantUsers();
		return changed;
	}

	// Splitting

	Value StripOffsets(Value pointer, out APInt offset)
	{
		offset = APInt(mLayout.IndexBits(pointer.mType.AddressSpace), 0);
		return pointer.StripAndAccumulateConstantOffsets(mLayout, ref offset, true);
	}

	static bool IsPointerCast(User user) => (user.OperatorOpcode == .BitCast) || (user.OperatorOpcode == .AddrSpaceCast);

	bool CollectParts(GlobalVariable global, Dictionary<uint64, Part> parts)
	{
		let work = scope List<Use*>();
		let visited = scope HashSet<Use*>();
		void AddUses(Value value)
		{
			for (let use in value.Uses)
			{
				if (visited.Add(use))
					work.Add(use);
			}
		}
		AddUses(global);
		while (!work.IsEmpty)
		{
			let use = work.PopBack();
			let user = use.mUser;
			let isGEP = GEPOperator.Match(user, let gep);
			if (IsPointerCast(user) || (isGEP && gep.HasAllConstantIndices))
			{
				AddUses(user);
				continue;
			}
			if (InstCast.IsLoadInst(user) || InstCast.IsStoreInst(user))
			{
				let isStore = InstCast.IsStoreInst(user);
				if (isStore && (use.OperandIndex == 0))
					return false;
				let pointer = StripOffsets(user.GetOperand(isStore ? 1 : 0), let offset);
				if ((pointer != global) || (offset.ActiveBits >= 64))
					return false;
				let type = isStore ? user.GetOperand(0).mType : user.mType;
				if (parts.TryAdd(offset.ZExtValue, ?, var part))
				{
					*part = new .() { mOffset = offset.ZExtValue, mType = type };
					(*part).mInitializer = ConstantFolding.ConstantFoldLoadFromConst(global.Initializer, type, offset, mLayout);
					if ((*part).mInitializer == null)
						return false;
				}
				if (((*part).mType != type) || type.IsScalable)
					return false;
				if (isStore)
					(*part).mIsStored |= user.GetOperand(0) != (*part).mInitializer;
				else
					(*part).mIsLoaded = true;
				continue;
			}
			if (!(user is Constant) || !Constant.IsSafeToDestroy((Constant)user))
				return false;
		}
		return true;
	}

	static MDNode CreateVariableExpression(MDNode variable, MDNode expression)
	{
		let context = variable.mContext;
		let node = context.CreateNode();
		node.mKind = DINodeKind.Find("DIGlobalVariableExpression");
		node.mFields = new .();
		node.mFields.Add(new DIField() { mName = "var", mNode = variable });
		node.mFields.Add(new DIField() { mName = "expr", mNode = expression });
		return context.UniqueNode(node);
	}

	/// Tells the debugger which part of the variable is in the new global.
	void TransferDebugInfo(GlobalVariable from, GlobalVariable to, uint64 fragmentOffset, uint64 fragmentSize, uint64 size)
	{
		for (let node in from.GetDebugInfo(.. scope .()))
		{
			let variable = DebugInfo.GetNode(node, "var");
			var expression = DebugInfo.GetNode(node, "expr");
			let rest = scope List<uint64>();
			if (!DIExpr.ExtractLeadingOffset(expression, let byteOffset, rest) || !rest.IsEmpty || (byteOffset < 0))
				continue;
			let offset = (uint64)byteOffset * 8;
			if (offset >= fragmentOffset + fragmentSize)
				continue;
			let variableSize = DebugInfo.GetNumber(DebugInfo.GetNode(variable, "type"), "size");
			let end = offset + variableSize;
			if ((variableSize != 0) && (end <= fragmentOffset))
				continue;
			if ((variableSize != 0) && (offset >= fragmentOffset) && (end <= fragmentOffset + fragmentSize))
				expression = DIExpr.Get(mModule.mContext, (offset != fragmentOffset) ? scope uint64[](DIExpr.cPlusUconst, (offset - fragmentOffset) / 8) : default(Span<uint64>));
			else if (fragmentSize < size)
			{
				if (offset > fragmentOffset)
					continue;
				var partSize = fragmentSize;
				if ((variableSize != 0) && (end < fragmentOffset + fragmentSize))
					partSize -= fragmentOffset + fragmentSize - end;
				if (offset != 0)
					expression = DIExpr.Get(mModule.mContext, default);
				expression = DIExpr.CreateFragment(expression, fragmentOffset - offset, partSize);
				if (expression == null)
					continue;
			}
			to.AddMetadata((.)MDKind.Dbg, CreateVariableExpression(variable, expression));
		}
	}

	/// Replaces a variable by one for each place that is accessed.
	bool Split(GlobalVariable global)
	{
		let parts = scope Dictionary<uint64, Part>();
		defer { for (let part in parts.Values) delete part; }
		if (!CollectParts(global, parts) || parts.IsEmpty)
			return false;
		let sorted = scope List<Part>();
		int numUsed = 0;
		for (let part in parts.Values)
		{
			sorted.Add(part);
			if (part.mIsLoaded && part.mIsStored)
				numUsed++;
		}
		if (((sorted.Count == 1) && (sorted[0].mType == global.mValueType)) || (numUsed > 16))
			return false;
		sorted.Sort(scope (a, b) => a.mOffset <=> b.mOffset);
		uint64 end = 0;
		for (let part in sorted)
		{
			if (part.mOffset < end)
				return false;
			end = part.mOffset + mLayout.AllocSize(part.mType);
		}
		if (end > mLayout.AllocSize(global.mValueType))
			return false;

		let align = (global.mAlign != 0) ? global.mAlign : mLayout.ABIAlign(global.mValueType);
		let size = mLayout.SizeInBits(global.mValueType);
		for (let part in sorted)
		{
			let name = scope $"{global.Name}.{@part.Index}";
			part.mGlobal = mModule.InsertGlobal(global, part.mType, false, .Internal, part.mInitializer, name, global.mType.AddressSpace);
			part.mGlobal.CopyAttributesFrom(global);
			part.mGlobal.mAlign = (part.mOffset == 0) ? align : Math.Min(align, part.mOffset & (0 - part.mOffset));
			TransferDebugInfo(global, part.mGlobal, part.mOffset * 8, mLayout.AllocSize(part.mType) * 8, size);
		}

		let work = scope List<User>();
		let visited = scope HashSet<User>();
		let dead = scope WeakValueList();
		void AddUsers(Value value)
		{
			for (let user in value.Users)
			{
				if (visited.Add(user))
					work.Add(user);
			}
		}
		AddUsers(global);
		while (!work.IsEmpty)
		{
			let user = work.PopBack();
			if (IsPointerCast(user) || GEPOperator.Match(user, ?))
			{
				AddUsers(user);
				if (user is Instruction)
					dead.Add(user);
				continue;
			}
			let access = user as MemoryInst;
			if (access == null)
				continue;
			let index = (access.mOpcode == .Store) ? 1 : 0;
			StripOffsets(access.GetOperand(index), let offset);
			let part = parts[offset.ZExtValue];
			let accessAlign = Local.GetOrEnforceKnownAlignment(part.mGlobal, mLayout.PreferredAlign(part.mType), mLayout, access);
			access.SetOperand(index, part.mGlobal);
			access.mAlign = accessAlign;
		}
		while (!dead.IsEmpty)
		{
			if (let inst = dead.PopBack() as Instruction)
				Local.RecursivelyDeleteTriviallyDeadInstructions(inst);
		}
		global.RemoveDeadConstantUsers();
		Erase(global);
		return true;
	}

	// Pointers that are null until one value is stored

	/// Every use of the value traps if it is null, apart from comparisons of loads with null.
	static bool AllUsesTrapIfNull(Value value, HashSet<Value> phis)
	{
		for (let user in value.Users)
		{
			let inst = user as Instruction;
			if ((inst != null) && IRFunction.IsNullPointerDefined(inst.Func))
				return false;
			if (inst == null)
				return false;
			switch (inst.mOpcode)
			{
			case .Load:
			case .Store:
				if (inst.GetOperand(0) == value)
					return false;
			case .Call, .Invoke:
				if (((CallBase)inst).Callee != value)
					return false;
			case .AddrSpaceCast, .GetElementPtr:
				if (!AllUsesTrapIfNull(inst, phis))
					return false;
			case .PHI:
				if (phis.Add(inst) && !AllUsesTrapIfNull(inst, phis))
					return false;
			case .ICmp:
				if (((CmpInst)inst).mPredicate.IsSigned || !InstCast.IsLoadInst(inst.GetOperand(0)) || !(inst.GetOperand(1) is ConstantPointerNull))
					return false;
			default: return false;
			}
		}
		return true;
	}

	static bool AllUsesOfLoadsTrapIfNull(GlobalVariable global)
	{
		let work = scope List<Value>()..Add(global);
		while (!work.IsEmpty)
		{
			let pointer = work.PopBack();
			for (let user in pointer.Users)
			{
				if (InstCast.IsLoadInst(user))
				{
					if (!((Instruction)user).IsSimpleAccess || !AllUsesTrapIfNull(user, scope .()))
						return false;
				}
				else if (InstCast.IsStoreInst(user))
				{
					if (!((Instruction)user).IsSimpleAccess || (user.GetOperand(1) != pointer))
						return false;
				}
				else if (user is ConstantExpr)
				{
					if (user.StripPointerCasts() != global)
						return false;
					work.Add(user);
				}
				else
					return false;
			}
		}
		return true;
	}

	/// Replaces uses that would trap if the value were null.
	static bool ReplaceTrappingUses(Value value, Constant replacement)
	{
		bool changed = false;
		let users = scope List<Instruction>();
		for (let user in value.Users)
			users.Add((Instruction)user);
		for (let inst in users)
		{
			if (IRFunction.IsNullPointerDefined(inst.Func))
				return false;
			switch (inst.mOpcode)
			{
			case .Load:
				inst.SetOperand(0, replacement);
				changed = true;
			case .Store:
				if (inst.GetOperand(1) == value)
				{
					inst.SetOperand(1, replacement);
					changed = true;
				}
			case .Call, .Invoke:
				let call = (CallBase)inst;
				if (call.Callee != value)
					continue;
				call.SetCalledOperand(replacement);
				changed = true;
				for (int i < call.mNumArgs)
				{
					if (call.GetOperand(i) == value)
						call.SetOperand(i, replacement);
				}
			case .AddrSpaceCast:
				changed |= ReplaceTrappingUses(inst, ConstantExpr.Cast(.AddrSpaceCast, replacement, inst.mType));
				if (!inst.HasUses)
				{
					inst.EraseFromParent();
					changed = true;
				}
			case .GetElementPtr:
				let indices = scope List<Constant>();
				for (int i = 1; i < inst.NumOperands; i++)
				{
					if (let index = inst.GetOperand(i) as Constant)
						indices.Add(index);
				}
				if (indices.Count == inst.NumOperands - 1)
					changed |= ReplaceTrappingUses(inst, ConstantExpr.GetElementPtr(((GetElementPtrInst)inst).mSourceType, replacement, indices));
				if (!inst.HasUses)
				{
					inst.EraseFromParent();
					changed = true;
				}
			default:
			}
		}
		return changed;
	}

	/// Only this value and null are ever stored, so what is loaded and used as a pointer is the value.
	bool ReplaceTrappingUsesOfLoads(GlobalVariable global, Constant stored)
	{
		bool changed = false, onlyStoresLeft = true;
		for (let user in global.Users)
		{
			if (InstCast.IsLoadInst(user))
			{
				changed |= ReplaceTrappingUses(user, stored);
				if (user.HasUses)
					onlyStoresLeft = false;
				else
				{
					((Instruction)user).EraseFromParent();
					changed = true;
				}
			}
			else if (!InstCast.IsStoreInst(user))
				onlyStoresLeft = false;
		}
		if (onlyStoresLeft)
		{
			if (IsLeakCheckerRoot(global))
				changed |= CleanUpPointerRoot(global);
			else
			{
				CleanUpConstant(global);
				changed = true;
			}
			if (!global.HasUses)
			{
				Erase(global);
				changed = true;
			}
		}
		return changed;
	}

	void FoldUsersOf(Value value, TargetLibraryInfo library)
	{
		let users = scope List<Instruction>();
		let seen = scope HashSet<Instruction>();
		for (let user in value.Users)
		{
			let inst = user as Instruction;
			if ((inst != null) && seen.Add(inst))
				users.Add(inst);
		}
		for (let inst in users)
		{
			let constant = ConstantFolding.ConstantFoldInstruction(inst, mLayout, library);
			if (constant == null)
				continue;
			inst.ReplaceAllUsesWith(constant);
			if (Local.IsTriviallyDead(inst, library))
				inst.EraseFromParent();
		}
	}

	/// Turns the memory that the call allocates into a variable, and the pointer into a flag that tells whether there was a call.
	void ReplaceAllocation(GlobalVariable global, CallBase call, uint64 size, Constant initial, TargetLibraryInfo library)
	{
		let context = mModule.mContext;
		let type = context.GetArray(context.Int8Type, size);
		let memory = mModule.InsertGlobal(null, type, false, .Internal, context.GetUndef(type), scope $"{global.Name}.body");
		memory.mThreadLocal = global.mThreadLocal;
		if (!(initial is UndefValue))
		{
			let builder = scope FoldingBuilder(call.mNext);
			builder.MemSet(memory, initial, builder.GetInt64(size), 0);
		}
		call.ReplaceAllUsesWith(memory);

		let flag = mModule.InsertGlobal(global, context.Int1Type, false, .Internal, ConstantInt.False(context), scope $"{global.Name}.init", global.mType.AddressSpace);
		flag.mThreadLocal = global.mThreadLocal;
		bool isFlagUsed = false;
		let accesses = scope List<MemoryInst>();
		let work = scope List<Value>()..Add(global);
		while (!work.IsEmpty)
		{
			for (let user in work.PopBack().Users)
			{
				if (user is ConstantExpr)
					work.Add(user);
				else
					accesses.Add((MemoryInst)user);
			}
		}
		for (let access in accesses)
		{
			let builder = scope FoldingBuilder(access);
			if (access.mOpcode == .Store)
			{
				let store = builder.Store(context.GetBool(!(access.GetOperand(0) is ConstantPointerNull)), flag, 1);
				store.CopyAtomicity(access);
				store.DebugLoc = access.DebugLoc;
				access.EraseFromParent();
				continue;
			}
			while (access.HasUses)
			{
				let use = access.mUseList;
				let compare = use.mUser as CmpInst;
				if (compare == null)
				{
					use.Set(memory);
					continue;
				}
				let load = builder.Load(context.Int1Type, flag, 1, scope $"{flag.Name}.val");
				load.CopyAtomicity(access);
				load.DebugLoc = access.DebugLoc;
				isFlagUsed = true;
				Value result = load;
				switch (compare.mPredicate)
				{
				case .IULT: result = ConstantInt.False(context);
				case .IUGE: result = ConstantInt.True(context);
				case .IULE, .IEQ:
					let not = Instruction.CreateXor(load, ConstantInt.True(context), "notinit");
					compare.mParent.Insert(not, compare);
					not.DebugLoc = compare.DebugLoc;
					result = not;
				default:
				}
				compare.ReplaceAllUsesWith(result);
				compare.EraseFromParent();
			}
			access.EraseFromParent();
		}
		if (!isFlagUsed)
		{
			while (flag.HasUses)
				((Instruction)flag.mUseList.mUser).EraseFromParent();
			Erase(flag);
		}
		Erase(global);
		call.EraseFromParent();
		FoldUsersOf(memory, library);
	}

	/// The allocation is only accessed, compared and stored to the variable.
	static bool IsOnlyStoredTo(CallBase call, GlobalVariable global)
	{
		let work = scope List<Value>()..Add(call);
		while (!work.IsEmpty)
		{
			let value = work.PopBack();
			for (let user in value.Users)
			{
				let inst = user as Instruction;
				if (inst == null)
					return false;
				switch (inst.mOpcode)
				{
				case .Load, .ICmp, .FCmp:
				case .Store:
					if ((inst.GetOperand(0) == value) && (inst.GetOperand(1).StripPointerCasts() != global))
						return false;
				case .GetElementPtr: work.Add(inst);
				default: return false;
				}
			}
		}
		return true;
	}

	bool TryReplaceAllocation(GlobalVariable global, CallBase call)
	{
		let library = LibraryOf(call.Func);
		if (!MemoryBuiltins.IsRemovableAlloc(call, library))
			return false;
		let initial = MemoryBuiltins.GetInitialValue(call, library, mModule.mContext.Int8Type);
		if (initial == null)
			return false;
		if (!MemoryBuiltins.GetObjectSize(call, mLayout, library, false, false, let size) || (size >= 2048))
			return false;
		if (!AllUsesOfLoadsTrapIfNull(global) || !IsOnlyStoredTo(call, global))
			return false;
		ReplaceAllocation(global, call, size, initial, library);
		return true;
	}

	bool OptimizeOnceStored(GlobalVariable global, Value stored)
	{
		let initializer = global.Initializer;
		if (!initializer.mType.IsPointer || !initializer.IsNullValue || !stored.mType.IsPointer || (initializer.mType.AddressSpace != 0))
			return false;
		if (let constant = stored as Constant)
			return ReplaceTrappingUsesOfLoads(global, constant);
		return IsAllocation(stored) && InstCast.IsCallInst(stored) && TryReplaceAllocation(global, (CallBase)stored);
	}

	/// The variable only holds its initializer or one other constant, so one bit is enough.
	bool ShrinkToBoolean(GlobalVariable global, Constant other)
	{
		let context = mModule.mContext;
		let type = global.mValueType;
		if (type.IsIntegerOf(1) || type.IsFloatingPoint || type.IsPointer || type.IsVector)
			return false;
		for (let user in global.Users)
		{
			let access = user as MemoryInst;
			if ((access == null) || ((access.mOpcode != .Load) && (access.mOpcode != .Store)))
				return false;
			if (((access.mOpcode == .Load) ? access.mType : access.GetOperand(0).mType) != type)
				return false;
		}
		let flag = mModule.InsertGlobal(global, context.Int1Type, false, .Internal, ConstantInt.False(context), scope $"{global.Name}.b", global.mType.AddressSpace);
		flag.CopyAttributesFrom(global);
		let initial = global.Initializer;

		bool isZeroOne = false, isPlainDebugInfo = true;
		let number = other as ConstantInt;
		if ((number != null) && (number.mValue.ActiveBits <= 64))
		{
			isZeroOne = initial.IsNullValue && number.mValue.IsOne;
			let first = initial as ConstantInt;
			if ((first != null) && (first.mValue.ActiveBits <= 64))
			{
				isPlainDebugInfo = false;
				for (let node in global.GetDebugInfo(.. scope .()))
				{
					// The value is flag * (other - first) + first.
					const uint64 cDerefSize = 0x94;
					const uint64 cMul = 0x1E;
					const uint64 cStackValue = 0x9F;
					const uint64 cFragment = 0x1000;
					let ops = scope List<uint64>();
					ops.AddRange(scope uint64[](cDerefSize, mLayout.AllocSize(context.Int1Type), DIExpr.cConstu, number.ZExtValue &- first.ZExtValue, cMul, DIExpr.cConstu,
						first.ZExtValue, DIExpr.cPlus));
					let elements = DIExpr.GetElements(DebugInfo.GetNode(node, "expr"), .. scope .());
					bool needsStackValue = true;
					for (int i = 0; i < elements.Count; )
					{
						let next = i + 1 + DIExpressionText.NumArgs(elements[i]);
						if (needsStackValue && (elements[i] == cStackValue))
							needsStackValue = false;
						else if (needsStackValue && (elements[i] == cFragment))
						{
							ops.Add(cStackValue);
							needsStackValue = false;
						}
						ops.AddRange(elements.GetRange(i, next - i));
						i = next;
					}
					if (needsStackValue)
						ops.Add(cStackValue);
					flag.AddMetadata((.)MDKind.Dbg, CreateVariableExpression(DebugInfo.GetNode(node, "var"), DIExpr.Get(context, ops)));
				}
			}
		}
		if (isPlainDebugInfo)
		{
			for (let node in global.GetDebugInfo(.. scope .()))
				flag.AddMetadata((.)MDKind.Dbg, node);
		}

		MemoryInst LoadFlag(MemoryInst from)
		{
			let builder = scope FoldingBuilder(from);
			let load = builder.Load(context.Int1Type, flag, 1, scope $"{from.Name}.b");
			load.CopyAtomicity(from);
			load.DebugLoc = from.DebugLoc;
			return load;
		}
		while (global.HasUses)
		{
			let access = (MemoryInst)global.mUseList.mUser;
			let builder = scope FoldingBuilder(access);
			if (access.mOpcode == .Store)
			{
				let stored = access.GetOperand(0);
				Value value;
				if ((stored == other) || (stored == initial))
					value = context.GetBool(stored == other);
				else if (InstCast.IsLoadInst(stored))
					value = LoadFlag((MemoryInst)stored);
				else
					value = ((User)stored).GetOperand(0); // The load has been replaced already.
				let store = builder.Store(value, flag, 1);
				store.CopyAtomicity(access);
				store.DebugLoc = access.DebugLoc;
			}
			else
			{
				let load = LoadFlag(access);
				Instruction result;
				if (isZeroOne)
					result = new Instruction(.ZExt, access.mType, load);
				else
					result = Instruction.CreateSelect(load, other, initial);
				access.mParent.Insert(result, access);
				if (!isZeroOne && access.Func.HasPositiveEntryCount)
					result.SetMetadata((.)MDKind.Prof, context.GetTuple(context.GetMDString("unknown"), context.GetMDString("globalopt")));
				result.TakeName(access);
				result.DebugLoc = access.DebugLoc;
				access.ReplaceAllUsesWith(result);
			}
			access.EraseFromParent();
		}
		flag.TakeName(global);
		Erase(global);
		return true;
	}

	// Variables that one function uses

	/// Every load in the function comes after a store that covers it.
	bool IsDeadOnEntry(IRFunction func, GlobalVariable global)
	{
		let loads = scope List<Instruction>();
		let stores = scope List<Instruction>();
		for (let user in global.Users)
		{
			if (InstCast.IsLoadInst(user))
				loads.Add((Instruction)user);
			else if (InstCast.IsStoreInst(user))
				stores.Add((Instruction)user);
			else
				return false;
		}
		let tree = mAnalyses.Get<DominatorTree>(func);
		if (loads.Count * stores.Count > 100)
			return false;
		for (let load in loads)
		{
			let size = mLayout.StoreSize(load.mType);
			bool isCovered = false;
			for (let store in stores)
			{
				if (tree.Dominates(store, load) && (size <= mLayout.StoreSize(store.GetOperand(0).mType)))
				{
					isCovered = true;
					break;
				}
			}
			if (!isCovered)
				return false;
		}
		return true;
	}

	/// Loads after the only store get the constant that it stores.
	bool ForwardStore(GlobalVariable global, MemoryInst store)
	{
		let stored = store.GetOperand(0);
		if (!(stored is Constant))
			return false;
		let func = store.Func;
		bool changed = false;
		let loads = scope List<Instruction>();
		for (let user in global.Users)
		{
			let load = InstCast.AsLoadInst(user);
			if ((load != null) && (load.Func == func) && (load.mType == stored.mType) && load.IsSimpleAccess)
				loads.Add(load);
		}
		if (loads.IsEmpty)
			return false;
		let tree = mAnalyses.Get<DominatorTree>(func);
		for (let load in loads)
		{
			if (!tree.Dominates(store, load))
				continue;
			load.ReplaceAllUsesWith(stored);
			load.EraseFromParent();
			changed = true;
		}
		return changed;
	}

	void Localize(GlobalVariable global, IRFunction func)
	{
		let first = func.mFirst.mFirst;
		let type = global.mValueType;
		let context = mModule.mContext;
		let alloca = new AllocaInst(context.GetPointer(mLayout.mAllocaAddressSpace), type, ConstantInt.Get(context.Int32Type, 1), mLayout.PreferredAlign(type));
		func.mFirst.Insert(alloca, first, true);
		func.mSymbols.SetName(alloca, global.Name);
		if (!(global.Initializer is UndefValue))
			func.mFirst.Insert(MemoryInst.CreateStore(global.Initializer, alloca, false, mLayout.ABIAlign(type)), first, true);
		global.ReplaceAllUsesWith(alloca);
		Erase(global);
	}

	bool ProcessInternal(GlobalVariable start, GlobalStatus status)
	{
		var global = start;
		let user = status.mHasMultipleAccessingFunctions ? null : status.mAccessingFunction;
		let type = global.mValueType;
		if ((user != null) && IsSingleValueType(type) && (global.mType.AddressSpace == mLayout.mAllocaAddressSpace) && !global.mExternallyInitialized &&
			user.HasFnAttribute(.NoRecurse) && IsDeadOnEntry(user, global))
		{
			Localize(global, user);
			return true;
		}
		bool changed = false;
		if (!status.mIsLoaded)
		{
			changed = IsLeakCheckerRoot(global) ? CleanUpPointerRoot(global) : CleanUpConstant(global);
			if (!global.HasUses)
			{
				Erase(global);
				changed = true;
			}
			return changed;
		}
		if (status.mStored <= .InitializerStored)
		{
			if (status.mOrdering == .NotAtomic)
			{
				global.mIsConstant = true;
				changed = true;
			}
			changed |= CleanUpConstant(global);
			if (!global.HasUses)
			{
				Erase(global);
				return true;
			}
		}
		if (!IsSingleValueType(type) && Split(global))
			return true;
		let stored = status.StoredOnceValue;
		if ((status.mStored != .StoredOnce) || (stored == null))
			return changed;
		// Unsupported targets decide by themselves which address spaces allow initializers.
		mAnalyses.Get<TargetTransformInfo>(status.mStoredOnceStore.Func);
		let constant = stored as Constant;
		if ((constant != null) && (global.mType.AddressSpace == 0) && (global.Initializer is UndefValue) && (mLayout.AllocSize(constant.mType) == mLayout.AllocSize(type)))
		{
			if (constant.mType == type)
				global.Initializer = constant;
			else
			{
				let replacement = mModule.InsertGlobal(global, constant.mType, global.mIsConstant, global.mLinkage, constant, "", global.mType.AddressSpace);
				replacement.TakeName(global);
				replacement.CopyAttributesFrom(global);
				global.ReplaceAllUsesWith(replacement);
				Erase(global);
				global = replacement;
			}
			CleanUpConstant(global);
			if (!global.HasUses)
				Erase(global);
			return true;
		}
		if (OptimizeOnceStored(global, stored))
			return true;
		if ((status.mNumStores == 1) && ForwardStore(global, status.mStoredOnceStore))
			return true;
		if ((constant != null) && (status.mOrdering == .NotAtomic) && ShrinkToBoolean(global, constant))
			return true;
		return changed;
	}

	static bool IsSingleValueType(IRType type) => type.IsInteger || type.IsFloatingPoint || type.IsPointer || type.IsVector;

	bool ProcessGlobal(GlobalValue global)
	{
		if (global.Name.StartsWith("llvm."))
			return false;
		let status = scope GlobalStatus();
		if (!status.Analyze(global))
			return false;
		bool changed = false;
		if (!status.mIsCompared && (global.mUnnamedAddr != .Global))
		{
			let kind = global.mLinkage.IsLocal ? UnnamedAddr.Global : UnnamedAddr.Local;
			if (global.mUnnamedAddr != kind)
			{
				global.mUnnamedAddr = kind;
				changed = true;
			}
		}
		let variable = global as GlobalVariable;
		if ((variable == null) || !variable.mLinkage.IsLocal || variable.mIsConstant || (variable.Initializer == null))
			return changed;
		return ProcessInternal(variable, status) || changed;
	}

	bool OptimizeVariables()
	{
		bool changed = false;
		for (let global in scope List<GlobalVariable>(mModule.mGlobals.GetEnumerator()))
		{
			if (!global.HasName && !global.IsDeclaration && !global.mLinkage.IsLocal)
				global.mLinkage = .Internal;
			if (let initializer = global.Initializer)
			{
				let folded = ConstantFolding.ConstantFoldConstant(initializer, mLayout);
				if (folded != initializer)
					global.Initializer = folded;
			}
			if (DeleteIfDead(global))
			{
				changed = true;
				continue;
			}
			changed |= ProcessGlobal(global);
		}
		return changed;
	}
}
