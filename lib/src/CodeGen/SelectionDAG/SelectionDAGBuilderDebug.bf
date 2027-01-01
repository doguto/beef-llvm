// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/CodeGen/SelectionDAG/SelectionDAGBuilder.cpp (debug records)
using System;
using System.Collections;
using BeefLLVM.IR;
using BeefLLVM.Transforms.Utils;

namespace BeefLLVM.CodeGen;

extension SelectionDAGBuilder
{
	/// A debug record about a value that has no node yet.
	struct DanglingDebugInfo
	{
		public MDNode mVariable;
		public MDNode mExpression;
		public MDNode mDebugLoc;
		public int32 mOrder;
	}

	/// Whether an argument is the value of the variable or its address.
	enum ArgumentKind
	{
		case Value, Declare;
	}

	/// Upstream keeps them by value, in the order in which the values came.
	List<Value> mDanglingValues = new .() ~ delete _;
	Dictionary<Value, List<DanglingDebugInfo>> mDangling = new .() ~ DeleteDictionaryAndValues!(_);

	bool FindDebugNode(Value value, out SDValue node)
	{
		if (FindValue(value, out node))
			return true;
		// Check unused arguments map.
		return (value is Argument) && mUnusedArgNodeMap.TryGetValue(value, out node) && node.IsValid;
	}

	void HandleDebugDeclare(Value address, MDNode variable, MDNode expression, MDNode debugLoc)
	{
		// Check if address has undef value.
		if ((address == null) || (address is UndefValue) || (!address.HasUses && !(address is Argument)))
			return;
		let isParameter = variable.IsParameter || (address is Argument);
		if (!FindDebugNode(address, let node))
		{
			// If Address is an argument then try to emit its dbg value using virtual register info from the FuncInfo.ValueMap.
			EmitFuncArgumentDbgValue(address, variable, expression, debugLoc, .Declare, default);
			return;
		}
		let slot = node.mNode as FrameIndexSDNode;
		if (isParameter && (slot != null))
			// Byval parameter. We have a frame index at this point.
			mDAG.AddDbgValue(variable, expression, .FromFrameIndex(slot.mIndex), true, debugLoc, mOrder, isParameter);
		else if (address is Argument)
			// Address is an argument, so try to emit its dbg value using virtual register info from the FuncInfo.ValueMap.
			EmitFuncArgumentDbgValue(address, variable, expression, debugLoc, .Declare, node);
		else
			mDAG.AddDbgValue(variable, expression, SDDbgOperand(node), true, debugLoc, mOrder, isParameter);
	}

	/// Handles the debug records in front of an instruction.
	public void VisitDbgInfo(Instruction inst)
	{
		if (let tracked = mFuncInfo.mVarLocs)
		{
			for (let location in tracked.GetLocations(inst, .. scope .()))
			{
				let variable = tracked.GetVariable(location.mVariable).mVariable, expression = location.mExpression;
				DropDanglingDebugInfo(variable, expression);
				if (location.IsKillLocation)
				{
					HandleKillDebugValue(variable, expression, location.mDebugLoc, mOrder);
					continue;
				}
				let values = location.GetValues(.. scope .());
				if (!HandleDebugValue(values, variable, expression, location.mDebugLoc, mOrder, location.HasArgList))
					AddDanglingDebugInfo(values, variable, expression, values.Count > 1, location.mDebugLoc, mOrder);
			}
		}
		if (!inst.HasDbgRecords)
			return;
		for (let record in inst.mDbgRecords)
		{
			if (record.IsLabel)
			{
				mDAG.mDbgInfo.mLabels.Add(new SDDbgLabel() { mLabel = (MDNode)record.mArgs[0], mDebugLoc = record.DebugLoc, mOrder = mOrder });
				continue;
			}
			// The locations above replace the records.
			if (mFuncInfo.mVarLocs != null)
				continue;
			let variable = record.Variable, expression = record.Expression, debugLoc = record.DebugLoc;
			DropDanglingDebugInfo(variable, expression);
			let values = record.GetLocationValues(.. scope .());
			if (record.IsDeclare)
			{
				if (!mFuncInfo.mPreprocessedDeclares.Contains(record))
					HandleDebugDeclare(values.IsEmpty ? null : values[0], variable, expression, debugLoc);
				continue;
			}
			// A record with no locations, or with an undef one, is a kill location.
			bool isKill = values.IsEmpty;
			for (let value in values)
				isKill |= (value == null) || (value is UndefValue);
			if (isKill)
			{
				HandleKillDebugValue(variable, expression, debugLoc, mOrder);
				continue;
			}
			let isVariadic = record.Location is DIArgList;
			if (!HandleDebugValue(values, variable, expression, debugLoc, mOrder, isVariadic))
				AddDanglingDebugInfo(values, variable, expression, isVariadic, debugLoc, mOrder);
		}
	}

	void AddDanglingDebugInfo(List<Value> values, MDNode variable, MDNode expression, bool isVariadic, MDNode debugLoc, int32 order)
	{
		if (isVariadic)
		{
			// For variadic dbg_values we will now insert poison.
			// FIXME: We can potentially recover these!
			let result = new SDDbgValue(variable, expression, debugLoc, order);
			result.mIsVariadic = true;
			for (let value in values)
				result.mLocations.Add(SDDbgOperand(value.mType.mContext.GetPoison(value.mType)));
			mDAG.AddDbgValue(result);
			return;
		}
		// TODO: Dangling debug info will eventually either be resolved or produce a poison DBG_VALUE. However in the resolution case, a gap may
		// appear between the original dbg.value location and its resolved DBG_VALUE, which we should ideally fill with an extra poison DBG_VALUE.
		let value = values[0];
		if (!mDangling.TryGetValue(value, var list))
		{
			list = new .();
			mDangling.Add(value, list);
			mDanglingValues.Add(value);
		}
		list.Add(.() { mVariable = variable, mExpression = expression, mDebugLoc = debugLoc, mOrder = order });
	}

	/// A later record about the same variable makes earlier ones that wait useless.
	void DropDanglingDebugInfo(MDNode variable, MDNode expression)
	{
		for (int i < mDanglingValues.Count)
		{
			let value = mDanglingValues[i];
			let list = mDangling[value];
			// If debug info is to be dropped, run it through final checks to see whether it can be salvaged.
			for (int j = 0; j < list.Count;)
			{
				let info = list[j];
				if ((info.mVariable != variable) || !DIExpr.FragmentsOverlap(expression, info.mExpression))
				{
					j++;
					continue;
				}
				list.RemoveAt(j);
				SalvageUnresolvedDbgValue(value, info);
			}
		}
	}

	/// Now that a value has a node, handles the records that came before it.
	void ResolveDanglingDebugInfo(Value value, SDValue node)
	{
		if (!mDangling.TryGetValue(value, let list))
			return;
		for (int i < list.Count)
		{
			let info = list[i];
			if (!node.IsValid)
			{
				mDAG.AddDbgValue(info.mVariable, info.mExpression, SDDbgOperand(value.mType.mContext.GetPoison(value.mType)), false, info.mDebugLoc, info.mOrder);
				continue;
			}
			if (EmitFuncArgumentDbgValue(value, info.mVariable, info.mExpression, info.mDebugLoc, .Value, node))
				continue;
			// Increase the SDNodeOrder for the DbgValue here to make sure it is inserted after the definition of Val when emitting the instructions after
			// ISel. An alternative could be to teach ScheduleDAGSDNodes::EmitSchedule to delay the insertion properly.
			let slot = node.mNode as FrameIndexSDNode;
			mDAG.AddDbgValue(info.mVariable, info.mExpression, (slot != null) ? SDDbgOperand.FromFrameIndex(slot.mIndex) : SDDbgOperand(node), false,
				info.mDebugLoc, Math.Max(info.mOrder, node.mNode.mIROrder));
		}
		list.Clear();
	}

	/// The last attempt to say where a value is that has no node: by other values it can be computed from.
	void SalvageUnresolvedDbgValue(Value original, DanglingDebugInfo info)
	{
		// TODO: For the variadic implementation, instead of only checking the fail state of HandleDebugValue, we need know specifically which values were
		// invalid, so that we attempt to salvage only those values when processing a DIArgList.
		var expression = info.mExpression;
		bool Handle(Value value, MDNode expression)
		{
			let values = scope List<Value>();
			values.Add(value);
			return HandleDebugValue(values, info.mVariable, expression, info.mDebugLoc, info.mOrder, false);
		}
		// Can this Value can be encoded without any further work?
		if (Handle(original, expression))
			return;
		// Attempt to salvage back through as many instructions as possible. Bail if a non-instruction is seen, such as a constant expression or global
		// variable. FIXME: Further work could recover those too.
		Value value = original;
		while (true)
		{
			let inst = value as Instruction;
			if (inst == null)
				break;
			let ops = scope List<uint64>();
			let additional = scope List<Value>();
			value = Local.GetSalvageOps(inst, DIExpr.GetNumLocationOperands(expression), ops, additional);
			// If we cannot salvage any further, and haven't yet found a suitable debug expression, bail out.
			// TODO: If additional isn't empty, then the salvage can only be represented with a DBG_VALUE_LIST, so we give up. When we have support here for
			// variadic dbg_values, remove that condition.
			if ((value == null) || !additional.IsEmpty)
				break;
			// New value and expr now represent this debuginfo.
			expression = DIExpr.AppendOpsToArg(expression, ops, 0, true);
			// Some kind of simplification occurred: check whether the operand of the salvaged debug expression can be encoded in this DAG.
			if (Handle(value, expression))
				return;
		}
		// This was the final opportunity to salvage this debug information, and it couldn't be done. Place a poison DBG_VALUE at this location to
		// terminate any earlier variable location.
		mDAG.AddDbgValue(info.mVariable, expression, SDDbgOperand(original.mType.mContext.GetPoison(original.mType)), false, info.mDebugLoc, mOrder);
	}

	void HandleKillDebugValue(MDNode variable, MDNode expression, MDNode debugLoc, int32 order)
	{
		let context = variable.mContext;
		let values = scope List<Value>();
		values.Add(context.GetPoison(context.Int1Type));
		HandleDebugValue(values, variable, DIExpr.ConvertToUndef(expression), debugLoc, order, false);
	}

	/// Makes a debug value if each of the values has a place already.
	bool HandleDebugValue(List<Value> values, MDNode variable, MDNode expression, MDNode debugLoc, int32 order, bool isVariadic)
	{
		if (values.IsEmpty)
			return true;
		// Filter EntryValue locations out early.
		if (VisitEntryValueDbgValue(values, variable, expression, debugLoc))
			return true;
		let result = new SDDbgValue(variable, expression, debugLoc, order);
		result.mIsVariadic = isVariadic;
		bool isUsed = false;
		defer
		{
			if (!isUsed)
				delete result;
		}
		for (let value in values)
		{
			// Constant value.
			if ((value is ConstantInt) || (value is ConstantFP) || (value is UndefValue) || (value is ConstantPointerNull))
			{
				result.mLocations.Add(SDDbgOperand(value));
				continue;
			}
			// Look through IntToPtr constants.
			if (let constant = value as ConstantExpr)
			{
				if (constant.mOpcode == .IntToPtr)
				{
					result.mLocations.Add(SDDbgOperand(constant.GetOperand(0)));
					continue;
				}
			}
			// If the Value is a frame index, we can create a FrameIndex debug value without relying on the DAG at all.
			if (let alloca = value as AllocaInst)
			{
				if (mFuncInfo.mStaticAllocaMap.TryGetValue(alloca, let index))
				{
					result.mLocations.Add(.FromFrameIndex(index));
					continue;
				}
			}
			// Do not use GetValue in here; we don't want to generate code at this point if it hasn't been done yet.
			if (FindDebugNode(value, let node))
			{
				// Only emit func arg dbg value for non-variadic dbg.values for now.
				if (!isVariadic && EmitFuncArgumentDbgValue(value, variable, expression, debugLoc, .Value, node))
					return true;
				if (let slot = node.mNode as FrameIndexSDNode)
				{
					// Construct a FrameIndexDbgValue for FrameIndexSDNodes so we can describe stack slot locations.
					result.AddDependency(node.mNode);
					result.mLocations.Add(.FromFrameIndex(slot.mIndex));
				}
				else
					result.mLocations.Add(SDDbgOperand(node));
				continue;
			}
			// Special rules apply for the first dbg.values of parameter variables in a function. Identify them by the fact they reference Argument Values,
			// that they're parameters, and they are parameters of the current function. We need to let them dangle until they get an SDNode.
			if ((value is Argument) && variable.IsParameter && (debugLoc.GetNode("inlinedAt") == null))
				return false;
			// The value is not used in this block yet (or it would have an SDNode). We still want the value to appear for the user if possible -- if it has
			// an associated VReg, we can refer to that instead.
			if (!mFuncInfo.mValueMap.TryGetValue(value, let register))
				return false;
			// If this is a PHI node, it may be split up into several MI PHI nodes (in FunctionLoweringInfo::set).
			let registers = scope RegsForValue(TLI, Layout, register, value.mType, null);
			if (registers.mRegisters.Count > 1)
			{
				// FIXME: We could potentially support variadic dbg_values here.
				if (isVariadic)
					return false;
				uint64 offset = 0;
				var bits = DIExpr.GetFragment(expression)?.mSize ?? DebugInfo.GetVariableSize(variable) ?? 0;
				for (let (part, size) in registers.GetRegsAndSizes(TLI, .. scope .()))
				{
					// Bail out if all bits are described already.
					if (offset >= bits)
						break;
					let fragment = DIExpr.CreateFragment(expression, offset, Math.Min(bits - offset, size));
					if (fragment == null)
						continue;
					mDAG.AddDbgValue(variable, fragment, .FromRegister(part), false, debugLoc, order);
					offset += size;
				}
				return true;
			}
			// We can use simple vreg locations for variadic dbg_values as well.
			result.mLocations.Add(.FromRegister(register));
		}
		// We have created a SDDbgOperand for each Value in Values.
		isUsed = true;
		mDAG.AddDbgValue(result);
		return true;
	}

	/// Try to fixup any remaining dangling debug info -- and drop it if we can't.
	public void ResolveOrClearDbgInfo()
	{
		for (int i < mDanglingValues.Count)
		{
			let list = mDangling[mDanglingValues[i]];
			for (int j < list.Count)
				SalvageUnresolvedDbgValue(mDanglingValues[i], list[j]);
		}
		mDanglingValues.Clear();
		for (let list in mDangling.Values)
			delete list;
		mDangling.Clear();
	}

	/// Find underlying registers used for a truncated, bitcasted, or split argument, with their sizes in bits.
	static void GetUnderlyingArgRegs(List<(Register register, uint64 size)> registers, SDValue node)
	{
		switch (node.Opcode)
		{
		case ISD.CopyFromReg: registers.Add((((RegisterSDNode)node[1].mNode).mRegister, (.)node[1].Type.Bits));
		case ISD.BITCAST, ISD.AssertZext, ISD.AssertSext, ISD.TRUNCATE: GetUnderlyingArgRegs(registers, node[0]);
		case ISD.BUILD_PAIR, ISD.BUILD_VECTOR, ISD.CONCAT_VECTORS:
			for (int i < node.mNode.NumOperands)
				GetUnderlyingArgRegs(registers, node[i]);
		default:
		}
	}

	/// Helper to create DBG_INSTR_REFs or DBG_VALUEs, depending on what kind we've been asked to pursue.
	MachineInstr MakeVRegDbgValue(Register register, MDNode variable, MDNode expression, bool isIndirect, MDNode debugLoc)
	{
		// For VRegs, in instruction referencing mode, create a DBG_INSTR_REF pointing at the VReg, which will be patched up later.
		if (!register.IsVirtual || !MF.mUseDebugInstrRef)
			return MF.CreateDebugValue(debugLoc, isIndirect, .Use(register), variable, expression);
		// We don't have an "Indirect" field in DBG_INSTR_REF, fold that into the DIExpression.
		let ops = scope List<uint64>();
		ops.AddRange(scope uint64[](DIExpr.cArg, 0));
		if (isIndirect)
			ops.Add(DIExpr.cDeref);
		let inst = MF.CreateInstr(TargetOpcode.DBG_INSTR_REF, debugLoc);
		inst.Add(.Metadata(variable));
		inst.Add(.Metadata(DIExpr.Prepend(expression, ops, false)));
		inst.Use(register);
		return inst;
	}

	/// If a debug record is about an argument of the function, creates the corresponding machine instruction for it now. At the end of instruction selection,
	/// they will be inserted to the entry BB.
	/// We don't currently support this for variadic dbg_values, as they shouldn't appear for function arguments or in the prologue.
	bool EmitFuncArgumentDbgValue(Value value, MDNode variable, MDNode expression, MDNode debugLoc, ArgumentKind kind, SDValue node)
	{
		let arg = value as Argument;
		if (arg == null)
			return false;
		if (kind == .Value)
		{
			// ArgDbgValues are hoisted to the beginning of the entry block. So we should only emit as ArgDbgValue if the dbg.value intrinsic is found in the
			// entry block.
			if (mFuncInfo.mBlock != MF.FirstBlock)
				return false;
			// ArgDbgValues are hoisted to the beginning of the entry block. So we should only emit as ArgDbgValue if the dbg.value intrinsic describes a
			// variable that also is a param.
			//
			// Although, if we are at the top of the entry block already, we can still emit using ArgDbgValue. This might catch some situations when the
			// dbg.value refers to an argument that isn't used in the entry block, so any CopyToReg node would be optimized out and the only way to express
			// this DBG_VALUE is by using the physical reg (or FI) as done in this method.
			let isInputArg = variable.IsParameter && (debugLoc.GetNode("inlinedAt") == null);
			let isInPrologue = mOrder == cLowestOrder;
			if (!isInPrologue && !isInputArg)
				return false;
			// Here we assume that a function argument on IR level only can be used to describe one input parameter on source level. Notice that we allow one
			// dbg.value per IR level argument, to accommodate for structures that come in several arguments with fragments.
			// If there is no node for the value being handled, we return true to skip the normal generation of debug info, as it would kill existing debug
			// info for the parameter in case of duplicates.
			if (isInputArg)
			{
				let number = arg.mFunc.mArgs.IndexOf(arg);
				if (number >= mFuncInfo.mDescribedArgs.Count)
					mFuncInfo.mDescribedArgs.Resize(number + 1);
				else if (!isInPrologue && mFuncInfo.mDescribedArgs[number])
					return !FindValue(value, ?);
				mFuncInfo.mDescribedArgs.Add(number);
			}
		}

		bool isIndirect = false;
		// Some arguments' frame index is recorded during argument lowering.
		int? slot = mFuncInfo.GetArgumentFrameIndex(arg);
		Register register = .None;
		let parts = scope List<(Register register, uint64 size)>();
		if (!slot.HasValue && node.IsValid)
		{
			GetUnderlyingArgRegs(parts, node);
			if (parts.Count == 1)
				register = parts[0].register;
			if (register.IsVirtual)
			{
				let physical = MF.mRegInfo.GetLiveInPhysical(register);
				if (physical != 0)
					register = physical;
			}
			if (register.IsValid)
				isIndirect = kind != .Value;
			else
			{
				// Check if frame index is available.
				if (let load = SDPattern.PeekThroughBitcasts(node).mNode as LoadSDNode)
				{
					if (let address = load.BasePtr.mNode as FrameIndexSDNode)
						slot = address.mIndex;
				}
			}
		}
		if (!slot.HasValue && !register.IsValid)
		{
			// Check if ValueMap has reg number.
			if (mFuncInfo.mValueMap.TryGetValue(value, let known))
			{
				let registers = scope RegsForValue(TLI, Layout, known, value.mType, null);
				if (registers.mRegisters.Count > 1)
				{
					parts.Clear();
					registers.GetRegsAndSizes(TLI, parts);
					EmitSplitArgument(parts, value, variable, expression, debugLoc, kind);
					return true;
				}
				register = known;
				isIndirect = kind != .Value;
			}
			else if (parts.Count > 1)
			{
				// This was split due to the calling convention, and no virtual register mapping exists for the value.
				EmitSplitArgument(parts, value, variable, expression, debugLoc, kind);
				return true;
			}
			else
				return false;
		}
		mFuncInfo.mArgDbgValues.Add(slot.HasValue ? MF.CreateDebugValue(debugLoc, true, .Frame(slot.Value), variable, expression) :
			MakeVRegDbgValue(register, variable, expression, isIndirect, debugLoc));
		return true;
	}

	/// Creates a debug value for each of the registers that hold an argument.
	void EmitSplitArgument(List<(Register register, uint64 size)> parts, Value value, MDNode variable, MDNode expression, MDNode debugLoc, ArgumentKind kind)
	{
		uint64 offset = 0;
		for (let (register, size) in parts)
		{
			// If the expression is already a fragment, the current register offset+size might extend beyond the fragment. In this case, only the register
			// bits that are inside the fragment are relevant.
			var fragmentSize = size;
			let whole = DIExpr.GetFragment(expression);
			if (whole.HasValue)
			{
				// The register is entirely outside the expression fragment, so is irrelevant for debug info.
				if (offset >= whole.Value.mSize)
					break;
				fragmentSize = Math.Min(fragmentSize, whole.Value.mSize - offset);
			}
			let fragment = DIExpr.CreateFragment(expression, offset, fragmentSize);
			offset += size;
			// If a valid fragment expression cannot be created, the variable's correct value cannot be determined and so it is set as poison.
			if (fragment == null)
				mDAG.AddDbgValue(variable, expression, SDDbgOperand(value.mType.mContext.GetPoison(value.mType)), false, debugLoc, mOrder);
			else
				mFuncInfo.mArgDbgValues.Add(MakeVRegDbgValue(register, variable, fragment, kind != .Value, debugLoc));
		}
	}

	/// If the expression is about an entry value, lower it using the corresponding physical register of the associated Argument value (guaranteed to exist by
	/// the verifier).
	bool VisitEntryValueDbgValue(List<Value> values, MDNode variable, MDNode expression, MDNode debugLoc)
	{
		if ((values.Count != 1) || !DIExpr.IsEntryValue(expression))
			return false;
		// Without a register, the record is dropped.
		if (!mFuncInfo.mValueMap.TryGetValue(values[0], let register))
			return true;
		for (let liveIn in MF.mRegInfo.mLiveIns)
		{
			if ((register == liveIn.mVirtual) || (register == Register(liveIn.mPhysical)))
			{
				mDAG.AddDbgValue(variable, expression, .FromRegister(liveIn.mPhysical), false, debugLoc, mOrder);
				return true;
			}
		}
		return true;
	}
}
