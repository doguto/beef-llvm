// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/Target/X86/X86LowerAMXType.cpp
using System;
using System.Collections;
using BeefLLVM.ADT;
using BeefLLVM.Analysis;
using BeefLLVM.CodeGen;
using BeefLLVM.IR;
using BeefLLVM.Support;
using BeefLLVM.Transforms.Utils;

namespace BeefLLVM.Target;

/// Turns casts between vectors and tiles into loads and stores of tiles, whose shape comes from the instructions that use or define the tile. Without optimization
/// all tiles also go through memory between their definition and their uses, so that the fast register allocator has only short live ranges.
class X86LowerAMXType
{
	typealias Shape = (Value row, Value col);

	readonly IRFunction mFunc;
	readonly Context mContext;
	readonly TargetLibraryInfo mLibrary;
	DominatorTree mDominators ~ delete _;

	this(IRFunction func, TargetLibraryInfo library)
	{
		mFunc = func;
		mContext = func.Context;
		mLibrary = library;
	}

	public static bool Run(IRFunction func, CodeGenOptLevel level, AnalysisManager analyses)
	{
		// Arguments and constants cannot be tiles, so that an instruction must make one.
		bool found = false;
		for (var block = func.mFirst; block != null; block = block.mNext)
		{
			for (var inst = block.mFirst; inst != null; inst = inst.mNext)
				found |= IsTile(inst);
		}
		if (!found)
			return false;
		let pass = scope X86LowerAMXType(func, analyses.Get<TargetLibraryInfo>(func));
		bool changed = pass.CombineCasts();
		// There might be remaining casts.
		changed |= pass.TransformCasts();
		changed |= pass.VisitBitcasts();
		// With optnone the front end has done that already.
		if ((level == .None) && !func.HasFnAttribute(.OptimizeNone))
			changed |= pass.MakeTilesVolatile();
		return changed;
	}

	static bool IsTile(Value value) => value.mType.mKind == .X86AMX;

	static CallBase AsIntrinsic(Value value)
	{
		let inst = value as Instruction;
		return ((inst != null) && (inst.IntrinsicID != .None)) ? (CallBase)inst : null;
	}

	static bool IsVectorToTile(Value value) => (value is Instruction) && (((Instruction)value).IntrinsicID == .X86CastVectorToTile);
	static bool IsTileToVector(Value value) => (value is Instruction) && (((Instruction)value).IntrinsicID == .X86CastTileToVector);
	static bool IsCast(Value value) => IsVectorToTile(value) || IsTileToVector(value);

	/// Whether it is an intrinsic with a tile that is not a cast.
	static bool IsAMXIntrinsic(Value value)
	{
		let call = AsIntrinsic(value);
		if ((call == null) || IsCast(call))
			return false;
		if (IsTile(call))
			return true;
		for (int i < call.mNumArgs)
		{
			if (IsTile(call.GetOperand(i)))
				return true;
		}
		return false;
	}

	Constant Int16(int64 value) => mContext.GetInt(mContext.GetInt(16), (uint64)value & 0xFFFF);
	Constant Stride => mContext.GetInt(mContext.Int64Type, 64);

	/// At the beginning of the entry block.
	AllocaInst CreateAlloca(IRType type, IRType alignType)
	{
		let alloca = new AllocaInst(mContext.GetPointer(0), type, mContext.GetInt(mContext.Int32Type, 1), mFunc.mModule.mDataLayout.PreferredAlign(alignType));
		let entry = mFunc.mFirst;
		entry.Insert(alloca, entry.mFirst);
		return alloca;
	}
	AllocaInst CreateAlloca(IRType type) => CreateAlloca(type, mContext.GetSimple(.X86AMX));

	static CallBase LoadTile(FoldingBuilder builder, Shape shape, Value pointer, Value stride) =>
		builder.CallIntrinsic("llvm.x86.tileloadd64.internal", .(), scope Value[](shape.row, shape.col, pointer, stride));
	static CallBase StoreTile(FoldingBuilder builder, Shape shape, Value pointer, Value stride, Value tile) =>
		builder.CallIntrinsic("llvm.x86.tilestored64.internal", .(), scope Value[](shape.row, shape.col, pointer, stride, tile));

	Value GetRowFromCol(Instruction user, Value value, uint32 granularity)
	{
		if (let constant = value as ConstantInt)
			return Int16(constant.mValue.SExtValue / granularity);
		let builder = scope FoldingBuilder(mContext);
		if (let inst = value as Instruction)
		{
			// The row must be known before all users of the tile, and not only before this one.
			builder.SetInsertPoint(inst);
			let row = builder.Binary(.UDiv, value, Int16(4));
			((Instruction)row).MoveBefore(inst.mNext);
			return row;
		}
		var place = mFunc.mFirst.mFirst;
		while (place is AllocaInst)
			place = place.mNext;
		builder.SetInsertPoint(place);
		return builder.Binary(.UDiv, value, Int16(granularity));
	}

	/// The shape of a tile that is an operand of an intrinsic.
	Shape GetShape(CallBase call, int operand)
	{
		Value Arg(int index) => call.GetOperand(index);
		switch (call.IntrinsicID)
		{
		case .X86Tileloadd64Internal, .X86Tileloaddt164Internal, .X86Tilestored64Internal, .X86Tileloaddrs64Internal, .X86Tileloaddrst164Internal,
			.X86Tcvtrowd2psInternal, .X86Tcvtrowps2bf16hInternal, .X86Tcvtrowps2bf16lInternal, .X86Tcvtrowps2phhInternal, .X86Tcvtrowps2phlInternal,
			.X86TilemovrowInternal:
			return (Arg(0), Arg(1));
		// a * b + c
		case .X86Tcmmimfp16psInternal, .X86Tcmmrlfp16psInternal, .X86TdpbssdInternal, .X86TdpbsudInternal, .X86TdpbusdInternal, .X86TdpbuudInternal,
			.X86Tdpbf16psInternal, .X86Tdpfp16psInternal, .X86Tmmultf32psInternal, .X86Tdpbf8psInternal, .X86Tdpbhf8psInternal, .X86Tdphbf8psInternal,
			.X86Tdphf8psInternal:
			switch (operand)
			{
			case 3: return (Arg(0), Arg(1));
			case 4: return (Arg(0), Arg(2));
			case 5: return (GetRowFromCol(call, Arg(2), 4), Arg(1));
			default: return (null, null);
			}
		default: Runtime.FatalError("Expect amx intrinsics");
		}
	}

	/// The shape of the first user that has one, or null.
	Shape GetShape(PHINode phi)
	{
		var use = phi.mUseList;
		while (use != null)
		{
			let user = use.mUser;
			if (IsAMXIntrinsic(user))
				return GetShape((CallBase)user, use.OperandIndex);
			if (!IsCast(user) && !(user is PHINode))
				break;
			use = user.mUseList;
		}
		return (null, null);
	}

	/// The intrinsic that defines a tile has the shape in front.
	static Shape GetDefinedShape(User definition) => (definition.GetOperand(0), definition.GetOperand(1));

	// Bitcasts

	bool TransformBitcast(Instruction cast)
	{
		let builder = scope FoldingBuilder(cast);
		let source = cast.GetOperand(0);
		Value replacement;
		if (IsTile(cast))
		{
			let use = cast.mUseList;
			let user = AsIntrinsic(use.mUser);
			if (user == null)
				return false;
			let slot = CreateAlloca(source.mType);
			builder.Store(source, slot, mFunc.mModule.mDataLayout.ABIAlign(source.mType));
			replacement = LoadTile(builder, GetShape(user, use.OperandIndex), slot, Stride);
		}
		else
		{
			let definition = AsIntrinsic(source);
			if (definition == null)
				return false;
			let slot = CreateAlloca(cast.mType);
			StoreTile(builder, GetDefinedShape(definition), slot, Stride, source);
			replacement = builder.Load(cast.mType, slot, mFunc.mModule.mDataLayout.ABIAlign(cast.mType));
		}
		cast.ReplaceAllUsesWith(replacement);
		return true;
	}

	bool VisitBitcasts()
	{
		let dead = scope List<Instruction>();
		let order = scope List<BasicBlock>();
		GraphUtils.GetPostOrder(mFunc.mFirst, order);
		for (let block in order)
		{
			Instruction previous;
			for (var cast = block.mLast; cast != null; cast = previous)
			{
				previous = cast.mPrev;
				if (cast.mOpcode != .BitCast)
					continue;
				let source = cast.GetOperand(0);
				if (!IsTile(cast) && !IsTile(source))
					continue;
				if (!cast.HasUses)
				{
					dead.Add(cast);
					continue;
				}
				if (IsTile(cast))
				{
					let load = source as MemoryInst;
					if ((load == null) || (load.mOpcode != .Load))
					{
						if (TransformBitcast(cast))
							dead.Add(cast);
						continue;
					}
					// Load the tile itself. The vector stays if it has other users.
					let use = cast.mUseList;
					let builder = scope FoldingBuilder(mContext);
					let shape = GetShape((CallBase)use.mUser, use.OperandIndex);
					builder.SetInsertPoint(cast);
					cast.ReplaceAllUsesWith(LoadTile(builder, shape, load.GetOperand(0), Stride));
					dead.Add(cast);
					if (load.HasOneUse)
						dead.Add(load);
					continue;
				}
				Instruction store = null;
				for (let use in cast.Uses)
				{
					if ((use.mUser as Instruction)?.mOpcode == .Store)
					{
						store = (Instruction)use.mUser;
						break;
					}
				}
				if (store == null)
				{
					if (TransformBitcast(cast))
						dead.Add(cast);
					continue;
				}
				// Store the tile itself, and load the vector again if it has other users.
				let builder = scope FoldingBuilder(store);
				StoreTile(builder, GetDefinedShape((User)source), store.GetOperand(1), Stride, source);
				if (!cast.HasOneUse)
					cast.ReplaceAllUsesWith(builder.Load(cast.mType, store.GetOperand(1), mFunc.mModule.mDataLayout.ABIAlign(cast.mType)));
				dead.Add(store);
				dead.Add(cast);
			}
		}
		for (let inst in dead)
			inst.EraseFromParent();
		return !dead.IsEmpty;
	}

	// Tiles in memory

	CallBase StoreAfterDefinition(Instruction definition, Value pointer)
	{
		let builder = scope FoldingBuilder(mContext);
		builder.SetInsertPoint(definition.mParent, definition.mNext);
		return StoreTile(builder, GetDefinedShape(definition), pointer, Stride, definition);
	}

	void ReplaceWithLoad(Use* use, Value pointer, bool isPHI = false)
	{
		let tile = use.mValue;
		let definition = isPHI ? ((PHINode)tile).GetIncomingValue(0) : tile;
		let user = (Instruction)use.mUser;
		user.ReplaceUsesOfWith(tile, LoadTile(scope FoldingBuilder(user), GetDefinedShape((User)definition), pointer, Stride));
	}

	/// Stores a tile where it is defined, and loads it again for the latest of its users. Upstream wants to do that for all of them, but its loop follows the use into
	/// the list of the new value. So it only gets to the other operands of that user, and makes one more load for each. The other users are still right.
	void StoreAndReload(Instruction definition, Value pointer)
	{
		let store = StoreAfterDefinition(definition, pointer);
		for (var use = definition.mUseList; use != null; use = use.mNext)
		{
			if ((use.mUser != store) && !(use.mUser is PHINode))
				ReplaceWithLoad(use, pointer);
		}
	}

	/// All uses of tiles get them from a load, and all definitions store them at once.
	bool MakeTilesVolatile()
	{
		let vectorType = mContext.GetVector(mContext.Int32Type, 256);
		bool changed = false;
		for (var block = mFunc.mFirst; block != null; block = block.mNext)
		{
			let phis = scope List<PHINode>();
			let definitions = scope List<Instruction>();
			for (var inst = block.mFirst; inst != null; inst = inst.mNext)
			{
				if (!IsTile(inst))
					continue;
				if (let phi = inst as PHINode)
					phis.Add(phi);
				else
					definitions.Add(inst);
			}
			for (let definition in definitions)
			{
				bool isIncoming = false;
				for (let use in definition.Uses)
					isIncoming |= use.mUser is PHINode;
				if (isIncoming)
					continue;
				StoreAndReload(definition, CreateAlloca(vectorType, vectorType));
				changed = true;
			}
			for (let phi in phis)
			{
				// The incoming values share their memory with the PHI.
				let pointer = CreateAlloca(vectorType, vectorType);
				let incoming = scope List<Instruction>();
				for (int i < phi.NumIncoming)
					incoming.Add((Instruction)phi.GetIncomingValue(i));
				for (let definition in incoming)
					StoreAndReload(definition, pointer);
				while (phi.HasUses)
					ReplaceWithLoad(phi.mUseList, pointer, true);
				phi.EraseFromParent();
				changed = true;
			}
		}
		return changed;
	}

	// Casts by intrinsics

	bool CombineCastStore(CallBase cast, Instruction store)
	{
		let tile = cast.GetOperand(0);
		// TODO: Specially handle the multi-use case.
		if (!tile.HasOneUse)
			return false;
		let shape = GetDefinedShape((User)tile);
		let builder = scope FoldingBuilder(store);
		StoreTile(builder, shape, store.GetOperand(1), builder.Cast(.SExt, shape.col, mContext.Int64Type), tile);
		return true;
	}

	/// Returns whether the load can go.
	bool CombineLoadCast(CallBase cast, Instruction load)
	{
		let use = cast.mUseList;
		// TODO: If it is cast intrinsic or phi node, we can propagate the shape information through def-use chain.
		if (!IsAMXIntrinsic(use.mUser))
			return false;
		let shape = GetShape((CallBase)use.mUser, use.OperandIndex);
		let builder = scope FoldingBuilder(load);
		var pointer = load.GetOperand(0);
		if (mDominators == null)
			mDominators = new .(mFunc);
		let isEarly = mDominators.Dominates(shape.row, load) && mDominators.Dominates(shape.col, load);
		if (!isEarly)
		{
			// The shape is not known yet. Store the vector to the stack and load it in front of the cast.
			pointer = CreateAlloca(load.mType);
			builder.SetInsertPoint(load.mNext);
			builder.Store(load, pointer, mFunc.mModule.mDataLayout.ABIAlign(load.mType));
			builder.SetInsertPoint(cast);
		}
		cast.ReplaceAllUsesWith(LoadTile(builder, shape, pointer, builder.Cast(.SExt, shape.col, mContext.Int64Type)));
		return isEarly;
	}

	bool CombineTileZero(CallBase cast)
	{
		let use = cast.mUseList;
		if (!IsAMXIntrinsic(use.mUser))
			return false;
		let shape = GetShape((CallBase)use.mUser, use.OperandIndex);
		cast.ReplaceAllUsesWith(scope FoldingBuilder(cast).CallIntrinsic("llvm.x86.tilezero.internal", .(), scope Value[](shape.row, shape.col)));
		return true;
	}

	bool CombineLoadsAndStores(List<Instruction> casts)
	{
		bool changed = false;
		for (let inst in casts)
		{
			let cast = (CallBase)inst;
			if (IsTileToVector(cast))
			{
				let dead = scope List<Instruction>();
				for (let use in cast.Uses)
				{
					let store = use.mUser as Instruction;
					if ((store.mOpcode == .Store) && CombineCastStore(cast, store))
						dead.Add(store);
				}
				for (let store in dead)
					store.EraseFromParent();
				changed |= !dead.IsEmpty;
				continue;
			}
			if (cast.GetOperand(0) is ConstantAggregateZero)
			{
				changed |= CombineTileZero(cast);
				continue;
			}
			let load = cast.GetOperand(0) as Instruction;
			if ((load == null) || (load.mOpcode != .Load) || !load.HasOneUse || !CombineLoadCast(cast, load))
				continue;
			cast.SetOperand(0, null);
			load.EraseFromParent();
			changed = true;
		}
		return changed;
	}

	/// Replaces PHIs between casts back and forth by PHIs of the original type.
	///     A  ->  B    cast
	///     PHI
	///     B  ->  A    cast
	bool OptimizeCastFromPHI(CallBase cast, PHINode start, SetVector<Instruction> dead)
	{
		let sourceType = cast.GetOperand(0).mType, destType = cast.mType;
		let builder = scope FoldingBuilder(cast);
		/// Whether it casts from A to B.
		bool IsMatching(Value value, IRType from, IRType to) => (((User)value).GetOperand(0).mType == from) && (value.mType == to);

		// Find all of the A->B casts and PHI nodes.
		let phis = scope SetVector<PHINode>();
		let worklist = scope List<PHINode>();
		phis.Add(start);
		worklist.Add(start);
		while (!worklist.IsEmpty)
		{
			let phi = worklist.PopBack();
			for (int i < phi.NumIncoming)
			{
				var value = phi.GetIncomingValue(i);
				if (let constant = value as Constant)
				{
					// TODO: Other constants
					if (!(constant is UndefValue) && !constant.IsZeroValue)
						return false;
					let shape = GetShape(phi);
					// TODO: If it is not constant the row and column must dominate the new intrinsic.
					if (!(shape.row is Constant) || !(shape.col is Constant))
						return false;
					let place = phi.GetIncomingBlock(i).Terminator;
					let zero = builder.CallIntrinsic("llvm.x86.tilezero.internal", .(), scope Value[](shape.row, shape.col));
					zero.MoveBefore(place);
					let vector = builder.CallIntrinsic("llvm.x86.cast.tile.to.vector", scope IRType[](value.mType), scope Value[](zero));
					vector.MoveBefore(place);
					phi.SetIncomingValue(i, vector);
					value = vector;
				}
				if (let incoming = value as PHINode)
				{
					if (phis.Add(incoming))
						worklist.Add(incoming);
					continue;
				}
				if (!IsCast(value) || !IsMatching(value, destType, sourceType))
					return false;
			}
		}

		// All users must be something that we can rewrite, so that no old PHI is needed afterwards.
		for (let phi in phis)
		{
			for (let use in phi.Uses)
			{
				if (IsCast(use.mUser))
				{
					// Upstream compares the types like this, so that this never fails.
					if ((use.mUser.mType != destType) || (use.mUser.GetOperand(0).mType != sourceType))
						return false;
				}
				else if (!(use.mUser is PHINode) || !phis.Contains((PHINode)use.mUser))
					return false;
			}
		}

		let replacements = scope Dictionary<PHINode, PHINode>();
		for (let phi in phis)
		{
			builder.SetInsertPoint(phi);
			let replacement = builder.Phi(destType);
			replacement.ReserveOperands(phi.NumOperands);
			replacements[phi] = replacement;
		}
		for (let phi in phis)
		{
			for (int i < phi.NumIncoming)
			{
				let value = phi.GetIncomingValue(i);
				replacements[phi].AddIncoming(IsCast(value) ? ((User)value).GetOperand(0) : replacements[(PHINode)value], phi.GetIncomingBlock(i));
			}
		}
		for (let phi in phis)
		{
			for (let use in phi.Uses)
			{
				if (!IsCast(use.mUser))
					continue;
				use.mUser.ReplaceAllUsesWith(replacements[phi]);
				dead.Add((Instruction)use.mUser);
			}
		}
		return true;
	}

	bool CombineCasts()
	{
		bool changed = false;
		let toTile = scope List<Instruction>();
		let toVector = scope List<Instruction>();
		for (var block = mFunc.mFirst; block != null; block = block.mNext)
		{
			for (var inst = block.mFirst; inst != null; inst = inst.mNext)
			{
				if (IsVectorToTile(inst))
					toTile.Add(inst);
				else if (IsTileToVector(inst))
					toVector.Add(inst);
			}
		}
		// A cast back and forth
		for (let list in List<Instruction>[?](toTile, toVector))
		{
			for (let inst in list)
			{
				for (let use in inst.Uses)
				{
					if (!((list == toTile) ? IsTileToVector(use.mUser) : IsVectorToTile(use.mUser)))
						continue;
					use.mUser.ReplaceAllUsesWith(inst.GetOperand(0));
					changed = true;
				}
			}
		}
		let live = scope List<Instruction>();
		void EraseUnused(Span<Instruction> casts)
		{
			for (let inst in casts)
			{
				if (inst.HasUses)
				{
					live.Add(inst);
					continue;
				}
				inst.EraseFromParent();
				changed = true;
			}
		}
		EraseUnused(toTile);
		EraseUnused(toVector);
		changed |= CombineLoadsAndStores(live);
		EraseUnused(scope List<Instruction>(live.GetEnumerator()));

		// Casts with PHIs between them
		let phiCasts = scope List<CallBase>();
		for (var block = mFunc.mFirst; block != null; block = block.mNext)
		{
			for (var inst = block.mFirst; inst != null; inst = inst.mNext)
			{
				if (IsCast(inst) && (inst.GetOperand(0) is PHINode))
					phiCasts.Add((CallBase)inst);
			}
		}
		let dead = scope SetVector<Instruction>();
		for (let cast in phiCasts)
		{
			if (dead.Contains(cast))
				continue;
			let phi = (PHINode)cast.GetOperand(0);
			if (OptimizeCastFromPHI(cast, phi, dead))
			{
				dead.Add(phi);
				changed = true;
			}
		}
		let operands = scope List<Instruction>();
		while (!dead.IsEmpty)
		{
			let inst = dead.PopBack();
			if (!Local.IsTriviallyDead(inst, mLibrary))
				continue;
			Local.SalvageDebugInfo(inst);
			operands.Clear();
			Local.DropOperands(inst, mLibrary, operands);
			for (let operand in operands)
				dead.Add(operand);
			inst.EraseFromParent();
			changed = true;
		}
		return changed;
	}

	/// Casts through memory.
	bool TransformCast(CallBase cast)
	{
		let source = cast.GetOperand(0);
		let layout = mFunc.mModule.mDataLayout;
		let builder = scope FoldingBuilder(cast);
		if (IsTile(cast))
		{
			if (!cast.HasUses)
			{
				cast.EraseFromParent();
				return true;
			}
			let use = cast.mUseList;
			let user = AsIntrinsic(use.mUser);
			if (user == null)
				return false;
			let slot = CreateAlloca(source.mType);
			builder.Store(source, slot, layout.ABIAlign(source.mType));
			let shape = GetShape(user, use.OperandIndex);
			cast.ReplaceAllUsesWith(LoadTile(builder, shape, slot, builder.Cast(.SExt, shape.col, mContext.Int64Type)));
		}
		else
		{
			let definition = AsIntrinsic(source);
			if (definition == null)
				return false;
			let slot = CreateAlloca(cast.mType);
			let shape = GetDefinedShape(definition);
			StoreTile(builder, shape, slot, builder.Cast(.SExt, shape.col, mContext.Int64Type), source);
			cast.ReplaceAllUsesWith(builder.Load(cast.mType, slot, layout.ABIAlign(cast.mType)));
		}
		cast.EraseFromParent();
		return true;
	}

	bool TransformCasts()
	{
		let casts = scope List<CallBase>();
		for (var block = mFunc.mFirst; block != null; block = block.mNext)
		{
			for (var inst = block.mFirst; inst != null; inst = inst.mNext)
			{
				if (IsCast(inst))
					casts.Add((CallBase)inst);
			}
		}
		bool changed = false;
		for (let cast in casts)
			changed |= TransformCast(cast);
		return changed;
	}
}
