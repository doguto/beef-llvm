// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/include/llvm/IR/Operator.h, llvm/lib/IR/Operator.cpp and of the pointer queries in llvm/lib/IR/Value.cpp
using System;
using System.Collections;
using BeefLLVM.ADT;
using BeefLLVM.Support;

namespace BeefLLVM.IR;

/// A getelementptr, either an instruction or a constant expression.
struct GEPOperator
{
	public User mUser;
	public IRType mSourceType;
	public InstFlags mFlags;

	/// Fails for other values.
	public static bool Match(Value value, out GEPOperator gep)
	{
		gep = default;
		if (let inst = value as GetElementPtrInst)
			gep = .() { mUser = inst, mSourceType = inst.mSourceType, mFlags = inst.mFlags };
		else if (let expr = value as ConstantExpr)
		{
			if (expr.mOpcode != .GetElementPtr)
				return false;
			gep = .() { mUser = expr, mSourceType = expr.mSourceType, mFlags = expr.mFlags };
		}
		else
			return false;
		return true;
	}

	public Value Pointer => mUser.GetOperand(0);
	public int NumIndices => mUser.NumOperands - 1;
	public Value GetIndex(int index) => mUser.GetOperand(index + 1);
	public bool IsInBounds => mFlags.HasFlag(.InBounds);

	public bool HasAllConstantIndices
	{
		get
		{
			for (int i < NumIndices)
			{
				if (!(GetIndex(i) is ConstantInt))
					return false;
			}
			return true;
		}
	}

	public bool HasAllZeroIndices
	{
		get
		{
			for (int i < NumIndices)
			{
				let index = GetIndex(i) as ConstantInt;
				if ((index == null) || !index.mValue.IsZero)
					return false;
			}
			return true;
		}
	}

	/// Adds the distance from the base pointer. Fails when it is not constant. The offset has the width of indices.
	public bool AccumulateConstantOffset(DataLayout layout, ref APInt offset)
	{
		let indices = scope List<Value>();
		for (int i < NumIndices)
			indices.Add(GetIndex(i));
		return AccumulateConstantOffset(mSourceType, indices, layout, ref offset);
	}

	/// Splits the distance from the base pointer into products of an index and a scale, and a constant. Fails for scalable
	/// types and vectors of structs. The offset has the width of indices.
	public bool CollectOffset(DataLayout layout, List<(Value index, APInt scale)> variable, ref APInt offset)
	{
		let width = offset.Width;
		var type = mSourceType;
		for (int i < NumIndices)
		{
			let container = type;
			let isStruct = (i > 0) && container.IsStruct;
			let index = GetIndex(i);
			var constant = index as ConstantInt;
			if ((constant != null) && !constant.mType.IsInteger)
				constant = null;
			if (i > 0)
			{
				if (isStruct && (constant == null))
					return false;
				type = container.GetTypeAtIndex(isStruct ? constant.ZExtValue : 0);
			}
			if ((constant != null) && constant.IsNullValue)
				continue;
			if (type.IsScalable)
				return false;
			if (isStruct)
			{
				offset += APInt(width, layout.GetStructLayout(container).mOffsets[(int)constant.ZExtValue]);
				continue;
			}
			// Elements of a vector lie as close as their size allows.
			let stride = APInt(width, container.IsVector && (i > 0) ? layout.StoreSize(type) : layout.AllocSize(type));
			if (constant != null)
			{
				offset += constant.mValue.SExtOrTrunc(width) * stride;
				continue;
			}
			if (stride.IsZero)
				continue;
			int known = 0;
			while ((known < variable.Count) && (variable[known].index != index))
				known++;
			if (known == variable.Count)
				variable.Add((index, stride));
			else
				variable[known].scale += stride;
		}
		return true;
	}

	public static bool AccumulateConstantOffset(IRType sourceType, Span<Value> indices, DataLayout layout, ref APInt offset)
	{
		let width = offset.Width;
		var type = sourceType;
		for (int i < indices.Length)
		{
			let isStruct = (i > 0) && type.IsStruct;
			let container = type;
			let index = indices[i] as ConstantInt;
			if ((index == null) || !index.mType.IsInteger)
				return false;
			if (i > 0)
				type = isStruct ? container.GetTypeAtIndex(index.ZExtValue) : container.GetTypeAtIndex(0);
			if (index.IsNullValue)
				continue;
			if (type.IsScalable)
				return false;
			if (isStruct)
				offset += APInt(width, layout.GetStructLayout(container).mOffsets[(int)index.ZExtValue]);
			else
			{
				// Elements of a vector lie as close as their size allows.
				let stride = container.IsVector && (i > 0) ? layout.StoreSize(type) : layout.AllocSize(type);
				offset += index.mValue.SExtOrTrunc(width) * APInt(width, stride);
			}
		}
		return true;
	}
}

extension Value
{
	/// The opcode of an instruction or constant expression.
	public Opcode? OperatorOpcode
	{
		get
		{
			if (let inst = this as Instruction)
				return inst.mOpcode;
			if (let expr = this as ConstantExpr)
				return expr.mOpcode;
			return null;
		}
	}

	enum StripKind
	{
		/// Casts and GEPs with only zero indices.
		ZeroIndices,
		/// The same, and what an alias stands for.
		ZeroIndicesAndAliases,
		/// The same without address space casts.
		ZeroIndicesSameRepresentation,
		/// Also phi nodes with one entry and invariant group intrinsics.
		ForAliasAnalysis,
		InBoundsConstantIndices,
		InBounds
	}

	Value Strip(StripKind kind)
	{
		if (!mType.IsPointer)
			return this;
		// Unreachable code may contain cycles.
		let visited = scope HashSet<Value>();
		visited.Add(this);
		var value = this;
		repeat
		{
			let opcode = value.OperatorOpcode;
			if (GEPOperator.Match(value, let gep))
			{
				if (kind <= .ForAliasAnalysis)
				{
					if (!gep.HasAllZeroIndices)
						return value;
				}
				else if (!gep.IsInBounds || ((kind == .InBoundsConstantIndices) && !gep.HasAllConstantIndices))
					return value;
				value = gep.Pointer;
			}
			else if (opcode == .BitCast)
			{
				let source = ((User)value).GetOperand(0);
				if (!source.mType.IsPointer)
					return value;
				value = source;
			}
			else if ((opcode == .AddrSpaceCast) && (kind != .ZeroIndicesSameRepresentation))
				value = ((User)value).GetOperand(0);
			else if ((kind == .ZeroIndicesAndAliases) && (value is GlobalIndirect) && !((GlobalIndirect)value).mIsIFunc)
				value = ((User)value).GetOperand(0);
			else if ((kind == .ForAliasAnalysis) && (opcode == .PHI) && (((PHINode)value).NumIncoming == 1))
				value = ((PHINode)value).GetIncomingValue(0);
			else
			{
				let call = value as CallBase;
				if (call == null)
					return value;
				let returned = call.ReturnedArgument;
				if (returned != null)
					value = returned;
				else if ((kind == .ForAliasAnalysis) && call.IsLaunderOrStripInvariantGroup)
					value = call.GetOperand(0);
				else
					return value;
			}
		}
		while (visited.Add(value));
		return value;
	}

	public Value StripPointerCasts() => Strip(.ZeroIndices);
	public Value StripPointerCastsAndAliases() => Strip(.ZeroIndicesAndAliases);
	public Value StripPointerCastsSameRepresentation() => Strip(.ZeroIndicesSameRepresentation);
	public Value StripPointerCastsForAliasAnalysis() => Strip(.ForAliasAnalysis);
	public Value StripInBoundsConstantOffsets() => Strip(.InBoundsConstantIndices);
	public Value StripInBoundsOffsets() => Strip(.InBounds);

	/// Follows casts and constant offsets, which are added to offset. The offset has the width of indices of this pointer.
	public Value StripAndAccumulateConstantOffsets(DataLayout layout, ref APInt offset, bool allowNonInBounds, bool allowInvariantGroup = false,
		bool lookThroughIntToPtr = false)
	{
		if (!mType.IsPtrOrPtrVector)
			return this;
		let visited = scope HashSet<Value>();
		visited.Add(this);
		var value = this;
		repeat
		{
			let opcode = value.OperatorOpcode;
			if (GEPOperator.Match(value, let gep))
			{
				if (!allowNonInBounds && !gep.IsInBounds)
					return value;
				// Behind an address space cast indices may have another width.
				var distance = APInt(layout.IndexBits(value.mType.AddressSpace), 0);
				if (!gep.AccumulateConstantOffset(layout, ref distance) || (distance.SignificantBits > offset.Width))
					return value;
				offset += distance.SExtOrTrunc(offset.Width);
				value = gep.Pointer;
			}
			else if ((opcode == .BitCast) || (opcode == .AddrSpaceCast))
				value = ((User)value).GetOperand(0);
			else if (let alias = value as GlobalIndirect)
			{
				if (!alias.mIsIFunc && !alias.IsInterposable)
					value = alias.Target;
			}
			else if (let call = value as CallBase)
			{
				let returned = call.ReturnedArgument;
				if (returned != null)
					value = returned;
				else if (allowInvariantGroup && call.IsLaunderOrStripInvariantGroup)
					value = call.GetOperand(0);
			}
			else if (lookThroughIntToPtr && allowNonInBounds && (opcode == .IntToPtr))
			{
				// inttoptr (add (ptrtoint p), offset)
				let add = ((User)value).GetOperand(0);
				if ((add.mType.ScalarSizeInBits != offset.Width) || (add.OperatorOpcode != .Add))
					return value;
				let source = ((User)add).GetOperand(0);
				let distance = ((User)add).GetOperand(1) as ConstantInt;
				if ((source.OperatorOpcode != .PtrToInt) || (distance == null))
					return value;
				offset += distance.mValue;
				value = ((User)source).GetOperand(0);
			}
		}
		while (visited.Add(value));
		return value;
	}

	/// The distance to other when both have the same base and constant offsets, in bytes.
	public int64? GetPointerOffsetFrom(Value other, DataLayout layout)
	{
		var offset = APInt(layout.IndexBits(mType.AddressSpace), 0);
		var otherOffset = APInt(layout.IndexBits(other.mType.AddressSpace), 0);
		let first = StripAndAccumulateConstantOffsets(layout, ref offset, true);
		let second = other.StripAndAccumulateConstantOffsets(layout, ref otherOffset, true);
		if (first == second)
			return offset.SExtValue - otherOffset.SExtValue;
		// Both may still differ in their last, variable GEP.
		if (!GEPOperator.Match(first, let gepA))
			return null;
		if (!GEPOperator.Match(second, let gepB))
			return null;
		let distance = GetOffsetBetween(gepA, gepB, layout);
		return distance.HasValue ? distance.Value + offset.SExtValue - otherOffset.SExtValue : null;
	}

	/// GEPs that agree in the base and in their leading indices, and have only constant indices behind them.
	static int64? GetOffsetBetween(GEPOperator a, GEPOperator b, DataLayout layout)
	{
		if ((a.Pointer != b.Pointer) || (a.mSourceType != b.mSourceType))
			return null;
		int common = 0;
		while ((common < a.NumIndices) && (common < b.NumIndices) && (a.GetIndex(common) == b.GetIndex(common)))
			common++;
		int64 total = 0;
		for (let gep in GEPOperator[?](a, b))
		{
			// Zeros in place of the common indices leave the distance from there on.
			let indices = scope List<Value>();
			for (int i < gep.NumIndices)
			{
				var index = gep.GetIndex(i);
				if (i < common)
				{
					// The type that the later indices apply to must not change, which never depends on the first one.
					if ((i == 0) || !(index is ConstantInt))
						index = index.Context.GetInt(index.mType, 0);
				}
				indices.Add(index);
			}
			var offset = APInt(layout.IndexBits(gep.mUser.mType.AddressSpace), 0);
			if (!GEPOperator.AccumulateConstantOffset(gep.mSourceType, indices, layout, ref offset))
				return null;
			total = (@gep == 0) ? offset.SExtValue : total - offset.SExtValue;
		}
		return total;
	}

	static uint64 GetMetadataNumber(Instruction inst, MDKind kind)
	{
		let node = inst.GetMetadata((.)kind);
		return (node != null) ? ((ConstantInt)((ValueAsMetadata)node.mOperands[0]).Value).mValue.LimitedValue() : 0;
	}

	/// The alignment that the pointer is known to have, at least 1.
	public uint64 GetPointerAlignment(DataLayout layout)
	{
		if (let func = this as IRFunction)
		{
			let align = Math.Max(layout.mFunctionPointerAlign, 1);
			return layout.mFunctionPointerAlignIsMultiple ? Math.Max(align, func.mAlign) : align;
		}
		if (let global = this as GlobalVariable)
		{
			if ((global.mAlign == 0) && global.mValueType.IsSized)
				return global.IsStrongDefinitionForLinker ? layout.PreferredAlign(global) : layout.ABIAlign(global.mValueType);
			return Math.Max(global.mAlign, 1);
		}
		if (let argument = this as Argument)
		{
			let attributes = argument.mFunc.mAttributes.GetParam(argument.mIndex);
			if (attributes?.Get(.Alignment) != null)
				return attributes.Get(.Alignment).mInt;
			let result = attributes?.Get(.StructRet);
			return ((result != null) && result.mType.IsSized) ? layout.ABIAlign(result.mType) : 1;
		}
		if (let alloca = this as AllocaInst)
			return alloca.mAlign;
		if (let call = this as CallBase)
			return Math.Max(call.GetRetAttr(.Alignment)?.mInt ?? 0, 1);
		if (OperatorOpcode == .Load)
			return Math.Max(GetMetadataNumber((.)this, .Align), 1);
		if ((this is ConstantExpr) && (OperatorOpcode == .IntToPtr))
		{
			if (let address = ((User)this).GetOperand(0) as ConstantInt)
				return (uint64)1 << Math.Min(address.mValue.CountTrailingZeros(), 32);
		}
		return 1;
	}

	/// Bytes known to be accessible behind the pointer, or behind it unless it is null.
	public uint64 GetDereferenceableBytes(DataLayout layout, out bool canBeNull)
	{
		canBeNull = false;
		uint64 GetEither(uint64 always, uint64 orNull, out bool canBeNull)
		{
			canBeNull = always == 0;
			return canBeNull ? orNull : always;
		}
		if (let argument = this as Argument)
		{
			let attributes = argument.mFunc.mAttributes.GetParam(argument.mIndex);
			var bytes = attributes?.Get(.Dereferenceable)?.mInt ?? 0;
			let memoryType = argument.InMemoryType;
			if ((bytes == 0) && (memoryType != null) && memoryType.IsSized)
				bytes = layout.StoreSize(memoryType);
			return GetEither(bytes, attributes?.Get(.DereferenceableOrNull)?.mInt ?? 0, out canBeNull);
		}
		if (let call = this as CallBase)
		{
			return GetEither(Math.Max(call.mAttributes.mRet?.Get(.Dereferenceable)?.mInt ?? 0, call.CalledFunction?.mAttributes.mRet?.Get(.Dereferenceable)?.mInt ?? 0),
				Math.Max(call.mAttributes.mRet?.Get(.DereferenceableOrNull)?.mInt ?? 0, call.CalledFunction?.mAttributes.mRet?.Get(.DereferenceableOrNull)?.mInt ?? 0),
				out canBeNull);
		}
		if ((this is Instruction) && ((OperatorOpcode == .Load) || (OperatorOpcode == .IntToPtr)))
			return GetEither(GetMetadataNumber((.)this, .Dereferenceable), GetMetadataNumber((.)this, .DereferenceableOrNull), out canBeNull);
		if (let alloca = this as AllocaInst)
			return alloca.IsArrayAllocation ? 0 : layout.StoreSize(alloca.mAllocatedType);
		if (let global = this as GlobalVariable)
			return (global.mValueType.IsSized && (global.mLinkage != .ExternalWeak)) ? layout.StoreSize(global.mValueType) : 0;
		return 0;
	}
}

extension Argument
{
	/// The type behind a pointer that the call makes point at memory of its own: byval, inalloca and so on. Or null.
	public IRType InMemoryType
	{
		get
		{
			let attributes = mFunc.mAttributes.GetParam(mIndex);
			if (attributes == null)
				return null;
			for (let kind in AttrKind[?](.ByVal, .ByRef, .Preallocated, .InAlloca, .StructRet))
			{
				let attr = attributes.Get(kind);
				if (attr != null)
					return attr.mType;
			}
			return null;
		}
	}
}

extension GlobalValue
{
	/// The linker cannot replace this definition by another one.
	public bool IsStrongDefinitionForLinker => !IsDeclaration && (mLinkage != .AvailableExternally) && !mLinkage.IsWeakForLinker;
}

extension Linkage
{
	public bool IsWeakForLinker
	{
		get
		{
			switch (this)
			{
			case .WeakAny, .WeakODR, .LinkOnceAny, .LinkOnceODR, .Common, .ExternalWeak: return true;
			default: return false;
			}
		}
	}
}

extension IRFunction
{
	/// Exact value of vscale, or 0 when it is not known.
	public uint64 VScaleValue
	{
		get
		{
			let attr = mAttributes.mFn?.Get(.VScaleRange);
			if (attr == null)
				return 0;
			let min = attr.mInt >> 32;
			return (min == (attr.mInt & 0xFFFFFFFF)) ? min : 0;
		}
	}

	/// How often the function runs according to the profile, or null.
	public ConstantInt EntryCount
	{
		get
		{
			if (mMetadata == null)
				return null;
			for (let attachment in mMetadata)
			{
				if ((attachment.mKind != (.)MDKind.Prof) || (attachment.mNode.mOperands.Count < 2))
					continue;
				let name = attachment.mNode.mOperands[0] as MDString;
				if (name?.mString != "function_entry_count")
					continue;
				let count = (attachment.mNode.mOperands[1] as ValueAsMetadata)?.Value as ConstantInt;
				return ((count != null) && !count.mValue.IsAllOnes) ? count : null;
			}
			return null;
		}
	}

	public bool HasProfileData => EntryCount != null;
	/// The profile says that the function runs.
	public bool HasPositiveEntryCount => (EntryCount != null) && !EntryCount.mValue.IsZero;

	/// The debug info of the function, or null.
	public MDNode Subprogram
	{
		get
		{
			if (mMetadata == null)
				return null;
			for (let attachment in mMetadata)
			{
				if (attachment.mKind == (.)MDKind.Dbg)
					return attachment.mNode;
			}
			return null;
		}
	}
}

extension DataLayout
{
	/// The alignment that a global gets when it is defined here.
	public uint64 PreferredAlign(GlobalVariable global)
	{
		if ((global.mAlign != 0) && (global.mSection != null))
			return global.mAlign;
		let type = global.mValueType;
		let preferred = PreferredAlign(type);
		if (global.mAlign != 0)
			return (global.mAlign >= preferred) ? global.mAlign : Math.Max(global.mAlign, ABIAlign(type));
		// Large globals are aligned for vector accesses.
		return ((global.Initializer != null) && (preferred < 16) && (SizeInBits(type) > 128)) ? 16 : preferred;
	}

	/// The address space's pointers cannot be converted from and to integers freely.
	public bool IsNonIntegral(int addressSpace)
	{
		let spec = GetPointerSpec(addressSpace);
		return (spec.mBits != spec.mIndexBits) || spec.mUnstable || spec.mExternalState;
	}
}

extension CallBase
{
	/// An attribute of the result, from the call or the function called.
	public IRAttribute GetRetAttr(AttrKind kind) => mAttributes.mRet?.Get(kind) ?? CalledFunction?.mAttributes.mRet?.Get(kind);

	/// The argument marked as returned, or null.
	public Value ReturnedArgument
	{
		get
		{
			for (let attributes in AttributeList[?](mAttributes, CalledFunction?.mAttributes))
			{
				if (attributes == null)
					continue;
				for (let param in attributes.mParams)
				{
					if ((param != null) && (param.Get(.Returned) != null))
						return GetOperand(@param.Index);
				}
			}
			return null;
		}
	}

	public bool IsLaunderOrStripInvariantGroup =>
		(IntrinsicBase == "llvm.launder.invariant.group") || (IntrinsicBase == "llvm.strip.invariant.group");

	/// Replaces the align attribute of an argument.
	public void SetRetAlign(uint64 align)
	{
		let builder = scope AttrBuilder();
		builder.AddAll(mAttributes.mRet);
		builder.Remove(.Alignment);
		builder.Add(new .(.Alignment, align));
		mAttributes.mRet = builder.Build(Context);
	}

	public void SetParamAlign(int index, uint64 align)
	{
		let builder = scope AttrBuilder();
		builder.AddAll(mAttributes.GetParam(index));
		builder.Remove(.Alignment);
		builder.Add(new .(.Alignment, align));
		mAttributes.SetParam(index, builder.Build(Context));
	}

	/// The align attribute of an argument, or 1.
	public uint64 GetParamAlign(int index) => mAttributes.GetParam(index)?.Get(.Alignment)?.mInt ?? 1;

	bool HasBundleOtherThan(params Span<StringView> tags)
	{
		if ((mBundles == null) || (IntrinsicBase == "llvm.assume"))
			return false;
		for (let bundle in mBundles)
		{
			bool known = false;
			for (let tag in tags)
				known |= bundle.mTag == tag;
			if (!known)
				return true;
		}
		return false;
	}

	public bool HasReadingBundles => HasBundleOtherThan("ptrauth", "kcfi", "convergencectrl", "deactivation-symbol");
	public bool HasClobberingBundles => HasBundleOtherThan("deopt", "funclet", "ptrauth", "kcfi", "convergencectrl", "deactivation-symbol");

	/// Whether an argument has the attribute, at the call or at the function called.
	public bool ParamHasAttr(int index, AttrKind kind)
	{
		if (mAttributes.HasParam(index, kind))
			return true;
		let func = CalledFunction;
		if ((func == null) || !func.mAttributes.HasParam(index, kind))
			return false;
		switch (kind)
		{
		case .ReadNone: return !HasReadingBundles && !HasClobberingBundles;
		case .ReadOnly: return !HasClobberingBundles;
		case .WriteOnly: return !HasReadingBundles;
		default: return true;
		}
	}

	/// The use of the function to call.
	public bool IsCallee(Use* use) => use == GetOperandUse(NumOperands - 1);

	/// An argument or bundle operand, as opposed to the callee and destinations.
	public bool IsDataOperand(int index)
	{
		if (index < mNumArgs)
			return true;
		if (mBundles == null)
			return false;
		return index < mBundles.Back.mBegin + mBundles.Back.mCount;
	}

	/// The call does not write through this operand.
	public bool OnlyReadsMemory(int index)
	{
		if (index < mNumArgs)
			return ParamHasAttr(index, .ByVal) || ParamHasAttr(index, .ReadOnly) || ParamHasAttr(index, .ReadNone);
		for (let bundle in mBundles)
		{
			if ((index >= bundle.mBegin) && (index < bundle.mBegin + bundle.mCount))
				return bundle.mTag == "deopt";
		}
		return false;
	}

	/// What the call may keep of an operand, as in the captures attribute: other components, then those of the result.
	public uint64 GetCaptureInfo(int index)
	{
		if (index < mNumArgs)
		{
			if (ParamHasAttr(index, .ByVal))
				return 0;
			uint64 result = 0xFF;
			for (let attributes in AttributeList[?](mAttributes, (Callee as IRFunction)?.mAttributes))
			{
				let attr = attributes?.GetParam(index)?.Get(.Captures);
				if (attr != null)
					result &= attr.mInt;
			}
			return result;
		}
		if (IntrinsicBase == "llvm.assume")
			return 0;
		for (let bundle in mBundles)
		{
			if ((index >= bundle.mBegin) && (index < bundle.mBegin + bundle.mCount))
				return (bundle.mTag == "deopt") ? 0 : 0xFF;
		}
		return 0xFF;
	}

	/// Only states facts or marks a region, so other code may treat it as if it were not there.
	public bool IsAssumeLike
	{
		get
		{
			switch (IntrinsicBase)
			{
			case "llvm.assume", "llvm.sideeffect", "llvm.pseudoprobe", "llvm.invariant.start", "llvm.invariant.end", "llvm.lifetime.start",
				"llvm.lifetime.end", "llvm.experimental.noalias.scope.decl", "llvm.objectsize", "llvm.ptr.annotation", "llvm.var.annotation":
				return true;
			default: return false;
			}
		}
	}

	public bool IsMemSet => (IntrinsicBase == "llvm.memset") || (IntrinsicBase == "llvm.memset.inline");
	public bool IsMemTransfer => (IntrinsicBase == "llvm.memcpy") || (IntrinsicBase == "llvm.memcpy.inline") || (IntrinsicBase == "llvm.memmove");
}

extension CallBase
{
	/// The volatile flag of llvm.memset, llvm.memcpy and llvm.memmove.
	/// The operand is the element size for the atomic versions.
	public bool IsVolatileMemIntrinsic => (GetOperand(3) as ConstantInt).mType.IsIntegerOf(1) && !((Constant)GetOperand(3)).IsNullValue;
}
