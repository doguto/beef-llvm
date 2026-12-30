// Port of llvm/lib/Target/X86/{X86ISelLoweringCall.cpp,X86CallingConv.td}: the System V calling convention
using System;
using System.Collections;
using BeefLLVM.ADT;
using BeefLLVM.CodeGen;
using BeefLLVM.IR;
using BeefLLVM.MC;
using BeefLLVM.Support;

namespace BeefLLVM.Target;

struct ABIArgument
{
	public IRType mType;
	public Span<Register> mParts;
	public AttributeSet mAttributes;

	public this(IRType type, Span<Register> parts, AttributeSet attributes = null)
	{
		mType = type;
		mParts = parts;
		mAttributes = attributes;
	}

	public bool Has(AttrKind kind) => (mAttributes != null) && (mAttributes.Get(kind) != null);
}

/// A part of a value that goes to one place, a register or the stack.
struct ABIPiece
{
	public enum Kind : uint8
	{
		Int,
		Half,
		Single,
		Double,
		X87,
		Quad,
		/// Up to 128 bits, padded with undefined elements.
		Vector
	}

	public Kind mKind;
	/// Index of the first of the parts of the value.
	public int mFirst;
	public int mCount;
	/// Width of the integer, or the distance between vector elements in the register.
	public int mBits;
	/// 0 on the stack.
	public MCRegister mReg;
	public int64 mOffset;
	/// The value is the address of the piece, which holds mBits / 8 bytes.
	public bool mIsByVal;
	public bool mIsZeroExtended;
	public bool mIsSignExtended;

	public bool IsWideInt => (mKind == .Int) && (mBits > 32);
	public bool IsOnX87Stack => (mReg == X86.ST0) || (mReg == X86.ST1);
}

extension X86ISel
{
	static MCRegister[6] sArgRegisters = .(X86.RDI, X86.RSI, X86.RDX, X86.RCX, X86.R8, X86.R9);
	const int cNumArgRegisters = 6;
	const int cNumArgVectors = 8;

	/// State of a variadic function.
	int mVarArgsSaveArea = -1;
	int mVarArgsRegisters;
	int mVarArgsVectors;
	int64 mVarArgsStack;
	/// The pointer argument for the result, which is also returned.
	Register mStructReturn;

	/// Splits a type the way both arguments and results are split.
	void Classify(IRType type, ref int part, List<ABIPiece> pieces)
	{
		void Add(ABIPiece.Kind kind, int count, int bits)
		{
			ABIPiece piece = default;
			piece.mKind = kind;
			piece.mFirst = part;
			piece.mCount = count;
			piece.mBits = bits;
			pieces.Add(piece);
			part += count;
		}

		switch (type.mKind)
		{
		case .Void:
		case .Integer:
			for (int left = type.BitWidth; left > 0; left -= 64)
				Add(.Int, 1, (type.BitWidth > 64) ? 64 : left);
		case .Pointer: Add(.Int, 1, 64);
		case .Half, .BFloat: Add(.Half, 1, 16);
		case .Float: Add(.Single, 1, 32);
		case .Double: Add(.Double, 1, 64);
		case .X86FP80: Add(.X87, 2, 80);
		case .FP128: Add(.Quad, 2, 128);
		case .Struct:
			for (let element in type.mContained)
				Classify(element, ref part, pieces);
		case .Array:
			for (int i < (int)type.NumElements)
				Classify(type.ElementType, ref part, pieces);
		case .FixedVector:
			let element = type.ElementType;
			let count = (int)type.NumElements;
			let bits = BitsOf(element);
			let isPowerOf2 = MathExtras.IsPowerOf2((.)count);
			let isSimple = (bits >= 8) && (bits <= 64) && MathExtras.IsPowerOf2((.)bits);
			// Other integers take the whole lane of a register, if all elements fit into one.
			let isPromoted = !isSimple && isPowerOf2 && (count > 1) && (128 / count >= Math.Max(bits, 8)) && (bits <= 64);
			// Only some of the types with an odd number of elements are simple, and then become a whole register.
			let isWidened = ((count == 3) && (bits == 32)) || ((count < 8) && (bits == 16) && ((count != 3) || !element.IsInteger));
			if ((count == 1) || (!isSimple && !isPromoted) || (!isPowerOf2 && !isWidened))
			{
				for (int i < count)
					Classify(element, ref part, pieces);
				break;
			}
			if (isPromoted)
			{
				Add(.Vector, count, 128 / count);
				break;
			}
			if (bits * count <= 128)
			{
				Add(.Vector, count, bits);
				break;
			}
			if (HasFeature("avx") || HasFeature("avx2") || HasFeature("avx512f"))
			{
				Unsupported(scope $"passing {type} in registers of 256 bits is");
				break;
			}
			for (int i = 0; i < count; i += 128 / bits)
				Add(.Vector, 128 / bits, bits);
		default: Unsupported(scope $"passing {type} is");
		}
	}

	struct ArgumentState
	{
		public int mRegisters;
		public int mVectors;
		public int64 mStack;

		public int64 AllocateStack(int64 size, int64 alignment) mut
		{
			mStack = (.)MathExtras.AlignTo((.)mStack, (.)alignment);
			let offset = mStack;
			mStack += size;
			return offset;
		}
	}

	/// Finds the places of one argument.
	void AssignArgument(IRType type, AttributeSet attributes, ref ArgumentState state, List<ABIPiece> pieces)
	{
		IRAttribute Get(AttrKind kind) => (attributes != null) ? attributes.Get(kind) : null;
		if (let byVal = Get(.ByVal))
		{
			let size = Math.Max((int64)mLayout.AllocSize(byVal.mType), 0);
			let given = Get(.StackAlignment) ?? Get(.Alignment);
			let alignment = Math.Max((given != null) ? given.mInt : mLayout.ABIAlign(byVal.mType), 8);
			ABIPiece piece = default;
			piece.mCount = 1;
			piece.mBits = (.)size * 8;
			piece.mIsByVal = true;
			piece.mOffset = state.AllocateStack((.)MathExtras.AlignTo((.)size, 8), (.)alignment);
			pieces.Add(piece);
			return;
		}
		if ((Get(.InAlloca) != null) || (Get(.Preallocated) != null))
			Unsupported("inalloca and preallocated arguments are");
		let first = pieces.Count;
		int part = 0;
		Classify(type, ref part, pieces);
		if (type.IsInteger && (type.BitWidth == 128) && (state.mRegisters + 2 > cNumArgRegisters))
		{
			// Never half in registers and half on the stack.
			let offset = state.AllocateStack(16, 16);
			pieces[first].mOffset = offset;
			pieces[first + 1].mOffset = offset + 8;
			return;
		}
		for (int i = first; i < pieces.Count; i++)
		{
			var piece = ref pieces[i];
			switch (piece.mKind)
			{
			case .Int:
				piece.mIsZeroExtended = Get(.ZExt) != null;
				piece.mIsSignExtended = Get(.SExt) != null;
				if (Get(.Nest) != null)
					piece.mReg = X86.R10;
				else if (Get(.SwiftSelf) != null)
					piece.mReg = X86.R13;
				else if (Get(.SwiftAsync) != null)
					piece.mReg = X86.R14;
				else if (Get(.SwiftError) != null)
					Unsupported("swifterror is");
				else if (state.mRegisters < cNumArgRegisters)
					piece.mReg = sArgRegisters[state.mRegisters++];
				else
					piece.mOffset = state.AllocateStack(8, 8);
			case .X87: piece.mOffset = state.AllocateStack(16, 16);
			default:
				if (state.mVectors < cNumArgVectors)
					piece.mReg = (.)(X86.XMM0 + state.mVectors++);
				else if ((piece.mKind == .Quad) || (piece.mKind == .Vector))
					piece.mOffset = state.AllocateStack(16, 16);
				else
					piece.mOffset = state.AllocateStack(8, 8);
			}
		}
	}

	/// Finds the registers of a result. Fails if there are not enough.
	bool AssignResult(IRType type, AttributeSet attributes, List<ABIPiece> pieces)
	{
		int part = 0;
		Classify(type, ref part, pieces);
		int ints = 0, vectors = 0, x87s = 0;
		MCRegister[3] intRegisters = .(X86.RAX, X86.RDX, X86.RCX);
		for (var piece in ref pieces)
		{
			switch (piece.mKind)
			{
			case .Int:
				if (ints == 3)
					return false;
				piece.mReg = intRegisters[ints++];
				piece.mIsZeroExtended = (attributes != null) && (attributes.Get(.ZExt) != null);
				piece.mIsSignExtended = (attributes != null) && (attributes.Get(.SExt) != null);
			case .X87:
				if (x87s == 2)
					return false;
				piece.mReg = (.)(X86.ST0 + x87s++);
			default:
				let isScalar = (piece.mKind == .Single) || (piece.mKind == .Double);
				if (vectors < (isScalar || (piece.mKind == .Quad) ? 2 : ((piece.mKind == .Half) ? 3 : 4)))
				{
					piece.mReg = (.)(X86.XMM0 + vectors++);
					break;
				}
				// More numbers fit onto the x87 stack.
				if (!isScalar || (x87s == 2))
					return false;
				piece.mReg = (.)(X86.ST0 + x87s++);
			}
		}
		return true;
	}

	/// The register for a piece, before it is copied to its place.
	Register PreparePiece(ABIPiece piece, Span<Register> parts)
	{
		let part = parts[piece.mFirst];
		switch (piece.mKind)
		{
		case .Int:
			let kind = piece.IsWideInt ? PartKind.I64 : PartKind.I32;
			if (piece.mIsSignExtended || piece.mIsZeroExtended)
				return Extend(Clean(part, piece.mBits, piece.mIsSignExtended), kind, piece.mIsSignExtended);
			return AnyExtend(part, kind);
		case .Half: return EmitUnary(X86.MOVDI2SSrr, .F32, Extend(part, .I32, false));
		case .Single, .Double: return part;
		case .Vector, .Quad:
			let slot = CreateSlot();
			StorePiece(piece, parts, .FromFrame(slot));
			let register = NewRegister(X86RegClass.VR128);
			AddAddress(Emit(X86.MOVAPSrm).Def(register), .FromFrame(slot));
			return register;
		default: Runtime.FatalError();
		}
	}

	/// Puts a piece into memory.
	void StorePiece(ABIPiece piece, Span<Register> parts, X86Address address)
	{
		switch (piece.mKind)
		{
		case .X87: StoreValue(parts.Slice(piece.mFirst, 2), mContext.X86FP80Type, address);
		case .Quad: StoreValue(parts.Slice(piece.mFirst, 2), mContext.FP128Type, address);
		case .Vector:
			for (int i < piece.mCount)
			{
				let part = parts[piece.mFirst + i];
				StorePart(KindOf(part).IsFloat ? part : AnyExtend(part, .ForBits(piece.mBits)), address.Offset(i * piece.mBits / 8));
			}
		case .Half: StorePart(parts[piece.mFirst], address);
		default: StorePart(PreparePiece(piece, parts), address);
		}
	}

	void LoadPiece(ABIPiece piece, Span<PartKind> kinds, Span<Register> parts, X86Address address)
	{
		switch (piece.mKind)
		{
		case .X87, .Quad:
			let value = LoadValue((piece.mKind == .X87) ? mContext.X86FP80Type : mContext.FP128Type, address);
			parts[piece.mFirst] = value[0];
			parts[piece.mFirst + 1] = value[1];
		default:
			for (int i < piece.mCount)
				parts[piece.mFirst + i] = LoadPart(address.Offset(i * piece.mBits / 8), kinds[piece.mFirst + i]);
		}
	}

	MCRegister PhysicalFor(ABIPiece piece) => ((piece.mKind == .Int) && !piece.IsWideInt) ? mRegisterInfo.GetSubReg(piece.mReg, X86.sub_32bit) : piece.mReg;

	/// Reads a piece from the register the caller or callee left it in. The conversion happens in FinishPiece.
	Register ReceivePiece(ABIPiece piece)
	{
		Register register;
		switch (piece.mKind)
		{
		case .Int: register = NewRegister(piece.IsWideInt ? PartKind.I64 : PartKind.I32);
		case .Half, .Single: register = NewRegister(PartKind.F32);
		case .Double: register = NewRegister(PartKind.F64);
		default: register = NewRegister(X86RegClass.VR128);
		}
		Emit(X86.COPY).Def(register).Use(PhysicalFor(piece));
		return register;
	}

	void FinishPiece(ABIPiece piece, Register register, Span<PartKind> kinds, Span<Register> parts)
	{
		switch (piece.mKind)
		{
		case .Int: parts[piece.mFirst] = Truncate(register, kinds[piece.mFirst]);
		case .Half: parts[piece.mFirst] = Truncate(ToInt(register), .I16);
		case .Single, .Double: parts[piece.mFirst] = register;
		default:
			let slot = CreateSlot();
			AddAddress(Emit(X86.MOVAPSmr), .FromFrame(slot)).Use(register);
			LoadPiece(piece, kinds, parts, .FromFrame(slot));
		}
	}

	// Functions

	static bool IsSupportedConvention(uint32 convention) =>
		(convention == CallingConv.cC) || (convention == CallingConv.cFast) || (convention == CallingConv.cCold) || (convention == CallingConv.cX86_64SysV);

	void SelectArguments()
	{
		if (!IsSupportedConvention(mSource.mCallingConv))
		{
			Unsupported(scope $"calling convention {mSource.mCallingConv} is");
			return;
		}
		let returnType = mSource.ReturnType;
		ArgumentState state = default;
		if (!AssignResult(returnType, mSource.mAttributes.mRet, scope .()))
		{
			mReturnAddress = CopyFromPhysical(sArgRegisters[0], .I64);
			state.mRegisters = 1;
		}
		let pieces = scope List<ABIPiece>();
		let received = scope List<Register>();
		let ends = scope List<int>();
		for (let argument in mSource.mArgs)
		{
			AssignArgument(argument.mType, mSource.mAttributes.GetParam(argument.mIndex), ref state, pieces);
			ends.Add(pieces.Count);
		}
		if (mError != null)
			return;
		if (mSource.FunctionType.mVarArg)
			SaveVarArgs(state);
		for (let piece in pieces)
			received.Add((piece.mReg != 0) ? ReceivePiece(piece) : .(0));
		int next = 0;
		for (let argument in mSource.mArgs)
		{
			let kinds = GetKinds(argument.mType);
			let parts = Allocate(kinds.Count);
			for (; next < ends[argument.mIndex]; next++)
			{
				let piece = pieces[next];
				if (piece.mReg != 0)
				{
					FinishPiece(piece, received[next], kinds, parts);
					continue;
				}
				X86Address address = .FromFrame(X86InstrInfo.cIncomingArea, piece.mOffset);
				if (piece.mIsByVal)
					parts[0] = EmitAddress(address);
				else
					LoadPiece(piece, kinds, parts, address);
			}
			mValues[argument] = parts;
			if (mSource.mAttributes.HasParam(argument.mIndex, .StructRet))
				mStructReturn = parts[0];
		}
	}

	/// Stores all registers that may contain variable arguments.
	void SaveVarArgs(ArgumentState state)
	{
		mVarArgsRegisters = state.mRegisters;
		mVarArgsVectors = state.mVectors;
		mVarArgsStack = state.mStack;
		mVarArgsSaveArea = mFunc.CreateFrameObject(176, 16);
		for (int i = state.mRegisters; i < cNumArgRegisters; i++)
			AddAddress(Emit(X86.MOV64mr), .FromFrame(mVarArgsSaveArea, i * 8)).Use(sArgRegisters[i]);
		if (mSource.mAttributes.HasFn(.NoImplicitFloat))
			return;
		for (int i = state.mVectors; i < cNumArgVectors; i++)
			AddAddress(Emit(X86.MOVAPSmr), .FromFrame(mVarArgsSaveArea, 48 + i * 16)).Use((MCRegister)(X86.XMM0 + i));
	}

	IRType TypeOnX87Stack(ABIPiece piece)
	{
		switch (piece.mKind)
		{
		case .Single: return mContext.FloatType;
		case .Double: return mContext.DoubleType;
		default: return mContext.X86FP80Type;
		}
	}

	void SelectReturn(Instruction inst)
	{
		MachineInstr FinishReturn(List<MCRegister> used)
		{
			let ret = Emit(X86.RET64);
			for (let register in used)
				ret.ImplicitUse(register);
			return ret;
		}

		let used = scope List<MCRegister>();
		if (mReturnAddress.IsValid || mStructReturn.IsValid)
		{
			let address = mReturnAddress.IsValid ? mReturnAddress : mStructReturn;
			if (mReturnAddress.IsValid)
				StoreValue(GetParts(inst.GetOperand(0)), inst.GetOperand(0).mType, .FromRegister(address));
			CopyTo((MCRegister)X86.RAX, address);
			used.Add(X86.RAX);
			FinishReturn(used);
			return;
		}
		if (inst.NumOperands > 0)
		{
			let value = inst.GetOperand(0);
			let parts = GetParts(value);
			let pieces = scope List<ABIPiece>();
			AssignResult(value.mType, mSource.mAttributes.mRet, pieces);
			let prepared = scope List<Register>();
			for (let piece in pieces)
				prepared.Add(piece.IsOnX87Stack ? .(0) : PreparePiece(piece, parts));
			// The first result ends up at the top of the stack.
			for (int i = pieces.Count - 1; i >= 0; i--)
			{
				let piece = pieces[i];
				if (piece.IsOnX87Stack)
					PushX87(FloatResize(parts.Slice(piece.mFirst, piece.mCount), TypeOnX87Stack(piece), mContext.X86FP80Type));
			}
			for (let piece in pieces)
			{
				let register = PhysicalFor(piece);
				if (!piece.IsOnX87Stack)
					CopyTo(register, prepared[@piece.Index]);
				used.Add(register);
			}
		}
		FinishReturn(used);
	}

	// Calls

	/// What to call: one of the three.
	struct CallTarget
	{
		public GlobalValue mGlobal;
		public String mName;
		public Register mRegister;
	}

	String KeepString(StringView text)
	{
		let result = new String(text);
		mFunc.mStrings.Add(result);
		return result;
	}

	Span<Register> EmitLibCall(StringView name, IRType resultType, params Span<ABIArgument> args)
	{
		CallTarget target = default;
		if (let known = mPrinter.mModule.GetNamed(name))
			target.mGlobal = known;
		else
			target.mName = KeepString(name);
		return EmitCall(target, resultType, null, args, false, null);
	}

	/// Copies memory for an argument that is passed by value.
	void CopyToStack(Register source, int64 offset, int64 size)
	{
		if (size <= 128)
		{
			CopySmallMemory(.FromRegister((MCRegister)X86.RSP, offset), .FromRegister(source), size);
			return;
		}
		let dest = EmitAddress(.FromRegister((MCRegister)X86.RSP, offset));
		EmitRepeatedMove(dest, source, EmitConstant(size, .I64));
	}

	void EmitRepeatedMove(Register dest, Register source, Register size)
	{
		CopyTo((MCRegister)X86.RCX, size);
		CopyTo((MCRegister)X86.RDI, dest);
		CopyTo((MCRegister)X86.RSI, source);
		Emit(X86.REP_MOVSB_64);
	}

	/// Loads everything before the first store, so the ranges may overlap.
	void CopySmallMemory(X86Address dest, X86Address source, int64 size)
	{
		let registers = scope List<Register>();
		for (int64 position = 0; position < size;)
		{
			var step = 8;
			while (step > size - position)
				step /= 2;
			registers.Add(LoadPart(source.Offset(position), .ForBits(step * 8)));
			position += step;
		}
		int64 position = 0;
		for (let register in registers)
		{
			StorePart(register, dest.Offset(position));
			position += KindOf(register).Size;
		}
	}

	/// call: the instruction, or null for library functions.
	Span<Register> EmitCall(CallTarget target, IRType resultType, AttributeSet resultAttributes, Span<ABIArgument> args, bool isVarArg, CallBase call)
	{
		mFunc.mHasCalls = true;
		ArgumentState state = default;
		let results = scope List<ABIPiece>();
		let isDemoted = !AssignResult(resultType, resultAttributes, results);
		int resultSlot = -1;
		if (isDemoted)
		{
			state.mRegisters = 1;
			resultSlot = mFunc.CreateFrameObject((.)mLayout.AllocSize(resultType), Math.Max(mLayout.ABIAlign(resultType), 1));
		}

		let copies = scope List<(MCRegister mPhysical, Register mRegister)>();
		for (let argument in args)
		{
			let pieces = scope List<ABIPiece>();
			AssignArgument(argument.mType, argument.mAttributes, ref state, pieces);
			if (mError != null)
				return UndefParts(resultType);
			for (let piece in pieces)
			{
				if (piece.mIsByVal)
					CopyToStack(argument.mParts[0], piece.mOffset, piece.mBits / 8);
				else if (piece.mReg != 0)
					copies.Add((PhysicalFor(piece), PreparePiece(piece, argument.mParts)));
				else
					StorePiece(piece, argument.mParts, .FromRegister((MCRegister)X86.RSP, piece.mOffset));
			}
		}
		mFunc.mMaxCallFrameSize = Math.Max(mFunc.mMaxCallFrameSize, state.mStack);
		if (isDemoted)
			copies.Add((sArgRegisters[0], EmitAddress(.FromFrame(resultSlot))));
		if (isVarArg)
			copies.Add((X86.AL, EmitConstant(state.mVectors, .I8)));
		for (let copy in copies)
			CopyTo(copy.mPhysical, copy.mRegister);

		MCSymbol begin = null;
		if ((call != null) && (call.mOpcode == .Invoke))
		{
			begin = mFunc.mContext.CreateTempSymbol();
			Emit(X86.EH_LABEL).Add(.Symbol(begin));
		}
		MachineInstr inst;
		if (target.mRegister.IsValid)
			inst = Emit(X86.CALL64r).Use(target.mRegister);
		else if (target.mGlobal != null)
			inst = Emit(X86.CALL64pcrel32).Add(.Global(target.mGlobal, 0, IsDSOLocal(target.mGlobal) ? X86.S_None : X86.S_PLT));
		else
			inst = Emit(X86.CALL64pcrel32).Add(.External(target.mName, X86.S_PLT));
		inst.Add(.RegisterMask(X86InstrInfo.CalleeSavedMask));
		for (let copy in copies)
			inst.ImplicitUse(copy.mPhysical);
		if (begin != null)
		{
			let end = mFunc.mContext.CreateTempSymbol();
			Emit(X86.EH_LABEL).Add(.Symbol(end));
			mFunc.GetLandingPad(mBlocks[call.GetSuccessor(1)]).mRanges.Add((begin, end));
		}

		if (isDemoted)
		{
			inst.ImplicitDef((MCRegister)X86.RAX);
			return LoadValue(resultType, .FromFrame(resultSlot));
		}
		let kinds = GetKinds(resultType);
		let parts = Allocate(kinds.Count);
		let received = scope List<Register>();
		for (let piece in results)
			inst.ImplicitDef(PhysicalFor(piece));
		for (let piece in results)
			received.Add(piece.IsOnX87Stack ? .(0) : ReceivePiece(piece));
		for (let piece in results)
		{
			if (piece.IsOnX87Stack)
			{
				let value = FloatResize(PopX87(), mContext.X86FP80Type, TypeOnX87Stack(piece));
				for (int i < value.Length)
					parts[piece.mFirst + i] = value[i];
			}
			else
				FinishPiece(piece, received[@piece.Index], kinds, parts);
		}
		return parts;
	}

	Span<Register> SelectCall(CallBase call)
	{
		if (!call.IntrinsicName.IsEmpty)
			return SelectIntrinsic(call);
		if (call.Callee is InlineAsm)
			return SelectInlineAsm(call);
		if (call.mTailKind == .MustTail)
		{
			Unsupported("musttail is");
			return UndefParts(call.mType);
		}
		if (!IsSupportedConvention(call.mCallingConv))
		{
			Unsupported(scope $"calling convention {call.mCallingConv} is");
			return UndefParts(call.mType);
		}
		if (call.mBundles != null)
		{
			for (let bundle in call.mBundles)
			{
				if ((bundle.mTag != "funclet") && (bundle.mTag != "clang.arc.attachedcall"))
					continue;
				Unsupported(scope $"operand bundle '{bundle.mTag}' is");
				return UndefParts(call.mType);
			}
		}
		let args = scope List<ABIArgument>();
		for (int i < call.mNumArgs)
		{
			let value = call.GetOperand(i);
			args.Add(.(value.mType, GetParts(value), call.mAttributes.GetParam(i)));
		}
		CallTarget target = default;
		target.mGlobal = call.Callee as GlobalValue;
		if ((target.mGlobal == null) || (target.mGlobal.mDLLStorage == .Import))
		{
			target.mGlobal = null;
			target.mRegister = GetPart(call.Callee);
		}
		return EmitCall(target, call.mFunctionType.ReturnType, call.mAttributes.mRet, args, call.mFunctionType.mVarArg, call);
	}

	void SelectInvoke(CallBase inst)
	{
		let block = inst.mParent;
		let normal = inst.GetSuccessor(0), unwind = inst.GetSuccessor(1);
		if (GetLandingPadInst(unwind) == null)
		{
			Unsupported("exception handling with funclets is");
			return;
		}
		// The unwinder jumps right out of the call.
		CopyToSuccessor(block, unwind);
		mValues[inst] = SelectCall(inst);
		CopyToSuccessor(block, normal);
		mBlock.AddSuccessor(mBlocks[unwind]);
		BranchTo(normal);
	}

	static LandingPadInst GetLandingPadInst(BasicBlock block)
	{
		for (let inst in block.Instructions)
		{
			if (!(inst is PHINode))
				return inst as LandingPadInst;
		}
		return null;
	}

	/// The start of a block that the unwinder jumps to, with the exception and the number of the handler in two registers.
	void SelectLandingPad(LandingPadInst inst)
	{
		let pad = mFunc.GetLandingPad(mBlock);
		pad.mLabel = mFunc.mContext.CreateTempSymbol();
		Emit(X86.EH_LABEL).Add(.Symbol(pad.mLabel));
		if (inst.mCleanup && (inst.NumOperands != 0))
			pad.mTypeIDs.Add(0);
		// The actions form a chain that starts at the last one.
		for (int i = inst.NumOperands - 1; i >= 0; i--)
		{
			let clause = (Constant)inst.GetOperand(i);
			if (!clause.mType.IsArray)
			{
				pad.mTypeIDs.Add(mFunc.GetTypeID(clause as GlobalValue));
				continue;
			}
			let filter = scope List<int>();
			for (int j < (int)clause.mType.NumElements)
				filter.Add(mFunc.GetTypeID(clause.GetElement(j) as GlobalValue));
			pad.mTypeIDs.Add(mFunc.GetFilterID(filter));
		}
		let exception = CopyFromPhysical(X86.RAX, .I64), selector = CopyFromPhysical(X86.RDX, .I64);
		let kinds = GetKinds(inst.mType);
		if ((kinds.Count != 2) || (kinds[0] != .I64) || kinds[1].IsFloat)
		{
			Unsupported(scope $"a landing pad of type {inst.mType} is");
			return;
		}
		let parts = Allocate(2);
		parts[0] = exception;
		parts[1] = Truncate(selector, kinds[1]);
		mValues[inst] = parts;
	}

	/// Only assembly without instructions, which programs use to keep the compiler from optimizing.
	Span<Register> SelectInlineAsm(CallBase call)
	{
		let code = (InlineAsm)call.Callee;
		let text = scope String(code.mAsm)..Trim();
		if (!text.IsEmpty || !call.mType.IsVoid)
			Unsupported("inline assembly is");
		return UndefParts(call.mType);
	}

	// Variable arguments

	void SelectVAStart(CallBase call)
	{
		let list = GetSimpleAddress(call.GetOperand(0));
		void Store32(int offset, int64 value) => AddAddress(Emit(X86.MOV32mi), list.Offset(offset)).Imm(value);
		Store32(0, mVarArgsRegisters * 8);
		Store32(4, 48 + mVarArgsVectors * 16);
		StorePart(EmitAddress(.FromFrame(X86InstrInfo.cIncomingArea, mVarArgsStack)), list.Offset(8));
		StorePart(EmitAddress(.FromFrame(mVarArgsSaveArea)), list.Offset(16));
	}

	/// The next argument of a list, from the saved registers or the stack.
	Span<Register> SelectVAArg(Instruction inst)
	{
		let type = inst.mType;
		let list = GetSimpleAddress(inst.GetOperand(0));
		let size = (int64)mLayout.AllocSize(type);
		let alignment = (int64)mLayout.ABIAlign(type);
		let slotSize = (int64)MathExtras.AlignTo((.)size, 8);
		let isVector = (type.mKind == .Half) || (type.mKind == .BFloat) || (type.mKind == .Float) || (type.mKind == .Double) || (type.mKind == .FP128) || type.IsVector;
		let isInMemory = type.IsAggregate || (type.mKind == .X86FP80) || (size > 16);
		let address = NewRegister(PartKind.I64);
		MachineBasicBlock done = null, onStack = null;
		let start = mBlock;
		if (!isInMemory)
		{
			let field = isVector ? 4 : 0;
			let step = isVector ? 16 : slotSize;
			let offset = LoadPart(list.Offset(field), .I32);
			let area = LoadPart(list.Offset(16), .I64);
			EmitCompare(offset, (isVector ? 176 : 48) - step);
			Emit(X86.JCC_1).Imm(X86.COND_A);
			let branch = mBlock.mLast;
			let inRegisters = StartBlock();
			start.AddSuccessor(inRegisters);
			CopyTo(address, EmitInt(.Add, area, ZeroExtend32(offset)));
			StorePart(EmitInt(.Add, offset, step), list.Offset(field));
			let registerEnd = mBlock;
			onStack = StartBlock();
			done = StartBlock();
			branch.mOperands.Insert(0, .Block(onStack));
			start.AddSuccessor(onStack);
			mBlock = registerEnd;
			Emit(X86.JMP_1).Add(.Block(done));
			registerEnd.AddSuccessor(done);
			mBlock = onStack;
		}
		var position = LoadPart(list.Offset(8), .I64);
		if (alignment > 8)
			position = EmitInt(.And, EmitInt(.Add, position, alignment - 1), -alignment);
		CopyTo(address, position);
		StorePart(EmitAddress(.FromRegister(position, slotSize)), list.Offset(8));
		if (done != null)
		{
			mBlock.AddSuccessor(done);
			mBlock = done;
		}
		return LoadValue(type, .FromRegister(address));
	}
}
