// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
using System;
using System.Collections;
using BeefLLVM.ADT;
using BeefLLVM.CodeGen;
using BeefLLVM.IR;
using BeefLLVM.MC;
using BeefLLVM.Target;

namespace bllc;

/// Runs programs on the selection graphs of their functions, before anything makes them legal. It shows whether
/// SelectionDAGBuilder and the lowering of calls keep the meaning of a program.
///
/// Registers are 64 bytes each, and values have their bits there and in memory without gaps, element 0 lowest.
class GraphInterpreter
{
	const int cRegisterSize = 64;
	const int cStackSize = 64 * 1024 * 1024;

	readonly Module mModule;
	readonly DataLayout mLayout;
	readonly MCRegisterInfo mRegisterInfo = X86MCTargetDesc.RegisterInfo;
	readonly Dictionary<IRFunction, GraphFunction> mFunctions;
	readonly Dictionary<GlobalValue, uint8*> mAddresses = new .() ~ delete _;
	readonly Dictionary<int, GlobalValue> mGlobalAt = new .() ~ delete _;
	readonly Dictionary<BasicBlock, int> mBlockAddresses = new .() ~ delete _;
	readonly Dictionary<Constant, uint8*> mConstants = new .() ~ delete _;
	readonly List<uint8*> mMemory = new .() ~ delete _;
	/// Of the machine, by the number of the largest register that a register is part of.
	uint8* mPhysical;
	int mStackPointer;

	/// What a call has of its own.
	class Frame
	{
		public GraphFunction mFunc;
		public APInt[] mSlots ~ delete _;
		public Dictionary<uint32, uint8*> mRegisters = new .() ~ delete _;
		public Dictionary<int, int> mObjects = new .() ~ delete _;
		public BumpAllocator mAlloc = new .() ~ delete _;
	}

	public this(Module module, Dictionary<IRFunction, GraphFunction> functions)
	{
		mModule = module;
		mLayout = module.mDataLayout;
		mFunctions = functions;
		mPhysical = Allocate(mRegisterInfo.NumRegisters * cRegisterSize);
		mStackPointer = (int)(void*)Allocate(cStackSize) + cStackSize - 4096;
		for (let func in module.mFunctions)
			SetAddress(func, Allocate(16));
		for (let variable in module.mGlobals)
		{
			if (variable.IsDeclaration)
				continue;
			SetAddress(variable, Allocate((int)mLayout.AllocSize(variable.mValueType) + 64, Math.Max((int)variable.mAlign, 64)));
		}
		for (let variable in module.mGlobals)
		{
			if (!variable.IsDeclaration)
				Initialize(mAddresses[variable], variable.Initializer);
		}
	}

	public ~this()
	{
		for (let memory in mMemory)
			delete memory;
	}

	public static void Fail(StringView message)
	{
		Console.Out.Flush();
		Console.Error.WriteLine(scope $"bllc: interpreter: {message} is not supported yet");
		Environment.Exit(1);
	}

	uint8* Allocate(int size, int align = 64)
	{
		let memory = new uint8[size + align]*;
		mMemory.Add(memory);
		return (.)(void*)(((int)(void*)memory + align - 1) & ~(align - 1));
	}

	void SetAddress(GlobalValue global, uint8* address)
	{
		mAddresses[global] = address;
		mGlobalAt[(int)(void*)address] = global;
	}

	int AddressOf(GlobalValue global)
	{
		if (mAddresses.TryGetValue(global, let address))
			return (int)(void*)address;
		if (let alias_ = global as GlobalIndirect)
			return AddressOf((GlobalValue)alias_.GetOperand(0));
		Fail(scope $"the address of '{global.mName}'");
		return 0;
	}

	int AddressOf(BasicBlock block)
	{
		if (mBlockAddresses.TryAdd(block, let key, let value))
			*value = 0x1000 + mBlockAddresses.Count * 16;
		return mBlockAddresses[block];
	}

	// Bits of memory

	public static APInt ReadBits(uint8* memory, int firstBit, int width)
	{
		if (((firstBit & 7) == 0) && (width <= 64) && ((width & 7) == 0))
		{
			uint64 value = 0;
			Internal.MemCpy(&value, memory + firstBit / 8, width / 8);
			return .(width, value);
		}
		var result = APInt.Zero(width);
		for (int i < width)
		{
			if ((memory[(firstBit + i) / 8] & (1 << ((firstBit + i) & 7))) != 0)
				result.SetBit(i);
		}
		return result;
	}

	static void WriteBits(uint8* memory, int firstBit, APInt value)
	{
		let width = value.Width;
		if (((firstBit & 7) == 0) && ((width & 7) == 0))
		{
			for (int i = 0; i < width; i += 64)
			{
				var word = value.GetWord(i / 64);
				Internal.MemCpy(memory + (firstBit + i) / 8, &word, Math.Min(width - i, 64) / 8);
			}
			return;
		}
		for (int i < width)
		{
			let position = firstBit + i;
			let mask = (uint8)1 << (position & 7);
			if (value[i])
				memory[position / 8] |= mask;
			else
				memory[position / 8] &= ~mask;
		}
	}

	/// Also clears the rest of the last byte.
	public static void WriteElements(uint8* memory, APInt* values, int count, int width)
	{
		let bits = count * width;
		if ((bits & 7) != 0)
			memory[bits / 8] = 0;
		for (int i < count)
			WriteBits(memory, i * width, (values[i].Width == width) ? values[i] : values[i].ZExtOrTrunc(width));
	}

	void Initialize(uint8* memory, Constant value)
	{
		let type = value.mType;
		if ((value is UndefValue) || (value is ConstantAggregateZero) || (value is ConstantPointerNull))
			return;
		if (let integer = value as ConstantInt)
		{
			var bits = integer.mValue;
			WriteElements(memory, &bits, 1, bits.Width);
		}
		else if (let float = value as ConstantFP)
		{
			var bits = float.mValue.mBits;
			WriteElements(memory, &bits, 1, bits.Width);
		}
		else if (type.IsStruct)
		{
			let layout = mLayout.GetStructLayout(type);
			for (int i < type.mContained.Count)
				Initialize(memory + (int)layout.mOffsets[i], value.GetElement(i));
		}
		else if (type.IsArray)
		{
			let size = (int)mLayout.AllocSize(type.ElementType);
			for (int i < (int)type.NumElements)
				Initialize(memory + i * size, value.GetElement(i));
		}
		else if (type.IsVector)
		{
			let width = (int)mLayout.SizeInBits(type.ElementType);
			for (int i < (int)type.NumElements)
			{
				let element = value.GetElement(i);
				if (element is UndefValue)
					continue;
				if (let integer = element as ConstantInt)
					WriteBits(memory, i * width, integer.mValue);
				else if (let float = element as ConstantFP)
					WriteBits(memory, i * width, float.mValue.mBits);
				else
					Initialize(memory + i * width / 8, element);
			}
		}
		else
		{
			var offset = APInt.Zero(64);
			let base_ = value.StripAndAccumulateConstantOffsets(mLayout, ref offset, true);
			int64 address = 0;
			if (let global = base_ as GlobalValue)
				address = AddressOf(global);
			else if (let block = base_ as BlockAddress)
				address = AddressOf(block.Block);
			else
				Fail(scope $"the initial value '{value}'");
			address += offset.SExtValue;
			*(int64*)memory = address;
		}
	}

	// Registers

	int RootOf(MCRegister register)
	{
		MCRegister root = register;
		for (let candidate in mRegisterInfo.GetSuperRegs(register))
		{
			if (mRegisterInfo.GetSuperRegs(candidate).IsEmpty)
				root = candidate;
		}
		return root;
	}

	uint8* Physical(MCRegister register) => mPhysical + RootOf(register) * cRegisterSize;
	ref int64 Integer(MCRegister register) => ref *(int64*)Physical(register);
	ref double Double(int index) => ref *(double*)Physical(X86.XMM0 + (.)index);

	uint8* RegisterOf(Frame frame, Register register)
	{
		if (!register.IsVirtual)
			return Physical((MCRegister)register.mID);
		if (frame.mRegisters.TryAdd(register.mID, let key, let value))
			*value = new:(frame.mAlloc) uint8[cRegisterSize]*;
		return frame.mRegisters[register.mID];
	}

	// Calls

	/// Runs main and returns its result.
	public int Run()
	{
		IRFunction func = null;
		for (let candidate in mModule.mFunctions)
		{
			if (candidate.mName == "main")
				func = candidate;
		}
		if (func == null)
			Fail("a program without main");
		Integer(X86.RDI) = 0;
		Integer(X86.RSI) = (int)(void*)Allocate(16);
		mStackPointer -= 8;
		Call(func);
		Console.Out.Flush();
		return (int32)Integer(X86.RAX);
	}

	/// The return address is on the stack.
	void Call(IRFunction first)
	{
		let entry = mStackPointer;
		var func = first;
		while (func != null)
		{
			if (!mFunctions.TryGetValue(func, let graphs))
			{
				mStackPointer = entry;
				ExternalFunctions.Call(this, func.mName);
				break;
			}
			mStackPointer = entry;
			func = Run(graphs, entry);
		}
		mStackPointer = entry + 8;
	}

	/// Calls what is at an address, for functions of the library with callbacks.
	public void CallAddress(int address)
	{
		mStackPointer = (mStackPointer & ~15) - 8;
		Call((IRFunction)mGlobalAt[address]);
	}

	/// Returns the function that a tail call continues with.
	IRFunction Run(GraphFunction func, int entry)
	{
		let frame = scope Frame();
		frame.mFunc = func;
		frame.mSlots = new .[func.mSlotCount];
		for (let (index, object) in func.mObjects)
		{
			if (object.mIsFixed)
				frame.mObjects[index] = entry + 8 + object.mOffset;
			else if (object.mSize > 0)
			{
				mStackPointer = (mStackPointer - object.mSize) & ~((int)object.mAlign - 1);
				frame.mObjects[index] = mStackPointer;
			}
		}
		mStackPointer &= ~63;
		for (let liveIn in func.mLiveIns)
		{
			if (liveIn.mVirtual.IsValid)
				Internal.MemCpy(RegisterOf(frame, liveIn.mVirtual), Physical(liveIn.mPhysical), cRegisterSize);
		}

		GraphBlock block = func.mBlocks[0];
		for (let candidate in func.mBlocks)
		{
			if (candidate.mNumber < block.mNumber)
				block = candidate;
		}
		while (true)
		{
			GraphBlock target = null;
			for (let node in block.mNodes)
			{
				if (node.mOpcode == X86ISD.RET_GLUE)
				{
					// Values for the x87 stack are operands.
					int index = 0;
					for (let input in node.mInputs)
					{
						if ((input.mType == MVT.f80) && !input.mNode.mRegister.IsValid)
							WriteElements(Physical((index++ == 0) ? X86.FP0 : X86.FP1), &frame.mSlots[input.mSlot], 1, 80);
					}
					return null;
				}
				if (node.mOpcode == X86ISD.TC_RETURN)
				{
					let callee = Callee(frame, node.mInputs[1], node);
					if (callee == null)
						Fail("a tail call of a library function by name");
					return callee;
				}
				if (GraphEvaluator.Run(frame.mSlots.Ptr, node))
					continue;
				// The first jump that is taken is the last thing that happens in a block.
				target = RunSpecial(frame, node);
				if (target != null)
					break;
			}
			if (target == null)
				target = block.mNext;
			if (target == null)
				Fail(scope $"the end of '{func.mSource.mName}'");
			EnterBlock(frame, target, block);
			block = target;
		}
	}

	void EnterBlock(Frame frame, GraphBlock block, GraphBlock from)
	{
		if (block.mPhis.IsEmpty)
			return;
		// All of them read before one writes.
		let values = scope uint8[block.mPhis.Count * cRegisterSize]*;
		for (let phi in block.mPhis)
		{
			bool isFound = false;
			for (let (register, source) in phi.mIncoming)
			{
				if (source != from)
					continue;
				Internal.MemCpy(values + @phi.Index * cRegisterSize, RegisterOf(frame, register), cRegisterSize);
				isFound = true;
				break;
			}
			if (!isFound)
			{
				Console.Error.WriteLine(scope $"bllc: interpreter: phi of bb.{block.mNumber} in '{frame.mFunc.mSource.mName}' has no value for bb.{from.mNumber}");
				Environment.Exit(1);
			}
		}
		for (let phi in block.mPhis)
			Internal.MemCpy(RegisterOf(frame, phi.mRegister), values + @phi.Index * cRegisterSize, cRegisterSize);
	}

	/// Nothing for a function that only has a name.
	IRFunction Callee(Frame frame, GraphNode.Input input, GraphNode call)
	{
		let producer = frame.mSlots[input.mSlot];
		let address = (int)producer.ZExtValue;
		if (mGlobalAt.TryGetValue(address, let global))
			return global as IRFunction;
		return null;
	}

	readonly List<String> mSymbolNames = new .() ~ DeleteContainerAndItems!(_);

	/// Nodes that need registers, the frame or the program. Returns the block that the node jumps to.
	GraphBlock RunSpecial(Frame frame, GraphNode node)
	{
		let slots = frame.mSlots.Ptr;
		void Set(int64 value, int result = 0) { slots[node.mResults[result].mSlot] = .(node.mResults[result].mType.ScalarBits, (uint64)value); }
		int Get(int index) => (int)slots[node.mInputs[index].mSlot].ZExtValue;

		switch (node.mOpcode)
		{
		case ISD.EntryToken, ISD.TokenFactor, ISD.Register, ISD.RegisterMask, ISD.BasicBlock, ISD.VALUETYPE, ISD.CONDCODE, ISD.SRCVALUE, ISD.MDNODE_SDNODE,
			ISD.LIFETIME_START, ISD.LIFETIME_END, ISD.EH_LABEL, ISD.ANNOTATION_LABEL, ISD.VAEND, ISD.PREFETCH, ISD.ATOMIC_FENCE, ISD.FAKE_USE:
		case ISD.GlobalAddress, ISD.TargetGlobalAddress, ISD.GlobalTLSAddress, ISD.TargetGlobalTLSAddress:
			Set(AddressOf(node.mGlobal) + node.mOffset);
		case ISD.ExternalSymbol, ISD.TargetExternalSymbol:
			// Numbers that are no addresses stand for names.
			let name = new String(node.mSymbol);
			mSymbolNames.Add(name);
			Set(-mSymbolNames.Count);
		case ISD.FrameIndex, ISD.TargetFrameIndex:
			Set(frame.mObjects[node.mIndex]);
		case ISD.ConstantPool, ISD.TargetConstantPool:
			if (mConstants.TryAdd(node.mConstantValue, let key, let value))
			{
				*value = Allocate((int)mLayout.AllocSize(node.mConstantValue.mType) + 64);
				Initialize(*value, node.mConstantValue);
			}
			Set((int)(void*)mConstants[node.mConstantValue] + node.mOffset);
		case ISD.JumpTable, ISD.TargetJumpTable:
			Set(node.mIndex);
		case ISD.BlockAddress, ISD.TargetBlockAddress:
			Set(AddressOf(node.mSource));
		case ISD.BRIND:
			for (let candidate in frame.mFunc.mBlocks)
			{
				if ((candidate.mSource != null) && mBlockAddresses.TryGetValue(candidate.mSource, let address) && (address == Get(1)))
					return candidate;
			}
			Fail("a jump to an unknown address");
		case ISD.CopyToReg:
			let register = RegisterNodeOf(node, 1);
			let value = node.mInputs[2];
			if (!register.IsVirtual)
			{
				// Writing the low half of a register clears the rest.
				if (value.mType == MVT.i32)
					Internal.MemSet(Physical((MCRegister)register.mID), 0, 8);
			}
			let count = value.mType.IsVector ? value.mType.Count : 1;
			if (register.mID == X86.RSP)
				mStackPointer = Get(2);
			WriteElements(RegisterOf(frame, register), slots + value.mSlot, count, value.mType.ScalarBits);
		case ISD.CopyFromReg, X86ISD.POP_FROM_X87_REG:
			let register = RegisterNodeOf(node, 1);
			if (register.mID == X86.RSP)
			{
				Set(mStackPointer);
				break;
			}
			let type = node.Type;
			let source = RegisterOf(frame, register);
			for (int i < (type.IsVector ? type.Count : 1))
				slots[node.mResults[0].mSlot + i] = ReadBits(source, i * type.ScalarBits, type.ScalarBits);
		case ISD.CALLSEQ_START:
			mStackPointer -= Get(1);
		case ISD.CALLSEQ_END:
			mStackPointer += Get(1);
		case X86ISD.CALL, X86ISD.NT_CALL:
			let callee = Callee(frame, node.mInputs[1], node);
			let before = mStackPointer;
			mStackPointer -= 8;
			if (callee != null)
				Call(callee);
			else
			{
				let number = -Get(1);
				if ((number <= 0) || (number > mSymbolNames.Count))
					Fail("a call of an unknown address");
				ExternalFunctions.Call(this, mSymbolNames[number - 1]);
				mStackPointer += 8;
			}
			Runtime.Assert(mStackPointer == before);
			for (let input in node.mInputs)
			{
				if (input.mNode.mPreserved != null)
					Clobber(input.mNode.mPreserved);
			}
		case ISD.BR:
			return node.mInputs[1].mNode.mBlock;
		case ISD.BRCOND:
			if (slots[node.mInputs[1].mSlot][0])
				return node.mInputs[2].mNode.mBlock;
		case ISD.BR_CC:
			if (GraphEvaluator.Compare(slots, node.mInputs[2], node.mInputs[3], 0, node.mInputs[1].mNode.mCondition))
				return node.mInputs[4].mNode.mBlock;
		case ISD.BR_JT:
			return frame.mFunc.mTables[Get(1)][Get(2)];
		case ISD.STACKSAVE:
			Set(mStackPointer);
		case ISD.STACKRESTORE:
			mStackPointer = Get(1);
		case ISD.DYNAMIC_STACKALLOC:
			let align = Math.Max(Get(2), 16);
			mStackPointer = (mStackPointer - Get(1)) & ~(align - 1);
			Set(mStackPointer);
		case ISD.VASTART:
			let list = (uint8*)(void*)Get(1);
			*(uint32*)list = frame.mFunc.mGPOffset;
			*(uint32*)(list + 4) = frame.mFunc.mFPOffset;
			*(int*)(list + 8) = frame.mObjects[frame.mFunc.mVarArgsIndex];
			*(int*)(list + 16) = frame.mObjects[frame.mFunc.mSaveAreaIndex];
		case ISD.VACOPY:
			Internal.MemCpy((void*)Get(1), (void*)Get(2), 24);
		case X86ISD.VASTART_SAVE_XMM_REGS:
			if (Get(1) == 0)
				break;
			for (int i = 4; i < node.mInputs.Count; i++)
			{
				let register = node.mInputs[i].mNode.mRegister;
				if (register.IsValid)
					Internal.MemCpy((void*)(Get(2) + Get(3) + (i - 4) * 16), RegisterOf(frame, register), 16);
			}
		case X86ISD.REP_MOVS, X86ISD.REP_STOS:
			let size = node.mInputs[1].mNode.mMemoryVT.StoreSize;
			var dest = (uint8*)(void*)(int)Integer(X86.RDI);
			var source = (uint8*)(void*)(int)Integer(X86.RSI);
			for (int i < Integer(X86.RCX))
			{
				Internal.MemCpy(dest, (node.mOpcode == X86ISD.REP_MOVS) ? source : Physical(X86.RAX), (int)size);
				dest += (int)size;
				source += (int)size;
			}
		case ISD.TRAP:
			Console.Out.Flush();
			Environment.Exit(133);
		default:
			Fail(scope $"the node '{(node.mOpcode < ISD.BUILTIN_OP_END) ? ISD.GetName(node.mOpcode) : X86ISD.GetName(node.mOpcode)}'");
		}
		return null;
	}

	static Register RegisterNodeOf(GraphNode node, int index) => node.mInputs[index].mNode.mRegister;

	/// Makes sure that nothing relies on registers that a call may change, apart from those of results.
	void Clobber(uint8* preserved)
	{
		for (int register = 1; register < mRegisterInfo.NumRegisters; register++)
		{
			if (RootOf((.)register) != register)
				continue;
			bool isResult = false;
			for (let result in MCRegister[?](X86.RAX, X86.RDX, X86.RCX, X86.XMM0, X86.XMM1, X86.XMM2, X86.XMM3, X86.FP0, X86.FP1))
				isResult |= RootOf(result) == register;
			if (!isResult && MachineOperand.Clobbers(preserved, (.)register))
				Internal.MemSet(mPhysical + register * cRegisterSize, 0xA5, cRegisterSize);
		}
	}

	// For ExternalFunctions

	static MCRegister[6] sIntegerRegisters = .(X86.RDI, X86.RSI, X86.RDX, X86.RCX, X86.R8, X86.R9);

	public int64 GetInteger(int index) => (index < 6) ? Integer(sIntegerRegisters[index]) : StackArgument(index - 6);
	public void SetInteger(int index, int64 value) { Integer(sIntegerRegisters[index]) = value; }
	/// Behind the return address.
	public ref int64 StackArgument(int index) => ref *(int64*)(void*)(mStackPointer + 8 + index * 8);
	public APFloat GetFloat(int index, FloatKind kind) => (kind == .X87Extended) ? .(kind, ReadBits((.)(void*)&StackArgument(index * 2), 0, 80)) :
		.(kind, ReadBits(Physical(X86.XMM0 + (.)index), 0, kind.SizeInBits));
	public void ReturnInteger(int64 value) { Integer(X86.RAX) = value; }
	public int64 ReturnedInteger => Integer(X86.RAX);
	/// The processor makes negative NaNs.
	public void ReturnComputed(APFloat value, bool hadNaN) => Return((value.IsNaN && !hadNaN) ? APFloat.QuietNaN(value.mKind, true) : value);
	public void Return(APFloat value) => WriteBits(Physical((value.mKind == .X87Extended) ? X86.FP0 : X86.XMM0), 0, value.mBits);
	public void Unknown(StringView name) => Fail(scope $"the function '{name}'");
}
