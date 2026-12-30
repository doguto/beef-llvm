// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/CodeGen/AsmPrinter/AsmPrinter.cpp, for ELF
using System;
using System.Collections;
using BeefLLVM.ADT;
using BeefLLVM.BinaryFormat;
using BeefLLVM.IR;
using BeefLLVM.MC;

namespace BeefLLVM.CodeGen;

/// Writes a module to a streamer: globals, and functions after they went through all passes.
abstract class AsmPrinter
{
	public readonly Module mModule;
	public readonly MCContext mContext;
	public readonly MCStreamer mStreamer;
	protected readonly DataLayout mLayout;
	public readonly TargetLoweringObjectFile mObjectFile ~ delete _;
	EHStreamer mExceptions ~ delete _;
	Dictionary<BasicBlock, MCSymbol> mBlockSymbols = new .() ~ delete _;

	protected this(Module module, MCStreamer streamer)
	{
		mModule = module;
		mStreamer = streamer;
		mContext = streamer.mContext;
		mLayout = module.mDataLayout;
		mObjectFile = new .(mContext, mLayout);
		mExceptions = new .(this);
	}

	protected abstract void EmitInstruction(MachineInstr inst);
	/// Assembles source in the current section.
	protected abstract void EmitAssembly(StringView source);
	/// Prints a register or an immediate the way modifier asks for, 0 if there is none. Fails if they do not fit.
	protected abstract Result<void> PrintAsmOperand(MachineInstr inst, int operand, char8 modifier, String text);
	protected abstract Result<void> PrintAsmMemoryOperand(MachineInstr inst, int operand, char8 modifier, String text);

	public void ReportError(StringView message) => mContext.ReportError(message);

	// Symbols

	Dictionary<GlobalValue, int> mUnnamed = new .() ~ delete _;

	public MCSymbol GetSymbol(GlobalValue global)
	{
		var name = global.Name;
		if (name.IsEmpty)
		{
			if (!mUnnamed.TryGetValue(global, var number))
			{
				number = mUnnamed.Count + 1;
				mUnnamed[global] = number;
			}
			name = scope:: $"__unnamed_{number}";
		}
		if (name.StartsWith('\x01'))
			return mContext.GetOrCreateSymbol(name.Substring(1));
		if (global.mLinkage == .Private)
			return mContext.GetOrCreateSymbol(scope $"{mContext.mAsmInfo.mPrivateGlobalPrefix}{name}");
		return mContext.GetOrCreateSymbol(name);
	}

	/// The label of a block whose address is taken.
	public MCSymbol GetBlockAddressSymbol(BasicBlock block)
	{
		if (!mBlockSymbols.TryGetValue(block, var symbol))
		{
			symbol = mContext.CreateTempSymbol();
			mBlockSymbols[block] = symbol;
		}
		return symbol;
	}

	static bool IsAddressTaken(BasicBlock block)
	{
		for (let use in block.Uses)
		{
			if (use.mUser is BlockAddress)
				return true;
		}
		return false;
	}

	void EmitVisibility(MCSymbol symbol, Visibility visibility)
	{
		switch (visibility)
		{
		case .Default:
		case .Hidden: mStreamer.EmitSymbolAttribute(symbol, .Hidden);
		case .Protected: mStreamer.EmitSymbolAttribute(symbol, .Protected);
		}
	}

	void EmitLinkage(GlobalValue global, MCSymbol symbol)
	{
		switch (global.mLinkage)
		{
		case .Common, .LinkOnceAny, .LinkOnceODR, .WeakAny, .WeakODR: mStreamer.EmitSymbolAttribute(symbol, .Weak);
		case .External: mStreamer.EmitSymbolAttribute(symbol, .Global);
		case .Private, .Internal:
		default: Runtime.FatalError(scope $"'{global.Name}' is not a definition");
		}
	}

	// Module

	public void Run(delegate void(IRFunction) emitFunction)
	{
		mStreamer.InitSections();
		mStreamer.EmitFileDirective(mModule.mSourceFileName);
		EmitModuleAssembly();
		for (let func in mModule.mFunctions)
		{
			if (!func.IsDeclaration && (func.mLinkage != .AvailableExternally))
				emitFunction(func);
		}
		for (let global in mModule.mGlobals)
			EmitGlobalVariable(global);
		mExceptions.EndModule();
		for (let func in mModule.mFunctions)
		{
			if (func.IsDeclaration && !func.IsIntrinsic)
				EmitVisibility(GetSymbol(func), func.mVisibility);
		}
		for (let global in mModule.mGlobals)
			EmitExternalWeak(global);
		for (let func in mModule.mFunctions)
			EmitExternalWeak(func);
		for (let alias in mModule.mAliases)
			EmitAlias(alias);
		for (let ifunc in mModule.mIFuncs)
			EmitIFunc(ifunc);
		for (let named in mModule.mNamedMetadata)
		{
			if (named.mName != "llvm.ident")
				continue;
			for (let node in named.mOperands)
			{
				if (let text = node.mOperands[0] as MDString)
					mStreamer.EmitIdent(text.mString);
			}
		}
		let trampoline = mModule.GetNamed("llvm.init.trampoline");
		if ((trampoline == null) || !trampoline.HasUses)
			mStreamer.SwitchSection(mContext.ObjectFileInfo.StackSection);
		mStreamer.Finish();
	}

	void EmitExternalWeak(GlobalValue global)
	{
		if (global.mLinkage == .ExternalWeak)
			mStreamer.EmitSymbolAttribute(GetSymbol(global), .Weak);
	}

	void EmitGlobalVariable(GlobalVariable global)
	{
		let symbol = GetSymbol(global);
		if (!global.IsDeclaration && EmitSpecialGlobal(global))
			return;
		EmitVisibility(symbol, global.mVisibility);
		if (global.IsDeclaration)
			return;
		symbol.RedefineIfPossible();
		if (symbol.IsDefined || symbol.IsVariable)
			ReportError(scope $"symbol '{symbol.mName}' is already defined");
		mStreamer.EmitSymbolAttribute(symbol, (global.mThreadLocal != .None) ? .TypeTLS : .TypeObject);
		let kind = mObjectFile.GetKind(global);
		let size = mLayout.AllocSize(global.mValueType);
		let alignment = GetAlignment(global);
		if (kind == .Common)
		{
			mStreamer.EmitCommonSymbol(symbol, Math.Max(size, 1), alignment);
			return;
		}
		let section = mObjectFile.GetSection(global, kind);
		if ((kind == .BSSLocal) && (section == mContext.ObjectFileInfo.BSSSection))
		{
			mStreamer.EmitLocalCommonSymbol(symbol, Math.Max(size, 1), alignment);
			return;
		}
		mStreamer.SwitchSection(section);
		EmitLinkage(global, symbol);
		if (alignment > 1)
			mStreamer.EmitValueToAlignment(alignment);
		mStreamer.EmitLabel(symbol);
		EmitConstant(global.Initializer);
		mStreamer.EmitELFSize(symbol, MCConstantExpr.Create((.)size, mContext));
	}

	/// The given alignment, or else the preferred one of the type.
	uint64 GetAlignment(GlobalVariable global)
	{
		if ((global.mAlign != 0) && (global.mSection != null))
			return global.mAlign;
		var alignment = mLayout.PreferredAlign(global.mValueType);
		if (global.mAlign != 0)
			alignment = (global.mAlign >= alignment) ? global.mAlign : Math.Max(global.mAlign, mLayout.ABIAlign(global.mValueType));
		else if (mLayout.SizeInBits(global.mValueType) > 128)
			alignment = Math.Max(alignment, 16);
		return alignment;
	}

	/// Handles variables that only tell the compiler something.
	bool EmitSpecialGlobal(GlobalVariable global)
	{
		if ((global.Name == "llvm.used") || ((global.mSection != null) && (global.mSection == "llvm.metadata")) || (global.mLinkage == .AvailableExternally))
			return true;
		if (global.mLinkage != .Appending)
			return false;
		if (global.Name == "llvm.global_ctors")
			EmitStructors(global.Initializer, true);
		else if (global.Name == "llvm.global_dtors")
			EmitStructors(global.Initializer, false);
		else
			ReportError(scope $"unknown special variable with appending linkage: {global.Name}");
		return true;
	}

	void EmitStructors(Constant list, bool isConstructor)
	{
		let structors = scope List<(int mPriority, Constant mFunc, GlobalValue mKey)>();
		if (let array = list as ConstantAggregate)
		{
			for (int i < array.NumOperands)
			{
				let entry = array.GetOperand(i) as ConstantAggregate;
				if ((entry == null) || entry.GetElement(1).IsNullValue)
					continue;
				structors.Add(((int)((ConstantInt)entry.GetElement(0)).mValue.LimitedValue(65535), entry.GetElement(1), entry.GetElement(2) as GlobalValue));
			}
		}
		// Equal priorities keep their order.
		for (int i = 1; i < structors.Count; i++)
		{
			for (int j = i; (j > 0) && (structors[j - 1].mPriority > structors[j].mPriority); j--)
				Swap!(structors[j - 1], structors[j]);
		}
		for (let structor in structors)
		{
			if ((structor.mKey != null) && structor.mKey.IsDeclaration)
				continue;
			mStreamer.SwitchSection(mObjectFile.GetStructorSection(isConstructor, structor.mPriority, (structor.mKey != null) ? GetSymbol(structor.mKey) : null));
			mStreamer.EmitValueToAlignment(8);
			mStreamer.EmitValue(LowerConstant(structor.mFunc), 8);
		}
	}

	void EmitAlias(GlobalIndirect alias)
	{
		if (alias.mLinkage == .AvailableExternally)
			return;
		let symbol = GetSymbol(alias);
		if (!alias.mLinkage.IsLocal)
			EmitLinkage(alias, symbol);
		if (alias.mValueType.IsFunction)
			mStreamer.EmitSymbolAttribute(symbol, .TypeFunction);
		else
			mStreamer.EmitSymbolAttribute(symbol, .TypeObject);
		EmitVisibility(symbol, alias.mVisibility);
		mStreamer.EmitAssignment(symbol, LowerConstant(alias.Target));
		if (!(alias.Target is GlobalValue) && !alias.mValueType.IsFunction && alias.mValueType.IsSized)
			mStreamer.EmitELFSize(symbol, MCConstantExpr.Create((.)mLayout.AllocSize(alias.mValueType), mContext));
	}

	void EmitIFunc(GlobalIndirect ifunc)
	{
		let symbol = GetSymbol(ifunc);
		if (!ifunc.mLinkage.IsLocal)
			EmitLinkage(ifunc, symbol);
		mStreamer.EmitSymbolAttribute(symbol, .TypeIndFunction);
		EmitVisibility(symbol, ifunc.mVisibility);
		mStreamer.EmitAssignment(symbol, LowerConstant(ifunc.Target));
	}

	// Functions

	public void EmitFunction(MachineFunction func)
	{
		let source = func.mSource;
		let symbol = GetSymbol(source);
		let section = mObjectFile.GetSection(source, .Text);
		mStreamer.SwitchSection(section);
		EmitVisibility(symbol, source.mVisibility);
		EmitLinkage(source, symbol);
		mStreamer.EmitCodeAlignment(Math.Max(source.mAlign, 16));
		mStreamer.EmitSymbolAttribute(symbol, .TypeFunction);
		if (source.PrefixData != null)
			EmitConstant(source.PrefixData);
		mStreamer.EmitLabel(symbol);
		if (source.PrologueData != null)
			EmitConstant(source.PrologueData);

		mBlockLabels.Clear();
		for (let block in func.Blocks)
		{
			for (let inst in block.Instructions)
			{
				for (let operand in ref inst.mOperands)
				{
					if (operand.mKind == .Block)
						GetBlockLabel(operand.Block);
				}
			}
		}
		if (func.mJumpTables != null)
		{
			for (let table in func.mJumpTables.mTables)
			{
				for (let block in table)
					GetBlockLabel(block);
			}
		}
		// Constants may still contain the addresses of blocks that were never generated.
		let generated = scope HashSet<BasicBlock>();
		for (let block in func.Blocks)
		{
			if (block.mSource != null)
				generated.Add(block.mSource);
		}
		for (let block in source.Blocks)
		{
			if (IsAddressTaken(block) && !generated.Contains(block))
				mStreamer.EmitLabel(GetBlockAddressSymbol(block));
		}
		mStreamer.EmitCFIStartProc();
		mExceptions.BeginFunction(func);
		EmitFunctionBodyStart(func);
		for (let block in func.Blocks)
		{
			if (block.mAlign > 1)
				mStreamer.EmitCodeAlignment(block.mAlign);
			if ((block.mSource != null) && IsAddressTaken(block.mSource))
				mStreamer.EmitLabel(GetBlockAddressSymbol(block.mSource));
			if (mBlockLabels.TryGetValue(block, let label))
				mStreamer.EmitLabel(label);
			for (let inst in block.Instructions)
				EmitInstruction(inst);
		}
		if ((func.FirstBlock == func.LastBlock) && (func.FirstBlock.mFirst == null))
		{
			// Two functions must not have the same address.
			EmitNop();
		}
		let end = mContext.CreateTempSymbol("func_end");
		mStreamer.EmitLabel(end);
		mStreamer.EmitELFSize(symbol, MCBinaryExpr.CreateSub(end, symbol, mContext));
		mStreamer.EmitCFIEndProc();
		mExceptions.EndFunction(func, end);
		mStreamer.SwitchSection(section);
		EmitFunctionBodyEnd(func, section);
		EmitJumpTables(func);
	}

	Dictionary<MachineBasicBlock, MCSymbol> mBlockLabels = new .() ~ delete _;

	public MCSymbol GetBlockLabel(MachineBasicBlock block)
	{
		if (!mBlockLabels.TryGetValue(block, var label))
		{
			label = mContext.CreateTempSymbol("BB");
			mBlockLabels[block] = label;
		}
		return label;
	}

	List<MCSymbol> mJumpTableSymbols = new .() ~ delete _;

	public MCSymbol GetJumpTableSymbol(int index)
	{
		while (mJumpTableSymbols.Count <= index)
			mJumpTableSymbols.Add(mContext.CreateTempSymbol("JTI"));
		return mJumpTableSymbols[index];
	}

	/// Entries are distances from the table, so that they need no relocation at run time.
	void EmitJumpTables(MachineFunction func)
	{
		if (func.mJumpTables != null)
		{
			mStreamer.SwitchSection(mContext.ObjectFileInfo.ReadOnlySection);
			for (let table in func.mJumpTables.mTables)
			{
				let symbol = GetJumpTableSymbol(@table.Index);
				mStreamer.EmitValueToAlignment(4);
				mStreamer.EmitLabel(symbol);
				for (let block in table)
					mStreamer.EmitValue(MCBinaryExpr.CreateSub(GetBlockLabel(block), symbol, mContext), 4);
			}
		}
		mJumpTableSymbols.Clear();
	}

	protected abstract void EmitNop();

	protected virtual void EmitFunctionBodyStart(MachineFunction func)
	{
	}

	/// For tables that belong to a function. The section may be changed.
	protected virtual void EmitFunctionBodyEnd(MachineFunction func, MCSection section)
	{
	}

	// Constants

	void EmitZeros(uint64 size)
	{
		if (size > 0)
			mStreamer.EmitZeros(size);
	}

	/// The bits of an integer or a floating point number, least significant byte first.
	void EmitBits(APInt value, uint64 size)
	{
		uint64 left = size;
		for (int i = 0; left > 0; i++)
		{
			let part = Math.Min(left, 8);
			var word = (i < value.WordCount) ? value.GetWord(i) : 0;
			if (part < 8)
				word &= ((uint64)1 << (int)(part * 8)) - 1;
			// Only sizes the assembler has a directive for.
			for (uint64 done = 0; done < part;)
			{
				uint64 step = 8;
				while (step > part - done)
					step /= 2;
				mStreamer.EmitIntValue((step == 8) ? word : ((word >> (int)(done * 8)) & (((uint64)1 << (int)(step * 8)) - 1)), (.)step);
				done += step;
			}
			left -= part;
		}
	}

	/// Emits a constant with the padding of its type.
	public void EmitConstant(Constant constant)
	{
		let type = constant.mType;
		let size = mLayout.AllocSize(type);
		if (size == 0)
			return;
		if (constant.IsNullValue || (constant is UndefValue))
		{
			EmitZeros(size);
			return;
		}
		if (let number = constant as ConstantInt)
		{
			let storeSize = mLayout.StoreSize(type);
			EmitBits(number.mValue.ZExt((.)storeSize * 8), storeSize);
			EmitZeros(size - storeSize);
			return;
		}
		if (let number = constant as ConstantFP)
		{
			let storeSize = mLayout.StoreSize(type);
			EmitBits(number.mValue.mBits, storeSize);
			EmitZeros(size - storeSize);
			return;
		}
		if (let text = constant as ConstantString)
		{
			mStreamer.EmitBytes(text.mBytes);
			return;
		}
		if (type.IsStruct)
		{
			let layout = mLayout.GetStructLayout(type);
			uint64 position = 0;
			for (int i < type.mContained.Count)
			{
				let offset = layout.mOffsets[i];
				EmitZeros(offset - position);
				EmitConstant(constant.GetElement(i));
				position = offset + mLayout.AllocSize(type.mContained[i]);
			}
			EmitZeros(size - position);
			return;
		}
		if (type.IsArray)
		{
			for (int i < (int)type.NumElements)
				EmitConstant(constant.GetElement(i));
			return;
		}
		if (type.IsVector && ((constant is ConstantAggregate) || (constant is ConstantSplat)))
		{
			EmitVector(constant, size);
			return;
		}
		if (type.IsPointer || (type.IsInteger && (type.BitWidth <= 64)))
		{
			let storeSize = mLayout.StoreSize(type);
			if ((storeSize & (storeSize - 1)) == 0)
			{
				mStreamer.EmitValue(LowerConstant(constant), (.)storeSize);
				EmitZeros(size - storeSize);
				return;
			}
		}
		let text = scope String();
		AsmWriter.PrintOperand(constant, text, true);
		ReportError(scope $"unsupported expression in static initializer: {text}");
	}

	/// Vectors have no padding between their elements.
	void EmitVector(Constant constant, uint64 size)
	{
		let element = constant.mType.ElementType;
		let count = (int)constant.mType.NumElements;
		if (element.IsPointer)
		{
			for (int i < count)
				EmitConstant(constant.GetElement(i));
			EmitZeros(size - (uint64)count * 8);
			return;
		}
		let width = element.PrimitiveSizeInBits;
		APInt bits = .Zero(width * count);
		for (int i < count)
		{
			let value = constant.GetElement(i);
			if (let number = value as ConstantInt)
				bits = bits.Insert(number.mValue, i * width);
			else if (let number = value as ConstantFP)
				bits = bits.Insert(number.mValue.mBits, i * width);
			else if (!(value is UndefValue) && !value.IsNullValue)
				ReportError("unsupported vector element in static initializer");
		}
		let storeSize = (uint64)(width * count + 7) / 8;
		EmitBits(bits, storeSize);
		EmitZeros(size - storeSize);
	}

	/// An expression for the value of a constant of up to 64 bits.
	public MCExpr LowerConstant(Constant constant)
	{
		if (constant.IsNullValue || (constant is UndefValue))
			return MCConstantExpr.Create(0, mContext);
		if (let number = constant as ConstantInt)
			return MCConstantExpr.Create((.)number.ZExtValue, mContext);
		if (let global = constant as GlobalValue)
			return MCSymbolRefExpr.Create(GetSymbol(global), mContext);
		if (let address = constant as BlockAddress)
			return MCSymbolRefExpr.Create(GetBlockAddressSymbol(address.Block), mContext);
		if (let wrapper = constant as GlobalWrapper)
			return LowerWrapper(wrapper);
		if (let expr = constant as ConstantExpr)
		{
			Constant Operand(int index) => (Constant)expr.GetOperand(index);
			switch (expr.mOpcode)
			{
			case .GetElementPtr:
				let baseExpr = LowerConstant(Operand(0));
				if (GetConstantOffset(expr, mLayout, let offset))
					return (offset == 0) ? baseExpr : MCBinaryExpr.CreateAdd(baseExpr, MCConstantExpr.Create(offset, mContext), mContext);
			case .Trunc, .BitCast, .IntToPtr, .PtrToInt, .PtrToAddr, .AddrSpaceCast: return LowerConstant(Operand(0));
			case .Sub: return MCBinaryExpr.CreateSub(LowerConstant(Operand(0)), LowerConstant(Operand(1)), mContext);
			case .Add: return MCBinaryExpr.CreateAdd(LowerConstant(Operand(0)), LowerConstant(Operand(1)), mContext);
			default:
			}
		}
		let text = scope String();
		AsmWriter.PrintOperand(constant, text, true);
		ReportError(scope $"unsupported expression in static initializer: {text}");
		return MCConstantExpr.Create(0, mContext);
	}

	protected abstract MCExpr LowerWrapper(GlobalWrapper wrapper);

	/// The distance in bytes of an element address with constant indices.
	public static bool GetConstantOffset(User address, DataLayout layout, out int64 offset)
	{
		offset = 0;
		let isInst = address is GetElementPtrInst;
		var type = isInst ? ((GetElementPtrInst)address).mSourceType : ((ConstantExpr)address).mSourceType;
		for (int i = 1; i < address.NumOperands; i++)
		{
			var index = address.GetOperand(i) as Constant;
			if (index == null)
				return false;
			if (index.mType.IsVector)
				index = index.SplatValue;
			let number = index as ConstantInt;
			if (number == null)
				return false;
			if (i > 1)
			{
				if (type.IsStruct)
				{
					let field = (int)number.ZExtValue;
					offset += (.)layout.GetStructLayout(type).mOffsets[field];
					type = type.mContained[field];
					continue;
				}
				let element = type.ElementType;
				offset &+= number.mValue.SExtOrTrunc(64).SExtValue &* (int64)GetElementStride(type, layout);
				type = element;
				continue;
			}
			offset &+= number.mValue.SExtOrTrunc(64).SExtValue &* (int64)layout.AllocSize(type);
		}
		return true;
	}

	/// The distance between elements of an array or vector.
	public static uint64 GetElementStride(IRType type, DataLayout layout) =>
		type.IsVector ? (layout.SizeInBits(type.ElementType) + 7) / 8 : layout.AllocSize(type.ElementType);
}
