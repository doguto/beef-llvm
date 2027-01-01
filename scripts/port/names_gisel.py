# Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
# under the Apache License v2.0 with LLVM Exceptions.
# See LICENSE for license information.
# SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
"""Names of GlobalISel's classes, in the form of names.py. Classes of generic instructions like GLoad become the instruction itself and a test of its opcode."""
import re

# The class of generic instructions: what it derives from and the values of its accessors, filled by read().
CLASSES = {}

TYPES = {"MachineInstrBuilder": "MachineInstr", "CmpPredicate": "CmpPredicate", "Predicate": "CmpPredicate", "MachineIRBuilderBase": "MachineIRBuilder", "GISelInstProfileBuilder": "GISelProfile",
         "LegalizeAction": "GLegalizeAction", "MIBuilder": "MachineIRBuilder", "FastMathFlags": "FastMathFlags", "BlockAddress": "BlockAddress", "LocationSize": "LocationSize",
         "LegacyLegalizeAction": "GLegalizeAction", "VRegAttrs": "VRegAttrs", "RegClassOrRegBank": "RegClassOrRegBank", "ArgInfo": "CallArgInfo", "MachineOperand": "MachineOperand"}
VALUES = {"DstOp", "SrcOp", "LLT", "ValueAndVReg", "FPValueAndVReg", "DefinitionAndSourceRegister", "VRegAttrs", "CmpPredicate", "LegalityQuery", "LegalizeActionStep", "GLegalizeAction", "MemDesc",
          "ArgFlagsTy", "PhiInfo", "MatchInfo"}

_lookup = {
    "getSizeInBits": "{0}.Bits", "getSizeInBytes": "{0}.Bytes", "getScalarSizeInBits": "{0}.ScalarBits", "getNumElements": "{0}.Count", "getElementCount": "{0}.Count", "getElementType": "{0}.Element",
    "getScalarType": "{0}.ScalarType", "getAddressSpace": "{0}.AddressSpace", "isValid": "{0}.IsValid", "isPointerOrPointerVector": "{0}.IsPointerOrPointerVector", "isPointer": "{0}.IsPointer",
    "changeElementType": "{0}.ChangeElement({1})", "changeElementSize": "{0}.ChangeElementSize({1})", "changeElementCount": "{0}.ChangeCount({1})", "isFixedVector": "{0}.IsFixedVector",
    "isScalableVector": "{0}.IsScalableVector", "isScalable": "{0}.IsScalableVector", "divide": "{0}.Divide({1})", "multiplyElements": "{0}.MultiplyElements({1})", "isByteSized": "{0}.IsByteSized",
    "isPointerVector": "{0}.IsPointerVector", "isToken": "{0}.IsToken"}
METHODS = {
    **{f"LLT.{name}": template for name, template in _lookup.items()},
    **{f"{owner}.{name}": template for owner in ("MachineIRBuilder", "CSEMIRBuilder") for name, template in {
        "getMF": "{0}.mFunc", "getMRI": "{0}.mRegInfo", "getTII": "{0}.mInstrInfo", "getDL": "{0}.mDebugLoc", "getDebugLoc": "{0}.mDebugLoc", "setDebugLoc": "{0}.mDebugLoc = {1}", "getDataLayout": "{0}.DataLayout",
        "getContext": "{0}.Context", "getMBB": "{0}.mBlock", "getInsertPt": "{0}.mPosition", "getObserver": "{0}.mObserver", "getCSEInfo": "{0}.mCSEInfo", "setCSEInfo": "{0}.mCSEInfo = {1}",
        "setChangeObserver": "{0}.mObserver = {1}", "isObservingChanges": "({0}.mObserver != null)", "stopObservingChanges": "{0}.mObserver = null"}.items()},
    "SrcOp.getLLTTy": "{0}.GetType({1})", "DstOp.getLLTTy": "{0}.GetType({1})", "SrcOp.getReg": "{0}.Reg", "DstOp.getReg": "{0}.Reg", "SrcOp.getSrcOpKind": "{0}.mKind", "DstOp.getDstOpKind": "{0}.mKind",
    "SrcOp.getImm": "{0}.Imm", "SrcOp.getPredicate": "{0}.Predicate", "DstOp.getRegClass": "{0}.mRegClass",
    "MachineInstrBuilder.addMemOperand": "{0}.Memory({1})", "MachineInstrBuilder.addPredicate": "{0}.Add(.Predicate((.){1}))", "MachineInstrBuilder.addIntrinsicID": "{0}.Add(.IntrinsicID((.){1}))",
    "MachineInstrBuilder.addShuffleMask": "{0}.Add(.ShuffleMask({1}))", "MachineInstrBuilder.addCImm": "{0}.Add(.CImm({1}))", "MachineInstrBuilder.addFPImm": "{0}.Add(.FPImm({1}))",
    "MachineInstrBuilder.addMetadata": "{0}.Add(.Metadata({1}))", "MachineInstrBuilder.addBlockAddress": "{0}.Add(.BlockAddress({*}))", "MachineInstrBuilder.setOperandDead": "{0}.SetOperandDead({1})",
    "MachineInstrBuilder.addFrameIndex": "{0}.Frame((.){1})", "MachineInstrBuilder.constrainAllUses": "GISel.ConstrainSelectedInstRegOperands({0}, {rest})",
    "MachineInstrBuilder.setMemRefs": "{0}.CloneMemOperands({1})", "MachineInstrBuilder.setMIFlags": "{0}.With({1})", "MachineInstrBuilder.setMIFlag": "{0}.With({1})",
    "MachineInstr.getFlags": "({0}.mFlags & .AllMath)", "MachineInstr.setFlags": "{0}.SetFlags({1})", "MachineInstr.getMF": "{0}.Func", "MachineInstr.isPHI": "{0}.IsPHI", "MachineInstr.getPrevNode": "{0}.mPrev",
    "MachineInstr.setPhysRegsDeadExcept": "{0}.SetPhysRegsDeadExcept({*})", "MachineInstr.memoperands_begin": "{0}.MemOperands[0]", "MachineInstr.memoperands": "{0}.MemOperands",
    "MachineInstr.isPreISelOpcode": "{0}.IsPreISelOpcode", "MachineInstr.addMemOperand": "{0}.AddMemOperand({2}, {1})", "MachineInstr.cloneMemRefs": "{0}.CloneMemOperands({2})",
    "MachineInstr.getMMRAMetadata": "{0}.MMRA", "MachineInstr.definesRegister": "{0}.DefinesRegister({*})", "MachineInstr.defs": "{0}.ExplicitDefs", "MachineInstr.uses": "{0}.ExplicitUses",
    "MachineInstr.explicit_operands": "{0}.ExplicitOperands", "MachineInstr.explicit_uses": "{0}.ExplicitUses", "MachineInstr.all_defs": "{0}.AllDefs", "MachineInstr.all_uses": "{0}.AllUses",
    "MachineInstr.isLoadFoldBarrier": "{0}.IsLoadFoldBarrier", "MachineInstr.getDebugVariable": "{0}.DebugVariable", "MachineInstr.isDebugInstr": "{0}.IsDebugInstr",
    "MachineOperand.getPredicate": "{0}.Predicate", "MachineOperand.getIntrinsicID": "{0}.IntrinsicID", "MachineOperand.isIntrinsicID": "({0}.mKind == .IntrinsicID)",
    "MachineOperand.isPredicate": "({0}.mKind == .Predicate)", "MachineOperand.isCImm": "{0}.IsCImm", "MachineOperand.isFPImm": "{0}.IsFPImm", "MachineOperand.getShuffleMask": "{0}.Shuffle",
    "MachineOperand.isGlobal": "{0}.IsGlobal", "MachineOperand.isMetadata": "{0}.IsMetadata", "MachineOperand.setIsDead": "{0}.IsDead = {1}", "MachineOperand.setIsKill": "{0}.IsKill = {1}",
    "MachineOperand.ChangeToFrameIndex": "{0}.ChangeTo(.Frame({1}))", "MachineOperand.isExternal": "{0}.IsExternalSymbol", "MachineOperand.setPredicate": "{0}.ChangeTo(.Predicate((.){1}))",
    "MachineRegisterInfo.createGenericVirtualRegister": "{0}.CreateGeneric({*})", "MachineRegisterInfo.getType": "{0}.GetType({1})", "MachineRegisterInfo.setType": "{0}.SetType({*})",
    "MachineRegisterInfo.setRegBank": "{0}.SetBank({*})", "MachineRegisterInfo.getRegBankOrNull": "{0}.GetBankOrNull({1})", "MachineRegisterInfo.getRegClassOrNull": "{0}.GetClassOrNull({1})",
    "MachineRegisterInfo.getRegClassOrRegBank": "{0}.GetClassOrBank({1})", "MachineRegisterInfo.setRegClassOrRegBank": "{0}.SetClassOrBank({*})", "MachineRegisterInfo.constrainRegAttrs": "{0}.ConstrainAttributes({*})",
    "MachineRegisterInfo.getVRegAttrs": "{0}.GetAttributes({1})", "MachineRegisterInfo.createVirtualRegister": "{0}.CreateVirtual({1})", "MachineRegisterInfo.getOneDef": "{0}.GetOneDef({1})",
    "MachineRegisterInfo.setSimpleHint": "{0}.SetSimpleHint({*})", "MachineRegisterInfo.createIncompleteVirtualRegister": "{0}.CreateIncomplete({*})", "MachineRegisterInfo.clearVirtRegTypes": "{0}.ClearTypes()",
    "MachineRegisterInfo.def_empty": "{0}.HasNoDefs({1})", "MachineRegisterInfo.reg_empty": "{0}.IsUnused({1})", "MachineRegisterInfo.hasAtMostUserInstrs": "{0}.HasAtMostUsers({*})",
    "MachineRegisterInfo.use_instr_nodbg_begin": "{0}.UseInstructionsNoDebug({1}).First", "MachineRegisterInfo.addLiveIn": "{0}.AddLiveIn({*})", "MachineRegisterInfo.getRegBank": "{0}.GetBank({1})",
    "MachineMemOperand.getMemoryType": "{0}.mType", "MachineMemOperand.getSizeInBits": "{0}.SizeInBits", "MachineMemOperand.getPointerInfo": "{0}.mPointer", "MachineMemOperand.getFlags": "{0}.mFlags",
    "MachineMemOperand.getSuccessOrdering": "{0}.mOrdering", "MachineMemOperand.isAtomic": "{0}.IsAtomic", "MachineMemOperand.getAAInfo": "{0}.mAAInfo", "MachineMemOperand.getRanges": "{0}.mRanges",
    "MachineMemOperand.getAddrSpace": "{0}.mPointer.mAddressSpace", "MachineMemOperand.getBaseAlign": "{0}.mBaseAlign", "MachineMemOperand.getOffset": "{0}.mPointer.mOffset",
    "MachineMemOperand.isVolatile": "{0}.IsVolatile", "MachineMemOperand.isUnordered": "{0}.IsUnordered", "MachineMemOperand.getValue": "{0}.mPointer.mValue", "MachineMemOperand.setType": "{0}.mType = {1}",
    "MachinePointerInfo.getWithOffset": "{0}.WithOffset({1})", "LocationSize.getValue": "{0}.Value", "LocationSize.hasValue": "{0}.HasValue", "LocationSize.isScalable": "false",
    "Function.getContext": "{0}.mModule.mContext", "Function.getDataLayout": "{0}.mModule.mDataLayout", "MachineFunction.getDataLayout": "{0}.DataLayout", "MachineFunction.getName": "{0}.mSource.mName",
    "MachineFunction.getProperties": "{0}", "MachineFunctionProperties.hasFailedISel": "{0}.Has(.FailedISel)", "MachineFunctionProperties.setFailedISel": "{0}.SetProperty(.FailedISel)",
    "MachineFunctionProperties.hasLegalized": "{0}.Has(.Legalized)", "MachineFunctionProperties.hasSelected": "{0}.Has(.Selected)", "MachineFunctionProperties.hasRegBankSelected": "{0}.Has(.RegBankSelected)",
    "MachineFunction.getTarget": "{0}.TargetMachine", "MachineFunction.getRegBankInfo": "{0}.RegBankInfo",
    "ConstantInt.getValue": "{0}.mValue", "ConstantFP.getValueAPF": "{0}.mValue", "ConstantFP.getValue": "{0}.mValue", "ConstantInt.getZExtValue": "{0}.mValue.ZExtValue", "ConstantInt.getSExtValue": "{0}.mValue.SExtValue",
    "ConstantInt.getBitWidth": "{0}.mValue.Width",
    "ValueAndVReg.Value": "{0}.mValue", "TargetRegisterInfo.getRegSizeInBits": "{0}.GetRegSizeInBits({*})", "TargetSubtargetInfo.getTargetLowering": "{0}.TargetLowering",
    "TargetRegisterInfo.getAllocatableClass": "{0}.GetAllocatableClass({1})", "TargetRegisterInfo.getCommonSubClass": "{0}.GetCommonSubClass({*})",
    **{f"TargetSubtargetInfo.get{name}": "{0}." + name for name in ("RegBankInfo", "LegalizerInfo", "InstructionSelector", "InlineAsmLowering", "CallLowering")},
    **{f"X86Subtarget.get{name}": "{0}." + name for name in ("RegBankInfo", "LegalizerInfo", "InstructionSelector", "InlineAsmLowering", "CallLowering", "TargetLowering")},
    "RegisterBank.getID": "{0}.mID", "RegisterBank.getName": "{0}.mName", "GISelObserverWrapper.addObserver": "{0}.Add({1})", "GISelObserverWrapper.removeObserver": "{0}.Remove({1})",
    "PeepholeOpt.empty": "{0}.IsEmpty", "GISelWorkList.empty": "{0}.IsEmpty", "GISelWorkList.pop_back_val": "{0}.Pop()", "GISelWorkList.insert": "{0}.Insert({1})", "GISelWorkList.remove": "{0}.Remove({1})",
    "GISelWorkList.clear": "{0}.Clear()", "GISelWorkList.finalize": "{0}.Complete()", "GISelWorkList.deferred_insert": "{0}.DeferredInsert({1})", "GISelWorkList.size": "{0}.Count",
}
FUNCTIONS = {
    "LLT.scalar": "LLT.Scalar({*})", "LLT.pointer": "LLT.Pointer({*})", "LLT.fixed_vector": "LLT.Vector({*})", "LLT.vector": "LLT.Vector({*})", "LLT.scalarOrVector": "LLT.ScalarOrVector({*})", "LLT.token": "LLT.Token",
    "LLT.integer": "LLT.Scalar({*})", "MachineOperand.CreateES": ".External({*})", "MachineOperand.CreateGA": ".Global({*})", "MachineOperand.CreateCImm": ".CImm({*})", "MachineOperand.CreateFPImm": ".FPImm({*})",
    "CmpInst.isSigned": "{0}.IsSigned", "CmpInst.isUnsigned": "{0}.IsUnsigned", "CmpInst.isIntPredicate": "{0}.IsInteger", "CmpInst.isFPPredicate": "{0}.IsFloat", "CmpInst.getInversePredicate": "{0}.Inverse",
    "CmpInst.getSwappedPredicate": "{0}.Swapped", "ICmpInst.isEquality": "{0}.IsEquality", "MIPatternMatch.mi_match": "MIMatch({*})", "MachinePointerInfo.getStack": "MachinePointerInfo.Stack({*})",
    "MachinePointerInfo.getUnknownStack": "MachinePointerInfo.UnknownStack({*})", "LocationSize.precise": "LocationSize.Precise({0})", "inferAlignFromPtrInfo": "GISel.InferAlign({*})", "eraseInstr": "GISel.EraseInstr({*})",
}
ENUMS = {"LegalizerHelper.LegalizeResult": "LegalizeResult", "LegalizeActions.LegalizeAction": "GLegalizeAction", "LegacyLegalizeActions.LegacyLegalizeAction": "GLegalizeAction", "CmpInst.Predicate": "CmpPredicate",
         "MachineInstr.MIFlag": "MachineInstr.Flags", "MachineMemOperand.Flags": "MachineMemOperand.Flags", "SrcOp.SrcType": "SrcOp.Kind", "DstOp.DstType": "DstOp.Kind", "AtomicOrdering": "AtomicOrdering",
         "MachineRegisterInfo.VRegAttrs": "VRegAttrs"}
ENUMERATORS = {"SrcOp.Kind.Ty_Reg": "Reg", "SrcOp.Kind.Ty_MIB": "Reg", "SrcOp.Kind.Ty_Predicate": "Predicate", "SrcOp.Kind.Ty_Imm": "Imm", "DstOp.Kind.Ty_LLT": "Type", "DstOp.Kind.Ty_Reg": "Reg",
               "DstOp.Kind.Ty_RC": "Class", "DstOp.Kind.Ty_VRegAttrs": "Attributes", "MachineMemOperand.Flags.MOLoad": "Load", "MachineMemOperand.Flags.MOStore": "Store", "MachineMemOperand.Flags.MOVolatile": "Volatile",
               "MachineMemOperand.Flags.MONone": "None", "MachineMemOperand.Flags.MODereferenceable": "Dereferenceable", "MachineMemOperand.Flags.MOInvariant": "Invariant", "MachineMemOperand.Flags.MONonTemporal": "NonTemporal",
               "CmpPredicate.FCMP_FALSE": "FFalse", "CmpPredicate.FCMP_TRUE": "FTrue",
               **{f"CmpPredicate.ICMP_{name}": "I" + name for name in "EQ NE UGT UGE ULT ULE SGT SGE SLT SLE".split()},
               **{f"CmpPredicate.FCMP_{name}": name for name in "OEQ OGT OGE OLT OLE ONE ORD UNO UEQ UGT UGE ULT ULE UNE".split()}}


def read(header):
    """Reads the accessors of the classes of generic instructions."""
    text = header.read_text()
    for match in re.finditer(r"^class (\w+)(?: final)?\s*:\s*(?:public )?(\w+) \{(.*?)^\};", text, re.S | re.M):
        name, base, body = match.groups()
        CLASSES[name] = base
        TYPES[name] = "MachineInstr"
        for accessor, value in re.findall(r"^  [\w&: ]+?[ &](\w+)\((?:unsigned I)?\) (?:const )?\{\s*return ([^;{}]*);\s*\}", body, re.M):
            value = re.sub(r"\bgetNumDefs\(\)", "{0}.NumOperands - 1", value)
            value = re.sub(r"\b(?:getReg|getOperand)\((.*?)\)(\.getReg\(\))?", lambda m: "{0}[" + re.sub(r"\bI\b", "{1}", m[1]) + "]" + (".Reg" if m[2] or m[0].startswith("getReg") else ""), value)
            for theirs, ours in ((".getImm()", ".Imm"), (".getMBB()", ".Block"), (".getShuffleMask()", ".Shuffle"), ("getNumOperands()", "{0}.NumOperands"), (".getCImm()->getValue()", ".CImm.mValue"),
                                 (".getZExtValue()", ".ZExtValue"), ("static_cast<CmpInst::Predicate>", ""), (".getPredicate()", ".Predicate"), ("**memoperands_begin()", "{0}.MemOperands[0]"),
                                 ("getMMO()", "{0}.MemOperands[0]"), (".getRanges()", ".mRanges"), (".isAtomic()", ".IsAtomic"), (".isVolatile()", ".IsVolatile"), (".isUnordered()", ".IsUnordered"),
                                 (".getAlign()", ".Align"), (".getSizeInBits()", ".Size * 8"), (".getSize()", ".Size"), ("isAtomic()", "{0}.MemOperands[0].IsAtomic"), ("isVolatile()", "{0}.MemOperands[0].IsVolatile")):
                value = value.replace(theirs, ours)
            if re.search(r"[a-z]\w*\(|::", value):
                continue
            METHODS[f"{name}.{accessor}"] = f"({value})" if re.search(r" [-/*&=]", value) else value
    METHODS["GIntrinsic.getIntrinsicID"] = "{0}.IntrinsicID"
    METHODS["GIntrinsic.is"] = "({0}.IntrinsicID == {1})"
    METHODS["GenericMachineInstr.getReg"] = "{0}[{1}].Reg"


def cast(name, text, wanted):
    """dyn_cast, cast and isa of generic instructions."""
    if name.startswith("isa"):
        return " || ".join(f"GInstr.Is({text}, .{one})" for one in wanted)
    return f"GInstr.As({text}, .{wanted[0]})" if name.startswith("dyn") else text


def split(text):
    """The arguments of a call, without the parentheses."""
    parts, depth, begin = [], 0, 0
    for i, symbol in enumerate(text):
        if symbol in "([{":
            depth += 1
        elif symbol in ")]}":
            depth -= 1
        elif symbol == "," and depth == 0:
            parts.append(text[begin:i].strip())
            begin = i + 1
    return parts + ([text[begin:].strip()] if text[begin:].strip() else [])


def closing(text, position):
    """The index of the parenthesis that ends what starts at a position behind the opening one."""
    depth = 0
    for i in range(position, len(text)):
        depth += (text[i] in "([{") - (text[i] in ")]}")
        if depth < 0:
            return i
    raise ValueError(text[position:position + 80])


def finish(text):
    """The builder has overloads for the usual numbers of operands, which make arrays superfluous."""
    text = re.sub(r"MachineInstr\.Flags (\w+) = (?:sNullopt|default)\b", r"MachineInstr.Flags \1 = .None", text)
    text = text.replace("sNullopt", "null")
    position = 0
    while match := re.compile(r"\bBuildInstr\(").search(text, position):
        end = closing(text, match.end())
        parts = split(text[match.end():end])
        if len(parts) > 2:
            for i in (1, 2):
                if array := re.fullmatch(r"scope (?:Dst|Src)Op\[\]\((.*)\)", parts[i], re.S):
                    inner = split(re.sub(r"\s*\n\s*", " ", array[1]))
                    if len(inner) == 1 or i == 2 and len(inner) <= 3 and not parts[1].startswith(("scope", "Span")):
                        parts[i] = ", ".join(inner)
            text = text[:match.end()] + ", ".join(parts) + text[end:]
        position = match.end()
    return text
