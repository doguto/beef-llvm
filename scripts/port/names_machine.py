# Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
# under the Apache License v2.0 with LLVM Exceptions.
# See LICENSE for license information.
# SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
"""Names of the machine classes, in the form of names.py. Iterators over instructions and blocks become the objects themselves, and null the end."""
import re

TYPES = {"MachineInstrBuilder": "MachineInstr", "TargetSubtargetInfo": "TargetSubtargetInfo", "MachineDominatorTree": "MachineDominatorTree", "Register": "Register",
         "MCRegister": "MCRegister", "MCRegUnit": "MCRegUnit", "DebugLoc": "MDNode", "MIMetadata": "MDNode", "LaneBitmask": "LaneBitmask", "MCRegisterClass": "TargetRegisterClass",
         "BitVector": "BitVector", "RegClassWeight": "RegClassWeight"}
VALUES = {"MachineOperand", "MCRegister", "MCRegUnit", "LaneBitmask", "SlotIndex", "BranchProbability", "BlockFrequency", "RegisterMaskPair"}

_FLAGS = {name[:1].upper() + name[1:]: name for name in ("isImplicit", "isKill", "isDead", "isUndef", "isRenamable", "isInternalRead", "isEarlyClobber", "isDebug")}
METHODS = {
    **{f"MachineOperand.{'set' + key}": "{0}." + key + " = {1}" for key in _FLAGS},
    **{f"MachineOperand.{name}": "{0}." + ours for name, ours in {
        "getReg": "Reg", "getSubReg": "SubReg", "getImm": "Imm", "getMBB": "Block", "getIndex": "Index", "getOffset": "Offset", "getGlobal": "Global", "getSymbolName": "SymbolName",
        "getMCSymbol": "Symbol", "getBlockAddress": "BlockAddress", "getMetadata": "Metadata", "getRegMask": "Mask", "getTargetFlags": "TargetFlags", "getParent": "mParent",
        "isMBB": "IsBlock", "isFI": "IsFrameIndex", "isCPI": "IsConstantPool", "isJTI": "IsJumpTable", "isMCSymbol": "IsSymbol", "isGlobal": "IsGlobal", "isSymbol": "IsExternalSymbol",
        "isBlockAddress": "IsBlockAddress", "isRegMask": "IsRegMask", "isTied": "IsTied", "readsReg": "ReadsReg", "getCImm": "CImm", "getFPImm": "FPImm", "getType": "mKind"}.items()},
    "MachineOperand.setReg": "{0}.Reg = {1}", "MachineOperand.setSubReg": "{0}.SubReg = {1}", "MachineOperand.setImm": "{0}.Imm = {1}", "MachineOperand.setMBB": "{0}.Block = {1}",
    "MachineOperand.setIndex": "{0}.Index = {1}", "MachineOperand.setOffset": "{0}.Offset = {1}", "MachineOperand.setTargetFlags": "{0}.TargetFlags = {1}",
    "MachineOperand.clobbersPhysReg": "{0}.Clobbers({1})", "MachineOperand.ChangeToImmediate": "{0}.ChangeToImmediate({*})", "MachineOperand.getOperandNo": "{0}.mParent.IndexOf(&{0})",
    # Instructions. The methods of the builder return the instruction.
    "ilist_node_impl.getIterator": "{0}", "ilist_node_with_parent.getNextNode": "{0}.mNext", "ilist_node_with_parent.getPrevNode": "{0}.mPrev", "ilist_node.getIterator": "{0}",
    "MachineInstr.getOperand": "{0}[{1}]", "MachineInstr.getOpcode": "{0}.Opcode", "MachineInstr.getNumOperands": "{0}.NumOperands", "MachineInstr.getDesc": "{0}.mDesc",
    "MachineInstr.setDesc": "{0}.mDesc = {1}", "MachineInstr.getParent": "{0}.mParent", "MachineInstr.getMF": "{0}.Func", "MachineInstr.getDebugLoc": "{0}.mDebugLoc",
    "MachineInstr.setDebugLoc": "{0}.mDebugLoc = {1}", "MachineInstr.operands": "ref {0}.mOperands", "MachineInstr.eraseFromParent": "{0}.Erase()", "MachineInstr.getIterator": "{0}",
    "MachineInstr.memoperands": "{0}.MemOperands", "MachineInstr.getFlag": "{0}.HasFlag({1})", "MachineInstr.setFlag": "{0}.SetFlag({1})", "MachineInstr.clearFlag": "{0}.SetFlag({1}, false)",
    "MachineInstr.addRegisterKilled": "{0}.AddRegisterKilled({*})", "MachineInstr.isMoveReg": "{0}.IsMoveReg", "MachineInstr.usesCustomInsertionHook": "{0}.UsesCustomInserter",
    "MachineInstr.findRegisterUseOperandIdx": "{0}.FindUse({*})", "MachineInstr.findRegisterDefOperandIdx": "{0}.FindDef({*})", "MachineInstr.setIsRenamable": "{0}",
    "MachineInstr.getNumExplicitOperands": "{0}.NumExplicitOperands", "MachineInstr.getNumMemOperands": "{0}.MemOperands.Length", "MachineInstr.mayLoad": "{0}.MayLoad",
    "MachineInstr.mayStore": "{0}.MayStore", "MachineInstr.addOperand": "{0}.Add({*})", "MachineInstr.removeOperand": "{0}.RemoveOperand({1})", "MachineInstr.getMFParent": "{0}.Func",
    "MachineInstr.readsVirtualRegister": "{0}.ReadsVirtual({1})", "MachineInstr.untieRegOperand": "{0}.UntieOperand({1})", "MachineInstr.setMemRefs": "{0}.SetMemOperands({rest}, {1})",
    "MachineInstr.memoperands_empty": "{0}.MemOperands.IsEmpty", "MachineInstr.memoperands_begin": "{0}.MemOperands[0]", "MachineInstr.isMetaInstruction": "{0}.IsMetaInstruction",
    **{f"MachineInstrBuilder.{name}": "{0}." + ours for name, ours in {
        "addReg": "Reg({*})", "addDef": "Def({*})", "addUse": "Use({*})", "addImm": "Imm({1})", "addMBB": "Block({1})", "addFrameIndex": "Frame({1})", "add": "Add({1})",
        "addGlobalAddress": "Add(.Global({*}))", "addExternalSymbol": "Add(.External({*}))", "addRegMask": "Add(.RegisterMask({1}))", "addJumpTableIndex": "Add(.JumpTable({*}))",
        "addConstantPoolIndex": "Add(.ConstantPool({*}))", "addSym": "Add(.Symbol({*}))", "addCFIIndex": "Add(.CFI({1}))", "addMemOperand": "With({1}, func)", "setMIFlag": "With({1})",
        "setMIFlags": "With({1})", "cloneMemRefs": "CloneMemOperands({1})", "setMemRefs": "SetMemOperands({1}, func)", "copyImplicitOps": "CopyImplicitOperands({1})",
        "addDisp": "⟦addDisp⟧({*})"}.items()},
    "MachineInstrBuilder.getInstr": "{0}", "MachineInstrBuilder.getReg": "{0}[{1}].Reg",
    "MachineMemOperand.getSize": "{0}.Size", "MachineMemOperand.getAlign": "{0}.Align", "MCInstrDesc.getOpcode": "{0}.mOpcode", "MCInstrDesc.getNumDefs": "{0}.mNumDefs",
    "MCInstrDesc.getNumOperands": "{0}.NumOperands",
    # Blocks and functions
    "MachineBasicBlock.getParent": "{0}.mFunc", "MachineBasicBlock.empty": "{0}.IsEmpty", "MachineBasicBlock.size": "{0}.InstrCount", "MachineBasicBlock.getNumber": "{0}.mNumber",
    "MachineBasicBlock.predecessors": "{0}.mPredecessors", "MachineBasicBlock.successors": "{0}.mSuccessors", "MachineBasicBlock.pred_size": "{0}.mPredecessors.Count",
    "MachineBasicBlock.succ_size": "{0}.mSuccessors.Count", "MachineBasicBlock.pred_empty": "{0}.mPredecessors.IsEmpty", "MachineBasicBlock.succ_empty": "{0}.mSuccessors.IsEmpty",
    "MachineBasicBlock.liveins": "{0}.mLiveIns", "MachineBasicBlock.livein_empty": "{0}.mLiveIns.IsEmpty", "MachineBasicBlock.phis": "{0}.PHIs", "MachineBasicBlock.front": "{0}.mFirst",
    "MachineBasicBlock.back": "{0}.mLast", "MachineBasicBlock.instrs": "{0}.AllInstructions", "MachineBasicBlock.insert": "{0}.Insert({2}, {1})", "MachineBasicBlock.push_back": "{0}.Insert({1})",
    "MachineBasicBlock.erase": "{0}.Erase({*})", "MachineBasicBlock.splice": "{0}.Splice({*})", "MachineBasicBlock.getIterator": "{0}", "MachineBasicBlock.getBasicBlock": "{0}.mSource",
    "MachineBasicBlock.isEHPad": "{0}.mIsEHPad", "MachineBasicBlock.getAlignment": "{0}.mAlign", "MachineBasicBlock.setAlignment": "{0}.mAlign = {1}", "MachineBasicBlock.getNextNode": "{0}.mNext",
    "MachineBasicBlock.getFirstTerminator": "{0}.FirstTerminator", "MachineBasicBlock.getLastNonDebugInstr": "{0}.LastNonDebug", "MachineBasicBlock.getFirstNonDebugInstr": "{0}.FirstNonDebug",
    "MachineBasicBlock.findDebugLoc": "MachineBasicBlock.FindDebugLoc({1})", "MachineBasicBlock.eraseFromParent": "{0}.Erase()", "MachineBasicBlock.getFirstNonPHI": "{0}.FirstNonPHI",
    "MachineFunction.getFunction": "{0}.mSource", "MachineFunction.getFrameInfo": "{0}.mFrame", "MachineFunction.getRegInfo": "{0}.mRegInfo", "MachineFunction.getSubtarget": "{0}.mSubtarget",
    "MachineFunction.getNumBlockIDs": "{0}.NumBlockIDs", "MachineFunction.getBlockNumbered": "{0}.GetBlock({1})", "MachineFunction.CreateMachineBasicBlock": "{0}.CreateBlock({1})",
    "MachineFunction.insert": "{0}.InsertBlock({2}, {1})", "MachineFunction.getMachineMemOperand": "{0}.CreateMemOperand({*})", "MachineFunction.getInfo": "((X86MachineFunctionInfo){0}.mInfo)",
    "MachineFunction.front": "{0}.FirstBlock", "MachineFunction.back": "{0}.LastBlock", "MachineFunction.size": "{0}.BlockCount",
    # Registers
    "MachineRegisterInfo.createVirtualRegister": "{0}.CreateVirtual({1})", "MachineRegisterInfo.getRegClass": "{0}.GetClass({1})", "MachineRegisterInfo.setRegClass": "{0}.SetClass({*})",
    "MachineRegisterInfo.constrainRegClass": "{0}.ConstrainClass({*})", "MachineRegisterInfo.getVRegDef": "{0}.GetVirtualDef({1})", "MachineRegisterInfo.getUniqueVRegDef": "{0}.GetUniqueDef({1})",
    "MachineRegisterInfo.replaceRegWith": "{0}.ReplaceRegister({*})", "MachineRegisterInfo.use_nodbg_empty": "{0}.HasNoUsesNoDebug({1})", "MachineRegisterInfo.use_empty": "{0}.HasNoUses({1})",
    "MachineRegisterInfo.hasOneNonDBGUse": "{0}.HasOneUseNoDebug({1})", "MachineRegisterInfo.hasOneUse": "{0}.HasOneUse({1})", "MachineRegisterInfo.hasOneDef": "{0}.HasOneDef({1})",
    "MachineRegisterInfo.hasOneNonDBGUser": "{0}.HasOneUserNoDebug({1})", "MachineRegisterInfo.reg_operands": "{0}.Operands({1})", "MachineRegisterInfo.def_operands": "{0}.Defs({1})",
    "MachineRegisterInfo.reg_nodbg_operands": "{0}.OperandsNoDebug({1})", "MachineRegisterInfo.use_operands": "{0}.Uses({1})", "MachineRegisterInfo.use_nodbg_operands": "{0}.UsesNoDebug({1})",
    "MachineRegisterInfo.def_instructions": "{0}.DefInstructions({1})", "MachineRegisterInfo.reg_instructions": "{0}.Instructions({1})", "MachineRegisterInfo.getNumVirtRegs": "{0}.NumVirtual",
    "MachineRegisterInfo.use_nodbg_instructions": "{0}.UseInstructionsNoDebug({1})", "MachineRegisterInfo.use_instructions": "{0}.UseInstructions({1})", "MachineRegisterInfo.getTargetRegisterInfo": "{0}.mRegisterInfo",
    "MachineRegisterInfo.isReserved": "{0}.IsReserved({1})", "MachineRegisterInfo.cloneVirtualRegister": "{0}.Clone({1})", "Register.isValid": "{0}.IsValid", "Register.isVirtual": "{0}.IsVirtual",
    "Register.isPhysical": "{0}.IsPhysical", "Register.asMCReg": "{0}.Physical", "Register.id": "{0}.mID", "Register.virtRegIndex": "{0}.VirtualIndex", "MCRegister.isValid": "({0} != 0)", "MCRegister.id": "{0}",
    "TargetRegisterInfo.regunits": "{0}.GetUnits({1})", "MCRegisterInfo.regunits": "{0}.GetUnits({1})", "MCRegisterInfo.subregs": "{0}.SubRegs({1})", "MCRegisterInfo.superregs": "{0}.SuperRegs({1})",
    "TargetRegisterInfo.getSubRegIndexLaneMask": "{0}.GetLaneMask({1})", "TargetRegisterInfo.regsOverlap": "{0}.Overlap({*})", "MCRegisterInfo.isSubRegister": "{0}.IsSubRegister({*})",
    "MCRegisterInfo.isSuperRegister": "{0}.IsSuperRegister({*})", "MCRegisterInfo.isSubRegisterEq": "{0}.IsSubRegisterEq({*})", "MCRegisterInfo.isSuperRegisterEq": "{0}.IsSuperRegisterEq({*})",
    "TargetRegisterClass.getID": "{0}.mID", "TargetRegisterClass.contains": "{0}.Contains({1})", "TargetRegisterClass.hasSuperClassEq": "{0}.HasSuperClassEq({1})", "TargetRegisterClass.hasSubClassEq": "{0}.HasSubClassEq({1})",
    "LaneBitmask.any": "({0} != 0)", "LaneBitmask.none": "({0} == 0)", "LaneBitmask.all": "({0} == LaneBitmask.MaxValue)", "TargetSubtargetInfo.getInstrInfo": "{0}.InstrInfo", "X86Subtarget.getInstrInfo": "{0}.InstrInfo",
    "TargetSubtargetInfo.getRegisterInfo": "{0}.RegisterInfo", "X86Subtarget.getRegisterInfo": "{0}.RegisterInfo", "TargetSubtargetInfo.getFrameLowering": "{0}.FrameLowering", "X86Subtarget.getFrameLowering": "{0}.FrameLowering",
}
FUNCTIONS = {
    "getKillRegState": "Kill({0})", "getDeadRegState": "Dead({0})", "getUndefRegState": "Undef({0})", "getDefRegState": "Define({0})", "MachineOperand.CreateReg": "⟦CreateReg⟧({*})", "MachineOperand.CreateImm": ".Imm({*})",
    "MachineOperand.CreateMBB": ".Block({*})", "MachineOperand.CreateFI": ".Frame({*})", "Register.index2VirtReg": "Register.Virtual({0})", "LaneBitmask.getNone": "0", "LaneBitmask.getAll": "LaneBitmask.MaxValue",
    "make_early_inc_range": "{0}", "make_range": "MachineBasicBlock.Range({*})", "make_filter_range": "⟦make_filter_range⟧({*})", "BlockFrequency": "{0}",
}
ENUMS = {"RegState": "RegState"}


def build(match):
    """BuildMI: a function or a block, a position, the location, the instruction and the register that it defines."""
    arguments, depth, start = [], 0, 0
    text = match.string
    position = match.end()
    begin = position
    while True:
        symbol = text[position]
        if symbol in "([{":
            depth += 1
        elif symbol in ")]}":
            if depth == 0:
                break
            depth -= 1
        elif symbol == "," and depth == 0:
            arguments.append(text[begin:position].strip())
            begin = position + 1
        position += 1
    arguments.append(text[begin:position].strip())
    return arguments, position + 1


def finish(text):
    """Puts calls of BuildMI in our form."""
    while match := re.search(r"\bBuildMI\(", text):
        arguments, end = build(match)
        at = next((i for i, argument in enumerate(arguments) if re.match(r"(\w+\.)*Get\(", argument)), None)
        if at is None:
            text = text[:match.start()] + "⟦BuildMI⟧(" + text[match.end():]
            continue
        opcode = re.fullmatch(r"(?:\w+\.)*Get\((.*)\)", arguments[at], re.S)[1]
        location = arguments[at - 1]
        places = arguments[:at - 1]
        define = f".Def({arguments[at + 1]})" if len(arguments) > at + 1 else ""
        if len(places) == 2:
            made = f"func.Build({places[0]}, {places[1]}, {opcode}, {location}){define}"
        else:
            made = f"⟦{places[0]}⟧.CreateInstr({opcode}, {location}){define}"
        text = text[:match.start()] + made + text[end:]
    text = re.sub(r"\.Reg\((\w+), RegState\.Define(?: \| ([^,()]*))?(, [^()]*)?\)", lambda m: f".Def({m[1]}{', ' + (m[2] or '.None') if m[2] or m[3] else ''}{m[3] or ''})", text)
    text = re.sub(r"\.Reg\((\w+)\)", r".Use(\1)", text)
    return text.replace("RegState.", ".")
