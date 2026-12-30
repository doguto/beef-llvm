#!/usr/bin/env python3
# Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
# under the Apache License v2.0 with LLVM Exceptions.
# See LICENSE for license information.
# SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
"""Generates the calling conventions of X86 from llvm/lib/Target/X86/X86.td, using bltblgen from the build.

lib/src/Target/X86/X86CallingConvTable.bf    a function for each CallingConv record, as llvm-tblgen -gen-callingconv writes them, and the registers
                                             of each CalleeSavedRegs record
"""
import json
import os
import pathlib
import re
import subprocess

import license

ROOT = pathlib.Path(__file__).resolve().parents[2]
TOOLCHAIN = pathlib.Path(os.environ.get("BEEF_LLVM_TOOLCHAIN", ROOT / ".toolchain"))
X86 = TOOLCHAIN / "llvm-project/llvm/lib/Target/X86"
TBLGEN = pathlib.Path(os.environ.get("BLTBLGEN", ROOT / "build/Release_Linux64/bltblgen/bltblgen"))

records = json.loads(subprocess.run([TBLGEN, "X86.td", "-I", "../../../include", "-I", ".", "-dump-json"], cwd=X86, check=True, capture_output=True).stdout)

CONVENTIONS = {
    "X86_FastCall": "X86FastCall", "CFGuard_Check": "CFGuardCheck", "AnyReg": "AnyReg", "Intel_OCL_BI": "IntelOCLBI", "Swift": "Swift", "SwiftTail": "SwiftTail",
    "PreserveNone": "PreserveNone", "X86_INTR": "X86Intr", "X86_RegCall": "X86RegCall", "X86_ThisCall": "X86ThisCall", "HiPE": "HiPE", "Tail": "Tail",
    "X86_64_SysV": "X86_64SysV", "Win64": "Win64", "Fast": "Fast", "X86_VectorCall": "X86VectorCall", "GHC": "GHC",
}
FLAGS = {name: "flags.m" + name[0].upper() + name[1:] for name in
         ("isByVal", "isPreallocated", "isSwiftSelf", "isSwiftAsync", "isSwiftError", "isCFGuardTarget", "isInConsecutiveRegs", "isInReg", "isNest", "isSplit", "isSRet", "isVarArg",
          "isPointer")}


def predicate(text):
    """The condition in Beef. Anything unknown is an error, so that a change of upstream is not missed."""
    text = " ".join(text.split())
    if match := re.fullmatch(r"State\.getCallingConv\(\) == CallingConv::(\w+)", text):
        return f"state.mCallingConv == CallingConv.c{CONVENTIONS[match[1]]}"
    if match := re.fullmatch(r"(!?)ArgFlags\.(\w+)\(\)", text):
        return match[1] + FLAGS[match[2]]
    if match := re.fullmatch(r"(!?)State\.isVarArg\(\)", text):
        return match[1] + "state.mIsVarArg"
    if match := re.fullmatch(r"\(ArgFlags\.isPointer\(\) && ArgFlags\.getPointerAddrSpace\(\) == (\d+)\)", text):
        return f"flags.mIsPointer && (flags.mPointerAddressSpace == {match[1]})"
    if match := re.fullmatch(r"(!?)State\.getMachineFunction\(\)\.getSubtarget<X86Subtarget>\(\)\.(\w+)\(\)", text.replace(" .", ".")):
        return f"{match[1]}Subtarget(state).{match[2][0].upper() + match[2][1:]}"
    if "RegCallv4" in text and text.endswith("!=nullptr"):
        return "HasModuleFlag(state, \"RegCallv4\")"
    if text.startswith("State.isVarArg() && ") and "isWindowsMSVCEnvironment" in text:
        return "state.mIsVarArg && Subtarget(state).IsTargetWindowsMSVC"
    raise SystemExit(f"unknown predicate: {text}")


def value_type(item):
    return "." + item["def"]


lists = {}


def registers(items):
    text = ", ".join("X86." + item["def"] for item in items)
    if text not in lists:
        lists[text] = (len(lists), len(items))
    return f"sRegisters{lists[text][0]}"


lines = []


def emit(action, indent):
    out = lambda text: lines.append("\t" * indent + text)
    record = records[action["def"]]
    classes = record["!superclasses"]
    if "CCPredicateAction" in classes:
        if "CCIfType" in classes:
            condition = " || ".join(f"(locVT == {value_type(item)})" for item in record["VTs"])
            condition = condition[1:-1] if len(record["VTs"]) == 1 else condition
        else:
            condition = predicate(record["Predicate"])
        while "CCIfType" in classes and len(condition) + indent * 4 > 150:
            cut = condition.rfind(" || ", 0, 140)
            out(("if (" if not condition.startswith("\t") else "") + condition[:cut] + " ||")
            condition = "\t" + condition[cut + 4:]
        out(("if (" if not condition.startswith("\t") else "") + condition + ")")
        out("{")
        emit(record["SubAction"], indent + 1)
        out("}")
    elif "CCDelegateTo" in classes:
        out(f"if (!{record['CC']['def']}(index, valVT, locVT, info, flags, origType, state))")
        out("\treturn false;")
    elif "CCAssignToReg" in classes or "CCAssignToRegWithShadow" in classes:
        assert "CCAssignToRegAndStack" not in classes
        arguments = [registers(record["RegList"])]
        if "CCAssignToRegWithShadow" in classes:
            arguments.append(registers(record["ShadowRegList"]))
        out(f"if (AssignToReg(state, index, valVT, locVT, info, {', '.join(arguments)}))")
        out("\treturn false;")
    elif "CCAssignToStack" in classes:
        size = record["Size"] or "SizeOf(state, locVT)"
        align = record["Align"] or "AlignOf(state, locVT)"
        out(f"state.AddLoc(.Mem(index, valVT, state.AllocateStack({size}, {align}), locVT, info));")
        out("return false;")
    elif "CCPromoteToType" in classes:
        out(f"locVT = {value_type(record['DestTy'])};")
        if record["DestTy"]["def"][0] == "f":
            out("info = .FPExt;")
        else:
            out("info = flags.mIsSExt ? .SExt : (flags.mIsZExt ? .ZExt : .AExt);")
    elif "CCBitConvertToType" in classes or "CCTruncToType" in classes or "CCPassIndirect" in classes:
        out(f"locVT = {value_type(record['DestTy'])};")
        out(f"info = .{'BCvt' if 'CCBitConvertToType' in classes else 'Trunc' if 'CCTruncToType' in classes else 'Indirect'};")
    elif "CCPassByVal" in classes:
        out(f"state.HandleByVal(index, valVT, locVT, info, {record['Size']}, {record['Align']}, flags);")
        out("return false;")
    elif "CCCustom" in classes:
        out(f"if ({record['FuncName']}(index, ref valVT, ref locVT, ref info, ref flags, state))")
        out("\treturn false;")
    else:
        raise SystemExit(f"unknown action: {classes}")


for name in records["!instanceof"]["CallingConv"]:
    record = records[name]
    if record["Custom"]:
        continue
    lines += ["", f"\tpublic static bool {name}(int index, MVT givenValVT, MVT givenLocVT, CCValAssign.LocInfo givenInfo, ArgFlags givenFlags, IRType origType, CCState state)", "\t{",
              "\t\tvar valVT = givenValVT;", "\t\tvar locVT = givenLocVT;", "\t\tvar info = givenInfo;", "\t\tvar flags = givenFlags;"]
    for action in record["Actions"]:
        emit(action, 2)
    lines += ["\t\treturn true;", "\t}"]


def expand(dag):
    """The registers of a set expression."""
    if "def" in dag:
        record = records[dag["def"]]
        if "CalleeSavedRegs" in record["!superclasses"]:
            return expand(record["SaveList"])
        if "RegisterClass" in record["!superclasses"]:
            return expand(record["MemberList"])
        return [dag["def"]]
    operator = dag["operator"]["def"]
    arguments = [argument[0] for argument in dag["args"]]
    if operator == "add":
        return list(dict.fromkeys(register for argument in arguments for register in expand(argument)))
    if operator == "sub":
        removed = {register for argument in arguments[1:] for register in expand(argument)}
        return [register for register in expand(arguments[0]) if register not in removed]
    if operator == "sequence":
        return [arguments[0].replace("%u", str(number)) for number in range(arguments[1], arguments[2] + 1)]
    raise SystemExit(f"unknown operator: {operator}")


head = license.lines() + ["// Generated by scripts/gen/x86_calling_conv.py from llvm/lib/Target/X86/X86CallingConv.td", "using System;", "using BeefLLVM.CodeGen;", "using BeefLLVM.IR;",
                          "using BeefLLVM.MC;", "", "namespace BeefLLVM.Target;", "", "extension X86CallingConv", "{"]
head += [f"\tstatic MCRegister[{count}] sRegisters{number} = .({text});" for text, (number, count) in lists.items()]
tail = ["}", "", "/// The registers that functions save, by convention.", "static class X86CalleeSavedRegs", "{"]
for name in records["!instanceof"]["CalleeSavedRegs"]:
    saved = expand(records[name]["SaveList"])
    text = ""
    for register in saved:
        item = f"X86.{register}, "
        if len(text.rsplit("\n", 1)[-1]) + len(item) > 130:
            text = text.rstrip() + "\n\t\t"
        text += item
    lines_of = text.rstrip(", ")
    tail.append(f"\tpublic static MCRegister[{len(saved)}] {name} = .({lines_of});")
(ROOT / "lib/src/Target/X86/X86CallingConvTable.bf").write_text("\n".join(head + lines + tail + ["}", ""]))
