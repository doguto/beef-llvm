#!/usr/bin/env python3
# Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
# under the Apache License v2.0 with LLVM Exceptions.
# See LICENSE for license information.
# SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
"""Drafts Beef code from a part of a C++ file of LLVM.

    cpp2beef.py [--into CLASS] [--included FILE] <file below llvm/lib> <first line> <last line>

It walks the typed AST that libclang makes (pip install libclang), so that it knows the class of every member. The draft follows the conventions
of this repository, but it is only a draft: read it against upstream, compile it, fix what the compiler reports, and compare its behavior with upstream's.
LLVM_GENERATED names the directory with the .inc files that llvm-tblgen makes for the headers. Members and functions that it did not find here are listed on stderr. ⟦…⟧ marks what it could not translate.
"""
import argparse
import collections
import ctypes
import os
import pathlib
import re
import sys

import clang.cindex as ci

import names
import names_gisel
import names_ir
import names_machine

from beef_index import Index

for table in ("TYPES", "METHODS", "FUNCTIONS", "ENUMS"):
    getattr(names, table).update(getattr(names_machine, table))
names.VALUES |= names_machine.VALUES
IR = "--ir" in sys.argv
if IR:
    for table in ("TYPES", "METHODS", "FUNCTIONS"):
        getattr(names, table).update(getattr(names_ir, table))
    names.VALUES |= names_ir.VALUES
GISEL = "--gisel" in sys.argv

ROOT = pathlib.Path(__file__).resolve().parents[2]
TOOLCHAIN = pathlib.Path(os.environ.get("BEEF_LLVM_TOOLCHAIN", ROOT / ".toolchain"))
LLVM = TOOLCHAIN / "llvm-project/llvm"
if GISEL:
    names_gisel.read(LLVM / "include/llvm/CodeGen/GlobalISel/GenericMachineInstrs.h")
    for table in ("TYPES", "METHODS", "FUNCTIONS", "ENUMS", "ENUMERATORS"):
        getattr(names, table).update(getattr(names_gisel, table))
    names.VALUES |= names_gisel.VALUES
GENERATED = pathlib.Path(os.environ.get("LLVM_GENERATED", "gen"))
WIDTH = 160
K = ci.CursorKind
T = ci.TypeKind
sys.setrecursionlimit(10000)

lib = ci.conf.lib
for name in ("clang_getCursorBinaryOperatorKind", "clang_getCursorUnaryOperatorKind"):
    getattr(lib, name).argtypes = [ci.Cursor]
    getattr(lib, name).restype = ctypes.c_int
for name in ("clang_getBinaryOperatorKindSpelling", "clang_getUnaryOperatorKindSpelling"):
    getattr(lib, name).argtypes = [ctypes.c_int]
    getattr(lib, name).restype = ci._CXString
    getattr(lib, name).errcheck = ci._CXString.from_result


def binary_operator(cursor):
    return lib.clang_getBinaryOperatorKindSpelling(lib.clang_getCursorBinaryOperatorKind(cursor))


def unary_operator(cursor):
    return lib.clang_getUnaryOperatorKindSpelling(lib.clang_getCursorUnaryOperatorKind(cursor))


ACRONYMS = re.compile(r"^([A-Z]+)(?=[A-Z][a-z]|\d|_|$)|^([A-Z]+)")


def camel(name):
    """NumElts -> numElts, RHS -> rhs, OpVT -> opVT, VTs -> vts."""
    if name in names.LOCALS:
        return names.LOCALS[name]
    if name.isupper() or re.fullmatch(r"[A-Z]+s?\d*", name):
        result = name.lower()
    else:
        head = re.match(r"[A-Z]+", name)
        if not head:
            result = name
        elif len(head[0]) > 1 and len(head[0]) < len(name) and name[len(head[0])].islower():
            result = head[0][:-1].lower() + name[len(head[0]) - 1:]
        else:
            result = head[0].lower() + name[len(head[0]):]
    result = re.sub(r"_(\w)", lambda match: match[1].upper(), result)
    return result + "Value" if result in names.RESERVED else result


def pascal(name):
    name = re.sub(r"_(\w)", lambda match: match[1].upper(), name)
    return name[:1].upper() + name[1:]


def strip_type(type):
    type = type.get_canonical()
    if type.kind in (T.LVALUEREFERENCE, T.RVALUEREFERENCE):
        type = type.get_pointee().get_canonical()
    return type


def class_name(type):
    """The class of a type or of what it points to, without its arguments."""
    type = strip_type(type)
    if type.kind == T.POINTER:
        type = type.get_pointee().get_canonical()
    return re.sub(r"<.*", "", type.spelling.replace("const ", "")).split("::")[-1].strip()


INTEGERS = {T.BOOL: "bool", T.CHAR_U: "char8", T.CHAR_S: "char8", T.SCHAR: "int8", T.UCHAR: "uint8", T.SHORT: "int16", T.USHORT: "uint16", T.INT: "int", T.UINT: "int",
            T.LONG: "int64", T.LONGLONG: "int64", T.ULONG: "uint64", T.ULONGLONG: "uint64", T.FLOAT: "float", T.DOUBLE: "double", T.VOID: "void"}
LISTS = {"SmallVector", "SmallVectorImpl", "vector"}
SPANS = {"ArrayRef", "MutableArrayRef"}
SETS = {"SmallPtrSet", "SmallPtrSetImpl", "DenseSet", "SmallSet", "SmallDenseSet", "set", "unordered_set"}
MAPS = {"DenseMap", "SmallDenseMap", "map", "unordered_map", "MapVector", "SmallMapVector"}
ITERATORS = {"MachineInstrBundleIterator", "ilist_iterator", "ilist_iterator_w_bits", "simple_ilist"}
WRAPPERS = {K.UNEXPOSED_EXPR, K.PAREN_EXPR}


class Converter:
    def __init__(self, path, index, owner, included=None):
        arguments = ["-x", "c++", "-std=c++17", "-DNDEBUG", "-D__STDC_CONSTANT_MACROS", "-D__STDC_FORMAT_MACROS", "-D__STDC_LIMIT_MACROS", "-ferror-limit=0"]
        for include in (TOOLCHAIN / "llvm/include", LLVM / "lib/Target/X86", path.parent, LLVM / "lib/CodeGen", LLVM / "lib/CodeGen/SelectionDAG", GENERATED,
                        "/usr/lib/llvm-18/lib/clang/18/include", "/usr/lib/clang/18/include"):
            arguments += ["-I", str(include)]
        self.included = included is not None
        self.path = str(included or path)
        self.source = (included or path).read_bytes()
        self.unit = ci.Index.create().parse(str(path), arguments)
        for diagnostic in self.unit.diagnostics:
            if diagnostic.severity >= 3:
                print(f"{diagnostic.location.file}:{diagnostic.location.line}: {diagnostic.spelling}", file=sys.stderr)
        self.index = index
        self.owner = owner
        self.missing = collections.Counter()
        self.comments = [(match.start(), match.end(), match[0].decode(errors="replace"))
                         for match in re.finditer(rb"//[^\n]*|/\*.*?\*/|\"(?:\\.|[^\"\\\n])*\"|'(?:\\.|[^'\\\n])*'", self.source, re.S)
                         if match[0][:2] in (b"//", b"/*")]
        self.written = set()
        self.opcodes = set()
        self.lambdas = {}

    # ---- Types

    def enum_type(self, type):
        spelling = type.spelling.replace("const ", "").replace("llvm::", "")
        for name, ours in names.ENUMS.items():
            if spelling == name.replace(".", "::"):
                return "int32" if ours == "ISD" else ours
        return names.TYPES.get(spelling.split("::")[-1], spelling.split("::")[-1])

    def type(self, type):
        spelling = type.spelling.replace("const ", "").strip()
        if spelling in ("size_t", "std::size_t"):
            return "int"
        if spelling in ("int32_t", "std::int32_t"):
            return "int32"
        if spelling in ("uint32_t", "std::uint32_t"):
            return "uint32"
        type = strip_type(type)
        kind = type.kind
        if kind in INTEGERS:
            return INTEGERS[kind]
        if kind == T.POINTER:
            pointee = type.get_pointee().get_canonical()
            if pointee.kind in (T.CHAR_S, T.CHAR_U):
                return "StringView"
            if pointee.kind in (T.FUNCTIONPROTO,):
                return self.function_type(pointee)
            inner = self.type(pointee)
            return inner if self.is_class(inner) else inner + "*"
        if kind == T.ENUM:
            return self.enum_type(type)
        if kind in (T.CONSTANTARRAY, T.INCOMPLETEARRAY):
            element = type.get_array_element_type()
            return f"{'int32' if element.get_canonical().kind == T.INT else self.type(element)}[{type.element_count if kind == T.CONSTANTARRAY else '?'}]"
        name = class_name(type)
        count = type.get_num_template_arguments()
        arguments = [type.get_template_argument_type(i) for i in range(max(count, 0))]
        plain = [argument.get_canonical().kind == T.INT for argument in arguments if argument.kind != T.INVALID]
        arguments = [self.type(argument) for argument in arguments if argument.kind != T.INVALID]
        if name in ITERATORS:
            if IR:
                return "BasicBlock" if "llvm::BasicBlock" in type.spelling else "Instruction"
            return "MachineBasicBlock" if "MachineBasicBlock" in type.spelling else "MachineInstr"
        if name in LISTS | SPANS and plain and plain[0]:
            # These are masks of shuffles.
            arguments[0] = "int32"
        if name in LISTS:
            return f"List<{arguments[0]}>" if arguments else "List<var>"
        if name in SPANS:
            return f"Span<{arguments[0]}>" if arguments else "Span<var>"
        if name in SETS:
            return f"HashSet<{arguments[0]}>"
        if name in MAPS:
            return f"Dictionary<{arguments[0]}, {arguments[1]}>"
        if name in ("SmallSetVector", "SetVector"):
            return f"SetVector<{arguments[0]}>"
        if name == "pair" or name == "tuple":
            return f"({', '.join(arguments)})"
        if name == "optional" and GISEL and "unsigned int" in type.spelling:
            return "MachineInstr.Flags"
        if name == "optional" and self.is_class(arguments[0]):
            return arguments[0]
        if name == "optional":
            return f"{arguments[0]}?"
        if name in ("function_ref", "function"):
            return self.function_type(type.get_template_argument_type(0))
        if name == "unique_ptr":
            return arguments[0]
        return names.TYPES.get(name, name)

    def function_type(self, type):
        arguments = [self.type(argument) for argument in type.argument_types()]
        return f"delegate {self.type(type.get_result())}({', '.join(arguments)})"

    def is_class(self, name):
        """Whether a type of ours is a reference type."""
        base = re.sub(r"<.*", "", name)
        if base in names.VALUES or base in INTEGERS.values() or base in ("Span", "uint32", "int32") or name.startswith("(") or name.endswith(("?", "*")):
            return False
        return self.index.kinds.get(base, "class") == "class"

    def wants_ref(self, type):
        """Whether an argument for a parameter of this type is passed by ref."""
        canonical = type.get_canonical()
        if canonical.kind != T.LVALUEREFERENCE or canonical.get_pointee().is_const_qualified():
            return False
        # A reference to a pointer lets the callee change which object it is, and so does one to an iterator that became an object.
        pointee = canonical.get_pointee()
        return pointee.kind == T.POINTER or class_name(pointee) in ITERATORS or not self.is_class(self.type(type))

    # ---- Expressions

    def children(self, cursor):
        return list(cursor.get_children())

    def bare(self, cursor):
        """An expression without parentheses and implicit conversions."""
        while cursor.kind in WRAPPERS or self.is_copy(cursor) or cursor.kind in (K.CXX_FUNCTIONAL_CAST_EXPR, K.CSTYLE_CAST_EXPR) and self.same_type(cursor):
            children = [child for child in self.children(cursor) if child.kind.is_expression()]
            if len(children) != 1:
                return cursor
            cursor = children[0]
        return cursor

    def same_type(self, cursor):
        children = [child for child in self.children(cursor) if child.kind.is_expression()]
        return len(children) == 1 and strip_type(children[0].type).spelling.replace("const ", "") == strip_type(cursor.type).spelling.replace("const ", "")

    def is_copy(self, cursor):
        """A copy or move, or a conversion by a constructor with one argument that needs no name in Beef."""
        if cursor.kind != K.CALL_EXPR or not cursor.referenced or cursor.referenced.kind != K.CONSTRUCTOR:
            return False
        arguments = self.arguments(cursor)
        if len(arguments) != 1:
            return False
        target, source = class_name(cursor.type), class_name(arguments[0].type)
        return (target == source and strip_type(arguments[0].type).kind != T.POINTER) or (target, source) in (
            ("EVT", "MVT"), ("EVT", "SimpleValueType"), ("MVT", "SimpleValueType"), ("ArrayRef", "SmallVector"), ("ArrayRef", "SmallVectorImpl"), ("StringRef", "char"),
            ("SDLoc", "SDValue"), ("SDLoc", "SDNode"), ("CmpPredicate", "Predicate"), ("TypeSize", "FixedOrScalableQuantity"), ("ElementCount", "FixedOrScalableQuantity")) or target in ("Twine", "optional", "function_ref", "function", "MaybeAlign", "SrcOp", "DstOp")

    def arguments(self, cursor):
        """The arguments that are in the source, without defaults."""
        result = []
        start, end = cursor.extent.start.offset, cursor.extent.end.offset
        for argument in cursor.get_arguments():
            if argument is None:
                break
            extent = argument.extent
            if extent.start.file is None or extent.start.offset == extent.end.offset or not (start <= extent.start.offset <= end) or extent.start.file.name != cursor.extent.start.file.name:
                if argument.kind == K.UNEXPOSED_EXPR or not self.children(argument):
                    break
            result.append(argument)
        return result

    def operand(self, cursor, level=0):
        """An expression as part of a larger one, with parentheses where they help."""
        text = self.expression(cursor)
        bare = self.bare(cursor)
        operator = bare.kind in (K.BINARY_OPERATOR, K.CONDITIONAL_OPERATOR, K.COMPOUND_ASSIGNMENT_OPERATOR) or (
            bare.kind == K.CALL_EXPR and re.match(r"operator(?!\(\)|\[\]|->|\*$| )\W", bare.spelling or "") and len(list(bare.get_arguments())) == 2)
        if (operator or re.search(r"^\(\w+\)|^[^(]* (as|is|\?\?|\?|==|&&) ", text)) and not self.enclosed(text) and re.search(r" (as|is|[-+*/%&|^<>=!?:]+) |^\(\w+\)", text):
            return f"({text})"
        return text

    @staticmethod
    def enclosed(text):
        if not text.startswith("("):
            return False
        depth = 0
        for i, char in enumerate(text):
            depth += (char == "(") - (char == ")")
            if depth == 0:
                return i == len(text) - 1
        return False

    def condition(self, cursor, negate=False):
        """An expression whose truth is asked for."""
        bare = self.bare(cursor)
        if bare.kind == K.UNARY_OPERATOR and unary_operator(bare) == "!":
            return self.condition(self.children(bare)[0], not negate)
        if bare.kind == K.CALL_EXPR and not bare.spelling and self.source[bare.extent.start.offset:bare.extent.start.offset + 1] == b"!":
            # In a template whose types are not known yet.
            return self.condition(self.children(bare)[-1], not negate)
        if bare.kind == K.CALL_EXPR and (bare.spelling or "").startswith("operator") and bare.spelling in ("operator bool", "operator!"):
            inner = self.children(bare)[0]
            if inner.kind == K.MEMBER_REF_EXPR:
                inner = self.children(inner)[0]
            elif bare.spelling == "operator!":
                inner = self.arguments(bare)[0]
            return self.truth(inner, negate != (bare.spelling == "operator!"))
        type = strip_type(bare.type)
        if bare.kind == K.BINARY_OPERATOR and binary_operator(bare) in ("&&", "||"):
            text = self.expression(bare)
            return f"!({text})" if negate else text
        if type.kind == T.BOOL:
            text = self.expression(bare)
            if not negate:
                return text
            match = re.fullmatch(r"(\([^()]*\)|[^()=!<>&|?]+) (==|!=|is) ([^=!<>&|?]+)", text)
            if match and match[2] != "is":
                return f"{match[1]} {'!=' if match[2] == '==' else '=='} {match[3]}"
            return f"!{text}" if re.fullmatch(r"[\w.\[\]]+(\(.*\))?", text) or self.enclosed(text) else f"!({text})"
        return self.truth(bare, negate)

    def truth(self, cursor, negate):
        bare = self.bare(cursor)
        type = strip_type(bare.type)
        text = self.operand(cursor)
        if type.kind == T.BOOL:
            return self.condition(cursor, negate)
        if type.kind == T.DEPENDENT:
            return ("!" if negate else "") + text
        equal = "==" if negate else "!="
        if type.kind in (T.POINTER, T.NULLPTR, T.MEMBERPOINTER) or class_name(type) in ("unique_ptr", "function_ref", "function") or type.spelling.endswith("*"):
            match = re.fullmatch(r"\((.*) as (\w+)\)", text)
            if match and not negate:
                return f"{match[1]} is {match[2]}"
            if match:
                return f"!({match[1]} is {match[2]})"
            return f"{text} {equal} null"
        if type.kind == T.RECORD:
            name = class_name(type)
            if name == "optional" and GISEL and self.is_class(self.type(type)):
                return f"{text} {equal} null"
            if name == "optional":
                return ("!" if negate else "") + text + ".HasValue"
            if name in ("SDValue", "Register"):
                return ("!" if negate else "") + text + ".IsValid"
            if name == "MaybeAlign":
                return f"{text} {equal} 0"
            if name == "opt":
                # An option of the command line; constants with the defaults stand for them.
                return ("!" if negate else "") + text if strip_type(type.get_template_argument_type(0)).kind == T.BOOL else f"{text} {equal} 0"
            return ("!" if negate else "") + text + ".IsValid"
        return f"{text} {equal} 0"

    def argument_list(self, cursor, arguments=None):
        """The arguments of a call as strings, with ref where the parameter needs it."""
        arguments = self.arguments(cursor) if arguments is None else arguments
        parameters = []
        referenced = cursor.referenced
        if referenced is not None and referenced.kind.is_declaration():
            try:
                parameters = list(referenced.type.argument_types())
            except Exception:
                parameters = []
        result = []
        for i, argument in enumerate(arguments):
            wanted = self.type(parameters[i]) if i < len(parameters) else ""
            text = self.converted(argument, wanted) if wanted in self.BITS else self.expression(argument)
            if i < len(parameters) and self.wants_ref(parameters[i]) and re.fullmatch(r"[\w.]+(\[[^\[\]()]*\][\w.]*)*", text):
                text = f"ref {text}"
            result.append(text)
        return result

    def fill(self, template, object, arguments):
        if "{*}" in template:
            template = template.replace("{*}", ", ".join(arguments))
        if "{rest}" in template:
            template = template.replace("{rest}", ", ".join(arguments[1:]))
        for i in range(4):
            value = object if i == 0 and object is not None else (arguments[i - 1] if object is not None and 0 < i <= len(arguments) else arguments[i] if object is None and i < len(arguments) else "")
            template = template.replace("{%d}" % i, value)
        return template

    def bases(self, cursor):
        """A class and its bases, nearest first."""
        result, queue = [], [cursor]
        while queue:
            current = queue.pop(0)
            if current is None:
                continue
            result.append(current)
            definition = current.get_definition() or current
            if definition.kind == K.CLASS_TEMPLATE or not self.children(definition):
                template = lib.clang_getSpecializedCursorTemplate(definition)
                if template is not None:
                    definition = template.get_definition() or template
            for child in self.children(definition):
                if child.kind == K.CXX_BASE_SPECIFIER:
                    queue.append(child.type.get_canonical().get_declaration())
        return result

    def lookup_template(self, owners, name):
        for owner in owners:
            template = names.METHODS.get(f"{owner}.{name}")
            if template is not None:
                return template
        for owner in owners:
            generic = "SmallVector" if owner in LISTS | {"SmallVectorTemplateCommon", "SmallVectorTemplateBase", "SmallVectorBase"} else "ArrayRef" if owner in SPANS else \
                "SmallPtrSet" if owner in SETS else "DenseMap" if owner in MAPS | {"DenseMapBase"} else None
            template = generic and names.METHODS.get(f"{generic}.{name}")
            if template is not None:
                return template
        return None

    def find_member(self, types, name, count):
        """Looks a member up here: (text after the object, whether it takes arguments)."""
        full = pascal(name)
        short = re.sub(r"^(Get|get)(?=[A-Z])", "", full)
        for type in types:
            type = names.TYPES.get(type, type)
            for candidate in ([short, "m" + short, full] if count == 0 else [full, short]):
                found = self.index.find(type, candidate)
                for member in found:
                    if count == 0 and member.kind in ("property", "field"):
                        return candidate, False
                    if member.kind == "method":
                        return candidate, True
        return None

    def member_call(self, cursor, member):
        """A call of a method."""
        children = self.children(member)
        referenced = member.referenced or cursor.referenced
        name = member.spelling or (referenced.spelling if referenced else "") or self.dependent_name(member)
        arguments = self.arguments(cursor)
        owner_cursor = referenced.semantic_parent if referenced is not None else None
        owners = [class_name(children[0].type)] if children and children[0].kind.is_expression() else []
        if owner_cursor is not None:
            owners += [base.spelling for base in self.bases(owner_cursor)]
        base = children[0] if children and children[0].kind.is_expression() else None
        implicit = base is None or self.bare(base).kind == K.CXX_THIS_EXPR
        object = "this" if implicit else self.object(base)
        # insert(begin, value) puts one value in front and is not meant here, only a range that ends in end().
        if name in ("insert", "append") and len(arguments) >= 2 and re.search(r"⟦(?:op_)?end⟧$", self.expression(arguments[-1])):
            begin = re.fullmatch(r"(.*)\.⟦(?:op_)?begin⟧( \+ .*)?", self.expression(arguments[-2]))
            if begin:
                extra = f".Skip({begin[2][3:]})" if begin[2] else ""
                operands = ".Operands" if "op_begin" in begin[0] else ""
                return f"{object}.AddRange({begin[1]}{operands}{extra})"
        if name in ("erase", "assign") and len(arguments) == 2:
            first, last = (re.fullmatch(r"\(?(.*?)\.⟦(begin|end)⟧(?: \+ (.*?))?\)?", self.expression(argument)) for argument in arguments)
            if first and last and first[1] == last[1]:
                start = first[3] or "0"
                if name == "erase":
                    count = f"{object}.Count - ({start})" if last[2] == "end" else last[3] if start == "0" else f"({last[3]}) - ({start})"
                    return f"{object}.RemoveRange({start}, {count})"
                if start == "0" and last[2] == "end":
                    return f"{object}..Clear().AddRange({first[1]})"
        place = {"begin": 0, "instr_begin": 0, "end": 1, "instr_end": 1, "rbegin": 2, "instr_rbegin": 2, "rend": 1, "instr_rend": 1}.get(name)
        if place is not None and set(owners) & {"MachineBasicBlock", "MachineFunction"}:
            return f"{object}." + ["FirstBlock", "", "LastBlock"][place] if "MachineFunction" in owners and place != 1 else "null" if place == 1 else object + [".mFirst", "", ".LastBundle"][place]
        if place is not None and IR and set(owners) & {"BasicBlock", "Function"}:
            return "null" if place == 1 else object + (".mFirst" if place == 0 else ".mLast")
        if name in ("begin", "end", "op_begin", "op_end", "rbegin", "rend"):
            return f"{object}.⟦{name}⟧"
        texts = self.argument_list(cursor, arguments)
        template = self.lookup_template(owners, name)
        if template is not None:
            text = self.fill(template, object, texts)
            return text[5:] if implicit and text.startswith("this.") else text
        if len(texts) == 1 and name == "is" + texts[0]:
            pass
        found = self.find_member(owners + ([self.owner] if implicit else []), name, len(arguments))
        prefix = "" if implicit else object + "."
        if found:
            return prefix + found[0] + (f"({', '.join(texts)})" if found[1] else "")
        full = pascal(name)
        if not (implicit and self.is_local(referenced)):
            self.missing[f"{owners[-1] if len(owners) == 1 else (owners[1] if len(owners) > 1 else '?')}.{name}"] += 1
        return f"{prefix}{full}({', '.join(texts)})"

    def dependent_name(self, cursor):
        """The name that a call in a template has before its types are known."""
        text = re.sub(r"<[^<>]*>$", "", self.source[cursor.extent.start.offset:cursor.extent.end.offset].decode(errors="replace"))
        match = re.search(r"(?:^|\.|->|::|\s)\s*([A-Za-z_]\w*)$", text)
        return match[1] if match else ""

    def is_local(self, cursor):
        return cursor is not None and cursor.location.file is not None and cursor.location.file.name == self.path

    def object(self, cursor):
        """The object of a member access: -> of SDValue goes to its node."""
        bare = self.bare(cursor)
        if bare.kind == K.CALL_EXPR and bare.spelling == "operator->":
            inner = self.arguments(bare)
            inner = inner[0] if inner else self.children(bare)[0]
            text = self.operand(inner)
            name = class_name(inner.type)
            if name == "optional" and not (GISEL and self.is_class(self.type(inner.type))):
                return text + ".Value"
            if name == "SDValue":
                return text + ".mNode"
            return text
        text = self.operand(cursor)
        if re.match(r"^[-!~]", text) and bare.kind in (K.UNARY_OPERATOR, K.CALL_EXPR):
            return f"({text})"
        return text

    def call(self, cursor):
        spelling = cursor.spelling or ""
        children = self.children(cursor)
        referenced = cursor.referenced
        if referenced is not None and referenced.kind == K.CONSTRUCTOR or (referenced is not None and referenced.kind == K.FUNCTION_TEMPLATE and referenced.semantic_parent is not None
                                                                          and referenced.spelling.split("<")[0] == referenced.semantic_parent.spelling):
            return self.construct(cursor)
        if spelling.startswith("operator"):
            return self.operator_call(cursor, spelling[len("operator"):])
        callee = self.bare(children[0]) if children else None
        if callee is not None and callee.kind == K.MEMBER_REF_EXPR:
            text = self.member_call(cursor, callee)
            method = callee.referenced
            if method is not None and method.kind == K.CXX_METHOD and method.is_virtual_method() and re.match(rb"(\w+::)+\w+", self.source[callee.extent.start.offset:callee.extent.end.offset]):
                # A qualified name of a virtual method calls that of the base class.
                return "base." + text.removeprefix("this.")
            return text
        arguments = self.arguments(cursor)
        name = spelling or (callee.spelling if callee is not None else "") or (self.dependent_name(callee) if callee is not None else "")
        if name in ("cast", "dyn_cast", "dyn_cast_or_null", "cast_or_null", "dyn_cast_if_present", "cast_if_present", "isa", "isa_and_nonnull", "isa_and_present") and arguments:
            return self.cast(cursor, name, arguments[0])
        if name in ("__builtin_unreachable", "llvm_unreachable_internal"):
            text = self.source[cursor.extent.start.offset:].decode(errors="replace")
            match = re.match(r'llvm_unreachable\(\s*((?:"(?:\\.|[^"\\])*"\s*)+)\)', text)
            message = "".join(re.findall(r'"((?:\\.|[^"\\])*)"', match[1])) if match else "unreachable"
            return f'Runtime.FatalError("{message}")'
        if name in ("next", "prev") and len(arguments) == 1 and class_name(arguments[0].type) in ITERATORS:
            return f"{self.operand(arguments[0])}.{self.neighbour(arguments[0], name == 'next')}"
        texts = self.argument_list(cursor, arguments)
        if name == "iota" and len(texts) == 3:
            return f"Algorithms.Iota({texts[0].replace('.⟦begin⟧', '')}, {texts[1]}, {texts[2]})"
        if not spelling and callee is not None and not callee.spelling and name:
            template = names.FUNCTIONS.get(name) or names.FUNCTIONS.get("SDPatternMatch." + name)
            return self.fill(template, None, texts) if template else f"{name if name.startswith('m_') else pascal(name)}({', '.join(texts)})"
        if referenced is None or referenced.kind not in (K.FUNCTION_DECL, K.CXX_METHOD, K.FUNCTION_TEMPLATE):
            return f"{self.expression(children[0]) if children else pascal(name)}({', '.join(texts)})"
        if name in ("isInt", "isUInt", "SignExtend32", "SignExtend64", "maskTrailingOnes", "maskLeadingOnes", "isShiftedInt", "isShiftedUInt"):
            bits = re.match(r"(?:llvm::)?\w+\s*<([^<>]*)>", self.source[cursor.extent.start.offset:cursor.extent.end.offset].decode(errors="replace"))
            if bits and name in ("isInt", "isUInt"):
                sign = "" if name == "isInt" else "u"
                value = self.operand(arguments[0])
                value = value if self.type(arguments[0].type) == f"{sign}int64" else f"({sign}int64){value}"
                return f"MathExtras.{'IsIntN' if name == 'isInt' else 'IsUIntN'}({bits[1]}, {value})"
            if bits and name.startswith("SignExtend"):
                return f"MathExtras.SignExtend64({texts[0]}, {bits[1]})"
        parent = referenced.semantic_parent
        scope = parent.spelling if parent is not None and parent.kind not in (K.TRANSLATION_UNIT,) else ""
        for key in (f"{scope}.{name}", name):
            template = names.FUNCTIONS.get(key)
            if template is not None and (key != name or parent.kind == K.NAMESPACE or not scope):
                return self.fill(template, None, [f"({text})" if "{*}" not in template and re.search(r" (as|\?|\+|&&) ", text) and not self.enclosed(text) else text for text in texts])
        full = pascal(name)
        if scope == "PatternMatch" and name.startswith("m_"):
            # Our patterns take as arguments what is a template argument there.
            given = re.match(r"(?:\w+::)*m_\w+\s*<([^<>()]*)>", self.source[cursor.extent.start.offset:cursor.extent.end.offset].decode(errors="replace"))
            if given and re.match(r"Intrinsic::|Instruction::|\d+$", given[1]):
                texts = [re.sub(r"Instruction::", "Opcode.", re.sub(r"Intrinsic::(\w+)", lambda match: "IntrinsicID." + pascal(match[1]), one.strip())) for one in given[1].split(",")] + texts
        if scope in ("SDPatternMatch", "PatternMatch", "MIPatternMatch") and name.startswith("m_"):
            return f"{name}({', '.join(texts)})"
        for candidate in (full, re.sub(r"^Get(?=[A-Z])", "", full)):
            if self.index.find(self.owner, candidate):
                return f"{candidate}({', '.join(texts)})"
            if parent is not None and parent.kind in (K.CLASS_DECL, K.STRUCT_DECL):
                ours = names.TYPES.get(scope, scope)
                if self.index.find(ours, candidate):
                    return f"{ours}.{candidate}({', '.join(texts)})"
                continue
            owners = self.index.statics.get(candidate, [])
            preferred = [owner for owner in owners if owner in ("SDPattern", "ISD", "MathExtras", "X86", "ValueTracking")]
            if self.is_local(referenced):
                break
            if preferred or len(owners) == 1:
                return f"{(preferred or owners)[0]}.{candidate}({', '.join(texts)})"
        if not self.is_local(referenced):
            self.missing[f"{scope}::{name}"] += 1
            if parent is not None and parent.kind in (K.CLASS_DECL, K.STRUCT_DECL):
                full = f"{names.TYPES.get(scope, scope)}.{full}"
        return f"{full}({', '.join(texts)})"

    def cast(self, cursor, name, argument):
        target = cursor.type
        types = [cursor.referenced.get_template_argument_type(i) for i in range(max(cursor.referenced.get_num_template_arguments(), 0))] if cursor.referenced is not None else []
        if name.startswith("isa"):
            # The template arguments are the types and then the type of the argument, except for a pack.
            text = self.source[cursor.extent.start.offset:cursor.extent.end.offset].decode()
            wanted = [part.strip().split("::")[-1] for part in re.match(r"(?:llvm::)?\w+\s*<([^<>]*)>", text)[1].split(",")] if re.match(r"(?:llvm::)?\w+\s*<([^<>]*)>", text) else ["?"]
        else:
            wanted = [class_name(target)]
        text = self.operand(argument)
        if IR and set(wanted) & set(names_ir.CASTS):
            if name.startswith("isa"):
                tests = [f"Is{one}({text})" if one in names_ir.CASTS else f"({text} is {one})" for one in wanted]
                return tests[0] if len(tests) == 1 else "(" + " || ".join(tests) + ")"
            return f"As{wanted[0]}({text})" if name.startswith("dyn") else f"({names_ir.CASTS[wanted[0]]}){text}"
        if GISEL and wanted[0] in names_gisel.CLASSES:
            return names_gisel.cast(name, text, wanted)
        wanted = [names.TYPES.get(one, one) for one in wanted]
        if class_name(argument.type) in ("SDValue", "SDUse") and not text.endswith(".mNode"):
            text += ".mNode"
        if name.startswith("isa"):
            tests = [f"{text} is {one}" for one in wanted]
            return tests[0] if len(tests) == 1 else " || ".join(f"({test})" for test in tests)
        if name.startswith("dyn"):
            return f"{text} as {wanted[0]}"
        return f"({wanted[0]}){text}"

    def construct(self, cursor):
        name = class_name(cursor.type)
        arguments = self.arguments(cursor)
        if self.is_copy(cursor):
            return self.expression(arguments[0])
        texts = self.argument_list(cursor, arguments)
        type = self.type(cursor.type)
        if (name in ITERATORS or name in ("MIMetadata", "DebugLoc", "MCRegister", "MachineInstrBuilder")) and texts:
            return texts[-1] if name == "MachineInstrBuilder" else texts[0]
        if (name in ITERATORS or name in ("MIMetadata", "DebugLoc")) and not texts:
            return "null"
        if name == "pair" or name == "tuple":
            return f"({', '.join(texts)})"
        if name == "SDLoc":
            return f"SDLoc({', '.join(texts)})" if texts else "SDLoc()"
        if name == "APInt" and len(texts) >= 2:
            return f"APInt({', '.join(texts[:2])})" if len(texts) == 2 else f"APInt({', '.join(texts)})"
        if name in ("ArrayRef", "MutableArrayRef") and len(texts) == 1:
            return texts[0]
        if name in ("Align",) and texts:
            return texts[0]
        if not texts:
            return f"{type}()" if not self.is_class(type) else f"scope {type}()"
        return f"{type}({', '.join(texts)})" if not self.is_class(type) else f"scope {type}({', '.join(texts)})"

    def operator_call(self, cursor, operator):
        arguments = self.arguments(cursor)
        if not arguments or operator == "->":
            children = self.children(cursor)
            if children and children[0].kind == K.MEMBER_REF_EXPR and self.children(children[0]):
                # A conversion, as operator bool or operator SDValue.
                inner = self.children(children[0])[0]
                return self.truth(inner, False) if operator == " bool" else self.expression(inner)
            return self.object(cursor) if operator == "->" else self.expression(children[0])
        if operator == "[]":
            return f"{self.operand(arguments[0])}[{self.expression(arguments[1])}]"
        if operator == "()":
            return f"{self.expression(arguments[0])}({', '.join(self.argument_list(cursor, arguments[1:]))})"
        if len(arguments) == 1:
            text = self.operand(arguments[0])
            if operator == "*":
                return text + ".Value" if class_name(arguments[0].type) == "optional" and not (GISEL and (self.is_class(self.type(arguments[0].type)) or self.type(arguments[0].type) == "MachineInstr.Flags")) else text
            if operator == "!":
                return self.condition(cursor)
            if operator in ("++", "--"):
                # An overloaded operator with one argument is the prefix form.
                return self.step(arguments[0], operator, True)
            return operator + text
        if len(arguments) == 2 and operator in ("++", "--"):
            return self.step(arguments[0], operator, False)
        left, right = self.operand(arguments[0]), self.operand(arguments[1])
        if operator == "=":
            return f"{left} = {self.expression(arguments[1])}"
        return f"{left} {operator} {right}"

    def neighbour(self, cursor, forward):
        """What comes after or before the object that stands for an iterator."""
        spelling = strip_type(cursor.type).spelling
        bundles = "MachineInstrBundleIterator" in spelling
        return ("NextBundle" if forward else "PrevBundle") if bundles else "mNext" if forward else "mPrev"

    def step(self, cursor, operator, is_prefix):
        text = self.operand(cursor)
        if class_name(cursor.type) in ITERATORS:
            return f"{text} = {text}.{self.neighbour(cursor, operator == '++')}"
        return operator + text if is_prefix else text + operator

    def enumerator(self, cursor):
        referenced = cursor.referenced
        type = referenced.semantic_parent
        path = []
        parent = type
        while parent is not None and parent.kind != K.TRANSLATION_UNIT:
            if parent.spelling and parent.spelling != "llvm" and "unnamed" not in parent.spelling and "anonymous" not in parent.spelling:
                path.insert(0, parent.spelling)
            parent = parent.semantic_parent
        ours = names.ENUMS.get(".".join(path))
        name = referenced.spelling
        if ours is None:
            unscoped = type.type.spelling.split("::")
            ours = ".".join(path[:-1]) if type.spelling and "unnamed" not in type.spelling and not type.is_scoped_enum() and len(path) > 1 else ".".join(path)
            if path and path[0] in ("X86ISD", "X86II"):
                ours = path[0]
        if path and path[0] == "Intrinsic":
            if name.startswith("x86_"):
                return f'"{names.x86_intrinsic(name)}"'
            return "IntrinsicID." + "".join(part[:1].upper() + part[1:] for part in name.split("_"))
        if ours == "int":
            ours = path[0]
        name = names.ENUMERATORS.get(f"{ours}.{name}", name)
        return f"{ours}.{name}" if ours else name

    def expression(self, cursor):
        kind = cursor.kind
        if kind in WRAPPERS:
            children = [child for child in self.children(cursor) if child.kind.is_expression()]
            if len(children) != 1:
                return self.raw(cursor)
            return self.implicit_cast(cursor, children[0]) if kind == K.UNEXPOSED_EXPR else self.expression(children[0])
        if kind == K.CALL_EXPR:
            return self.call(cursor)
        if kind == K.DECL_REF_EXPR:
            referenced = cursor.referenced
            if referenced is None:
                return camel(cursor.spelling)
            if referenced.kind == K.ENUM_CONSTANT_DECL:
                return self.enumerator(cursor)
            if referenced.kind in (K.FUNCTION_DECL, K.CXX_METHOD):
                return pascal(referenced.spelling)
            if referenced.kind == K.VAR_DECL and referenced.hash in self.lambdas:
                return pascal(cursor.spelling)
            if referenced.kind == K.VAR_DECL and referenced.semantic_parent.kind in (K.TRANSLATION_UNIT, K.NAMESPACE):
                return ("c" if class_name(cursor.type) == "opt" else "s") + pascal(cursor.spelling)
            return camel(cursor.spelling)
        if kind == K.MEMBER_REF_EXPR:
            children = self.children(cursor)
            name = cursor.spelling
            if not children or self.bare(children[0]).kind == K.CXX_THIS_EXPR:
                return "m" + pascal(name) if name not in ("DAG", "CurDAG", "TLI", "Subtarget") else {"DAG": "mDAG", "CurDAG": "mDAG", "TLI": "mTLI", "Subtarget": "mSubtarget"}[name]
            object = self.object(children[0])
            owner = class_name(children[0].type)
            if owner == "pair" and name == "second" and re.search(r"\.Add\([^()]*(\([^()]*\)[^()]*)*\)$", object):
                return object
            if owner == "pair":
                return f"{object}.{ {'first': 0, 'second': 1}[name] }"
            template = names.METHODS.get(f"{owner}.{name}")
            if template:
                return self.fill(template, object, [])
            found = self.find_member([owner], name, 0)
            return f"{object}.{found[0] if found and not found[1] else 'm' + pascal(name)}"
        if kind == K.CXX_THIS_EXPR:
            return "this"
        if kind == K.INTEGER_LITERAL:
            text = self.raw(cursor).replace("'", "_")
            match = re.fullmatch(r"(0[xX][0-9a-fA-F_]+|0[bB][01_]+|\d[\d_]*)(\w*)", text)
            if not match:
                tokens = [token.spelling for token in cursor.get_tokens()]
                return tokens[0] if len(tokens) == 1 else self.evaluate(cursor)
            return match[1]
        if kind == K.CXX_BOOL_LITERAL_EXPR:
            text = self.raw(cursor)
            return text if text in ("true", "false") else self.evaluate(cursor)
        if kind == K.CXX_NULL_PTR_LITERAL_EXPR or kind == K.GNU_NULL_EXPR:
            return "null"
        if kind in (K.FLOATING_LITERAL, K.STRING_LITERAL, K.CHARACTER_LITERAL):
            return self.raw(cursor)
        children = self.children(cursor)
        if kind == K.BINARY_OPERATOR:
            operator = binary_operator(cursor)
            if operator in ("&&", "||"):
                return f"{self.logical(children[0], operator)} {operator} {self.logical(children[1])}"
            if operator == ",":
                return f"{self.expression(children[0])}, {self.expression(children[1])}"
            if operator == "=":
                return f"{self.expression(children[0])} = {self.converted(children[1], self.type(children[0].type))}"
            left, right = self.numbers(children) if operator not in ("<<", ">>") else [self.operand(self.unwrapped(child)) for child in children]
            if operator == "<<":
                # A shift does not widen a small type in Beef.
                inner = strip_type(self.bare(children[0]).type).kind
                wide = strip_type(cursor.type).kind
                if inner in (T.CHAR_U, T.CHAR_S, T.SCHAR, T.UCHAR, T.SHORT, T.USHORT, T.BOOL):
                    left = f"(int){left}"
                elif self.bare(children[0]).kind == K.INTEGER_LITERAL and wide in (T.ULONG, T.ULONGLONG):
                    left = f"((uint64){left})"
            return f"{left} {operator} {right}"
        if kind == K.COMPOUND_ASSIGNMENT_OPERATOR:
            operator = binary_operator(cursor)
            value = self.expression(self.unwrapped(children[1])) if operator in ("<<=", ">>=") else self.converted(children[1], self.type(children[0].type))
            return f"{self.expression(children[0])} {operator} {value}"
        if kind == K.UNARY_OPERATOR:
            operator = unary_operator(cursor)
            inner = children[0]
            if operator == "!":
                return self.condition(cursor)
            text = self.operand(inner)
            if operator in ("++", "--"):
                # 3 and 4 are the prefix forms. As a statement of its own, the postfix one is the style here.
                return operator + text if lib.clang_getCursorUnaryOperatorKind(cursor) in (3, 4) else text + operator
            if operator in ("&", "*"):
                return text if self.is_class(self.type(inner.type).rstrip("*")) else operator + text
            return operator + text
        if kind == K.CONDITIONAL_OPERATOR:
            test, first, second = children
            return f"{self.logical(test)} ? {self.operand(first)} : {self.operand(second)}"
        if kind == K.ARRAY_SUBSCRIPT_EXPR:
            return f"{self.operand(children[0])}[{self.expression(children[1])}]"
        if kind in (K.CXX_STATIC_CAST_EXPR, K.CSTYLE_CAST_EXPR, K.CXX_FUNCTIONAL_CAST_EXPR, K.CXX_CONST_CAST_EXPR, K.CXX_REINTERPRET_CAST_EXPR):
            values = [child for child in children if child.kind.is_expression()]
            if not values:
                return f"{self.type(cursor.type)}()"
            if strip_type(cursor.type).kind == T.VOID:
                return ""
            type = self.type(cursor.type)
            inner = self.bare(values[-1])
            if strip_type(cursor.type).kind == T.RECORD or self.type(values[-1].type) == type:
                return self.expression(values[-1])
            value = values[-1]
            while value.kind == K.UNEXPOSED_EXPR and len(self.children(value)) == 1:
                value = self.children(value)[0]
            if self.type(value.type) == type:
                return self.expression(value)
            return f"({type}){self.operand(value)}"
        if kind == K.INIT_LIST_EXPR:
            texts = [self.expression(child) for child in children]
            type = strip_type(cursor.type)
            if type.kind == T.RECORD:
                return f".({', '.join(texts)})"
            element = type.get_array_element_type()
            name = self.type(element) if element.kind != T.INVALID else None
            if GISEL and name:
                return f"scope {name}[]({', '.join(texts)})"
            return f"{name}[?]({', '.join(texts)})" if name else f".({', '.join(texts)})"
        if kind == K.LAMBDA_EXPR:
            return self.lambda_expression(cursor)
        if kind == K.CXX_UNARY_EXPR:
            return self.evaluate(cursor)
        if kind == K.CXX_NEW_EXPR:
            return "new " + self.expression(children[-1])
        if kind == K.CXX_DELETE_EXPR:
            return "delete " + self.expression(children[0])
        if kind == K.TYPE_REF:
            return ""
        return self.raw(cursor)

    BITS = {"bool": 1, "char8": 8, "int8": 8, "uint8": 8, "int16": 16, "uint16": 16, "int32": 32, "uint32": 32, "int": 64, "int64": 64, "uint64": 64}

    # What returns int here, although it is an unsigned 64-bit number in C++.
    SIZES = {"getScalarSizeInBits", "getSizeInBits", "getFixedSizeInBits", "getStoreSize", "getStoreSizeInBits", "getFixedValue", "getKnownMinValue", "size", "getValueSizeInBits",
             "getScalarValueSizeInBits", "getScalarStoreSize", "operator unsigned long", "getTypeSizeInBits", "getTypeAllocSize", "getTypeStoreSize", "getFixedStoreSize", "use_size", "count"}

    def unwrapped(self, cursor):
        """An expression without parentheses and implicit conversions, but with explicit ones."""
        while cursor.kind in WRAPPERS:
            children = [child for child in self.children(cursor) if child.kind.is_expression()]
            if len(children) != 1:
                break
            cursor = children[0]
        return cursor

    def own_type(self, cursor):
        """The type that an expression has here."""
        cursor = self.unwrapped(cursor)
        type = self.type(cursor.type)
        if cursor.kind in (K.INTEGER_LITERAL, K.CHARACTER_LITERAL):
            return "literal"
        if cursor.kind == K.CALL_EXPR and cursor.spelling in self.SIZES and type in ("uint64", "int"):
            return "int"
        if cursor.kind == K.CALL_EXPR and type == "int" and re.search(r"Opcode$", cursor.spelling or "") or cursor.kind == K.DECL_REF_EXPR and (re.search(r"Opc(ode)?\d*$|^Opc", cursor.spelling) or cursor.referenced is not None and cursor.referenced.hash in self.opcodes):
            return "int32" if type == "int" else type
        if cursor.kind == K.UNARY_OPERATOR and unary_operator(cursor) in ("-", "+", "~"):
            return self.own_type(self.children(cursor)[0])
        if cursor.kind == K.BINARY_OPERATOR and type in self.BITS and type != "bool":
            left, right = (self.own_type(child) for child in self.children(cursor))
            if binary_operator(cursor) in ("<<", ">>"):
                return type if left == "literal" else left if left in self.BITS else type
            if left == "literal" or right == "literal":
                return right if left == "literal" else left
            return type if "uint64" in (left, right) else "int" if type in ("int", "uint64") else type
        return type

    def converts(self, source, target):
        """Whether Beef converts between integer types by itself."""
        if source == target or source not in self.BITS or target not in self.BITS or source == "literal":
            return True
        signs = target.startswith("u"), source.startswith("u")
        return self.BITS[target] > self.BITS[source] and (signs[1] or not signs[0]) or self.BITS[target] == self.BITS[source] and signs[0] == signs[1]

    def converted(self, cursor, target):
        """An expression where a value of a type is wanted."""
        inner = self.unwrapped(cursor)
        source = self.own_type(inner)
        kind = strip_type(inner.type).kind
        if target == "bool":
            return self.condition(cursor)
        if target not in self.BITS:
            return self.expression(cursor)
        if kind == T.ENUM and source not in ("int32", target) and source in names.ENUMS.values():
            return f"({target}){self.operand(inner)}"
        if source == "bool":
            text = self.condition(inner)
            return f"({text}) ? 1 : 0" if " " in text else f"{text} ? 1 : 0"
        if source == "literal":
            return f"({target}){self.expression(inner)}" if self.expression(inner).startswith("-") and target.startswith("u") else self.expression(inner)
        if inner.kind == K.CONDITIONAL_OPERATOR and not self.converts(source, target):
            test, first, second = self.children(inner)
            return f"{self.logical(test)} ? {self.parenthesized(self.converted(first, target))} : {self.parenthesized(self.converted(second, target))}"
        return self.expression(inner) if self.converts(source, target) else f"({target}){self.operand(inner)}"

    @staticmethod
    def parenthesized(text):
        return f"({text})" if " ? " in text else text

    def numbers(self, children):
        """Both operands of an operator, with a conversion where one is unsigned and the other signed."""
        inner = [self.unwrapped(child) for child in children]
        types = [self.own_type(child) for child in inner]
        texts = [self.operand(child) for child in inner]
        if "uint64" in types:
            for i in range(2):
                if types[i] != "uint64" and types[i] in self.BITS and not self.converts(types[i], "uint64"):
                    texts[i] = f"(uint64){texts[i]}"
                elif types[i] == "literal" and texts[i].startswith("-"):
                    texts[i] = f"(uint64)({texts[i]})"
        return texts

    def implicit_cast(self, cursor, child):
        """An implicit conversion, which Beef only does where no value can change."""
        target = self.type(cursor.type)
        if strip_type(cursor.type).kind not in INTEGERS or target not in self.BITS or strip_type(child.type).kind not in INTEGERS and strip_type(child.type).kind != T.ENUM:
            return self.expression(child)
        return self.converted(child, target)

    def logical(self, cursor, chain=None):
        """An operand of a logical operator. A chain of the same operator needs no parentheses."""
        text = self.condition(cursor)
        bare = self.bare(cursor)
        if chain and bare.kind == K.BINARY_OPERATOR and binary_operator(bare) == chain:
            return text
        return f"({text})" if re.search(r" (==|!=|<|>|<=|>=|&&|\|\||is|&|\|) ", self.outside(text)) and not self.enclosed(text) else text

    @staticmethod
    def outside(text):
        """The text that is in no parentheses or brackets."""
        result, depth = [], 0
        for char in text:
            depth -= char in ")]"
            if depth == 0:
                result.append(char)
            depth += char in "(["
        return "".join(result)

    def evaluate(self, cursor):
        lib.clang_Cursor_Evaluate.restype = ctypes.c_void_p
        lib.clang_Cursor_Evaluate.argtypes = [ci.Cursor]
        lib.clang_EvalResult_getAsLongLong.argtypes = [ctypes.c_void_p]
        lib.clang_EvalResult_getAsLongLong.restype = ctypes.c_longlong
        result = lib.clang_Cursor_Evaluate(cursor)
        if not result:
            return self.raw(cursor)
        value = lib.clang_EvalResult_getAsLongLong(result)
        return ("true" if value else "false") if strip_type(cursor.type).kind == T.BOOL else str(value)

    def raw(self, cursor):
        text = self.source[cursor.extent.start.offset:cursor.extent.end.offset].decode(errors="replace")
        if cursor.kind in (K.INTEGER_LITERAL, K.CXX_BOOL_LITERAL_EXPR, K.FLOATING_LITERAL, K.STRING_LITERAL, K.CHARACTER_LITERAL):
            return re.sub(r"\s*\n\s*", " ", text)
        return "⟦" + re.sub(r"\s+", " ", text) + "⟧"

    def lambda_parts(self, cursor):
        parameters = [child for child in self.children(cursor) if child.kind == K.PARM_DECL]
        body = [child for child in self.children(cursor) if child.kind == K.COMPOUND_STMT][-1]
        return parameters, body

    def lambda_expression(self, cursor):
        parameters, body = self.lambda_parts(cursor)
        statements = self.children(body)
        head = f"scope ({', '.join(camel(parameter.spelling) for parameter in parameters)}) =>"
        if len(statements) == 1 and statements[0].kind == K.RETURN_STMT:
            return f"{head} {self.expression(self.children(statements[0])[0])}"
        lines = self.block(body)
        return head + "\n" + "\n".join(lines)

    # ---- Statements

    def comments_between(self, start, end):
        result = []
        for first, last, text in self.comments:
            if first >= start and last <= end and first not in self.written:
                self.written.add(first)
                for line in text.split("\n"):
                    line = line.strip()
                    if text.startswith("/*"):
                        line = re.sub(r"^/?\*+/?|\*+/$", "", line).strip()
                        line = "// " + line if line else ""
                    if line and not re.fullmatch(r"//[-=/* ]*", line):
                        result.append(line)
        return result

    def wrap(self, text, indent):
        """Splits a long line after a comma or an operator."""
        lines = []
        for part in text.split("\n"):
            tabs = len(part) - len(part.lstrip("\t"))
            limit = WIDTH - 4 * (indent + tabs)
            first = True
            while len(part.lstrip("\t")) > limit:
                cut = max(part.rfind(mark, 40, limit) + len(mark) if part.rfind(mark, 40, limit) > 0 else -1 for mark in (", ", " && ", " || ", " ? ", " : ", " + "))
                if cut <= 0:
                    break
                for mark in (" && ", " || ", " ? "):
                    best = part.rfind(mark, 60, limit)
                    if best > 0:
                        cut = best + len(mark)
                        break
                lines.append(part[:cut].rstrip())
                part = "\t" * (tabs + 1) + part[cut:] if first else "\t" * tabs + part[cut:]
                if first:
                    tabs += 1
                first = False
            lines.append(part)
        return lines

    def block(self, cursor):
        """A compound statement with its braces."""
        return ["{"] + ["\t" + line if line else "" for line in self.statements(cursor)] + ["}"]

    def statements(self, cursor):
        lines = []
        position = cursor.extent.start.offset
        for child in self.children(cursor):
            lines += self.comments_between(position, child.extent.start.offset)
            lines += self.statement(child)
            position = child.extent.end.offset
        lines += self.comments_between(position, cursor.extent.end.offset)
        return lines

    def body(self, cursor):
        """The statement that belongs to an if or a loop."""
        if cursor.kind == K.COMPOUND_STMT:
            lines = self.statements(cursor)
            if len(lines) == 1 and not lines[0].startswith(("//", "if ", "for ", "while ", "let ", "var ")):
                return ["\t" + lines[0]]
            return ["{"] + ["\t" + line if line else "" for line in lines] + ["}"]
        lines = self.statement(cursor)
        if not lines:
            return ["{", "}"]
        if len(lines) > 1 or lines[0].startswith("//"):
            return ["{"] + ["\t" + line for line in lines] + ["}"]
        return ["\t" + line for line in lines]

    def statement(self, cursor):
        kind = cursor.kind
        method = {K.COMPOUND_STMT: self.block, K.IF_STMT: self.if_statement, K.FOR_STMT: self.for_statement, K.CXX_FOR_RANGE_STMT: self.range_statement,
                  K.WHILE_STMT: self.while_statement, K.DO_STMT: self.do_statement, K.SWITCH_STMT: self.switch_statement, K.DECL_STMT: self.declaration_statement,
                  K.RETURN_STMT: self.return_statement}.get(kind)
        if method:
            return method(cursor)
        if kind == K.BREAK_STMT:
            return ["break;"]
        if kind == K.CONTINUE_STMT:
            return ["continue;"]
        if kind == K.NULL_STMT:
            return []
        if kind in (K.CASE_STMT, K.DEFAULT_STMT):
            return ["⟦case outside of a switch⟧"]
        if kind == K.UNEXPOSED_STMT:
            text = self.raw(cursor)
            return ["fallthrough;"] if "fallthrough" in text.lower() else [text]
        text = self.expression(cursor)
        if not text or re.fullmatch(r"⟦(assert|LLVM_DEBUG|LLVM_FALLTHROUGH).*⟧|0|\w+", text, re.S) or text.startswith("⟦assert"):
            return []
        return self.wrap(text + ";", 2)

    def return_statement(self, cursor):
        children = self.children(cursor)
        if not children:
            return ["return;"]
        text = self.expression(children[0])
        result = strip_type(children[0].type)
        bare = self.bare(children[0])
        if bare.kind == K.INIT_LIST_EXPR or (bare.kind == K.CALL_EXPR and bare.referenced is not None and bare.referenced.kind == K.CONSTRUCTOR and not self.arguments(bare)):
            text = "default" if not self.children(bare) or not self.arguments(bare) and bare.kind == K.CALL_EXPR else text
        if self.returns_bool and result.kind == T.BOOL:
            text = self.condition(children[0])
        elif self.type(children[0].type) in self.BITS and not self.returns_bool:
            text = self.converted(children[0], self.type(children[0].type))
        return self.wrap(f"return {text};", 2)

    def is_modified(self, declaration, scope):
        """Whether a local may change after its declaration."""
        key = declaration.hash
        if key not in self.modified_cache:
            self.modified_cache[key] = False
        return self.modified_cache[key]

    def collect_modified(self, cursor):
        """Fills the cache with the locals that a function assigns to, takes by reference or calls a mutating method of."""
        def target(expression):
            expression = self.bare(expression)
            while expression.kind in (K.MEMBER_REF_EXPR, K.ARRAY_SUBSCRIPT_EXPR) and self.children(expression):
                expression = self.bare(self.children(expression)[0])
            if expression.kind == K.DECL_REF_EXPR and expression.referenced is not None:
                self.modified_cache[expression.referenced.hash] = True

        for node in cursor.walk_preorder():
            kind = node.kind
            if kind == K.COMPOUND_ASSIGNMENT_OPERATOR or kind == K.BINARY_OPERATOR and binary_operator(node) == "=":
                target(self.children(node)[0])
            elif kind == K.UNARY_OPERATOR and unary_operator(node) in ("++", "--", "&"):
                target(self.children(node)[0])
            elif kind == K.CALL_EXPR and node.referenced is not None and node.referenced.kind.is_declaration():
                spelling = node.spelling or ""
                arguments = list(node.get_arguments())
                if re.fullmatch(r"operator([-+*/|&^%]|<<|>>)?=|operator(\+\+|--)", spelling) and arguments and arguments[0] is not None:
                    target(arguments[0])
                else:
                    try:
                        parameters = list(node.referenced.type.argument_types())
                    except Exception:
                        parameters = []
                    if spelling.startswith("operator") and len(arguments) == len(parameters) + 1:
                        arguments = arguments[1:]
                    for argument, parameter in zip(arguments, parameters):
                        if argument is not None and self.wants_ref(parameter):
                            target(argument)
                    children = self.children(node)
                    callee = self.bare(children[0]) if children else None
                    if callee is not None and callee.kind == K.MEMBER_REF_EXPR and node.referenced.kind == K.CXX_METHOD and not node.referenced.is_const_method() and self.children(callee):
                        base = self.children(callee)[0]
                        if strip_type(base.type).kind != T.POINTER and class_name(base.type) in ("APInt", "APFloat", "KnownBits", "SDNodeFlags", "SDValue", "ConstantRange"):
                            target(base)

    def declaration(self, cursor):
        """A local variable, without its semicolon."""
        children = [child for child in self.children(cursor) if child.kind.is_expression() and child.kind != K.TYPE_REF]
        name = camel(cursor.spelling)
        declared = strip_type(cursor.type)
        initial = children[-1] if children else None
        spelled = self.source[cursor.extent.start.offset:cursor.location.offset].decode(errors="replace")
        modified = self.modified_cache.get(cursor.hash, False)
        if declared.kind in (T.CONSTANTARRAY, T.INCOMPLETEARRAY):
            element = self.type(declared.get_array_element_type())
            if initial is not None and self.bare(initial).kind == K.INIT_LIST_EXPR:
                texts = [self.expression(child) for child in self.children(self.bare(initial))]
                if "static" in spelled:
                    return f"const {element}[?] {name} = .({', '.join(texts)})"
                return f"{element}[?] {name} = .({', '.join(texts)})"
            return f"{element}[{declared.element_count}] {name} = ?"
        if initial is not None:
            bare = self.bare(initial)
            if bare.kind == K.LAMBDA_EXPR:
                return None
        type = self.type(cursor.type)
        kind = class_name(cursor.type)
        opcode = self.is_opcode(cursor) and strip_type(cursor.type).kind == T.UINT
        if opcode:
            type = "int32"
        if kind in LISTS | SETS | MAPS | {"SmallSetVector", "SetVector", "BitVector", "SmallBitVector"} and "&" not in spelled:
            constructor = self.unwrapped(initial) if initial is not None else None
            arguments = self.arguments(constructor) if constructor is not None and constructor.kind == K.CALL_EXPR else []
            text = f"let {name} = scope {type}()"
            if arguments and not self.is_copy(constructor):
                texts = [self.expression(argument) for argument in arguments]
                begin = re.fullmatch(r"(.*)\.⟦(op_)?begin⟧( \+ .*)?", texts[0]) if len(texts) == 2 else None
                if begin:
                    extra = f".Skip({begin[3][3:]})" if begin[3] else ""
                    return f"let {name} = scope {type}({begin[1]}{'.Operands' if begin[2] else ''}{extra})"
                if len(texts) == 1 and self.type(arguments[0].type) == "int":
                    return text + f"..Resize({texts[0]})"
                if len(texts) == 2:
                    return text + f"..Resize({texts[0]}, {texts[1]})"
                return f"let {name} = scope {type}({', '.join(texts)})"
            if constructor is not None and arguments:
                return f"let {name} = scope {type}({self.expression(arguments[0])})"
            return text
        if initial is None:
            if self.is_class(type) and strip_type(cursor.type).kind != T.POINTER:
                return f"let {name} = scope {type}()"
            return f"{type} {name} = {self.default(type)}"
        constructor = self.bare(initial)
        empty = constructor.kind == K.CALL_EXPR and constructor.referenced is not None and constructor.referenced.kind == K.CONSTRUCTOR and not self.arguments(constructor)
        if empty and constructor.extent.start.offset >= cursor.location.offset:
            if self.is_class(type) and strip_type(cursor.type).kind != T.POINTER:
                return f"let {name} = scope {type}()"
            return f"{type} {name} = {self.default(type)}"
        if type == "bool":
            text = self.condition(initial)
        else:
            text = self.converted(initial, type)
        keyword = "var" if modified else "let"
        if "static" in spelled and "const" in spelled:
            return f"const {type} {name} = {text}"
        if text in ("null", "default") or text.startswith(".") or type == "SDLoc" and not text.startswith("SDLoc"):
            return f"{type} {name} = {text}"
        needs_type = type in ("int", "int32", "uint32", "uint64", "int64", "uint8", "uint16", "int16", "int8") and (
            bare.kind in (K.INTEGER_LITERAL, K.CONDITIONAL_OPERATOR, K.BINARY_OPERATOR, K.UNARY_OPERATOR) or self.type(bare.type) != type or opcode)
        if needs_type or type in ("float", "double"):
            return f"{type} {name} = {text}"
        if "&" in spelled and modified and not self.is_class(type):
            return f"var {name} = ref {text}"
        return f"{keyword} {name} = {text}"

    def default(self, type):
        if type.endswith("*") or self.is_class(type) or type.endswith("?"):
            return "null"
        if type in INTEGERS.values() or type in ("int32", "uint32"):
            return {"bool": "false", "float": "0", "double": "0"}.get(type, "0")
        return "default"

    def declaration_statement(self, cursor):
        lines = []
        children = self.children(cursor)
        for child in children:
            if child.kind == K.VAR_DECL:
                inner = [one for one in self.children(child) if one.kind.is_expression()]
                bare = self.bare(inner[-1]) if inner else None
                while bare is not None and bare.kind == K.CALL_EXPR and bare.referenced is not None and bare.referenced.kind == K.CONSTRUCTOR and len(self.arguments(bare)) == 1:
                    bare = self.bare(self.arguments(bare)[0])
                if bare is not None and bare.kind == K.LAMBDA_EXPR:
                    self.lambdas[child.hash] = True
                    lines += self.local_function(child, bare)
                    continue
                text = self.declaration(child)
                if text is not None:
                    lines += self.wrap(text + ";", 2)
            elif child.kind in (K.UNEXPOSED_DECL,) or "structured" in str(child.kind).lower():
                lines.append(self.structured(child))
            elif child.kind in (K.STRUCT_DECL, K.CLASS_DECL, K.ENUM_DECL):
                lines.append(self.raw(child))
            elif child.kind in (K.USING_DIRECTIVE, K.USING_DECLARATION, K.TYPE_ALIAS_DECL, K.TYPEDEF_DECL, K.STATIC_ASSERT):
                pass
            else:
                lines.append(self.raw(child))
        return lines

    def structured(self, cursor):
        text = self.source[cursor.extent.start.offset:cursor.extent.end.offset].decode(errors="replace")
        match = re.match(r"(?:const )?auto\s*&?&?\s*\[(.*?)\]", text)
        values = [child for child in self.children(cursor) if child.kind.is_expression()]
        if match and values:
            return f"let ({', '.join(camel(name.strip()) for name in match[1].split(','))}) = {self.expression(values[-1])};"
        return self.raw(cursor)

    def collect_opcodes(self, function):
        """Finds the variables that hold opcodes of nodes, which are int32 here."""
        self.opcodes = set()
        for node in function.walk_preorder():
            if node.kind == K.CALL_EXPR and node.spelling in ("getNode", "getMemIntrinsicNode", "getStrictFPNode"):
                arguments = self.arguments(node)
                bare = self.bare(arguments[0]) if arguments else None
                if bare is not None and bare.kind == K.DECL_REF_EXPR and bare.referenced is not None:
                    self.opcodes.add(bare.referenced.hash)

    def is_opcode(self, cursor):
        return bool(re.search(r"Opc(ode)?\d*$|^Opc", cursor.spelling)) or cursor.hash in self.opcodes

    def parameter(self, cursor):
        type = self.type(cursor.type)
        if self.is_opcode(cursor) and strip_type(cursor.type).kind == T.UINT:
            type = "int32"
        text = f"{'ref ' if self.wants_ref(cursor.type) else ''}{type} {camel(cursor.spelling) if cursor.spelling else '_'}"
        spelled = self.source[cursor.location.offset:cursor.extent.end.offset].decode(errors="replace")
        values = [child for child in self.children(cursor) if child.kind.is_expression()]
        if "=" in spelled and values:
            value = self.expression(values[-1])
            text += f" = {'default' if value.startswith('⟦') or value.endswith('()') else value}"
        return text

    def local_function(self, cursor, function):
        parameters, body = self.lambda_parts(function)
        result = "void"
        for node in function.walk_preorder():
            if node.kind == K.RETURN_STMT and self.children(node):
                result = self.type(self.children(node)[0].type)
                break
        for node in self.children(function.type.get_canonical().get_declaration()):
            if node.spelling == "operator()":
                result = self.type(node.result_type)
        outer, self.returns_bool = self.returns_bool, result == "bool"
        head = f"{result} {pascal(cursor.spelling)}({', '.join(self.parameter(parameter) for parameter in parameters)})"
        statements = self.children(body)
        if len(statements) == 1 and statements[0].kind == K.RETURN_STMT and self.children(statements[0]):
            value = self.children(statements[0])[0]
            text = self.condition(value) if self.returns_bool else self.expression(value)
            lines = self.wrap(f"{head} => {text};", 2)
        else:
            lines = [head] + self.block(body)
            for parameter in parameters:
                if self.modified_cache.get(parameter.hash) and not self.wants_ref(parameter.type):
                    lines.insert(2, f"\tvar {camel(parameter.spelling)};")
        self.returns_bool = outer
        return lines

    def if_statement(self, cursor):
        children = self.children(cursor)
        lines = []
        declaration = None
        while children[0].kind in (K.DECL_STMT, K.VAR_DECL):
            first = children.pop(0)
            if first.kind == K.VAR_DECL:
                declaration = first
            else:
                lines += self.declaration_statement(first)
        if declaration is not None:
            text = self.declaration(declaration)
            # Newer versions of libclang also give the reference to the variable.
            if self.bare(children[0]).kind == K.DECL_REF_EXPR or class_name(children[0].type) == class_name(declaration.type) or children[0].kind.is_expression():
                children.pop(0)
            match = re.fullmatch(r"(?:let|var) (\w+) = (.*) as (\w+)", text)
            type = strip_type(declaration.type)
            if match:
                test = text
            elif type.kind == T.POINTER:
                lines += self.wrap(text + ";", 2)
                test = f"{camel(declaration.spelling)} != null"
            elif type.kind == T.RECORD:
                lines += self.wrap(text + ";", 2)
                test = f"{camel(declaration.spelling)}.{'HasValue' if class_name(type) == 'optional' else 'IsValid'}"
            else:
                lines += self.wrap(text + ";", 2)
                test = camel(declaration.spelling) + (" != 0" if type.kind != T.BOOL else "")
        else:
            test = self.condition(children.pop(0))
        lines += self.wrap(f"if ({test})", 2)
        lines += self.body(children[0])
        if len(children) > 1:
            other = children[1]
            if other.kind == K.IF_STMT:
                rest = self.if_statement(other)
                position = next(i for i, line in enumerate(rest) if line.startswith("if ("))
                if position == 0:
                    lines += ["else " + rest[0]] + rest[1:]
                else:
                    lines += ["else", "{"] + ["\t" + line for line in rest] + ["}"]
            else:
                lines += ["else"] + self.body(other)
        return lines

    def for_statement(self, cursor):
        # libclang leaves out missing parts, so look at the semicolons.
        children = self.children(cursor)
        body = children.pop()
        text = self.source[cursor.extent.start.offset:body.extent.start.offset].decode(errors="replace")
        begin = cursor.extent.start.offset
        depth, marks = 0, []
        for i, char in enumerate(text):
            depth += (char in "([{") - (char in ")]}")
            if char == ";" and depth == 1:
                marks.append(begin + i)
        first = second = third = None
        for child in children:
            offset = child.extent.start.offset
            if len(marks) == 2 and offset > marks[1]:
                third = child
            elif marks and offset > marks[0]:
                second = child
            else:
                first = child
        lines = []
        variables = [child for child in self.children(first) if child.kind == K.VAR_DECL] if first is not None and first.kind == K.DECL_STMT else []
        simple = None
        if variables and second is not None and third is not None:
            counter = variables[0]
            step = self.expression(third)
            name = camel(counter.spelling)
            test = self.bare(second)
            touched = [node for node in body.walk_preorder() if (node.kind == K.COMPOUND_ASSIGNMENT_OPERATOR or node.kind == K.BINARY_OPERATOR and binary_operator(node) == "="
                                                                or node.kind == K.UNARY_OPERATOR and unary_operator(node) in ("++", "--"))
                       and self.bare(self.children(node)[0]).kind == K.DECL_REF_EXPR and self.bare(self.children(node)[0]).referenced.hash == counter.hash]
            if step in (f"{name}++", f"++{name}") and test.kind == K.BINARY_OPERATOR and binary_operator(test) in ("!=", "<") and not touched:
                left, right = self.children(test)
                if self.expression(left) == name:
                    limit = self.expression(right)
                    if len(variables) == 2 and limit == camel(variables[1].spelling):
                        initial = [child for child in self.children(variables[1]) if child.kind.is_expression()]
                        limit = self.expression(initial[-1])
                    elif len(variables) > 1:
                        limit = None
                    if limit is not None:
                        start = self.expression([child for child in self.children(counter) if child.kind.is_expression()][-1])
                        type = self.type(counter.type)
                        simple = f"for ({type} {name} < {limit})" if start == "0" else f"for ({type} {name} = {start}; {name} < {limit}; {name}++)"
        if simple is None:
            declarations = []
            for variable in variables:
                declarations.append(self.declaration(variable))
            extra = declarations[1:]
            for one in extra:
                lines.append(one + ";")
            start = declarations[0] if declarations else (self.expression(first) if first is not None else "")
            start = re.sub(r"^let ", "var ", start)
            simple = f"for ({start}; {self.condition(second) if second is not None else ''}; {self.expression(third) if third is not None else ''})"
        return lines + self.wrap(simple, 2) + self.body(body)

    def range_statement(self, cursor):
        children = self.children(cursor)
        body = children[-1]
        variable = children[0]
        text = self.source[cursor.extent.start.offset:body.extent.start.offset].decode(errors="replace")
        expressions = [child for child in children[1:-1] if child.kind.is_expression()]
        if not expressions:
            expressions = [child for child in self.children(variable) if child.kind.is_expression()]
        match = re.search(r"\[([\w, ]+)\]\s*:", text)
        name = f"({', '.join(camel(one.strip()) for one in match[1].split(','))})" if match else camel(variable.spelling)
        range = self.bare(expressions[0]) if expressions else None
        while range is not None and range.kind == K.CALL_EXPR and range.referenced is not None and range.referenced.kind == K.CONSTRUCTOR and len(self.arguments(range)) == 1:
            range = self.bare(self.arguments(range)[0])
        values = self.expression(range) if range is not None else "⟦range⟧"
        if range is not None and range.kind == K.INIT_LIST_EXPR:
            type = self.type(variable.type)
            values = f"{type}[?]({', '.join(self.expression(child) for child in self.children(range))})"
        kind = class_name(range.type) if IR and range is not None else ""
        if kind in ("BasicBlock", "Function"):
            values += ".Instructions" if kind == "BasicBlock" else ".Blocks"
            return self.wrap(f"for (let {name} in {values})", 2) + self.body(body)
        reference = "&" in text.split(":")[0] and "const" not in text.split(":")[0] and self.modified_cache.get(variable.hash)
        return self.wrap(f"for ({'var' if reference else 'let'} {name} in {'ref ' if reference else ''}{values})", 2) + self.body(body)

    def while_statement(self, cursor):
        children = self.children(cursor)
        if children[0].kind == K.VAR_DECL:
            declaration = self.declaration(children[0])
            name = re.match(r"(?:let|var|[\w<>?]+) (\w+)", declaration)[1]
            type = strip_type(children[0].type)
            stop = f"!{name}.HasValue" if class_name(type) == "optional" else f"!{name}.IsValid" if type.kind == T.RECORD else f"{name} == null" if type.kind == T.POINTER else f"{name} == 0"
            body = self.body(children[-1])
            body = body[1:-1] if body and body[0] == "{" else body
            return ["while (true)", "{", f"\t{declaration};", f"\tif ({stop})", "\t\tbreak;"] + body + ["}"]
        return self.wrap(f"while ({self.condition(children[0])})", 2) + self.body(children[-1])

    def do_statement(self, cursor):
        body, test = self.children(cursor)
        if self.condition(test) == "false" and not self.statements(body):
            return []  # LLVM_DEBUG
        return ["repeat"] + (self.block(body) if body.kind == K.COMPOUND_STMT else ["{"] + ["\t" + line for line in self.statement(body)] + ["}"]) + [f"while ({self.condition(test)});"]

    def switch_statement(self, cursor):
        children = self.children(cursor)
        lines = []
        while children[0].kind in (K.DECL_STMT, K.VAR_DECL):
            first = children.pop(0)
            lines += self.declaration_statement(first) if first.kind == K.DECL_STMT else [self.declaration(first) + ";"]
        value, body = children[0], children[-1]
        groups = []  # (labels, statements, position)
        position = body.extent.start.offset

        def add(statement, fresh):
            nonlocal position
            if statement.kind in (K.CASE_STMT, K.DEFAULT_STMT):
                parts = self.children(statement)
                label = None if statement.kind == K.DEFAULT_STMT else self.expression(self.unwrapped(parts[0]))
                comments = self.comments_between(position, statement.extent.start.offset)
                if groups and not groups[-1][1] and not comments:
                    groups[-1][0].append(label)
                else:
                    groups.append(([label], [], comments))
                    if len(groups) > 1 and not groups[-2][1]:
                        groups[-1][0][:0] = groups[-2][0]
                        groups[-1][2][:0] = groups[-2][2]
                        del groups[-2]
                position = parts[-1].extent.start.offset
                add(parts[-1], True)
            else:
                if groups:
                    groups[-1][1].extend(self.comments_between(position, statement.extent.start.offset))
                    if statement.kind == K.COMPOUND_STMT and fresh:
                        groups[-1][1].extend(self.statements(statement))
                        self.block_scopes.add(id(groups[-1][1]))
                    else:
                        groups[-1][1].extend(self.statement(statement) or ["{}"][:0])
                    if not groups[-1][1] and statement.kind == K.BREAK_STMT:
                        groups[-1][1].append("break;")
                position = statement.extent.end.offset

        self.block_scopes = set()
        for child in self.children(body):
            add(child, False)
        trailing = self.comments_between(position, body.extent.end.offset)
        lines += self.wrap(f"switch ({self.expression(self.unwrapped(value))})", 2) + ["{"]
        groups.sort(key=lambda group: None in group[0])
        for i, (labels, statements, comments) in enumerate(groups):
            lines += comments
            if None in labels:
                lines.append("default:")
            else:
                lines += self.wrap(f"case {', '.join(labels)}:", 2)
            if len(statements) > 1 and statements[-1] == "break;":
                statements.pop()
            last = next((line for line in reversed(statements) if not line.lstrip().startswith("//")), "")
            if not statements:
                statements = ["break;"]
            elif i + 1 < len(groups) and last not in ("break;", "fallthrough;", "continue;") and not last.startswith(("return", "Runtime.FatalError")) and self.falls(body, i):
                pass
            lines += ["\t" + line if line else "" for line in statements]
        lines += trailing + ["}"]
        return lines

    def falls(self, body, i):
        return False

    # ---- Functions

    def function(self, cursor, inside):
        """A function or method with its comment."""
        body = [child for child in self.children(cursor) if child.kind == K.COMPOUND_STMT]
        if not body:
            return []
        body = body[-1]
        self.modified_cache = {}
        self.collect_modified(cursor)
        self.collect_opcodes(cursor)
        result = "" if cursor.kind == K.CONSTRUCTOR else self.type(cursor.result_type) + " "
        if cursor.kind == K.CXX_METHOD and re.search(r"(Opc|Opcode)\w*$", cursor.spelling) and result == "int ":
            result = "int32 "
        self.returns_bool = result == "bool "
        static = "static " if (cursor.kind != K.CXX_METHOD and cursor.kind != K.CONSTRUCTOR) or cursor.is_static_method() else ""
        parameters = [child for child in self.children(cursor) if child.kind == K.PARM_DECL]
        if cursor.kind == K.CXX_METHOD:
            # The defaults are at the declaration.
            declaration = cursor.canonical
            others = [child for child in self.children(declaration) if child.kind == K.PARM_DECL]
            outer, self.source_backup = self.path, self.source
            texts = []
            for ours, theirs in zip(parameters, others if len(others) == len(parameters) else parameters):
                text = self.parameter(ours)
                values = [child for child in self.children(theirs) if child.kind.is_expression()]
                if values and "=" not in text:
                    value = "".join(token.spelling for token in values[-1].get_tokens())
                    text += f" = {'default' if not re.fullmatch(r'true|false|nullptr|[-]?[0-9]+', value) else value.replace('nullptr', 'null')}"
                texts.append(text)
        else:
            texts = [self.parameter(parameter) for parameter in parameters]
        override = "public override " if cursor.kind == K.CXX_METHOD and cursor.is_virtual_method() else ""
        name = "this" if cursor.kind == K.CONSTRUCTOR else pascal(cursor.spelling)
        head = f"{static}{override}{result}{name}({', '.join(texts)})"
        lines = self.wrap(head, 1)
        statements = self.children(body)
        changed = [(camel(parameter.spelling)) for parameter in parameters if self.modified_cache.get(parameter.hash) and not self.wants_ref(parameter.type)]
        if len(statements) == 1 and statements[0].kind == K.RETURN_STMT and self.children(statements[0]) and not changed:
            value = self.children(statements[0])[0]
            text = self.condition(value) if self.returns_bool else self.expression(value)
            return self.wrap(f"{head} => {text};", 1)
        content = self.block(body)
        for one in reversed(changed):
            content.insert(1, f"\tvar {one};")
        return lines + content

    def convert(self, first, last):
        output = []
        position = 0

        def visit(parent):
            nonlocal position
            for cursor in self.children(parent):
                if cursor.location.file is None or os.path.realpath(cursor.location.file.name) != os.path.realpath(self.path):
                    if self.included and cursor.kind in (K.NAMESPACE, K.CLASS_DECL, K.STRUCT_DECL):
                        visit(cursor)
                    continue
                start, end = cursor.extent.start, cursor.extent.end
                if end.line < first or start.line > last:
                    position = end.offset
                    continue
                if cursor.kind in (K.NAMESPACE, K.LINKAGE_SPEC) or cursor.kind in (K.CLASS_DECL, K.STRUCT_DECL) and start.line < first:
                    visit(cursor)
                    continue
                if cursor.kind in (K.CLASS_DECL, K.STRUCT_DECL) and cursor.is_definition():
                    comments = self.comments_between(position, start.offset)
                    output.extend(["\t" + line for line in comments])
                    output.append(f"\t⟦class {cursor.spelling}⟧")
                    visit(cursor)
                    position = end.offset
                    continue
                if start.line < first:
                    continue
                if cursor.kind in (K.FUNCTION_DECL, K.CXX_METHOD, K.CONSTRUCTOR, K.FUNCTION_TEMPLATE):
                    if not cursor.is_definition():
                        position = end.offset
                        continue
                    comments = [line for line in self.comments_between(position, start.offset)]
                    comments = [re.sub(r"^//+ ?", "/// ", line) for line in comments]
                    try:
                        lines = self.function(cursor, parent)
                    except Exception as error:
                        import traceback
                        traceback.print_exc()
                        lines = [f"⟦{cursor.spelling}: {error}⟧"]
                    output.extend(["\t" + line for line in comments + lines] + [""])
                elif cursor.kind == K.FIELD_DECL:
                    values = [child for child in self.children(cursor) if child.kind.is_expression()]
                    text = f"{self.type(cursor.type)} m{pascal(cursor.spelling)}" + (f" = {self.expression(values[-1])}" if values else "")
                    output.extend("\t" + line for line in self.comments_between(position, start.offset))
                    output.append(f"\t{text};")
                elif cursor.kind == K.VAR_DECL:
                    output.append(f"\t⟦{self.raw(cursor)[1:-1]}⟧")
                position = end.offset
        visit(self.unit.cursor)
        return output


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--into", default="")
    parser.add_argument("--included", type=pathlib.Path, help="convert this file, which the other one includes")
    parser.add_argument("--ir", action="store_true", help="the file works on IR, not on machine instructions")
    parser.add_argument("--gisel", action="store_true", help="the file belongs to GlobalISel")
    parser.add_argument("file", type=pathlib.Path)
    parser.add_argument("first", type=int)
    parser.add_argument("last", type=int)
    options = parser.parse_args()
    path = options.file if options.file.is_absolute() else LLVM / "lib" / options.file
    converter = Converter(path, Index([ROOT / "lib/src"]), options.into, options.included)
    text = "\n".join(converter.convert(options.first, options.last))
    # Sizes and indices of lists are int here.
    text = re.sub(r"\[\(uint64\)(\w+|\([^\[\]]*\))\]", lambda match: f"[{match[1].removeprefix('(').removesuffix(')') if match[1].startswith('(') else match[1]}]", text)
    text = re.sub(r"(\.(?:Resize|Reserve|AddRange)\()\(uint64\)", r"\1", text)
    text = names_machine.finish(text)
    if GISEL:
        text = names_gisel.finish(text)
    print(names_ir.finish(text) if IR else text)
    print("Not found here:", ", ".join(f"{name} ×{count}" for name, count in converter.missing.most_common()), file=sys.stderr)


if __name__ == "__main__":
    main()
