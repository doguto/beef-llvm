#!/usr/bin/env python3
# Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
# under the Apache License v2.0 with LLVM Exceptions.
# See LICENSE for license information.
# SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
"""What the types of this repository declare: a rough parser that is enough to look up members by name."""
import pathlib
import re

MODIFIERS = r"(?:public|protected|private|internal|static|virtual|override|abstract|new|readonly|const|mut|inline|extern|append)"
TYPE = re.compile(r"^(?:\[[^\]]*\]\s*)*(?:" + MODIFIERS + r"\s+)*(class|struct|enum|extension|interface)\s+(\w+)(?:<[^>]*>)?\s*(?::\s*(.*))?$")
METHOD = re.compile(r"^(?:\[[^\]]*\]\s*)*((?:" + MODIFIERS + r"\s+)*)(?:([\w.<>\[\]?*(), ]+?)\s+)?(\w+)(?:<[\w, ]+>)?\((.*)$")
PROPERTY = re.compile(r"^((?:" + MODIFIERS + r"\s+)*)([\w.<>\[\]?*(), ]+?)\s+(\w+)\s*(?:mut\s*)?(=>.*|\{.*)?$")
FIELD = re.compile(r"^((?:" + MODIFIERS + r"\s+)*)([\w.<>\[\]?*(), ]+?)\s+([mscg][A-Z]\w*(?:\s*(?:=[^,;]*)?,\s*[mscg][A-Z]\w*)*)\b.*;")


class Member:
    def __init__(self, owner, name, kind, static, type, params):
        self.owner, self.name, self.kind, self.static, self.type, self.params = owner, name, kind, static, type, params


class Index:
    def __init__(self, roots):
        self.members = {}
        self.bases = {}
        self.statics = {}
        self.kinds = {}
        for root in roots:
            for path in sorted(pathlib.Path(root).rglob("*.bf")):
                self.read(path.read_text())

    def add(self, member):
        self.members.setdefault(member.owner, {}).setdefault(member.name, []).append(member)
        if member.static and member.kind == "method":
            owners = self.statics.setdefault(member.name, [])
            if member.owner not in owners:
                owners.append(member.owner)

    def read(self, text):
        stack = []
        depth = 0
        pending = None
        lines = text.split("\n")
        for number, raw in enumerate(lines):
            line = re.sub(r"//.*", "", raw).rstrip()
            bare = line.strip()
            if not bare:
                continue
            indent = len(raw) - len(raw.lstrip("\t"))
            while stack and indent <= stack[-1][1] and bare not in ("{",) and not (indent == stack[-1][1] and bare.startswith("{")):
                stack.pop()
            match = TYPE.match(bare)
            if match and indent == (stack[-1][1] + 1 if stack else 0):
                kind, name, base = match.groups()
                stack.append((name, indent, kind))
                if kind != "extension":
                    self.kinds[name] = kind
                if base:
                    self.bases.setdefault(name, []).extend(re.findall(r"\w+", base.split("where")[0]))
                continue
            if not stack or indent != stack[-1][1] + 1:
                continue
            owner, _, kind = stack[-1]
            if bare.startswith("case ") and self.kinds.get(owner) == "enum":
                for name in re.findall(r"(\w+)(?:\s*=\s*[^,;]+)?\s*[,;]", bare[5:]):
                    self.add(Member(owner, name, "case", True, owner, None))
                continue
            if bare[0] in "{}[(" and not bare.startswith("["):
                continue
            match = FIELD.match(bare)
            if match and "(" not in match[1] and "=>" not in bare.split("=")[0]:
                for name in re.findall(r"\b[mscg][A-Z]\w*", re.sub(r"=[^,;]*", "", match[3])):
                    self.add(Member(owner, name, "field", "static" in match[1] or "const" in match[1], match[2], None))
                continue
            match = METHOD.match(bare)
            if match and match[3] not in ("if", "for", "while", "switch", "return", "operator") and "=>" not in bare[:match.start(3)] and "=" not in bare[:match.start(3)]:
                self.add(Member(owner, match[3], "method", "static" in match[1], match[2], match[4]))
                continue
            if " const " in f" {bare} " and (match := re.search(r"(\w+) = ", bare)):
                self.add(Member(owner, match[1], "field", True, None, None))
                continue
            match = PROPERTY.match(bare)
            if match:
                self.add(Member(owner, match[3], "property", "static" in match[1], match[2], None))

    def find(self, owner, name, seen=None):
        """The overloads of a member of a type or of a type it derives from."""
        seen = seen or set()
        if owner in seen:
            return []
        seen.add(owner)
        found = self.members.get(owner, {}).get(name, [])
        if found:
            return found
        for base in self.bases.get(owner, []):
            found = self.find(base, name, seen)
            if found:
                return found
        return []


if __name__ == "__main__":
    import sys
    index = Index([pathlib.Path(__file__).resolve().parents[2] / "lib/src"])
    for owner in sys.argv[1:]:
        print(owner, index.bases.get(owner))
        for name, found in index.members.get(owner, {}).items():
            print("  ", name, [(member.kind, member.static, member.type, member.params) for member in found])
