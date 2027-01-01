// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/include/llvm/Support/ModRef.h (ModRefInfo, MemoryEffects)
using System;
using BeefLLVM.IR;

namespace BeefLLVM.Analysis;

/// What an instruction may do to some memory. Values as in the memory attribute.
enum ModRefInfo : uint8
{
	case NoModRef = 0;
	case Ref = 1;
	case Mod = 2;
	case ModRef = 3;

	public bool IsMod => (this & .Mod) != .NoModRef;
	public bool IsRef => (this & .Ref) != .NoModRef;
	public bool IsNone => this == .NoModRef;
}

/// What a function may do to each kind of memory. Two bits per kind, as in the memory attribute.
struct ModRefEffects
{
	public enum Kind { ArgMem, InaccessibleMem, ErrnoMem, Other }

	public uint64 mBits;

	public this(uint64 bits) { mBits = bits; }

	public static Self Uniform(ModRefInfo access) => .(IRAttribute.UniformMemory((.)access));
	public static Self Unknown => Uniform(.ModRef);
	public static Self None => .(0);
	public static Self ReadOnly => Uniform(.Ref);
	public static Self WriteOnly => Uniform(.Mod);
	public static Self ArgMemOnly(ModRefInfo access = .ModRef) => Only(.ArgMem, access);
	public static Self InaccessibleMemOnly(ModRefInfo access = .ModRef) => Only(.InaccessibleMem, access);
	public static Self Only(Kind kind, ModRefInfo access) => .((uint64)access << ((int)kind * 2));

	public ModRefInfo this[Kind kind] => (.)(mBits >> ((int)kind * 2) & 3);
	public Self Without(Kind kind) => .(mBits & ~(3UL << ((int)kind * 2)));

	/// The accesses to any kind.
	public ModRefInfo ModRef => (.)((((mBits & WriteOnly.mBits) != 0) ? 2 : 0) | (((mBits & ReadOnly.mBits) != 0) ? 1 : 0));
	public bool DoesNotAccessMemory => mBits == 0;
	public bool OnlyReadsMemory => !ModRef.IsMod;
	public bool OnlyWritesMemory => !ModRef.IsRef;
	public bool OnlyAccessesArgPointees => Without(.ArgMem).DoesNotAccessMemory;
	public bool DoesAccessArgPointees => !this[.ArgMem].IsNone;
	public bool OnlyAccessesInaccessibleMem => Without(.InaccessibleMem).DoesNotAccessMemory;
	public bool OnlyAccessesInaccessibleOrArgMem => Without(.InaccessibleMem).Without(.ArgMem).DoesNotAccessMemory;

	public static Self operator&(Self a, Self b) => .(a.mBits & b.mBits);
	public static Self operator|(Self a, Self b) => .(a.mBits | b.mBits);
}
