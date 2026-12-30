// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/include/llvm/Bitcode/LLVMBitCodes.h
namespace BeefLLVM.Bitcode;

/// Blocks of a module.
static class BlockId
{
	public const uint32 cModule = 8;
	public const uint32 cParamattr = 9;
	public const uint32 cParamattrGroup = 10;
	public const uint32 cConstants = 11;
	public const uint32 cFunction = 12;
	public const uint32 cIdentification = 13;
	public const uint32 cValueSymtab = 14;
	public const uint32 cMetadata = 15;
	public const uint32 cMetadataAttachment = 16;
	public const uint32 cType = 17;
	public const uint32 cUselist = 18;
	public const uint32 cModuleStrtab = 19;
	public const uint32 cGlobalvalSummary = 20;
	public const uint32 cOperandBundleTags = 21;
	public const uint32 cMetadataKind = 22;
	public const uint32 cStrtab = 23;
	public const uint32 cFullLtoGlobalvalSummary = 24;
	public const uint32 cSymtab = 25;
	public const uint32 cSyncScopeNames = 26;
}

/// Records in the identification block.
static class IdentificationCode
{
	public const uint32 cString = 1;
	public const uint32 cEpoch = 2;
}

/// Records in the module block.
static class ModuleCode
{
	public const uint32 cVersion = 1;
	public const uint32 cTriple = 2;
	public const uint32 cDatalayout = 3;
	public const uint32 cAsm = 4;
	public const uint32 cSectionname = 5;
	public const uint32 cDeplib = 6;
	public const uint32 cGlobalvar = 7;
	public const uint32 cFunction = 8;
	public const uint32 cAliasOld = 9;
	public const uint32 cGcname = 11;
	public const uint32 cComdat = 12;
	public const uint32 cVstoffset = 13;
	public const uint32 cAlias = 14;
	public const uint32 cMetadataValuesUnused = 15;
	public const uint32 cSourceFilename = 16;
	public const uint32 cHash = 17;
	public const uint32 cIfunc = 18;
}

/// Records in the two attribute blocks.
static class AttributeCode
{
	public const uint32 cCodeEntryOld = 1;
	public const uint32 cCodeEntry = 2;
	public const uint32 cGrpCodeEntry = 3;
}

/// Records in the type table.
static class TypeRecordCode
{
	public const uint32 cNumentry = 1;
	public const uint32 cVoid = 2;
	public const uint32 cFloat = 3;
	public const uint32 cDouble = 4;
	public const uint32 cLabel = 5;
	public const uint32 cOpaque = 6;
	public const uint32 cInteger = 7;
	public const uint32 cPointer = 8;
	public const uint32 cFunctionOld = 9;
	public const uint32 cHalf = 10;
	public const uint32 cArray = 11;
	public const uint32 cVector = 12;
	public const uint32 cX86Fp80 = 13;
	public const uint32 cFp128 = 14;
	public const uint32 cPpcFp128 = 15;
	public const uint32 cMetadata = 16;
	public const uint32 cX86Mmx = 17;
	public const uint32 cStructAnon = 18;
	public const uint32 cStructName = 19;
	public const uint32 cStructNamed = 20;
	public const uint32 cFunction = 21;
	public const uint32 cToken = 22;
	public const uint32 cBfloat = 23;
	public const uint32 cX86Amx = 24;
	public const uint32 cOpaquePointer = 25;
	public const uint32 cTargetType = 26;
}

/// Records in a value symbol table.
static class SymtabCode
{
	public const uint32 cEntry = 1;
	public const uint32 cBbentry = 2;
	public const uint32 cFnentry = 3;
	public const uint32 cCombinedEntry = 5;
}

/// Records in a metadata block.
static class MetadataCode
{
	public const uint32 cStringOld = 1;
	public const uint32 cValue = 2;
	public const uint32 cNode = 3;
	public const uint32 cName = 4;
	public const uint32 cDistinctNode = 5;
	public const uint32 cKind = 6;
	public const uint32 cLocation = 7;
	public const uint32 cOldNode = 8;
	public const uint32 cOldFnNode = 9;
	public const uint32 cNamedNode = 10;
	public const uint32 cAttachment = 11;
	public const uint32 cGenericDebug = 12;
	public const uint32 cSubrange = 13;
	public const uint32 cEnumerator = 14;
	public const uint32 cBasicType = 15;
	public const uint32 cFile = 16;
	public const uint32 cDerivedType = 17;
	public const uint32 cCompositeType = 18;
	public const uint32 cSubroutineType = 19;
	public const uint32 cCompileUnit = 20;
	public const uint32 cSubprogram = 21;
	public const uint32 cLexicalBlock = 22;
	public const uint32 cLexicalBlockFile = 23;
	public const uint32 cNamespace = 24;
	public const uint32 cTemplateType = 25;
	public const uint32 cTemplateValue = 26;
	public const uint32 cGlobalVar = 27;
	public const uint32 cLocalVar = 28;
	public const uint32 cExpression = 29;
	public const uint32 cObjcProperty = 30;
	public const uint32 cImportedEntity = 31;
	public const uint32 cModule = 32;
	public const uint32 cMacro = 33;
	public const uint32 cMacroFile = 34;
	public const uint32 cStrings = 35;
	public const uint32 cGlobalDeclAttachment = 36;
	public const uint32 cGlobalVarExpr = 37;
	public const uint32 cIndexOffset = 38;
	public const uint32 cIndex = 39;
	public const uint32 cLabel = 40;
	public const uint32 cStringType = 41;
	public const uint32 cCommonBlock = 44;
	public const uint32 cGenericSubrange = 45;
	public const uint32 cArgList = 46;
	public const uint32 cAssignId = 47;
	public const uint32 cSubrangeType = 48;
	public const uint32 cFixedPointType = 49;
}

/// Records in a constants block.
static class ConstantCode
{
	public const uint32 cSettype = 1;
	public const uint32 cNull = 2;
	public const uint32 cUndef = 3;
	public const uint32 cInteger = 4;
	public const uint32 cWideInteger = 5;
	public const uint32 cFloat = 6;
	public const uint32 cAggregate = 7;
	public const uint32 cString = 8;
	public const uint32 cCstring = 9;
	public const uint32 cCeBinop = 10;
	public const uint32 cCeCast = 11;
	public const uint32 cCeGepOld = 12;
	public const uint32 cCeSelect = 13;
	public const uint32 cCeExtractelt = 14;
	public const uint32 cCeInsertelt = 15;
	public const uint32 cCeShufflevec = 16;
	public const uint32 cCeCmp = 17;
	public const uint32 cInlineasmOld = 18;
	public const uint32 cCeShufvecEx = 19;
	public const uint32 cCeInboundsGep = 20;
	public const uint32 cBlockaddress = 21;
	public const uint32 cData = 22;
	public const uint32 cInlineasmOld2 = 23;
	public const uint32 cCeGepWithInrangeIndexOld = 24;
	public const uint32 cCeUnop = 25;
	public const uint32 cPoison = 26;
	public const uint32 cDsoLocalEquivalent = 27;
	public const uint32 cInlineasmOld3 = 28;
	public const uint32 cNoCfiValue = 29;
	public const uint32 cInlineasm = 30;
	public const uint32 cCeGepWithInrange = 31;
	public const uint32 cCeGep = 32;
	public const uint32 cPtrauth = 33;
	public const uint32 cPtrauth2 = 34;
}

/// Records in a function block.
static class FunctionCode
{
	public const uint32 cDeclareblocks = 1;
	public const uint32 cInstBinop = 2;
	public const uint32 cInstCast = 3;
	public const uint32 cInstGepOld = 4;
	public const uint32 cInstSelect = 5;
	public const uint32 cInstExtractelt = 6;
	public const uint32 cInstInsertelt = 7;
	public const uint32 cInstShufflevec = 8;
	public const uint32 cInstCmp = 9;
	public const uint32 cInstRet = 10;
	public const uint32 cInstBr = 11;
	public const uint32 cInstSwitch = 12;
	public const uint32 cInstInvoke = 13;
	public const uint32 cInstUnreachable = 15;
	public const uint32 cInstPhi = 16;
	public const uint32 cInstAlloca = 19;
	public const uint32 cInstLoad = 20;
	public const uint32 cInstVaarg = 23;
	public const uint32 cInstStoreOld = 24;
	public const uint32 cInstExtractval = 26;
	public const uint32 cInstInsertval = 27;
	public const uint32 cInstCmp2 = 28;
	public const uint32 cInstVselect = 29;
	public const uint32 cInstInboundsGepOld = 30;
	public const uint32 cInstIndirectbr = 31;
	public const uint32 cDebugLocAgain = 33;
	public const uint32 cInstCall = 34;
	public const uint32 cDebugLoc = 35;
	public const uint32 cInstFence = 36;
	public const uint32 cInstCmpxchgOld = 37;
	public const uint32 cInstAtomicrmwOld = 38;
	public const uint32 cInstResume = 39;
	public const uint32 cInstLandingpadOld = 40;
	public const uint32 cInstLoadatomic = 41;
	public const uint32 cInstStoreatomicOld = 42;
	public const uint32 cInstGep = 43;
	public const uint32 cInstStore = 44;
	public const uint32 cInstStoreatomic = 45;
	public const uint32 cInstCmpxchg = 46;
	public const uint32 cInstLandingpad = 47;
	public const uint32 cInstCleanupret = 48;
	public const uint32 cInstCatchret = 49;
	public const uint32 cInstCatchpad = 50;
	public const uint32 cInstCleanuppad = 51;
	public const uint32 cInstCatchswitch = 52;
	public const uint32 cOperandBundle = 55;
	public const uint32 cInstUnop = 56;
	public const uint32 cInstCallbr = 57;
	public const uint32 cInstFreeze = 58;
	public const uint32 cInstAtomicrmw = 59;
	public const uint32 cBlockaddrUsers = 60;
	public const uint32 cDebugRecordValue = 61;
	public const uint32 cDebugRecordDeclare = 62;
	public const uint32 cDebugRecordAssign = 63;
	public const uint32 cDebugRecordValueSimple = 64;
	public const uint32 cDebugRecordLabel = 65;
	public const uint32 cDebugRecordDeclareValue = 66;
}

/// Records in a use list block.
static class UseListCode
{
	public const uint32 cDefault = 1;
	public const uint32 cBb = 2;
}

/// Numbers of the attribute kinds in bitcode.
static class AttributeKindCode
{
	/// By AttrKind.
	public const uint8[?] cCodes = .(80, 81, 2, 35, 36, 43, 90, 98, 103, 91, 78, 84, 72, 95, 60, 5, 4, 40, 6, 70, 7, 8, 9, 10, 71, 56, 105, 100, 12, 99, 62, 13, 14, 66, 73, 48, 16, 17, 79, 76, 63, 68, 18, 15, 39, 67, 57, 88, 19, 37, 83, 20, 21, 22, 23, 24, 44, 30, 104, 55, 64, 32, 93, 96, 97, 31, 101, 58, 85, 53, 59, 26, 27, 28, 54, 75, 47, 46, 61, 89, 52, 34, 69, 3, 77, 38, 65, 29, 1, 82, 51, 102, 41, 42, 86, 87, 25, 33, 74, 92, 94);
}
