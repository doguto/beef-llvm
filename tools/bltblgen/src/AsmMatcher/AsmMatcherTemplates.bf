// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/utils/TableGen/AsmMatcherEmitter.cpp
using System;

namespace bltblgen;

/// The parts of the generated code that depend on little. See CodeTemplate for the directives.
static class AsmMatcherTemplates
{
	/// The declarations for the class of the parser.
	public const String cHeader =
		"""

		#ifdef GET_ASSEMBLER_HEADER
		#undef GET_ASSEMBLER_HEADER
		  // This should be included into the middle of the declaration of
		  // your subclasses implementation of MCTargetAsmParser.
		  FeatureBitset ComputeAvailableFeatures(const FeatureBitset &FB) const;
		@if OptionalOperands
		  void convertToMCInst(unsigned Kind, MCInst &Inst, unsigned Opcode,
		                       const OperandVector &Operands,
		                       const SmallBitVector &OptionalOperandsMask,
		                       ArrayRef<unsigned> DefaultsOffset);
		@else
		  void convertToMCInst(unsigned Kind, MCInst &Inst, unsigned Opcode,
		                       const OperandVector &Operands);
		@end
		  void convertToMapAndConstraints(unsigned Kind,
		                           const OperandVector &Operands) override;
		  unsigned MatchInstructionImpl(const OperandVector &Operands,
		                                MCInst &Inst,
		@if NearMisses
		                                SmallVectorImpl<NearMissInfo> *NearMisses,
		@else
		                                uint64_t &ErrorInfo,
		                                FeatureBitset &MissingFeatures,
		@end
		                                bool matchingInlineAsm,
		                                unsigned VariantID = 0);
		@ifnot NearMisses
		  unsigned MatchInstructionImpl(const OperandVector &Operands,
		                                MCInst &Inst,
		                                uint64_t &ErrorInfo,
		                                bool matchingInlineAsm,
		                                unsigned VariantID = 0) {
		    FeatureBitset MissingFeatures;
		    return MatchInstructionImpl(Operands, Inst, ErrorInfo, MissingFeatures,
		                                matchingInlineAsm, VariantID);
		  }

		@end
		@if CustomParsers
		  ParseStatus MatchOperandParserImpl(
		    OperandVector &Operands,
		    StringRef Mnemonic,
		    bool ParseForAllFeatures = false);
		  ParseStatus tryCustomParseOperand(
		    OperandVector &Operands,
		    unsigned MCK);

		@end
		#endif // GET_ASSEMBLER_HEADER


		""";

	/// The rows of the tables of instructions.
	public const String cMatchEntry =
		"""
		namespace {
		  struct MatchEntry {
		    @MnemonicType@ Mnemonic;
		    uint16_t Opcode;
		    @ConverterType@ ConvertFn;
		    @FeaturesType@ RequiredFeaturesIdx;
		    @ClassType@ Classes[@MaxFormals@];
		    StringRef getMnemonic() const {
		      return StringRef(MnemonicTable + Mnemonic + 1,
		                       MnemonicTable[Mnemonic]);
		    }
		  };

		  // Predicate for searching for an opcode.
		  struct LessOpcode {
		    bool operator()(const MatchEntry &LHS, StringRef RHS) {
		      return LHS.getMnemonic() < RHS;
		    }
		    bool operator()(StringRef LHS, const MatchEntry &RHS) {
		      return LHS < RHS.getMnemonic();
		    }
		    bool operator()(const MatchEntry &LHS, const MatchEntry &RHS) {
		      return LHS.getMnemonic() < RHS.getMnemonic();
		    }
		  };
		} // end anonymous namespace


		""";

	/// The function that looks for an instruction.
	public const String cMatchInstruction =
		"""
		#include "llvm/Support/Debug.h"
		#include "llvm/Support/Format.h"

		unsigned @Target@@Parser@::
		MatchInstructionImpl(const OperandVector &Operands,
		                     MCInst &Inst,
		@if NearMisses
		                     SmallVectorImpl<NearMissInfo> *NearMisses,
		@else
		                     uint64_t &ErrorInfo,
		                     FeatureBitset &MissingFeatures,
		@end
		                     bool matchingInlineAsm, unsigned VariantID) {
		@ifnot NearMisses
		  // Eliminate obvious mismatches.
		  if (Operands.size() > @MaxOperands@) {
		    ErrorInfo = @MaxOperands@;
		    return Match_InvalidOperand;
		  }

		@end
		  // Get the current feature set.
		  const FeatureBitset &AvailableFeatures = getAvailableFeatures();

		  // Get the instruction mnemonic, which is the first token.
		@if MnemonicFirst
		  StringRef Mnemonic = ((@Target@Operand &)*Operands[0]).getToken();

		@else
		  StringRef Mnemonic;
		  if (Operands[0]->isToken())
		    Mnemonic = ((@Target@Operand &)*Operands[0]).getToken();

		@end
		@if Aliases
		  // Process all MnemonicAliases to remap the mnemonic.
		  applyMnemonicAliases(Mnemonic, AvailableFeatures, VariantID);

		@end
		@ifnot NearMisses
		  // Some state to try to produce better error messages.
		  bool HadMatchOtherThanFeatures = false;
		  bool HadMatchOtherThanPredicate = false;
		  unsigned RetCode = Match_InvalidOperand;
		  MissingFeatures.set();
		  // Set ErrorInfo to the operand that mismatches if it is
		  // wrong for all instances of the instruction.
		  ErrorInfo = ~0ULL;
		@end
		@if OptionalOperands
		  SmallBitVector OptionalOperandsMask(@MaxFormals@);
		@end
		  // Find the appropriate table for this asm variant.
		  const MatchEntry *Start, *End;
		  switch (VariantID) {
		  default: llvm_unreachable("invalid variant!");
		@VariantCases@
		  }
		  // Search the table.
		@if MnemonicFirst
		  auto MnemonicRange = std::equal_range(Start, End, Mnemonic, LessOpcode());

		@else
		  auto MnemonicRange = std::pair(Start, End);
		  unsigned SIndex = Mnemonic.empty() ? 0 : 1;
		  if (!Mnemonic.empty())
		    MnemonicRange = std::equal_range(Start, End, Mnemonic.lower(), LessOpcode());

		@end
		  DEBUG_WITH_TYPE("asm-matcher", dbgs() << "AsmMatcher: found " <<
		  std::distance(MnemonicRange.first, MnemonicRange.second) <<
		  " encodings with mnemonic '" << Mnemonic << "'\\n");

		  // Return a more specific error code if no mnemonics match.
		  if (MnemonicRange.first == MnemonicRange.second)
		    return Match_MnemonicFail;

		  for (const MatchEntry *it = MnemonicRange.first, *ie = MnemonicRange.second;
		       it != ie; ++it) {
		    const FeatureBitset &RequiredFeatures = FeatureBitsets[it->RequiredFeaturesIdx];
		    bool HasRequiredFeatures =
		      (AvailableFeatures & RequiredFeatures) == RequiredFeatures;
		    DEBUG_WITH_TYPE("asm-matcher", dbgs() << "Trying to match opcode "
		                                          << MII.getName(it->Opcode) << "\\n");
		@if NearMisses
		    // Some state to record ways in which this instruction did not match.
		    NearMissInfo OperandNearMiss = NearMissInfo::getSuccess();
		    NearMissInfo FeaturesNearMiss = NearMissInfo::getSuccess();
		    NearMissInfo EarlyPredicateNearMiss = NearMissInfo::getSuccess();
		    NearMissInfo LatePredicateNearMiss = NearMissInfo::getSuccess();
		    bool MultipleInvalidOperands = false;
		@end
		@if MnemonicFirst
		    // equal_range guarantees that instruction mnemonic matches.
		    assert(Mnemonic == it->getMnemonic());
		@end
		@ifnot NearMisses
		    bool OperandsValid = true;
		@end
		@if OptionalOperands
		    OptionalOperandsMask.reset(0, @MaxFormals@);
		@end
		    for (unsigned FormalIdx = @FirstFormal@, ActualIdx = @FirstActual@; FormalIdx != @MaxFormals@; ++FormalIdx) {
		      auto Formal = static_cast<MatchClassKind>(it->Classes[FormalIdx]);
		      DEBUG_WITH_TYPE("asm-matcher",
		                      dbgs() << "  Matching formal operand class " << getMatchClassName(Formal)
		                             << " against actual operand at index " << ActualIdx);
		      if (ActualIdx < Operands.size())
		        DEBUG_WITH_TYPE("asm-matcher", dbgs() << " (";
		                        Operands[ActualIdx]->print(dbgs(), *getContext().getAsmInfo()); dbgs() << "): ");
		      else
		        DEBUG_WITH_TYPE("asm-matcher", dbgs() << ": ");
		      if (ActualIdx >= Operands.size()) {
		        DEBUG_WITH_TYPE("asm-matcher", dbgs() << "actual operand index out of range\\n");
		@if NearMisses
		        bool ThisOperandValid = (Formal == InvalidMatchClass) || isSubclass(Formal, OptionalMatchClass);
		        if (!ThisOperandValid) {
		          if (!OperandNearMiss) {
		            // Record info about match failure for later use.
		            DEBUG_WITH_TYPE("asm-matcher", dbgs() << "recording too-few-operands near miss\\n");
		            OperandNearMiss =
		                NearMissInfo::getTooFewOperands(Formal, it->Opcode);
		          } else if (OperandNearMiss.getKind() != NearMissInfo::NearMissTooFewOperands) {
		            // If more than one operand is invalid, give up on this match entry.
		            DEBUG_WITH_TYPE(
		                "asm-matcher",
		                dbgs() << "second invalid operand, giving up on this opcode\\n");
		            MultipleInvalidOperands = true;
		            break;
		          }
		        } else {
		          DEBUG_WITH_TYPE("asm-matcher", dbgs() << "but formal operand not required\\n");
		          if (isSubclass(Formal, OptionalMatchClass)) {
		            OptionalOperandsMask.set(FormalIdx);
		          }
		        }
		        continue;
		@else
		        if (Formal == InvalidMatchClass) {
		@if OptionalOperands
		          OptionalOperandsMask.set(FormalIdx, @MaxFormals@);
		@end
		          break;
		        }
		        if (isSubclass(Formal, OptionalMatchClass)) {
		@if OptionalOperands
		          OptionalOperandsMask.set(FormalIdx);
		@end
		          continue;
		        }
		        OperandsValid = false;
		        ErrorInfo = ActualIdx;
		        break;
		@end
		      }
		      MCParsedAsmOperand &Actual = *Operands[ActualIdx];
		      unsigned Diag = validateOperandClass(Actual, Formal, *STI);
		      if (Diag == Match_Success) {
		        DEBUG_WITH_TYPE("asm-matcher",
		                        dbgs() << "match success using generic matcher\\n");
		        ++ActualIdx;
		        continue;
		      }
		      // If the generic handler indicates an invalid operand
		      // failure, check for a special case.
		      if (Diag != Match_Success) {
		        unsigned TargetDiag = validateTargetOperandClass(Actual, Formal);
		        if (TargetDiag == Match_Success) {
		          DEBUG_WITH_TYPE("asm-matcher",
		                          dbgs() << "match success using target matcher\\n");
		          ++ActualIdx;
		          continue;
		        }
		        // If the target matcher returned a specific error code use
		        // that, else use the one from the generic matcher.
		        if (TargetDiag != Match_InvalidOperand && HasRequiredFeatures)
		          Diag = TargetDiag;
		      }
		      // If current formal operand wasn't matched and it is optional
		      // then try to match next formal operand
		      if (Diag == Match_InvalidOperand && isSubclass(Formal, OptionalMatchClass)) {
		@if OptionalOperands
		        OptionalOperandsMask.set(FormalIdx);
		@end
		        DEBUG_WITH_TYPE("asm-matcher", dbgs() << "ignoring optional operand\\n");
		        continue;
		      }
		@if NearMisses
		      if (!OperandNearMiss) {
		        // If this is the first invalid operand we have seen, record some
		        // information about it.
		        DEBUG_WITH_TYPE(
		            "asm-matcher",
		            dbgs()
		                << "operand match failed, recording near-miss with diag code "
		                << Diag << "\\n");
		        OperandNearMiss =
		            NearMissInfo::getMissedOperand(Diag, Formal, it->Opcode, ActualIdx);
		        ++ActualIdx;
		      } else {
		        // If more than one operand is invalid, give up on this match entry.
		        DEBUG_WITH_TYPE(
		            "asm-matcher",
		            dbgs() << "second operand mismatch, skipping this opcode\\n");
		        MultipleInvalidOperands = true;
		        break;
		      }
		    }

		@else
		      // If this operand is broken for all of the instances of this
		      // mnemonic, keep track of it so we can report loc info.
		      // If we already had a match that only failed due to a
		      // target predicate, that diagnostic is preferred.
		      if (!HadMatchOtherThanPredicate &&
		          (it == MnemonicRange.first || ErrorInfo <= ActualIdx)) {
		        if (HasRequiredFeatures && (ErrorInfo != ActualIdx || Diag != Match_InvalidOperand))
		          RetCode = Diag;
		        ErrorInfo = ActualIdx;
		      }
		      // Otherwise, just reject this instance of the mnemonic.
		      OperandsValid = false;
		      break;
		    }

		@end
		@if NearMisses
		    if (MultipleInvalidOperands) {
		@else
		    if (!OperandsValid) {
		@end
		      DEBUG_WITH_TYPE("asm-matcher", dbgs() << "Opcode result: multiple "
		                                               "operand mismatches, ignoring "
		                                               "this opcode\\n");
		      continue;
		    }
		    if (!HasRequiredFeatures) {
		@ifnot NearMisses
		      HadMatchOtherThanFeatures = true;
		@end
		      FeatureBitset NewMissingFeatures = RequiredFeatures & ~AvailableFeatures;
		      DEBUG_WITH_TYPE("asm-matcher", dbgs() << "Missing target features:";
		                      for (unsigned I = 0, E = NewMissingFeatures.size(); I != E; ++I)
		                        if (NewMissingFeatures[I])
		                          dbgs() << ' ' << I;
		                      dbgs() << "\\n");
		@if NearMisses
		      FeaturesNearMiss = NearMissInfo::getMissedFeature(NewMissingFeatures);
		@else
		      if (NewMissingFeatures.count() <=
		          MissingFeatures.count())
		        MissingFeatures = NewMissingFeatures;
		      continue;
		@end
		    }

		    Inst.clear();

		    Inst.setOpcode(it->Opcode);
		    // We have a potential match but have not rendered the operands.
		    // Check the target predicate to handle any context sensitive
		    // constraints.
		    // For example, Ties that are referenced multiple times must be
		    // checked here to ensure the input is the same for each match
		    // constraints. If we leave it any later the ties will have been
		    // canonicalized
		    unsigned MatchResult;
		    if ((MatchResult = checkEarlyTargetMatchPredicate(Inst, Operands)) != Match_Success) {
		      Inst.clear();
		      DEBUG_WITH_TYPE(
		          "asm-matcher",
		          dbgs() << "Early target match predicate failed with diag code "
		                 << MatchResult << "\\n");
		@if NearMisses
		      EarlyPredicateNearMiss = NearMissInfo::getMissedPredicate(MatchResult);
		@else
		      RetCode = MatchResult;
		      HadMatchOtherThanPredicate = true;
		      continue;
		@end
		    }

		@if NearMisses
		    // If we did not successfully match the operands, then we can't convert to
		    // an MCInst, so bail out on this instruction variant now.
		    if (OperandNearMiss) {
		      // If the operand mismatch was the only problem, report it as a near-miss.
		      if (NearMisses && !FeaturesNearMiss && !EarlyPredicateNearMiss) {
		        DEBUG_WITH_TYPE(
		            "asm-matcher",
		            dbgs()
		                << "Opcode result: one mismatched operand, adding near-miss\\n");
		        NearMisses->push_back(OperandNearMiss);
		      } else {
		        DEBUG_WITH_TYPE("asm-matcher", dbgs() << "Opcode result: multiple "
		                                                 "types of mismatch, so not "
		                                                 "reporting near-miss\\n");
		      }
		      continue;
		    }

		@end
		@if OptionalOperands
		    unsigned DefaultsOffset[@OffsetCount@] = { 0 };
		    assert(OptionalOperandsMask.size() == @MaxFormals@);
		    for (unsigned i = 0, NumDefaults = 0; i < @MaxFormals@; ++i) {
		      DefaultsOffset[i + 1] = NumDefaults;
		      NumDefaults += (OptionalOperandsMask[i] ? 1 : 0);
		    }

		@end
		    if (matchingInlineAsm) {
		      convertToMapAndConstraints(it->ConvertFn, Operands);
		@ifnot NearMisses
		@if OptionalOperands
		      if (!checkAsmTiedOperandConstraints(*this, it->ConvertFn, Operands,
		                                          DefaultsOffset, ErrorInfo))
		@else
		      if (!checkAsmTiedOperandConstraints(*this, it->ConvertFn, Operands,
		                                          ErrorInfo))
		@end
		        return Match_InvalidTiedOperand;

		@end
		      return Match_Success;
		    }

		    // We have selected a definite instruction, convert the parsed
		    // operands into the appropriate MCInst.
		@if OptionalOperands
		    convertToMCInst(it->ConvertFn, Inst, it->Opcode, Operands,
		                    OptionalOperandsMask, DefaultsOffset);
		@else
		    convertToMCInst(it->ConvertFn, Inst, it->Opcode, Operands);
		@end

		    // We have a potential match. Check the target predicate to
		    // handle any context sensitive constraints.
		    if ((MatchResult = checkTargetMatchPredicate(Inst)) != Match_Success) {
		      DEBUG_WITH_TYPE("asm-matcher",
		                      dbgs() << "Target match predicate failed with diag code "
		                             << MatchResult << "\\n");
		      Inst.clear();
		@if NearMisses
		      LatePredicateNearMiss = NearMissInfo::getMissedPredicate(MatchResult);
		@else
		      RetCode = MatchResult;
		      HadMatchOtherThanPredicate = true;
		      continue;
		@end
		    }

		@if NearMisses
		    int NumNearMisses = ((int)(bool)OperandNearMiss +
		                         (int)(bool)FeaturesNearMiss +
		                         (int)(bool)EarlyPredicateNearMiss +
		                         (int)(bool)LatePredicateNearMiss);
		    if (NumNearMisses == 1) {
		      // We had exactly one type of near-miss, so add that to the list.
		      assert(!OperandNearMiss && "OperandNearMiss was handled earlier");
		      DEBUG_WITH_TYPE("asm-matcher", dbgs() << "Opcode result: found one type of "
		                                            "mismatch, so reporting a "
		                                            "near-miss\\n");
		      if (NearMisses && FeaturesNearMiss)
		        NearMisses->push_back(FeaturesNearMiss);
		      else if (NearMisses && EarlyPredicateNearMiss)
		        NearMisses->push_back(EarlyPredicateNearMiss);
		      else if (NearMisses && LatePredicateNearMiss)
		        NearMisses->push_back(LatePredicateNearMiss);

		      continue;
		    } else if (NumNearMisses > 1) {
		      // This instruction missed in more than one way, so ignore it.
		      DEBUG_WITH_TYPE("asm-matcher", dbgs() << "Opcode result: multiple "
		                                               "types of mismatch, so not "
		                                               "reporting near-miss\\n");
		      continue;
		    }
		@end
		@if Cleanup
		    @Cleanup@(Inst);
		@end
		@if Deprecation
		    std::string Info;
		    if (!getParser().getTargetParser().getTargetOptions().MCNoDeprecatedWarn &&
		        MII.getDeprecatedInfo(Inst, getSTI(), Info)) {
		      SMLoc Loc = ((@Target@Operand &)*Operands[0]).getStartLoc();
		      getParser().Warning(Loc, Info, {});
		    }
		@end
		@ifnot NearMisses
		@if OptionalOperands
		    if (!checkAsmTiedOperandConstraints(*this, it->ConvertFn, Operands,
		                                         DefaultsOffset, ErrorInfo))
		@else
		    if (!checkAsmTiedOperandConstraints(*this, it->ConvertFn, Operands,
		                                         ErrorInfo))
		@end
		      return Match_InvalidTiedOperand;

		@end
		    DEBUG_WITH_TYPE(
		        "asm-matcher",
		        dbgs() << "Opcode result: complete match, selecting this opcode\\n");
		    return Match_Success;
		  }

		@if NearMisses
		  // No instruction variants matched exactly.
		  return Match_NearMisses;
		@else
		  // Okay, we had no match.  Try to return a useful error code.
		  if (HadMatchOtherThanPredicate || !HadMatchOtherThanFeatures)
		    return RetCode;

		  ErrorInfo = 0;
		  return Match_MissingFeature;
		@end
		}


		""";

	/// The start of the function that turns parsed operands into those of an instruction.
	public const String cConvertToMCInst =
		"""
		@if OptionalOperands
		void @Target@@Parser@::
		convertToMCInst(unsigned Kind, MCInst &Inst, unsigned Opcode,
		                const OperandVector &Operands,
		                const SmallBitVector &OptionalOperandsMask,
		                ArrayRef<unsigned> DefaultsOffset) {
		@else
		void @Target@@Parser@::
		convertToMCInst(unsigned Kind, MCInst &Inst, unsigned Opcode,
		                const OperandVector &Operands) {
		@end
		  assert(Kind < CVT_NUM_SIGNATURES && "Invalid signature!");
		  const uint8_t *Converter = ConversionTable[Kind];
		  Inst.setOpcode(Opcode);
		  for (const uint8_t *p = Converter; *p; p += 2) {
		@if OptionalOperands
		    unsigned OpIdx = *(p + 1) - DefaultsOffset[*(p + 1)];
		@else
		    unsigned OpIdx = *(p + 1);
		@end
		    switch (*p) {
		    default: llvm_unreachable("invalid conversion entry!");
		    case CVT_Reg:
		      static_cast<@Operand@ &>(*Operands[OpIdx]).addRegOperands(Inst, 1);
		      break;
		    case CVT_Tied: {
		      assert(*(p + 1) < (size_t)(std::end(TiedAsmOperandTable) -
		                              std::begin(TiedAsmOperandTable)) &&
		             "Tied operand not found");
		      unsigned TiedResOpnd = TiedAsmOperandTable[*(p + 1)][0];
		      if (TiedResOpnd != (uint8_t)-1)
		        Inst.addOperand(Inst.getOperand(TiedResOpnd));
		      break;
		    }

		""";

	/// The start of the function that gives the constraints of operands for inline assembly.
	public const String cConvertToMap =
		"""
		void @Target@@Parser@::
		convertToMapAndConstraints(unsigned Kind,
		                           const OperandVector &Operands) {
		  assert(Kind < CVT_NUM_SIGNATURES && "Invalid signature!");
		  unsigned NumMCOperands = 0;
		  const uint8_t *Converter = ConversionTable[Kind];
		  for (const uint8_t *p = Converter; *p; p += 2) {
		    switch (*p) {
		    default: llvm_unreachable("invalid conversion entry!");
		    case CVT_Reg:
		      Operands[*(p + 1)]->setMCOperandNum(NumMCOperands);
		      Operands[*(p + 1)]->setConstraint("r");
		      ++NumMCOperands;
		      break;
		    case CVT_Tied:
		      ++NumMCOperands;
		      break;

		""";

	/// The rows of the table of operands with their own parsers.
	public const String cOperandMatchEntry =
		"""
		namespace {
		  struct OperandMatchEntry {
		    @MnemonicType@ Mnemonic;
		    @MaskType@ OperandMask;
		    @ClassType@ Class;
		    @FeaturesType@ RequiredFeaturesIdx;

		    StringRef getMnemonic() const {
		      return StringRef(MnemonicTable + Mnemonic + 1,
		                       MnemonicTable[Mnemonic]);
		    }
		  };

		  // Predicate for searching for an opcode.
		  struct LessOpcodeOperand {
		    bool operator()(const OperandMatchEntry &LHS, StringRef RHS) {
		      return LHS.getMnemonic()  < RHS;
		    }
		    bool operator()(StringRef LHS, const OperandMatchEntry &RHS) {
		      return LHS < RHS.getMnemonic();
		    }
		    bool operator()(const OperandMatchEntry &LHS, const OperandMatchEntry &RHS) {
		      return LHS.getMnemonic() < RHS.getMnemonic();
		    }
		  };
		} // end anonymous namespace


		""";

	/// The function that looks for the parser of an operand.
	public const String cMatchOperandParser =
		"""
		ParseStatus @Target@@Parser@::
		MatchOperandParserImpl(OperandVector &Operands,
		                       StringRef Mnemonic,
		                       bool ParseForAllFeatures) {
		  // Get the current feature set.
		  const FeatureBitset &AvailableFeatures = getAvailableFeatures();

		  // Get the next operand index.
		  unsigned NextOpNum = Operands.size()@SkippedMnemonic@;
		  // Search the table.
		@if MnemonicFirst
		  auto MnemonicRange =
		    std::equal_range(std::begin(OperandMatchTable), std::end(OperandMatchTable),
		                     Mnemonic, LessOpcodeOperand());

		@else
		  auto MnemonicRange = std::pair(std::begin(OperandMatchTable), std::end(OperandMatchTable));
		  if (!Mnemonic.empty())
		    MnemonicRange =
		      std::equal_range(std::begin(OperandMatchTable), std::end(OperandMatchTable),
		                       Mnemonic, LessOpcodeOperand());

		@end
		  if (MnemonicRange.first == MnemonicRange.second)
		    return ParseStatus::NoMatch;

		  for (const OperandMatchEntry *it = MnemonicRange.first,
		       *ie = MnemonicRange.second; it != ie; ++it) {
		    // equal_range guarantees that instruction mnemonic matches.
		    assert(Mnemonic == it->getMnemonic());

		    // check if the available features match
		    const FeatureBitset &RequiredFeatures = FeatureBitsets[it->RequiredFeaturesIdx];
		    if (!ParseForAllFeatures && (AvailableFeatures & RequiredFeatures) != RequiredFeatures)
		      continue;

		    // check if the operand in question has a custom parser.
		    if (!(it->OperandMask & (1 << NextOpNum)))
		      continue;

		    // call custom parse method to handle the operand
		    ParseStatus Result = @OperandParser@(Operands, it->Class);
		    if (!Result.isNoMatch())
		      return Result;
		  }

		  // Okay, we had no match.
		  return ParseStatus::NoMatch;
		}


		""";

	/// The function that checks that operands which stand for one register are the same.
	public const String cCheckTiedOperands =
		"""
		static bool checkAsmTiedOperandConstraints(const @Target@@Parser@&AsmParser,
		                               unsigned Kind, const OperandVector &Operands,
		@if OptionalOperands
		                               ArrayRef<unsigned> DefaultsOffset,
		@end
		                               uint64_t &ErrorInfo) {
		  assert(Kind < CVT_NUM_SIGNATURES && "Invalid signature!");
		  const uint8_t *Converter = ConversionTable[Kind];
		  for (const uint8_t *p = Converter; *p; p += 2) {
		    switch (*p) {
		    case CVT_Tied: {
		      unsigned OpIdx = *(p + 1);
		      assert(OpIdx < (size_t)(std::end(TiedAsmOperandTable) -
		                              std::begin(TiedAsmOperandTable)) &&
		             "Tied operand not found");
		      unsigned OpndNum1 = TiedAsmOperandTable[OpIdx][1];
		      unsigned OpndNum2 = TiedAsmOperandTable[OpIdx][2];
		@if OptionalOperands
		      OpndNum1 = OpndNum1 - DefaultsOffset[OpndNum1];
		      OpndNum2 = OpndNum2 - DefaultsOffset[OpndNum2];
		@end
		      if (OpndNum1 != OpndNum2) {
		        auto &SrcOp1 = Operands[OpndNum1];
		        auto &SrcOp2 = Operands[OpndNum2];
		        if (!AsmParser.areEqualRegs(*SrcOp1, *SrcOp2)) {
		          ErrorInfo = OpndNum2;
		          return false;
		        }
		      }
		      break;
		    }
		    default:
		      break;
		    }
		  }
		  return true;
		}


		""";

	/// The function that proposes mnemonics.
	public const String cSpellCheck =
		"""
		static std::string @Target@MnemonicSpellCheck(StringRef S, const FeatureBitset &FBS, unsigned VariantID) {
		@ifnot Variants
		  return "";}
		@else
		  const unsigned MaxEditDist = 2;
		  std::vector<StringRef> Candidates;
		  StringRef Prev = "";

		  // Find the appropriate table for this asm variant.
		  const MatchEntry *Start, *End;
		  switch (VariantID) {
		  default: llvm_unreachable("invalid variant!");
		@VariantCases@
		  }

		  for (auto I = Start; I < End; I++) {
		    // Ignore unsupported instructions.
		    const FeatureBitset &RequiredFeatures = FeatureBitsets[I->RequiredFeaturesIdx];
		    if ((FBS & RequiredFeatures) != RequiredFeatures)
		      continue;

		    StringRef T = I->getMnemonic();
		    // Avoid recomputing the edit distance for the same string.
		    if (T == Prev)
		      continue;

		    Prev = T;
		    unsigned Dist = S.edit_distance(T, false, MaxEditDist);
		    if (Dist <= MaxEditDist)
		      Candidates.push_back(T);
		  }

		  if (Candidates.empty())
		    return "";

		  std::string Res = ", did you mean: ";
		  unsigned i = 0;
		  for (; i < Candidates.size() - 1; i++)
		    Res += Candidates[i].str() + ", ";
		  return Res + Candidates[i].str() + "?";
		}
		@end


		""";

	/// The function that tells whether a mnemonic exists.
	public const String cCheckMnemonic =
		"""
		static bool @Target@CheckMnemonic(StringRef Mnemonic,
		                                const FeatureBitset &AvailableFeatures,
		                                unsigned VariantID) {
		@ifnot Variants
		  return false;
		@else
		@if Aliases
		  // Process all MnemonicAliases to remap the mnemonic.
		  applyMnemonicAliases(Mnemonic, AvailableFeatures, VariantID);

		@end
		  // Find the appropriate table for this asm variant.
		  const MatchEntry *Start, *End;
		  switch (VariantID) {
		  default: llvm_unreachable("invalid variant!");
		@VariantCases@
		  }

		  // Search the table.
		@if MnemonicFirst
		  auto MnemonicRange = std::equal_range(Start, End, Mnemonic, LessOpcode());

		@else
		  auto MnemonicRange = std::pair(Start, End);
		  unsigned SIndex = Mnemonic.empty() ? 0 : 1;
		  if (!Mnemonic.empty())
		    MnemonicRange = std::equal_range(Start, End, Mnemonic.lower(), LessOpcode());

		@end
		  if (MnemonicRange.first == MnemonicRange.second)
		    return false;

		  for (const MatchEntry *it = MnemonicRange.first, *ie = MnemonicRange.second;
		       it != ie; ++it) {
		    const FeatureBitset &RequiredFeatures =
		      FeatureBitsets[it->RequiredFeaturesIdx];
		    if ((AvailableFeatures & RequiredFeatures) == RequiredFeatures)
		      return true;
		  }
		  return false;
		@end
		}


		""";
}
