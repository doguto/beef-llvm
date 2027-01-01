#!/bin/bash
# Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
# under the Apache License v2.0 with LLVM Exceptions.
# See LICENSE for license information.
# SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
# Installs the pinned toolchain into .toolchain/ : LLVM 22.1.8 (test oracle and
# Beef's own backend), the Beef compiler, and the LLVM sources being ported.
set -euo pipefail
ROOT=$(cd "$(dirname "$0")/.." && pwd); T=${BEEF_LLVM_TOOLCHAIN:-$ROOT/.toolchain}
LLVM_VER=22.1.8
BEEF_REV=210b356f38240d53212b4796c95cc2048b98c9ff
MAMBA=micromamba-2.10.0-1.tar.bz2
mkdir -p "$T"; cd "$T"

fetch_llvm() {
  [ -x llvm/bin/llc ] && return
  mkdir -p mm
  curl -fsSL --retry 3 "https://conda.anaconda.org/conda-forge/linux-64/$MAMBA" | tar xj -C mm bin/micromamba
  MAMBA_ROOT_PREFIX=$T/mroot mm/bin/micromamba create -y -q -p "$T/llvm" \
    --override-channels -c conda-forge "llvmdev=$LLVM_VER"
}
fetch_ref() {
  [ -d llvm-project/llvm/test/MC/ELF ] && [ -d llvm-project/llvm/test/Analysis/LazyCallGraph ] && return
  if [ ! -d llvm-project/llvm/lib ]; then
    rm -rf llvm-project
    git clone -q --depth 1 --filter=blob:none --no-checkout -b "llvmorg-$LLVM_VER" \
      https://github.com/llvm/llvm-project llvm-project
  fi
  git -C llvm-project sparse-checkout set --no-cone /llvm/lib /llvm/include /llvm/docs/LangRef.rst \
    /llvm/test/Assembler /llvm/test/Verifier /llvm/test/CodeGen/{X86,MIR,WinEH} /llvm/test/MC/{AsmParser,COFF,ELF,X86} /llvm/test/DebugInfo /llvm/test/TableGen /llvm/utils/TableGen \
    "/llvm/tools/*/*.td" "/llvm/unittests/Option/*.td" "/llvm/examples/*/*.td" /llvm/test/Transforms/{Mem2Reg,SROA,InstCombine,SimplifyCFG,GVN,DCE,LICM,SCCP,InstSimplify,ADCE,BDCE,EarlyCSE,Reassociate} \
    /llvm/test/Transforms/{LoopSimplify,LCSSA,LoopDeletion,LoopRotate,LoopUnroll,LoopIdiom,LoopVectorize,IndVarSimplify,JumpThreading,StructurizeCFG} \
    /llvm/test/Transforms/{EntryExitInstrumenter,ExpandIRInsts,SelectOptimize,DeadStoreElimination,MemCpyOpt,PhaseOrdering,Util,BreakCriticalEdges,UnifyLoopExits,CodeGenPrepare,ConstantHoisting,MergeICmps,ExpandMemCmp,LoopStrengthReduce,LowerConstantIntrinsics,InterleavedAccess,PreISelIntrinsicLowering,PartiallyInlineLibCalls,SafeStack,CanonicalizeFreezeInLoops,AtomicExpand/X86,ScalarizeMaskedMemIntrin/X86} \
    /llvm/test/tools/llvm-profdata /llvm/test/Transforms/{SampleProfile,PGOProfile,AddDiscriminators,AggressiveInstCombine,AlignmentFromAssumptions,ArgumentPromotion,CallSiteSplitting,CalledValuePropagation,ConstantMerge,ConstraintElimination,CorrelatedValuePropagation,DeadArgElim,DivRemPairs,EliminateAvailableExternally,Float2Int,ForcedFunctionAttrs,FunctionAttrs,FunctionSpecialization,GlobalDCE,GlobalOpt,InferAlignment,InferFunctionAttrs,Inline,Internalize,LoopDistribute,LoopInstSimplify,LoopLoadElim,LoopSimplifyCFG,LoopVersioning,LowerExpectIntrinsic,MergedLoadStoreMotion,MoveAutoInit,SimpleLoopUnswitch,Sink,SpeculativeExecution,SLPVectorizer,LoadStoreVectorizer,StripDeadPrototypes,StripSymbols,TailCallElim,VectorCombine} \
    /llvm/test/Analysis/{CallGraph,LazyCallGraph,LazyValueAnalysis,LoopAccessAnalysis} /llvm/test/Analysis/CostModel/X86 \
    /llvm/test/Analysis/{BasicAA,TypeBasedAliasAnalysis,ScopedNoAliasAA,MemorySSA,AliasSet,MemoryDependenceAnalysis,ScalarEvolution} \
    /llvm/test/Analysis/{Dominators,PostDominators,LoopInfo,ValueTracking,GlobalsModRef,Lint}
  git -C llvm-project checkout -q
}
fetch_beef() {
  [ -d beef/.git ] && return
  git init -q beef
  git -C beef fetch -q --depth 1 https://github.com/beefytech/beef "$BEEF_REV"
  git -C beef checkout -q FETCH_HEAD
  (cd beef/BeefySysLib/third_party/libffi && ./configure --disable-docs && make -j2) >ffi.log 2>&1
}
pids=(); for f in fetch_llvm fetch_ref fetch_beef; do $f & pids+=($!); done
for p in "${pids[@]}"; do wait "$p"; done

D=$T/beef/IDE/dist
if [ ! -x "$D/BeefBuild_boot" ]; then
  export PATH=$T/llvm/bin:$PATH LD_LIBRARY_PATH=$T/llvm/lib LIBRARY_PATH=$T/llvm/lib
  # Beef's CMake files look up libffi relative to the current directory.
  mkdir -p beef/jbuild
  (cd beef/jbuild && CC=/usr/bin/clang CXX=/usr/bin/clang++ cmake -GNinja -DLLVM_DIR="$T/llvm/lib/cmake/llvm" \
    -DCMAKE_PREFIX_PATH="$T/llvm" -DCMAKE_BUILD_TYPE=RelWithDebInfo ..) >cmake.log
  ninja -C beef/jbuild >ninja.log || { tail -40 ninja.log; exit 1; }
  B=$T/beef/jbuild/Release/bin; cd "$D"
  for l in BeefRT BeefySysLib IDEHelper; do
    ln -sf "$B/lib$l.a" .; ln -sf "$B/lib$l.a" ../../BeefLibs/Beefy2D/dist/
  done
  ln -sf "$(find "$T/beef/jbuild" -name libhunspell.so | head -1)" libhunspell.so
  "$B/BeefBoot" --out=BeefBuild_boot --src=../src --src=../../BeefBuild/src --src=../../BeefLibs/corlib/src \
    --src=../../BeefLibs/Beefy2D/src --define=CLI --startup=BeefBuild.Program \
    --linkparams="./libBeefRT.a ./libIDEHelper.a ./libBeefySysLib.a ./libhunspell.so $(<IDEHelper_libs.txt) -L$T/llvm/lib -Wl,-rpath,$T/llvm/lib -ldl -lpthread -Wl,-rpath -Wl,\$ORIGIN" >"$T/boot.log"
fi
echo "toolchain ready: $T"
