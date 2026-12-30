# 計画

最終目標は LLVM 22.1.8 の `llvm/` 全体(`llvm/lib` と `llvm/include` で約391万行)。
clang / lld / MLIR は対象外。x86-64 の縦切りを先に通し、動く状態を保ったまま広げる。

各マイルストーンは完了条件のコマンドが `scripts/test.sh` に入った時点で完了とする。
照合先(オラクル)は `.toolchain/llvm/bin` の本家バイナリ。

## 縦切り: x86-64

| # | 内容 | 完了条件 |
|---|---|---|
| M1 | Support: APInt, APFloat, BumpPtrAllocator, StringMap, raw_ostream 相当 | 乱数入力で本家の定数畳み込みと一致 |
| M2 | IR: Type, Value, Use, Constant, Instruction, Function, Module, DataLayout | API で組んだ Module を出力し `llvm-as` が受理 |
| M3 | .ll の Lexer / Parser / AsmWriter | `test/Assembler` の対象ファイルで、出力が `llvm-as \| llvm-dis` と一致 |
| M4 | Verifier, DominatorTree, LoopInfo | `test/Verifier` の対象ファイルで合否が `opt -passes=verify` と一致 |
| M5 | x86-64 アセンブリ出力: 素朴な命令選択、線形走査レジスタ割り付け、SysV ABI | 実行結果が `llc` 版と一致 |
| M6 | MC: x86-64 エンコーダ、ELF 書き出し | `.o` をリンクして実行、`llvm-mc` とバイト列が一致 |
| M7 | PassManager, Mem2Reg, SROA, SimplifyCFG, DCE, SCCP, InstCombine, GVN, LICM | 最適化前後で実行結果が一致、`test/Transforms` の対象ファイルが通過 |

## 拡張

| # | 内容 |
|---|---|
| E1 | Bitcode の読み書き |
| E2 | TableGen と .td からの x86 記述生成、SelectionDAG、GreedyRA |
| E3 | 残りの Analysis / Transforms(Vectorize, IPO を含む) |
| E4 | DWARF, Object, ProfileData, ORC JIT |
| E5 | AArch64、続いて残りのターゲット |

オラクルに同梱されていない本家ツール(`FileCheck`, `llvm-mc` など)は、必要になった時点で
パッケージの有無を確かめ、無ければ Beef 側で実装する。
