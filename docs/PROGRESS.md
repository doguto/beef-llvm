# 進捗

## 現在地

M4 の途中。DominatorTree と LoopInfo は済み、Verifier が残っている

## 記録

- ツールチェーン構築、ワークスペース、テスト実行の土台。移植済みは `MathExtras` の一部のみ。
- M1: APInt と APFloat。`blfuzz` が生成した演算を本家 `opt -passes=instsimplify` で畳み込み、結果が一致することを
  `tests/fuzz-*.sh` で確認。未対応: `ppc_fp128` の演算、16進浮動小数リテラル(`0x1.8p3`)、IR に無い8bit以下の形式、例外フラグ。
- M2: IR のクラス群、DataLayout、IRBuilder、AsmWriter。API で組んだモジュール(`blfuzz irsample`)の出力が本家 `opt -S -passes=verify` の
  出力と一致することを `tests/ir-api.sh` で確認。DataLayout の名前付きアドレス空間とターゲット拡張型のサイズは未対応。
- M3: .ll の Lexer / Parser / AsmWriter、intrinsic の表(`lib/data/intrinsics.txt`、`scripts/gen/intrinsics.py` で生成)、AutoUpgrade。
  本家テスト約7,500ファイルを `bllc -emit-llvm` に通し、本家の出力と比べる(`tests/ir-text.sh`)。一致しないファイルは
  `tests/ir-text/*.txt` に全て載せてあり、リストと結果がずれるとテストが落ちる。更新は `scripts/compare-ir.py --update <リスト>`。
  - 未対応(エラーで止まる): モジュールサマリ(`^0 = ...`)、x86 / AArch64 / NVVM など各ターゲットの旧 intrinsic の更新、`nvvm.annotations` の更新。
  - `diff` の多くは、デバッグ情報が壊れたモジュール。本家は Verifier の結果を見て取り除く。M4 で対応する。
  - データレイアウトの更新(`AutoUpgrade.UpgradeDataLayout`)は本家と同じく .ll では行わない。Bitcode の読み込みで使う。
- M4(途中): DominatorTree、PostDominatorTree、LoopInfo、AnalysisManager、パイプライン構文(`bllc -passes=...`)。
  `print<domtree>` などの出力を本家と比べる(`tests/analyses.sh`)。支配木の差分更新は未移植で、辺が変わったら作り直す。
