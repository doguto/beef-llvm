# 進捗

## 現在地

M5(x86-64 アセンブリ出力、素朴な命令選択、線形走査レジスタ割り当て、SysV ABI)の始め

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
  - データレイアウトの更新(`AutoUpgrade.UpgradeDataLayout`)は本家と同じく .ll では行わない。Bitcode の読み込みで使う。
- M4: DominatorTree、PostDominatorTree、LoopInfo、AnalysisManager、パイプライン構文(`bllc -passes=...`)。
  `print<domtree>` などの出力を本家と比べる(`tests/analyses.sh`)。支配木の差分更新は未移植で、辺が変わったら作り直す。
  Verifier は `lib/src/IR/Verifier*.bf`。本家 `test/Verifier` の418入力のうち416で、受理・拒否と違反メッセージの列が `opt -passes=verify` と一致する
  (`tests/verifier.sh`)。残り2件は旧 intrinsic の更新が未対応。`bllc` は読み込み後とパス実行後に検証し、`-disable-verify` で省ける。
  - メッセージに続く値の表示は本家より簡素。メタデータのノードは表示しない。
  - 本家の verifyCompileUnits(`llvm.dbg.cu` への登録漏れ)は、`opt` と同じく行わない。
- M6: MC 層(`lib/src/MC`、`lib/src/Target/X86/MCTargetDesc`)。命令・レジスタの表は `scripts/gen/x86.py` が本家の .td から生成する。
  21,390命令について乱数で作った約128万件を、本家 `llvm-mc` の逆アセンブルとアセンブルの両方向で照合(`tests/x86-encode.sh`)。
  本家の逆アセンブラ側の制限などで照合できないものは、理由つきで `tests/x86-encode.exceptions` に載せてある。
  オブジェクト出力は402本が `llvm-mc -filetype=obj` とバイト単位で一致(`tests/elf-object.sh`)。
  - 未対応: 16/32ビットモード、Intel 構文、DWARF の行番号表、Mach-O / COFF、`.reloc`、`.symver`、サブセクション。
