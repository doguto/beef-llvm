# 進捗

## 現在地

M2 完了。次: M3(.ll の Lexer / Parser / AsmWriter)

## 記録

- ツールチェーン構築、ワークスペース、テスト実行の土台。移植済みは `MathExtras` の一部のみ。
- M1: APInt と APFloat。`blfuzz` が生成した演算を本家 `opt -passes=instsimplify` で畳み込み、結果が一致することを
  `tests/fuzz-*.sh` で確認。未対応: `ppc_fp128` の演算、16進浮動小数リテラル(`0x1.8p3`)、IR に無い8bit以下の形式、例外フラグ。
- M2: IR のクラス群、DataLayout、IRBuilder、AsmWriter。API で組んだモジュール(`blfuzz irsample`)の出力が本家 `opt -S -passes=verify` の
  出力と一致することを `tests/ir-api.sh` で確認。DataLayout の名前付きアドレス空間とターゲット拡張型のサイズは未対応。
