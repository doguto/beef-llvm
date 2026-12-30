# 進捗

## 現在地

M1 完了。次: M2(IR)

## 記録

- ツールチェーン構築、ワークスペース、テスト実行の土台。移植済みは `MathExtras` の一部のみ。
- M1: APInt と APFloat。`blfuzz` が生成した演算を本家 `opt -passes=instsimplify` で畳み込み、結果が一致することを
  `tests/fuzz-*.sh` で確認。未対応: `ppc_fp128` の演算、16進浮動小数リテラル(`0x1.8p3`)、IR に無い8bit以下の形式、例外フラグ。
