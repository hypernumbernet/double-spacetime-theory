# scripts/

データ単一情報源（`data/`）からの生成と、移行用ワンショット編集。

## `emit_data.py`（必須・常用）

`data/codata2018.toml`・`data/nist/*.toml`・`data/ionization.toml`・`data/hylleraas.toml` を読み、次を生成する。

* Lean: `DoubleSpacetimeTheory/ElectronShell/Codata.lean`、`Nist.lean`、`HylleraasCoeffs.lean`
* TeX: `papers/atoms/common/constants.tex`、`ionization/*.tex`、`ionization-summary.tex`

```bash
python3 scripts/emit_data.py          # 再生成して書き込み
python3 scripts/emit_data.py --check  # 生成物が古いと非ゼロ終了
```

生成物はコミット対象。手で直さない。

### Python への供給方針（Phase 2 決定）

**方針 A:** Python（`calc/constants.py`）は `data/*.toml` を**直接**読む。  
`emit_data.py` は Lean / TeX のみを出力し、`calc/constants.py` は生成しない。  
`--check` の対象も Lean / TeX / Hylleraas 生成物に限る。

将来 Lean の `Codata.lean` / `Nist.lean` をカテゴリ B に移しても、**TeX 生成と Python の `data/` 読みは維持**する。

## `hylleraas_coeffs.py`（係数生成）

`data/hylleraas.toml` から Lean の Hylleraas 係数モジュールを描画する。  
通常は `emit_data.py` 経由で呼ばれる。単体実行も可能。

## `apply_foundation.py`（移行用ワンショット）

元素論文・Lean を共有 CODATA / NIST 参照へ付け替えるための一回限りの編集スクリプト。  
置換先が既にあればスキップするため再実行は安全だが、**基盤移行が完了したあとは再実行不要**。  
新規の日常作業では使わない。将来は `scripts/archive/` へ移す候補。
