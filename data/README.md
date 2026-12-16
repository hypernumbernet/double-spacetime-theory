# data/（単一情報源）

観測入力と参照値の編集はここだけ。手で Lean / TeX / Python に転記しない。

| ファイル | 内容 |
| --- | --- |
| `codata2018.toml` | CODATA 2018 入力（`G` を含む）。導出量は置かない |
| `nist/*.toml` | NIST / 文献のイオン化・電子親和力 |
| `ionization.toml` | DST 結果行と NIST id の対応（残差は生成時に計算） |
| `hylleraas.toml` | Hylleraas 変分係数の証憑 |

## 元素カバレッジ計画

| 範囲 | 状態 | メモ |
| --- | --- | --- |
| H–F | 既存 | `nist/{h…f}.toml` + ionization 行 |
| Ne | Phase 2 で追加 | `nist/ne.toml`（`Ne_I1`, `Ne_I10`）。EA は非束縛のため行なし |
| Na–Al | 拡張予定 | Lean / 論文は先行。NIST 行を `nist/{na,mg,al}.toml` に追加し ionization を揃える |
| Si–P | 拡張予定 | 同上（`dst-014`, `dst-015`） |

Python は `calc.constants` 経由でこのディレクトリを読む（方針 A）。  
Lean / TeX は `python3 scripts/emit_data.py` で再生成する。
