# Lean 4 & Python ハイブリッド構成 移行計画書

本ドキュメントは、`double-spacetime-theory` リポジトリにおいて、トークン消費の最適化と理論探索の高速化を実現するための **「Lean 4 × Python ハイブリッド構成」** への移行計画および実行チェックリストです。

## 1. 目的と基本方針

1. **AIの「経験的な成長の場（実験室）」の提供**

   * 検証ツールを「ミスを取り締まる監視装置」としてだけでなく、AIが複雑な計算を外部化して負荷を下げ、物理的な手応えを得ながら試行錯誤できる実験室として位置づける。

   * 試行錯誤のコードをリポジトリに残すことで、セッションをまたいだ経験の蓄積を可能にする。

2. **トークン効率と保守性の劇的な改善**

   * 微分解析・級数展開・数値比較・元素別検証など、Lean 4での形式化コストが極端に高い領域をPython（SymPy / NumPy / pytest）へ移管する。

   * Lean 4は「変更頻度が低く、純粋な代数構造が支配的な不動のコア」に絞り込む。

3. **将来のRustシミュレータ統合への布石**

   * 別リポジトリ（`double-spacetime-simulator`）との将来的な統合を見据え、**観測入力**は `data/` を SSOT として共有し、**理論フィクスチャ**（論文／Lean が明示する少数の基準スカラー）は観測 TOML と混ぜず別レーンで渡す。詳細は Phase 5。

4. **成功指標（Before / After で測る）**

   * `lake build` の壁時計時間と Lean ソース LOC（特に `ElectronShell/`）。

   * AIセッションあたりの手戻り回数（式の推測ミス・再形式化の回数）。

   * `pytest verify/` のカバレッジ（下表の論文領域のうち、MVP＋拡張の消化率）。

## 2. ハイブリッド構成の役割分担

| レイヤー | 担当ツール | 対象領域・役割 | 同期の厳密さ |
| ----- | ----- | ----- | ----- |
| **不動の代数コア** | **Lean 4** (`DoubleSpacetimeTheory/`) | $\mathrm{Cl}(3,1)$ 双四元数代数、双対写像、符号付き時間因子 $\Omega = \cos\beta$ の基本恒等式、双曲構成則からの 1PN 導出、離散格子・席数・不変量など **形式証明として残す価値がある命題** | 必須（`lake build`） |
| **共有計算道具箱** | **Python** (`calc/`) | $\Omega = \cos\beta$、双曲構成則 $\sinh^2(\beta/\sqrt{2})=U$、電荷変調因子 $\kappa(\beta)$、放出法則 $a^i=-\Omega^3 c^2\partial_i\Omega$、$\mathrm{Cl}(3,1)$ 演算など再利用可能な関数群 | 必須（`verify/` からインポートしてテスト。Lean コア式とのクロスチェックあり） |
| **論文の裏付け検証** | **Python** (`verify/`) | ポストニュートン近似の数値確認、極限挙動、負時間領域（$\Omega < 0$）での符号反転、元素別数値比較、銀河・宇宙論・量子セクターの記号・数値検算 | 必須（`pytest` でCI） |
| **自由な実験場** | **Python** (`lab/`) | ワープ航法の試算、数論的テンソル幾何学の探索、新仮説のプロトタイピング | 任意（CI対象外）。論文に載せたら `verify/` へ昇格必須 |
| **単一情報源** | **Data / Scripts** (`data/`, `scripts/`) | CODATA・NIST・イオン化・Hylleraas 等の**観測／台帳入力**。TeX / Lean（残存分）/ Python への供給。将来 Rust も同じ観測 `data/` を読む。理論基準値の生成物はここに手で混ぜない（Phase 5） | 必須（`emit_data.py --check`） |

### 2.1 構成則・コア式（表記の正本）

計画・実装・テストで用いる正本は論文・Lean・README と同一とする。

* 双曲構成則: $\displaystyle\sinh^2\!\bigl(\beta/\sqrt{2}\bigr)=U$（**$\beta/2$ ではない**。$1/\sqrt{2}$ は弱場 1PN で $\gamma=1,\ \beta_{\mathrm{PPN}}=1$ を出すための固定スケール）。
* 符号付き時間因子: $\Omega=\cos\beta$（絶対値を取らない）。
* 普遍的放出法則: $a^i=-\Omega^3 c^2\partial_i\Omega$。
* 電荷変調因子: $\displaystyle\kappa(\beta)=\frac{\cos^2\beta\,\sin(2\beta)}{\sqrt{2}\,\sinh(\sqrt{2}\,\beta)}$。

### 2.2 新命題の置き場所（意思決定木）

理論を更新・追加するとき、次の順で置き場所を決める。

1. **純粋な代数恒等式・不変量・構成則からの構造的帰結** → Lean コア（必須）＋必要なら `verify/` に数値の健全性テスト。
2. **解析近似・数値表・元素別照合・変更頻度の高い応用検算** → `calc/` ＋ `verify/`（Lean には置かない／既存は移管後に凍結削除）。
3. **まだ論文に載せない探索** → `lab/` のみ。論文・README に採用したら必ず `verify/` へ昇格。
4. **観測入力（$G,\ \alpha,\ a_0,\ L_U$、NIST 行など）** → `data/` のみ編集。生成物は手で直さない。

## 3. 目標ディレクトリ構成

```
double-spacetime-theory/
├── DoubleSpacetimeTheory.lean      # [Lean 4] カテゴリ A ルート（デフォルト lake build）
├── DoubleSpacetimeTheoryFull.lean  # [Lean 4] A を import し、カテゴリ B だけを追加する保持ルート
├── DoubleSpacetimeTheory/          # [Lean 4] モジュール本体（B ファイルは当面残置）
├── calc/                    # [Python] DST共有計算コア（道具箱）
│   ├── __init__.py
│   ├── algebra.py           # Cl(3,1) 演算・双対写像
│   ├── core.py              # Ω=cosβ, sinh²(β/√2)=U, κ(β), 放出法則
│   └── constants.py         # data/ 読み込み、または emit_data 生成
├── verify/                  # [Python] 論文の記号・数値検証スイート (pytest)
│   ├── test_core_crosscheck.py  # Lean 正本式とのドリフト防止
│   ├── test_gravity.py          # 1PN、ねじれ星、負時間反転
│   ├── test_electron.py         # 電荷チャンネル、球面溝
│   ├── test_atoms.py            # 元素別数値（段階的に拡張）
│   ├── test_galactic.py         # （拡張）回転曲線・RAR 等
│   ├── test_cosmology.py        # （拡張）宇宙論的斥力
│   └── test_quantum.py          # （拡張）量子セクターの健全性
├── lab/                     # [Python] サンドボックス（CI対象外）
│   └── README.md            # 命名・昇格ルール・成果物の扱い
├── data/                    # [SSOT] 定数・参照値・基準データ（TOML/JSON）
├── scripts/                 # emit_data.py, hylleraas_coeffs.py 等
├── papers/                  # [LaTeX] 英語論文
├── pyproject.toml           # 依存・pytest・パッケージ設定
├── .github/workflows/       # Lean / pytest / emit_data を分離または並列
└── README.md                # 執筆・運用ルール（ハイブリッド同期）
```

### 3.1 Python パッケージ方針（Phase 1 で固定）

* Python **3.11+**（標準庫 `tomllib` を前提）。
* `pyproject.toml` でプロジェクトをパッケージ化し、`pip install -e .`（または同等）で `import calc` 可能にする。`PYTHONPATH` ハックに依存しない。
* 依存は当面 **`sympy`, `numpy`, `pytest`** を必須とする。`scipy` は具体的用途（特殊関数・積分など）が決まるまで入れない。
* 数値比較の既定許容は `verify/` で統一する（相対誤差・絶対誤差のヘルパを1箇所に定義。NIST/CODATA 照合は相対、記号極限の係数一致は厳密または極小絶対誤差）。

## 4. 論文・Lean ↔ `verify/` カバレッジ表

Lean を削る前に、対応する `verify/` が存在するかをこの表で管理する。**MVP** を先に完了させ、拡張は Phase 2 以降で順次埋める。

| 領域 | 論文（代表） | Lean（代表） | `verify/` 目標 | 優先度 |
| --- | --- | --- | --- | --- |
| 基礎重力・1PN・ねじれ星 | `double-spacetime-theory.tex` | `Gravity/Constitutive`, `Light`, `TorsionStar`, …（**A**） | `test_gravity.py`（実装済） | **MVP** |
| 電子殻・電荷チャンネル | `dst-electron-shell.tex` | `ForceAndGroove`, `GrooveExclusion`, …（**A**） | `test_electron.py`（実装済） | **MVP** |
| 元素別（H–Ne） | `papers/atoms/dst-00{1–10}*.tex` | `ElectronShell/{Hydrogen…Neon}*`（**B・Full のみ**） | `test_atoms.py`（H–Ne 実装済） | **MVP** |
| 元素別（Na–P および Lean 先行分） | `dst-011`…`dst-015` 等 | `Sodium`…`Phosphorus` 等（**B・Full のみ・ゲート前**） | `test_atoms.py`（H–P） | 拡張 |
| 銀河回転 | `dst-galactic-rotation.tex` | `Gravity/Galactic*`（**A**・verify 待ち） | `test_galactic.py` | 拡張 |
| 宇宙論的斥力 | `dst-cosmological-repulsion.tex` | `Gravity/Cosmological*`（**A**・verify 待ち） | `test_cosmology.py` | 拡張 |
| 量子重力・ディラック | `dst-quantum-gravity.tex` | `Quantum/*`（**A**・verify 待ち） | `test_quantum.py` | 拡張 |
| 数論的テンソル幾何 | `dst-arithmetic-tensor-geometry.tex` | `Comparison/ArithmeticTensorGeometry`（**A**） | `lab/` → 必要なら verify | 探索 |
| その他草稿論文 | `dst-bec.tex`, `dst-elliptic-curve.tex` 等 | （状況による） | 原則 `lab/` | 探索 |

元素行のイオン化台帳は `test_atoms.py` に残し、主要数値は `test_hydrogen.py` … `test_phosphorus.py` で再計算する。

**ルール:** 表で「MVP／拡張」のセルが空のままカテゴリ B/C として Lean を削除してはならない。

## 5. 段階的移行計画・チェックリスト

### Phase 1: Python計算環境の基盤整備

- [x] `pyproject.toml` を作成する（Python 3.11+、`sympy` / `numpy` / `pytest`、editable インストール、`pytest` の `pythonpath` またはパッケージ設定）。

- [x] `calc/` を作成し、正本コア（$\Omega=\cos\beta$、$\sinh^2(\beta/\sqrt{2})=U$、$\kappa(\beta)$、放出法則）を実装する。

- [x] `verify/test_core_crosscheck.py` を置き、コア式の既知展開・符号領域（$\Omega>0$ / $\Omega<0$）の健全性を最初から通す。

- [x] `verify/` のスキャフォールドと `pytest` のローカル実行を確認する。

- [x] `lab/` と `lab/README.md` を作成する（CI外・試行錯誤歓迎・**論文採用時は verify 昇格必須**・大きい成果物や秘密情報をコミットしない）。

- [x] `.gitignore` に `__pycache__/`、`.pytest_cache/`、`.venv/`、`*.egg-info/` 等を追加する（既存の `__pycache__/` 方針と統合）。

### Phase 2: `data/` パイプラインと検証スイートの接続

- [x] **`emit_data` の出力方針を決めて文書化する**（いずれか、または併用）:

  * **採用: A** — Python は `data/*.toml` を直接読む（`calc/constants.py`）。
  * B: `emit_data.py` が `calc/constants.py`（または生成 JSON）も出力し、`--check` 対象に含める（未採用。将来 Lean 生成を廃しても A のまま供給可能）。

  詳細は `scripts/README.md`。Lean の `Codata.lean` / `Nist.lean` を後でカテゴリ B にしても、**TeX 生成と Python 供給は維持**する。

- [x] 既存スクリプトの位置づけを明記する: `hylleraas_coeffs.py`（係数生成）、`apply_foundation.py`（移行用ワンショット。完了後は再実行不要なら archive 方針）。→ `scripts/README.md`。

- [x] NIST / イオン化などの SSOT を、論文・Lean の元素範囲（少なくとも H–Ne、可能なら Na–Al / Si–P）に揃える拡張計画を立て、不足分を `data/` に追加する。

  * H–Ne: `data/nist/ne.toml` と ionization 行を追加済み。計画表は `data/README.md`。
  * Na–Al / Si–P: `data/nist/{na,mg,al,si,p}.toml` と `data/ionization.toml` を追加済み。`verify/test_atoms.py` は H–P。

- [x] MVP 検証を実装する:

  * `test_gravity.py`: 弱場 1PN（$\gamma=1,\ \beta_{\mathrm{PPN}}=1$）、$\Omega<0$ での加速度反転など。
  * `test_electron.py`: 電荷チャンネル・球面溝・$\ell_E$ と $\ell_Q$ の区別。
  * `test_atoms.py`: 水素〜ネオンの数値チェックを自動化。

- [x] README 規則 4（観測入力 vs 理論導出）を `verify/` のコメント／fixture 命名にも反映する。

  * fixture 名: `observational_codata` / `observational_nist` / `theory_ionization_rows`。
  * 観測入力を「導出成功」として assert しない（残差は DST−NIST の帳簿照合）。

### Phase 2.5: Lean ＋ pytest 二重走行ゲート（削除禁止期間）

カテゴリ B の Lean を消す・ルート import から外す **前に**、次をすべて満たす。

- [x] 対象命題について、既存の `lake build` が通った状態を保ったまま、対応する `pytest` も緑である。

  * 記録日: 2026-12-17。
  * `lake build`: **成功**（6896 jobs）。警告のみ（`Quantum/QuantumGravity.lean` の longLine linter）。
  * `pytest verify/`: **43 passed**（`.venv/bin/python -m pytest verify/ -q`）。

- [x] 同じ入力に対する数値・極限係数が、Lean 側の期待（または論文の明示値）と `verify/` で一致する（許容誤差ポリシーに従う）。

  * 詳細は下表「二重走行ゲート記録」。不一致なし（MVP 範囲）。

- [x] 不一致がある間は「移管完了」とみなさず、Lean を残す。

  * 本 Phase では Lean を一切削除・ルート import から外していない。ゲート通過は Phase 3 の分類前提であり、削除許可ではない。

- [x] 二重走行の記録（どのモジュールがゲート通過済みか）を本計画のチェックリストまたは短い STATUS メモで残す。

#### 二重走行ゲート記録（MVP・2026-12-17）

| Lean（正本） | `verify/` | 照合内容 | ゲート |
| --- | --- | --- | --- |
| `Gravity/Constitutive.lean` | `test_core_crosscheck.py`, `test_gravity.py` | $U=\sinh^2(\beta/\sqrt{2})$、$\Omega=\cos\beta$（符号付き）、$\kappa=$ `releaseFactor`、`release_acceleration_signed`、弱場 $\Omega=1-U+U^2/2+O(U^3)$ | **通過** |
| `Gravity/Light.lean`（`omega_channels_1pn`） | `test_gravity.py` | $\Omega^2=1-2U+2U^2+O(U^3)$ ⇒ $\gamma=1$, $\beta_{\mathrm{PPN}}=1$；拒否する共形読み $\beta_{\mathrm{PPN}}=2/3$ との差 | **通過** |
| `Gravity/Channels.lean` | `test_electron.py` | `channelNullRadius` 最外因子 $\approx 0.5458\,\ell$、障壁で $\Omega=0$、溝深さ $k_{\mathrm{pair}}/(4\ell)$、力の符号反転 | **通過** |
| `ElectronShell/ForceAndGroove.lean` | `test_electron.py` | 層収縮比 $\to e^{-\sqrt{2}\pi}$、`channelEqRadius` $<$ `channelNullRadius` | **通過** |
| `ElectronShell/Codata.lean` ＋ `data/codata.toml` | `test_electron.py` | $\ell_Q\approx 1.381\times10^{-36}\,\mathrm{m}$、$\lambda_Q\approx 2.609\times10^{-26}$（相対 0.5%）；$\ell_E$ 上限は観測入力として区別 | **通過** |
| `ElectronShell/Nist.lean` ＋ `data/nist/*.toml` | `test_atoms.py` | H–Ne の I1（および Ne I10）リテラルが SSOT と一致 | **通過** |
| `ElectronShell/{Hydrogen…Neon}*`（イオン化台帳） | `test_atoms.py` | `data/ionization.toml` の DST−NIST 残差帳簿（H I1 $<10^{-3}\,\mathrm{eV}$ 等）。**元素 Lean 本体の削除許可ではない** | **通過（MVP 配線）** |

**未通過（拡張・Phase 3 以降）:** `test_galactic.py` / `test_cosmology.py` / `test_quantum.py` 未実装。対応 Lean（`Gravity/Galactic*`、`Gravity/Cosmological*`、`Quantum/*`）は **A としてデフォルトルート維持**。元素 Na–P は Full ルートのみ。NIST TOML は H–P まで追加済み。

**Phase 3 後:** デフォルトルートは A のみ。B 元素モジュールはファイル残置＋`DoubleSpacetimeTheoryFull`。ファイル削除は保持期間（A＋pytest 連続 3 サイクル緑）と元素本体ゲート完了まで禁止。

### Phase 3: Lean 4 の適用範囲の最適化（棚卸しとスリム化）

- [x] 各 Lean モジュールを次の基準で A/B/C に分類する（「数値に見える＝B」としない）:

  | カテゴリ | 判定 | 例 |
  | --- | --- | --- |
  | **A（維持）** | 代数構造・不変量・構成則からの構造的帰結・形式証明として残す価値がある | `Algebra/*`、構成則→1PN、離散格子の地平線不在、双対写像のノルム保存など |
  | **B（移管後に凍結/削除）** | 元素テーブル照合、埋め込み数値、変更頻度の高い応用検算。**かつ Phase 2.5 ゲート通過済み** | 元素別の長大な数値 witness、NIST 行の埋め込み中心モジュールなど |
  | **C（削除）** | 現行理論で不要（PGA 残滓など）。削除前に参照ゼロと論文非依存を確認 | 実在すれば退避ブランチへ |

  `*PaperVerification*` のように「数値っぽいが級数境界や恒等式の形式証明」であるものは **原則 A**（または A の子集へ分割）とし、安易に B にしない。

  分類結果は下表「Phase 3 分類インベントリ」。記録日: 2026-12-17。

- [x] カバレッジ表（§4）で MVP／当該拡張の `verify/` が埋まっていることを確認する。

  * MVP: `test_gravity.py` / `test_electron.py` / `test_atoms.py` 実装済。`test_atoms.py` は H–P、`pytest verify/` は **59 passed**。
  * 拡張未埋まり: `test_galactic.py` / `test_cosmology.py` / `test_quantum.py`。対応 Lean は **A または B候補（ゲート前）** としてルート維持／Full に残置。Na–P の NIST TOML は追加済み。

- [x] カテゴリ B/C はいきなり `main` から消さず、退避ブランチまたはタグに残し、**保持期間（目安: ゲート通過後も少なくとも数サイクルの CI 緑）** を決めてから削除する。

  * 退避タグ: `lean-phase3-pre-slim-20261217`（スリム前のフルツリー基準点）。
  * 保持ターゲット: `DoubleSpacetimeTheoryFull.lean`（`lake build DoubleSpacetimeTheoryFull`）。`import DoubleSpacetimeTheory` とカテゴリ B のモジュールだけを書く。A の import は再掲しない。B の `.lean` ファイルはディスク上に残す。
  * **保持期間:** デフォルト `lake build`（A）＋ `pytest verify/` が **連続 3 サイクル緑**になるまで B ファイルを削除しない。元素本体（H–Ne）はイオン化台帳ゲートのみ通過のため、**ファイル削除は verify 拡充または明示的な分割まで禁止**（ルートから外すのみ）。
  * C: PGA 残滓モジュールは無し。`Basic.lean`（`hello` のみ・未参照）は C 候補（削除は保持期間後で可）。

- [x] `DoubleSpacetimeTheory.lean` の import を A のみに絞り、`lake build` 時間と LOC を計測して成功指標に記録する。

  * デフォルトルート = カテゴリ A（＋ A が依存する B-retained: `Codata` / `Nist`）。
  * 計測は下表「成功指標（Phase 3）」。

#### Phase 3 分類インベントリ（2026-12-17）

| 区分 | モジュール | 備考 |
| --- | --- | --- |
| **A** | `Algebra/*`（7） | 不動の代数コア |
| **A** | `Kinematics/*`（5） | ローター・有効記述・$S^3$ 対数図・楕円準位 |
| **A** | `Gravity/{RestFrame,Conformal,FourMomentum,Constitutive,Light,Clock,Continuation,Ledger,TorsionStar,Channels}` | 構成則・1PN・ねじれ星・チャンネル |
| **A** | `Gravity/{Galactic,GalacticInstability,GalacticPaperVerification,CosmologicalRepulsion,CosmologicalDynamics}` | 形式証明。verify 未実装のため **削除不可**（拡張ゲート待ち） |
| **A** | `Discrete/*`（5） | 格子・Dirichlet・Weyl 等 |
| **A** | `Electromagnetism/*`（4） | Faraday・二体・Breit 等 |
| **A** | `Quantum/*`（7）含む `PaperVerification` | 級数境界・恒等式の形式証明 → **A**（数値っぽくても B にしない） |
| **A** | `Comparison/ArithmeticTensorGeometry` | 接続命題 |
| **A** | `ElectronShell/{ForceAndGroove,GrooveExclusion,ShellCalculus,MultiBodyAndCovalent,AnglesAndCrystals,VibrationsAndThermal,HydrogenDipole}` | 殻の構造定理・排除・結晶・振動 |
| **B-retained** | `ElectronShell/{Codata,Nist}` | 生成埋め込み。ゲート通過済だが A（`ForceAndGroove` 等）が依存 → **ルート維持**。依存解消後に削除可 |
| **B（ルート外・ファイル残置）** | `ElectronShell/HylleraasCoeffs`、H–Ne 元素群（`Hydrogen*`…`Neon*`、`HydrogenMolecule`）、Na–P 元素群（`Sodium*`…`Phosphorus*`） | H–Ne は MVP イオン化配線のみゲート通過。構造定理混在のため **ファイル削除禁止**。Na–P は Full のみ。`verify/test_atoms.py` は H–P |
| **C 候補** | `Basic.lean` | 未参照の `hello`。PGA 残滓は無し |

#### 成功指標（Phase 3）

| 指標 | Before（フルルート） | After（A ルート） |
| --- | --- | --- |
| 到達可能 Lean LOC（ルートから） | 72 954 | **26 526**（約 64% 減） |
| ルート直接 import 数 | 112 | **53** |
| `lake build` jobs | **6896**（`DoubleSpacetimeTheoryFull`） | **6764**（デフォルト A；差は主に元素 B） |
| `lake build` 壁時計（2026-12-17） | **878.8 s**（Full 再ビルド） | **180.5 s**（A 再ビルド）／暖機後 **2.7 s**（A） |
| `ElectronShell/` ディスク上 LOC | 50 204（68 files） | 同左（B ファイルは削除せず残置） |
| `pytest verify/` | 43 passed | 43 passed（変化なし） |

**運用:** 通常は `lake build`（A）。元素 Lean の型検査が必要なときだけ `lake build DoubleSpacetimeTheoryFull`。

### Phase 4: 運用ルール・CI・AI向けガイドラインの更新

記録日: 2026-12-17。

- [x] `.github/workflows/` を更新する。現行の Lean-only ワークフローに対し、少なくとも次を **ジョブ分離**（失敗原因が分かるように）する:

  * `lake build`（Lean コア）
  * `pytest`（`verify/`）
  * `python3 scripts/emit_data.py --check`

  Mathlib キャッシュと pip キャッシュを活かし、実行時間悪化を抑える。

  * 実施: `.github/workflows/lean_action_ci.yml` を並列3ジョブ `lean` / `pytest` / `emit-data` に分離。
  * `lean`: `leanprover/lean-action@v1` でデフォルト `lake build`（カテゴリ A）。`use-mathlib-cache: true` と `use-github-cache: true`（`.lake` の GitHub Actions キャッシュ）。`DoubleSpacetimeTheoryFull` は CI に入れない。
  * `pytest`: Python 3.11、`actions/setup-python` の `cache: pip`、`pip install -e .`、`python -m pytest verify/ -q`。
  * `emit-data`: Python 3.11（追加依存なし）、`python3 scripts/emit_data.py --check`。

- [x] `README.md` の同期ルールを **「英語論文 ⇔ 検証スイート（Lean コア ＋ Python `verify/`）」** へ改定し、§2.2 の意思決定木を短く引用する。

  * 規則 3 を改定。冒頭の位置づけにハイブリッド（`calc/` / `verify/` / `lab/`）を追記。ビルド節に `pytest verify/`、`emit_data.py --check`、`lake build DoubleSpacetimeTheoryFull` を追加。規則 2 に $\sinh^2(\beta/\sqrt{2})=U$（$\beta/2$ 禁止）を追記。

- [x] AI向けルールを具体パスで更新する（例: `README.md` および `.cursor/rules/` または `AGENTS.md` のいずれか既存方針に合わせる）:

  * 複雑な式変形や数値推測を頭の中だけで行わず、まず `calc/` を `lab/` で実行して手応えを確認する。
  * 確立した導出・数値検証は `verify/` に残し、純粋な代数コアのみ Lean 4 に書く。
  * 構成則は必ず $\sinh^2(\beta/\sqrt{2})=U$ を使う（$\beta/2$ と書かない）。

  * 実施: `.cursor/rules/hybrid-workflow.mdc`（`alwaysApply: true`）。上の3点に加え、$\Omega=\cos\beta$（絶対値なし）、`data/` のみ編集、`lab/` は CI 外で採用時は `verify/` へ昇格。詳細は README と本計画 §2.2 へ委譲。

### Phase 5: 将来のRustシミュレータ統合に向けた準備（オプション）

**本ブランチ（Phase 1–4）では見送り。** 別ブランチで後日着手する。

ハイブリッド基盤（Phase 1–4）が安定したあとの布石。スキーマ合意より先に**式の正本差分**を明らかにする。理論フィクスチャを観測 `data/` に書き戻さない（規則 4・§6.2 の自己正当化防止）。

- [ ] **前提:** `double-spacetime-simulator` の `dst-math` と、本リポの Lean／`calc/core` 正本との式差分を短いメモに列挙する（少なくとも構成則 $\sinh^2(\beta/\sqrt{2})=U$、放出法則 $a^i=-\Omega^3 c^2\partial_i\Omega$、$\Omega=\cos\beta$）。差分が残る間は「同じファイルを読んでいるが物理が違う」状態を契約完了とみなさない。

- [ ] **観測 SSOT の共有:** Rust 側が `data/codata2018.toml`（必要なら NIST の一部）を読む方針を合意する。手編集は本リポの `data/` のみ。シミュレータ内の `G` 等ハードコードはここに寄せる。

- [ ] **理論フィクスチャは別レーン:** 論文／Lean が明示する**少数のスカラー**（例: 弱場 1PN 係数、最外ヌル因子）だけを、`data/generated/` または `artifacts/reference/` 等へ **`schema_version` 付き**で書き出す設計を検討する。観測 TOML と混在させない。生成物・手編集禁止。`verify/` の全期待値ダンプや、テストが自分で書いた値を読む循環は置かない。

- [ ] **初期クロスチェック:** PyO3 より先に、上記フィクスチャを Rust テストが読むゴールデンファイル方式を既定とする。

- [ ] **PyO3 / `maturin`（降格・任意）:** `lab/` から N 体などシミュレータ性能が必要になったときだけ、呼び出し方向と境界を短いメモに残す。Phase 5 の必須条件にはしない。

## 6. Python検証における品質ガードレール

Lean 4 の適用範囲を絞る代わりに、`verify/` で以下のすり抜けを防ぐ。

1. **SymPyの暗黙の仮定を明示する**

   * 変数定義時に `real=True`, `positive=True` 等を明記する。
   * $\Omega=\cos\beta$ が負になり得る領域で絶対値簡約されないよう、正時間・負時間の両方で境界テストを書く。

2. **テストの自己正当化を防ぐ**

   * 導出式をそのまま期待値にしない。
   * 「弱場・$\hbar\to 0$ 等の既知極限への帰着」「NIST/CODATA・独立数値との突き合わせ」「Lean 正本式とのクロスチェック」を基準にする。
   * Phase 2.5 以前に Lean を消して Python だけを正にしない。

3. **論文（TeX）との乖離を防ぐ**

   * 定数・数値テーブルは必ず `data/`（と `scripts/emit_data.py`）を経由し、TeX / 残存 Lean / Python への手書き転記を禁止する。

4. **数値許容と単位を統一する**

   * 相対誤差・絶対誤差のヘルパを `verify/` 内で共有する。
   * 単位系（SI / 原子単位 / 論文の慣用）をテスト名または docstring で明示する。

5. **観測入力と理論導出の境界**

   * README 規則 4 と同様、代数から出ない入力を「導出成功」として assert しない。入力は `data/` から読み、理論側は関係式・極限・符号構造を検証する。

## 7. `lab/` 運用（要約）

* CI 対象外。失敗してもビルドを止めない。
* 命名は日付または短い意図が分かる名前（例: `lab/2026-12-16_warp_estimate.py`）。
* **論文・README・正式な予言に採用したら `verify/` へ移し、pytest 化する**（昇格ゲート）。
* 大きい数値出力・機密・再現不要な一時ファイルはコミットしない。
