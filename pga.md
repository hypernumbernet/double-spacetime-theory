# 射影幾何代数 $G(3,1,1)$（PGA）削除および算術テンソル幾何学への移行計画書

## 1. 目的と背景

* **目的**: 二重時空理論（DST）のコア体系を16次元双四元数代数 $\mathrm{Cl}(3,1)$、符号付き時間因子 $\Omega = \cos\beta$、およびコンパクト双対空間 $S^3 \cong \mathrm{SU}(2)$ に一本化し、32次元射影幾何代数 $G(3,1,1)$（PGA）を完全に削除する。
* **背景**: PGAのモーター表現 $M = RT$ は平坦なミンコフスキー空間の剛体運動（ポアンカレ群 $\mathrm{SO}(3,1) \ltimes \mathbb{R}^{3,1}$）に強くロックインされており、局所的な枠角制御や非線形な距離操作を伴う**ワープ航法の検討・定式化を阻害するボトルネック**となっている。
* **移行先（受け皿）**: PGAが担っていた「背景多様体なしの関係的間隔」および「宇宙論的斥力（ギガパーセクの溝）の非加法的・関係的解釈」を、リポジトリ内の**算術テンソル幾何学（`dst-arithmetic-tensor-geometry`）**へ正式に移管・統合する。

---

## 2. PGAから算術テンソル幾何学への移行設計（役割マッピング）

PGAを削除しても理論の整合性を損なわず、かつワープ航法へスムーズに接続するための対応表を以下に定める。

| 従来のPGA $G(3,1,1)$ の役割                                                         | 算術テンソル幾何学での代替・移行先                                                                                      | ワープ航法へのメリット                                                           |
| :---------------------------------------------------------------------------- | :----------------------------------------------------------------------------------------------------- | :-------------------------------------------------------------------- |
| **二粒子の関係的間隔** ヌル並進子による $\tilde{M}_a M_b = T(b-a)$                             | **関係的距離（Relational Distance）** 背景多様体を置かず、平坦な通常図上の二粒子間の関係量として距離を直接定義する。                                 | 剛体並進群の制約が外れ、局所的な枠角 $\beta(t,\mathbf{x})$ に応じた有効距離の非線形な伸縮・短縮を自然に記述できる。 |
| **宇宙論的溝の非加法性** 相対モーターによる大域的ユークリッド加法場の回避                                       | **非加法的射影（Non-additive Projection）** 大域的な距離・場が単純なユークリッド和にならず、非加法的な射影則に従う構造として記述する。                      | 局所領域と大域領域の接続（ワープバブル内外の境界やショートカット構造）を非加法的射影として統一的に扱える。                 |
| **局所ローレンツ対称性と並進の結合** ポアンカレ・リー代数 $\mathfrak{so}(3,1) \ltimes \mathbb{R}^{3,1}$ | **$\mathrm{Cl}(3,1)$ コア＋局所・大域構造** 局所対称性は16次元 $\mathrm{Cl}(3,1)$ で完結させ、大域的な空間接続は算術テンソル幾何学の局所・大域構造へ委譲する。 | 代数コアが16次元に純化され、物理的メカニズム（負時間・引力斥力反転）と幾何学的接続（ワープ）の責務が明確に分離される。          |

---

## 3. 事前準備と影響範囲の特定（Phase 1）

まずはリポジトリ全体でPGAに依存している箇所を洗い出し、削除による波及範囲を確定させる。

- [x] 作業用ブランチを作成する（現行: `pga_removal`。例名 `remove-pga-migrate-atg` に相当）。
- [x] リポジトリ全体でPGA関連キーワードの全文検索（`grep` / `rg`）を実行し、該当ファイルと行番号をリストアップする。
  - 検索キーワード例: `PGA`, `G(3,1,1)`, `e_4`, `motor`, `モーター`, `Poincare`, `ポアンカレ`, `射影幾何`
  - 検索注意: 光円錐・時間反転の「ヌル」、および `ElectronShell` のローカル名 `e4` は偽陽性。削除時の軸は \(G(3,1,1)\)、\(e_4\)、モーター／`motor`、\(d_{\mathrm{PGA}}\)、`Algebra.PGA` に限る。
- [x] 以下の主要対象における依存箇所を分類する。
  - [x] 基礎論文（`papers/double-spacetime-theory.tex` / `papers/japanese/double-spacetime-theory-ja.tex`）
  - [x] 宇宙論的斥力論文（`papers/dst-cosmological-repulsion.tex` / `papers/japanese/dst-cosmological-repulsion-ja.tex`）
  - [x] 算術テンソル幾何学論文（`papers/dst-arithmetic-tensor-geometry.tex` / `papers/japanese/dst-arithmetic-tensor-geometry-ja.tex`）
  - [x] その他の分野別論文・元素別論文（PGAへの参照や相互引用がないか確認）
  - [x] Lean 4 モジュール（`DoubleSpacetimeTheory/` 配下および `DoubleSpacetimeTheory.lean`）
  - [x] `README.md` および `scripts/`・`data/` 配下

### Phase 1 依存インベントリ

作業ブランチ `pga_removal` 上の全文検索（2026-12-16）による分類。論文本文と Lean 実装は未改訂。Phase 2 以降の削除・書き換え対象は **heavy** と **light**。

#### Heavy（削除・書き換え必須）

| 対象 | 主な箇所 | Phase 2 以降の扱い |
| :--- | :--- | :--- |
| `papers/double-spacetime-theory.tex` | 導入の柱（約 L51, L59）、等時刻 translator（約 L1104）、専用節 `\label{sec:pga}`（L1282、`sec:pga-poincare` L1295、`sec:pga-null-rotor` L1332）、結論台帳（約 L1516, L1529） | PGA 節を削除し、関係的距離は算術テンソル幾何学へ接続 |
| `papers/japanese/double-spacetime-theory-ja.tex` | 英版と同構造。`\label{sec:pga}` L1275、`sec:pga-poincare` L1287、`sec:pga-null-rotor` L1324 | 英語版と対で同期 |
| `papers/dst-cosmological-repulsion.tex` | `\label{sec:relational-pga}` L386、尺度自己同型 \(\Sigma_\lambda\)（約 L550–556）、比較表 L685、結論（約 L770, L787–789） | 相対モーターを非加法的射影・関係的距離へ置換 |
| `papers/japanese/dst-cosmological-repulsion-ja.tex` | `\label{sec:relational-pga}` L392。英版の \(\Sigma_\lambda\)・結論に対応 | 英語版と対で同期 |
| `papers/dst-quantum-gravity.tex` | 導入 L58、役割表 L85、境界小节 L144（ヌル倍加 L161–167）、等時刻モーター否定 L538–540、比較・存在論 L1416, L1427, L1442, L1451 | 専用節ではないが \(G(3,1,1)\) 境界とモーター語彙が本体に食い込んでいる |
| `papers/japanese/dst-quantum-gravity-ja.tex` | 英版に対応（L56, L83, L142, L536–538, L1417, L1428, L1443, L1452） | 英語版と対で同期 |
| `DoubleSpacetimeTheory/Algebra/PGA.lean` | `structure PGA`、ポアンカレ、translator、motor、`scaleAut`、`pga_scale_automorphism`。同居する `nullRotor*`（L659 以降）は \(\mathrm{Cl}(3,1)\) 側へ移す | PGA コア。削除 |
| `DoubleSpacetimeTheory/Algebra/PGA/MassCondition.lean` | `import Algebra.PGA`。質量付き translator と換算質量モーター | PGA コア。削除 |
| `DoubleSpacetimeTheory/Gravity/CosmologicalDynamics.lean` | `import Algebra.PGA`。`pga_relative_motor_global_invariance`（L77）、`pga_scale_automorphism` 再輸出（L562） | 当該二定理を外す。宇宙論本体は非依存 |
| `DoubleSpacetimeTheory/Comparison/ArithmeticTensorGeometry.lean` | `import Algebra.PGA`。付録 `translator_commutes`（L358）と mod-8 対比 | 付録のみ書き換え。双対ヒルベルト本体は非依存 |
| `DoubleSpacetimeTheory/Quantum/PaperVerification.lean` | `import Algebra.PGA`。`pga_left_ideal_decomposition_corrected`（L125） | 当該定理を \(\mathrm{Cl}(3,1)\) へ書き換えるか削除 |
| `DoubleSpacetimeTheory/Electromagnetism/TwoBody.lean` | `import Algebra.PGA`。コード使用は `nullRotor` のみ（L136） | `nullRotor` を \(\mathrm{Cl}(3,1)\) へ移し import を外す |
| `DoubleSpacetimeTheory.lean` | L6–8 で `Algebra.PGA`、`PGA.MassCondition`、`PGA.PoincareMoment` を import | 前二者を外す。`PoincareMoment` は移設後に import を張り替える |

#### Light（用語差し替え）

| 対象 | 主な箇所 |
| :--- | :--- |
| `papers/dst-arithmetic-tensor-geometry.tex` | DST 要約の相対モーターと \(d_{\mathrm{PGA}}\)（L48–51）、未解決の射影（L217, L238） |
| `papers/japanese/dst-arithmetic-tensor-geometry-ja.tex` | 同上（L34, L37, L203, L219） |
| `papers/atoms/common/assumptions.tex` / `papers/atoms/japanese/common/assumptions.tex` | L20。「equal-time motors／等時刻モーター」の否定文のみ |
| `papers/atoms/dst-002helium.tex` L275 / `papers/atoms/japanese/dst-002helium-ja.tex` L276 | 同上 |
| `papers/atoms/dst-008oxygen.tex` L382 / `papers/atoms/japanese/dst-008oxygen-ja.tex` L381 | 同上 |
| `README.md` | 理論概要の \(G(3,1,1)\)（L9）、ギガパーセク溝の相対モーター（L34）、第8項（L35, L37） |
| `scripts/apply_foundation.py` | L425。He/O と同じ “equal-time motors” 文 |
| `DoubleSpacetimeTheory/Electromagnetism/DirectAction.lean` | L9。コメントのみ（import なし） |
| `note/dst-note-pga.tex` | PGA 質量条件の研究ノート全文。論文本文ではなく管理対象 |

#### 保持・移設（PGA 代数ではない）

`DoubleSpacetimeTheory/Algebra/PGA/PoincareMoment.lean` は `Algebra.Cl31` のみを import し、`PGA` 型を使わない。`PGA/` ツリー削除時は別パスへ移す。

#### 依存なし

- 分野別: `dst-galactic-rotation`、`dst-elliptic-curve`、`dst-electron-shell`、`dst-bec`（英日ともヒットなし）
- 元素別: H, Li, Be, B, C, N, F, Ne, Na, Mg, Al, Si, P および ionization 共通片（He・O・`assumptions` を除く）
- `data/` 全体
- `ElectronShell/*.lean` の `e4` 等はローカル名であり `PGA.e4` ではない

---

## 4. 算術テンソル幾何学へのインターフェース整備（Phase 2）

PGAを削除する前に、基礎論文・宇宙論論文と算術テンソル幾何学論文の接続インターフェースを確定させる。

- [x] **算術テンソル幾何学論文の独立性・接続性の確認**:
  - `dst-arithmetic-tensor-geometry` 側にPGAへの依存記述がある場合は削除し、$\mathrm{Cl}(3,1)$ コアおよび平坦な通常図の記帳ルールと直接接続する形へ整理する。
- [ ] **二粒子の関係的間隔の移行案作成**:
  - 基礎論文において、$\tilde{M}_a M_b = T(b-a)$ を削除した箇所に、「背景多様体を置かない関係的距離の定義および局所・大域構造の詳細は算術テンソル幾何学論文で扱う」旨の簡潔な接続記述を用意する。
- [ ] **宇宙論的時間反転溝の移行案作成**:
  - 宇宙論的斥力論文において、「ギガパーセクの溝が大域的ユークリッド加法場にならない」ことの裏付けを、PGAの相対モーターから**算術テンソル幾何学の非加法的射影・関係的距離**へ書き換える文案を作成する。

### Phase 2.1 確認結果（算術テンソル幾何学論文の独立性・接続性）

- **PGA 依存の完全除去（英日同期・PDF 再ビルド済）**: `papers/dst-arithmetic-tensor-geometry.tex` および `papers/japanese/dst-arithmetic-tensor-geometry-ja.tex` の 4 箇所（第1節 DST 要約・摩擦 (iii)、第6.2節未解決の射影同定問題、第7節総括台帳）から $G(3,1,1)$・相対モーター・$d_{\mathrm{PGA}}$ を削除し、本文に廃止経緯を書かずに直接 $\mathrm{Cl}(3,1)$ コアおよび平坦通常図の記帳ルールへ接続した。両 `.tex` の PGA 関連語彙残存はゼロ、PDF（英 8 頁・日 7 頁）ともエラーなくビルド確認済み。
- **確定した接続インターフェース（Phase 2.2 / 2.3・Phase 3 の共通語彙・記号）**:
  - **関係的距離**: $d_{\mathrm{rel}}(a,b) = \|\mathbf{x}_b - \mathbf{x}_a\|$（背景多様体を置かず、平坦なユークリッド通常図の記帳ルール上で記録）。
  - **非加法的射影**: 二次写像である未来光円錐フィルター $m(u)$ の干渉交差項 $2\operatorname{Re}(u^\dagger\sigma^\mu v)$、$\mathcal{H}_{\mathrm{dual}}(N)$ 内の凸包平均幅 $\mathcal{W}_\phi$、および相互作用層の有界非線形因子 $\Omega(\mathbf{x}) = \cos\beta(\mathbf{x})$ により、通常図観測量への射影は大域的ユークリッド加法和にはならない（`\label{sec:projection}`）。
  - **局所・大域構造**: ウィントナーのトレース障害による通常図の連続ローレンツ対称性 $\mathrm{SO}^+(3,1)$ と双対内部 $\mathcal{H}_{\mathrm{dual}}(N)$ の分離、および中国剰余定理・射影極限 $\widehat{\mathbb{Z}} \cong \prod_p \mathbb{Z}_p$ による局所・大域積構造。
  - **認識論的境界の保持**: 双対内部のスペクトル幾何 $(\phi, d_\phi, \mathcal{W}_\phi)$ から通常図観測量（質量・散乱位相・$d_{\mathrm{rel}}$）への厳密な射影写像自体は未同定である旨を総括台帳で引き続き明示。
- **Lean 側の独立性確認（Phase 4 向けメモ）**: `DoubleSpacetimeTheory/Comparison/ArithmeticTensorGeometry.lean` の双対ヒルベルト空間・巡回畳み込み・ワイル対・光円錐フィルター本体（L1–355）は `Algebra.PGA` 非依存。依存は末尾の付録（`translator_commutes`, `null_translation_blocks_mod8`, L358–416）のみであり、Phase 4 で整理する。

---

## 5. 論文（英語・日本語対）の改訂（Phase 3）

リポジトリの執筆規則に従い、**英語論文と日本語論文を必ず対で同期**させながら改訂する。

> **重要（執筆規則の遵守）**
> キリング形式の廃止時と同様、**論文本文には「PGAを廃止した」「以前は $G(3,1,1)$ を用いていた」「PGAから算術テンソル幾何学へ移行した」といった経緯や撤回宣言を一切書かないこと。** 最初から $\mathrm{Cl}(3,1)$ と算術テンソル幾何学で独立して完結した理論論文として記述する。

- [ ] **基礎論文の改訂**:
  - [ ] `papers/double-spacetime-theory.tex` からPGA（ヌル生成子 $e_4$、$G(3,1,1)$、モーター $M=RT$）の節・記述・数式を削除し、算術テンソル幾何学への参照で滑らかに接続する。
  - [ ] `papers/japanese/double-spacetime-theory-ja.tex` を英語版と完全に同期させる。
- [ ] **宇宙論的斥力論文の改訂**:
  - [ ] `papers/dst-cosmological-repulsion.tex` のギガパーセクの溝に関するPGA記述を、算術テンソル幾何学の非加法的射影・関係的距離の枠組みへ書き換える。
  - [ ] `papers/japanese/dst-cosmological-repulsion-ja.tex` を英語版と完全に同期させる。
- [ ] **算術テンソル幾何学論文およびその他論文の点検・改訂**:
  - [ ] `dst-arithmetic-tensor-geometry`（英・日）のPGA参照を削除し、基礎論文・宇宙論論文からの参照先として記号・用語を統一する。
  - [ ] `dst-quantum-gravity`、`dst-galactic-rotation`、`dst-electron-shell`、および元素別論文（`papers/atoms/`）にPGAへの孤立した参照（`\ref` や用語）が残っていないか確認し、あれば修正する。

---

## 6. Lean 4 形式化の整理と削除（Phase 4）

※Lean 4の運用を継続する場合の手順（将来的にPython検証スイートへ移行する場合も、まずはビルドが通るクリーンな状態にする）。

- [ ] `DoubleSpacetimeTheory/` 配下のPGA関連ファイル（$G(3,1,1)$、モーター、ポアンカレ・リー代数など）を削除する。
- [ ] `DoubleSpacetimeTheory.lean`（および `Main.lean`）から、削除したモジュールの `import` 文を取り除く。
- [ ] 他のLeanモジュールがPGAモジュールに依存していないか確認し、依存がある場合は $\mathrm{Cl}(3,1)$ のみの定義へ書き換える。
- [ ] `lake build` を実行し、エラー・警告なくビルドが通ることを確認する。

---

## 7. ビルド・整合性検証（Phase 5）

すべての成果物がエラーなく生成でき、データ同期が保たれていることを検証する。

- [ ] データ同期チェックを実行する。
  - `python3 scripts/emit_data.py --check`
- [ ] 改訂したすべての英語論文を `pdflatex`（`latexmk -r latexmkrc <file>.tex`）でコンパイルし、エラーおよび未解決参照（`??`）がないことを確認する。
- [ ] 改訂したすべての日本語論文を `lualatex`（`latexmk -r latexmkrc <file>-ja.tex`）でコンパイルし、エラーおよび未解決参照（`??`）がないことを確認する。
- [ ] リポジトリ全体で再度 `grep` / `rg` を実行し、意図しないPGA関連用語の取り残しがないことを確認する。

---

## 8. 管理ドキュメントの更新と次フェーズへの移行（Phase 6）

- [ ] `README.md` を更新する。
  - [ ] 「理論の概要」から射影幾何代数 $G(3,1,1)$ の記述を削除し、$\mathrm{Cl}(3,1)$ コアと算術テンソル幾何学（関係的距離・非加法的射影・局所大域構造）を中心とした構成に書き換える。
  - [ ] 必要に応じて「プロジェクトの位置づけ」等の管理セクションにのみ、PGAを廃止して $\mathrm{Cl}(3,1)$ と算術テンソル幾何学の連携へ純化した開発経緯を簡潔に記録する。
- [ ] 変更差分（`git diff`）を最終レビューし、コミット・マージを行う。
- [ ] **次フェーズ（ワープ航法の検討）へ移行**: PGAの剛体並進の制約から解放された「$\mathrm{Cl}(3,1)$ ＋ $\Omega = \cos\beta$ ＋ 算術テンソル幾何学」の土台の上で、局所枠角制御や非加法的射影を用いたワープ航法のモデル検討を開始する。