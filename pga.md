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
- [x] **二粒子の関係的間隔の移行案作成**:
  - 基礎論文において、$\tilde{M}_a M_b = T(b-a)$ を削除した箇所に、「背景多様体を置かない関係的距離の定義および局所・大域構造の詳細は算術テンソル幾何学論文で扱う」旨の簡潔な接続記述を用意する。
- [x] **宇宙論的時間反転溝の移行案作成**:
  - 宇宙論的斥力論文において、「ギガパーセクの溝が大域的ユークリッド加法場にならない」ことの裏付けを、PGAの相対モーターから**算術テンソル幾何学の非加法的射影・関係的距離**へ書き換える文案を作成する。

### Phase 2.1 確認結果（算術テンソル幾何学論文の独立性・接続性）

- **PGA 依存の完全除去（英日同期・PDF 再ビルド済）**: `papers/dst-arithmetic-tensor-geometry.tex` および `papers/japanese/dst-arithmetic-tensor-geometry-ja.tex` の 4 箇所（第1節 DST 要約・摩擦 (iii)、第6.2節未解決の射影同定問題、第7節総括台帳）から $G(3,1,1)$・相対モーター・$d_{\mathrm{PGA}}$ を削除し、本文に廃止経緯を書かずに直接 $\mathrm{Cl}(3,1)$ コアおよび平坦通常図の記帳ルールへ接続した。両 `.tex` の PGA 関連語彙残存はゼロ、PDF（英 8 頁・日 7 頁）ともエラーなくビルド確認済み。
- **確定した接続インターフェース（Phase 2.2 / 2.3・Phase 3 の共通語彙・記号）**:
  - **関係的距離**: $d_{\mathrm{rel}}(a,b) = \|\mathbf{x}_b - \mathbf{x}_a\|$（背景多様体を置かず、平坦なユークリッド通常図の記帳ルール上で記録）。
  - **非加法的射影**: 二次写像である未来光円錐フィルター $m(u)$ の干渉交差項 $2\operatorname{Re}(u^\dagger\sigma^\mu v)$、$\mathcal{H}_{\mathrm{dual}}(N)$ 内の凸包平均幅 $\mathcal{W}_\phi$、および相互作用層の有界非線形因子 $\Omega(\mathbf{x}) = \cos\beta(\mathbf{x})$ により、通常図観測量への射影は大域的ユークリッド加法和にはならない（`\label{sec:projection}`）。
  - **局所・大域構造**: ウィントナーのトレース障害による通常図の連続ローレンツ対称性 $\mathrm{SO}^+(3,1)$ と双対内部 $\mathcal{H}_{\mathrm{dual}}(N)$ の分離、および中国剰余定理・射影極限 $\widehat{\mathbb{Z}} \cong \prod_p \mathbb{Z}_p$ による局所・大域積構造。
  - **認識論的境界の保持**: 双対内部のスペクトル幾何 $(\phi, d_\phi, \mathcal{W}_\phi)$ から通常図観測量（質量・散乱位相・$d_{\mathrm{rel}}$）への厳密な射影写像自体は未同定である旨を総括台帳で引き続き明示。
- **Lean 側の独立性確認（Phase 4 向けメモ）**: `DoubleSpacetimeTheory/Comparison/ArithmeticTensorGeometry.lean` の双対ヒルベルト空間・巡回畳み込み・ワイル対・光円錐フィルター本体（L1–355）は `Algebra.PGA` 非依存。依存は末尾の付録（`translator_commutes`, `null_translation_blocks_mod8`, L358–416）のみであり、Phase 4 で整理する。

### Phase 2.2 移行案・適用結果（基礎論文：二粒子の関係的間隔・`sec:pga` の置換）

対象: `papers/double-spacetime-theory.tex` / `papers/japanese/double-spacetime-theory-ja.tex`（**英日同時適用・PDF 再ビルド済**；英語 39 頁・日本語 36 頁、PGA 関連語彙残存ゼロ）。本文には PGA 廃止・移行の経緯を一切書いていない。

#### 構造方針（第12節の扱い）

- 旧 `\label{sec:pga}`（EN L1282–1354 / JA L1274–1346）のうち、`sec:pga-poincare`（$e_4$・$G(3,1,1)$・ポアンカレ代数・ヌル並進子 $T(a)$・モーター $M=RT$・$\tilde{M}_a M_b = T(b-a)$）を完全削除する。
- 同節後半の `sec:pga-null-rotor`（放物型ローレンツ・ヌルローター $R_{\mathrm{null}}(t)=1+t(iI+J)$、式 `eq:parabolic-null-rotor`–`eq:null-rotor-shear`）は純粋に 16 次元 $\mathrm{Cl}(3,1)$ 内部の定理であり、L1104（EN）/ L1095（JA）および Lean 側でも保持するため、新ラベル `\label{sec:cl31-null-rotor}` として温存する。
- 第12節全体を新設節 **`\label{sec:relational-distance}`**（EN: `Relational Distance on the Flat Usual Chart and Parabolic Null Rotors` / JA: `平坦通常図上の関係的距離と放物型ヌルローター`）へ置き換え、以下の 2 小節構成とする：
  1. `\label{sec:relational-chart}`（EN: `Relational distance without a background manifold and local--global structure` / JA: `背景多様体を置かない関係的距離と局所・大域構造`）— 算術テンソル幾何学論文 `\cite{dst-atg}` への簡潔な接続記述。
  2. `\label{sec:cl31-null-rotor}` — 既存の放物型ローレンツ・ヌルローター小節をそのまま保持。

#### 箇所別 書き換え文案（全 8 箇所・英日対）

1. **Abstract（EN L38 / JA L27）** — 項目 `(iii)` を刷新：
   - EN: `(iii) The six bivectors of \(\mathrm{Cl}(3,1)\) host the Faraday bivector, Hodge duality, commutator Lorentz four-force, circular-wave non-drive boundary, \(\mathfrak{so}(2,1)\) chirality split, and parabolic Lorentz null rotors, while pairwise relational distances \(d_{\mathrm{rel}}(a,b)=\|\mathbf{x}_{b}-\mathbf{x}_{a}\|\) are recorded on the flat usual chart without a background manifold and connect to the dual-interior local--global structure of arithmetic tensor geometry.`
   - JA: `(iii) \(\mathrm{Cl}(3,1)\) の六つのバイベクトルはファラデー・バイベクトル、ホッジ双対、交換子ローレンツ四元力、円偏光波の非駆動境界、\(\mathfrak{so}(2,1)\) カイラリティ分解、および放物型ローレンツ・ヌルローターを宿し、背景多様体を置かない二粒子間の関係的距離 \(d_{\mathrm{rel}}(a,b)=\|\mathbf{x}_{b}-\mathbf{x}_{a}\|\) は平坦通常図上で記帳されて算術テンソル幾何学の双対内部における局所・大域構造へ接続する。`
2. **Introduction 存在論段落（EN L51 / JA L40）**：
   - EN: `The macroscopic continuum survives only as a flat bookkeeping chart; pairwise relational distances \(d_{\mathrm{rel}}(a,b)=\|\mathbf{x}_{b}-\mathbf{x}_{a}\|\) are recorded directly on this usual chart without a pre-existing curved stage, while their manifold-free relational formulation and local--global structure are developed in the companion arithmetic tensor geometry study~\cite{dst-atg} (Section~\ref{sec:relational-distance}).`
   - JA: `巨視的連続体は平坦な記帳の図としてのみ残り、粒子間の関係的距離 \(d_{\mathrm{rel}}(a,b)=\|\mathbf{x}_{b}-\mathbf{x}_{a}\|\) はあらかじめ曲がった舞台を置かずに通常図上で直接記帳され、その背景多様体を置かない関係的距離の定義および局所・大域構造の詳細は算術テンソル幾何学論文~\cite{dst-atg}で扱う（第\ref{sec:relational-distance}節）。`
3. **Introduction 第 5 柱（EN L59 / JA L48）**：
   - EN: `\item \textbf{Unified algebraic home for electromagnetism, relational distance, and quantum states.} Without adding extra primitives, the same six bivectors host the Faraday bivector, Lorentz four-force (Section~\ref{sec:faraday-weak}), and parabolic Lorentz null rotors; pairwise relational distances are recorded on the flat usual chart and connect to the local--global structure of arithmetic tensor geometry~\cite{dst-atg} (Section~\ref{sec:relational-distance}); and the compact \(\mathrm{SU}(2)\) dual sector hosts quantum spinors...`
   - JA: `\item \textbf{電磁気、関係的距離、および量子状態の統一的代数基盤。} 新たな原始対象を加えることなく、同じ六つのバイベクトルがファラデー・バイベクトルとローレンツ四元力（第\ref{sec:faraday-weak}節）および放物型ローレンツ・ヌルローターを宿し、二粒子間の関係的距離は平坦通常図上で記帳されて算術テンソル幾何学の局所・大域構造~\cite{dst-atg}へ接続し（第\ref{sec:relational-distance}節）、コンパクトな \(\mathrm{SU}(2)\) 双対セクターが量子スピノルを収容する...`
4. **Introduction 構成案内（EN L62 / JA L51）**：
   - EN: `...the Faraday bivector and chirality boundaries, relational distance on the flat usual chart and parabolic null rotors inside \(\mathrm{Cl}(3,1)\), and the \(\mathrm{SU}(2)\) dual-spinor quantum sector...`
   - JA: `...ファラデー・バイベクトルとカイラリティ境界、平坦通常図上の関係的距離と \(\mathrm{Cl}(3,1)\) 内部の放物型ヌルローター、およびもつれとディラック因数分解を含む \(\mathrm{SU}(2)\) 双対スピノル量子セクター...`
5. **電磁気直接作用境界文（EN L1104 / JA L1095）**：
   - EN: `That boost and the parabolic null rotor do not insert the orbit--orbit factor \(\tfrac12\).`
   - JA: `そのブーストも放物型ヌルローターも、軌道--軌道の因子 \(\tfrac12\) は挿入しない。`
6. **第12節 `\label{sec:relational-distance}`（旧 `sec:pga` EN L1282–1329 / JA L1274–1321 の置換文案）**：
   - EN（導入＋小節 `sec:relational-chart`）:
     > The sixteen-real-dimensional biquaternion algebra \(\mathrm{Cl}(3,1)\) closes local Lorentz boosts and compact dual rotations within its six bivectors \(\{B_{a}^{+},B_{a}^{-}\}\) without adjoining a curved background manifold or a rigid background translation group. On the macroscopic bookkeeping stage, the separation between two particles \(a\) and \(b\) is recorded directly as the pairwise relational distance \(d_{\mathrm{rel}}(a,b)=\|\mathbf{x}_{b}-\mathbf{x}_{a}\|\) on the flat Euclidean usual chart, while interactions enter through the nonlinear signed time factor \(\Omega(\mathbf{x})=\cos\beta(\mathbf{x})\).
     >
     > A manifold-free formulation of relational distance and the accompanying local--global structure are treated in detail in the companion arithmetic tensor geometry study~\cite{dst-atg}. There, Wintner's trace obstruction separates the continuous usual-chart Lorentz symmetry \(\mathrm{SO}^{+}(3,1)\) and differentiable chart fields from the strictly positive-definite dual Hilbert space \(\mathcal{H}_{\mathrm{dual}}(N)=\mathbb{C}^{2}\otimes\ell^{2}(\mathbb{Z}/N\mathbb{Z})^{\otimes 3}\), inside which cyclic convolution and finite Weyl tensors admit prime-resolved local--global factorization across \(\widehat{\mathbb{Z}}\cong\prod_{p}\mathbb{Z}_{p}\); because projection onto the usual chart passes through the quadratic future light-cone filter \(m(u)\) and the bounded nonlinear factor \(\Omega(\mathbf{x})=\cos\beta(\mathbf{x})\), macroscopic observables do not reduce to a global Euclidean additive sum, while the exact projection map from dual-interior spectral geometry to usual-chart relational distances \(d_{\mathrm{rel}}\) remains an explicit structural boundary~\cite{dst-atg}.
   - JA（導入＋小節 `sec:relational-chart`）:
     > 16実次元の双四元数代数 \(\mathrm{Cl}(3,1)\) は、曲がった背景多様体や剛体的な背景並進群を付け加えることなく、六つのバイベクトル \(\{B_{a}^{+},B_{a}^{-}\}\) の内部で局所ローレンツブーストとコンパクトな双対回転を閉じる。巨視的な記帳舞台の上では、二粒子 \(a,b\) 間の隔たりは平坦なユークリッド通常図上の関係的距離 \(d_{\mathrm{rel}}(a,b)=\|\mathbf{x}_{b}-\mathbf{x}_{a}\|\) として直接記録され、相互作用は非線形な符号付き時間因子 \(\Omega(\mathbf{x})=\cos\beta(\mathbf{x})\) を通じて入る。
     >
     > 背景多様体を置かない関係的距離の定義および局所・大域構造の詳細は、別稿の算術テンソル幾何学論文~\cite{dst-atg}で扱う。そこではウィントナーのトレース障害によって通常図の連続ローレンツ対称性 \(\mathrm{SO}^{+}(3,1)\) および微分可能場と厳密正定値な双対ヒルベルト空間 \(\mathcal{H}_{\mathrm{dual}}(N)=\mathbb{C}^{2}\otimes\ell^{2}(\mathbb{Z}/N\mathbb{Z})^{\otimes 3}\) とが分離され、双対内部の巡回畳み込みテンソルおよび有限ワイル・テンソルは \(\widehat{\mathbb{Z}}\cong\prod_{p}\mathbb{Z}_{p}\) にわたる素数別の局所・大域分解を備える。通常図への射影は二次写像である未来光円錐フィルター \(m(u)\) と有界非線形因子 \(\Omega(\mathbf{x})=\cos\beta(\mathbf{x})\) を通過するため、巨視的観測量は大域的なユークリッド加法和へ還元されず、双対内部のスペクトル幾何から通常図上の関係的距離 \(d_{\mathrm{rel}}\) への厳密な射影写像の同定は明示的な構造境界として記録される~\cite{dst-atg}。
   - 続く小節 `\label{sec:cl31-null-rotor}` は既存 `sec:pga-null-rotor`（`R_{\mathrm{null}}(t)=1+t(iI+J)` と式 `eq:parabolic-null-rotor`–`eq:null-rotor-shear`）をそのまま維持する。
7. **Conclusions 項目 3 & 統合台帳（EN L1516, L1528–1530 / JA L1510, L1522–1524）**：
   - 箇条書き第 3 項: `G(3,1,1)`・`e_4`・ポアンカレ代数・モーター・`\tilde{M}_a M_b = T(b-a)` を削り、「六つのバイベクトルがファラデー場・カイラリティ分解・放物型ヌルローターを宿し、平坦通常図上の関係的距離 $d_{\mathrm{rel}}(a,b)$ と局所・大域構造が算術テンソル幾何学~\cite{dst-atg}へ接続し、量子セクターが $\mathrm{SU}(2)$ 双対スピノルに宿る」構成へ書き換える。
   - 統合台帳（Table `tab:summary-ledger` 第 1 行）:
     - 領域: `Algebra \& kinematics (\S\ref{sec:math}--\ref{sec:timedilation}, \S\ref{sec:relational-distance})` / `代数と運動学（第\ref{sec:math}--\ref{sec:timedilation}節、第\ref{sec:relational-distance}節）`
     - 導出: `\(\mathbb{H}\otimes\mathbb{H}\cong\mathrm{Cl}(3,1)\); dual map \(X\mapsto Xi\); \(\gamma_{\mathrm{eff}}(\alpha,\theta)\); parabolic null rotor \(R_{\mathrm{null}}(t)\); flat-chart relational distance \(d_{\mathrm{rel}}(a,b)\)` / `\(\mathbb{H}\otimes\mathbb{H}\cong\mathrm{Cl}(3,1)\)、双対写像 \(X\mapsto Xi\)、\(\gamma_{\mathrm{eff}}(\alpha,\theta)\)、放物型ヌルローター \(R_{\mathrm{null}}(t)\)、平坦図上の関係的距離 \(d_{\mathrm{rel}}(a,b)\)`
     - 入力・境界: `No continuous manifold primitive; \(c\) sets unit conversion; relational spectral geometry and local--global structure in~\cite{dst-atg}` / `連続多様体を原始対象としない。\(c\) は単位換算を定める。関係的スペクトル幾何と局所・大域構造は~\cite{dst-atg}で扱う`
8. **Bibliography 追加（EN L1811 / JA L1805 末尾）**：
   - `\bibitem{dst-atg}` を追加（`dst-bec.tex` / `dst-bec-ja.tex` と同一書式：英語版は `papers/dst-arithmetic-tensor-geometry.pdf`、日本語版は `papers/japanese/dst-arithmetic-tensor-geometry-ja.pdf`）。

### Phase 2.3 移行案・適用結果（宇宙論的斥力論文：ギガパーセクの溝・尺度自由度の置換）

対象: `papers/dst-cosmological-repulsion.tex` / `papers/japanese/dst-cosmological-repulsion-ja.tex`（**英日同時適用・PDF 再ビルド済**；英語 19 頁・日本語 17 頁、警告・未解決参照ゼロ、PGA 関連語彙残存ゼロ）。本文には PGA 廃止・移行の経緯を一切書いていない。

#### 構造方針

- 旧 `\label{sec:relational-pga}`（EN L385–415 / JA L391–421）から $G(3,1,1)$・ユニモジュラモーター $M_a = RT(x_a)$・相対モーター $\widetilde{M}_a M_b = T(x_b - x_a)$・式 `eq:pga-global-inv` を完全削除し、新節 **`\label{sec:relational-groove}`**（EN: `Relational Distance, Non-Additive Projection, and Observer-Relativity of the Groove` / JA: `関係的距離、非加法的射影、および溝の観測者相対性`）へ置き換える。
  - 二粒子の隔たりは平坦通常図上の関係的距離 $d_{\mathrm{rel}}(a,b)=\|\mathbf{x}_b-\mathbf{x}_a\|$ で直接記帳し、大域剛体運動 $\mathbf{x}_k\mapsto R\mathbf{x}_k+\mathbf{d}$ に対する不変式 `\label{eq:rel-dist-inv}`、関係的ポテンシャル・枠角 `eq:rel-U-beta`、および弱場 3 粒子コサイクル `eq:weak-cocycle`（$\mathbf{a}_{ab}+\mathbf{a}_{bc}=\mathbf{a}_{ac}$）を確立する。
  - 定理 1 による非線形並進障害（変種 I の符号反転・変種 II の原点移動時計変化）をそのまま維持しつつ、**算術テンソル幾何学~\cite{dst-atg}の非加法的射影構造**（双対ヒルベルト空間 $\mathcal{H}_{\mathrm{dual}}(N)$ および $\widehat{\mathbb{Z}}\cong\prod_p\mathbb{Z}_p$ の局所・大域構造から、二次写像である未来光円錐フィルター $m(u)$、多点縮約の凸包平均幅 $\mathcal{W}_\phi$、および有界非線形因子 $\Omega(\mathbf{x})=\cos\beta(\mathbf{x})$ を経由する非加法的射影）と明示的に接続し、ギガパーセクの溝の観測者相対性を裏付ける。
- 第 5.3 節の $G(3,1,1)$ 尺度自己同型 $\Sigma_\lambda(a+be_4)=a+(\lambda b)e_4$（旧 `eq:pga-scale-aut`）を削除し、無次元代数 $\mathrm{Cl}(3,1)$・双対内部スペクトル不変量および無次元場（$U_N, U_{\mathrm{global}}, \beta, \Omega, x$）を点ごとに固定しつつ放出則と銀河 $x\coth x$ 則を同次に $\lambda^{-1}$ 倍する厳密な一パラメータ時空相似対称性 **`D_{\lambda}`**（式 `\label{eq:scale-dilation}`：`D_{\lambda}: (t,\mathbf{x},d_{\mathrm{rel}},L_{U},a_{0},GM)\mapsto(\lambda t,\lambda\mathbf{x},\lambda d_{\mathrm{rel}},\lambda L_{U},\lambda^{-1}a_{0},\lambda GM)`）へ置き換える。これにより、次元を持つ $L_U, a_0$ の代数的未固定性と、無次元赤外結合 $\eta=c^2/(L_U a_0)\approx 4.742$ の厳密な尺度不変性および時代非依存 $a_0$ の予言を PGA なしで完全に保持する。

#### 箇所別 書き換え一覧（全 8 箇所＋Bibliography・英日対）

1. **Abstract（EN L26 / JA L26）**: 第 3 点の相対モーター記述を平坦通常図上の関係的距離 $d_{\mathrm{rel}}(a,b)$ と算術テンソル幾何学~\cite{dst-atg}の非加法的射影へ、第 4 点の $G(3,1,1)$ 尺度自己同型を一パラメータ尺度自由度対称性 $D_\lambda$ へ書き換え。
2. **Introduction 構成案内（EN L71 / JA L71）**: 第 4 節の案内を関係的距離・非加法的射影へ、第 5 節の案内を尺度自由度対称性定理へ書き換え。
3. **第 4.4 節 `\label{sec:relational-groove}`（旧 `sec:relational-pga`）**: 見出し・本文・式 `\label{eq:rel-dist-inv}`・`\label{eq:rel-U-beta}` を関係的距離 $d_{\mathrm{rel}}(a,b)$ と算術テンソル幾何学の非加法的射影構造へ刷新（弱場コサイクル・変種 I 符号反転・変種 II 時計依存は厳密保持）。
4. **第 5.3 節（EN L520, L549–557 / JA L528, L557–565）**: 小節名を `Scale Unification and the Scale-Freedom Symmetry Theorem` / `尺度統一と尺度自由度対称性定理` とし、旧 `eq:pga-scale-aut` を一パラメータ相似対称性 $D_\lambda$（式 `\label{eq:scale-dilation}`）へ置換。
5. **第 6 節 候補機構比較表 Table `tab:mechanisms` 第 1 行（EN L686 / JA L694）**: `relational PGA motor \widetilde{M}_a M_b` を `relational distance d_{\mathrm{rel}}(a,b) and non-additive projection~\cite{dst-atg}` / `関係的距離 d_{\mathrm{rel}}(a,b) と非加法的射影~\cite{dst-atg}` へ置換。
6. **第 7.3 節 認識論的台帳 Table `tab:ledger`（EN L771, L773 / JA L779, L781）**: 厳密定理行の PGA 大域不変性・$\Sigma_\lambda$ を関係的距離の剛体運動不変性・尺度自由度対称性 $D_\lambda$ へ更新し、観測入力行の `unfixed by \Sigma_\lambda` を `unfixed by D_\lambda` / `D_\lambda により未固定` へ同期。
7. **第 8 節 Conclusions 項目 2・4（EN L788, L790 / JA L796, L798）**: 項目 2 を関係的距離 $d_{\mathrm{rel}}(a,b)$ と算術テンソル幾何学の非加法的射影へ、項目 4 を尺度自由度対称性 $D_\lambda$ へ同期。
8. **Bibliography（EN L818 / JA L823）**: `\bibitem{dst-atg}` を追加（英語版は `papers/dst-arithmetic-tensor-geometry.pdf`、日本語版は `papers/japanese/dst-arithmetic-tensor-geometry-ja.pdf`）。

---

## 5. 論文（英語・日本語対）の改訂（Phase 3）

リポジトリの執筆規則に従い、**英語論文と日本語論文を必ず対で同期**させながら改訂する。

> **重要（執筆規則の遵守）**
> キリング形式の廃止時と同様、**論文本文には「PGAを廃止した」「以前は $G(3,1,1)$ を用いていた」「PGAから算術テンソル幾何学へ移行した」といった経緯や撤回宣言を一切書かないこと。** 最初から $\mathrm{Cl}(3,1)$ と算術テンソル幾何学で独立して完結した理論論文として記述する。

- [x] **基礎論文の改訂**:
  - [x] `papers/double-spacetime-theory.tex` からPGA（ヌル生成子 $e_4$、$G(3,1,1)$、モーター $M=RT$）の節・記述・数式を削除し、算術テンソル幾何学への参照で滑らかに接続する。
  - [x] `papers/japanese/double-spacetime-theory-ja.tex` を英語版と完全に同期させる。
- [x] **宇宙論的斥力論文の改訂**:
  - [x] `papers/dst-cosmological-repulsion.tex` のギガパーセクの溝に関するPGA記述を、算術テンソル幾何学の非加法的射影・関係的距離の枠組みへ書き換える。
  - [x] `papers/japanese/dst-cosmological-repulsion-ja.tex` を英語版と完全に同期させる。
- [x] **算術テンソル幾何学論文およびその他論文の点検・改訂**:
  - [x] `dst-arithmetic-tensor-geometry`（英・日）のPGA参照を削除し、基礎論文・宇宙論論文からの参照先として記号・用語を統一する。
  - [x] `dst-quantum-gravity`、`dst-galactic-rotation`、`dst-electron-shell`、および元素別論文（`papers/atoms/`）にPGAへの孤立した参照（`\ref` や用語）が残っていないか確認し、あれば修正する。

### Phase 3 点検・改訂結果（算術テンソル幾何学論文およびその他論文）

- **算術テンソル幾何学論文（`papers/dst-arithmetic-tensor-geometry.tex` / `papers/japanese/dst-arithmetic-tensor-geometry-ja.tex`）**:
  - Phase 2.1 の改訂結果を全文点検し、PGA 関連語彙の残存ゼロを確認。基礎論文・宇宙論論文・量子重力論文からの参照先として、関係的距離 $d_{\mathrm{rel}}(a,b)=\|\mathbf{x}_b-\mathbf{x}_a\|$、双対ヒルベルト空間 $\mathcal{H}_{\mathrm{dual}}(N)=\mathbb{C}^2\otimes\mathcal{H}_N^{\otimes 3}$、未来光円錐フィルター $m(u)$、凸包平均幅 $\mathcal{W}_\phi$、有界非線形因子 $\Omega(\mathbf{x})=\cos\beta(\mathbf{x})$、非加法的射影（`\label{sec:projection}`）、および $\widehat{\mathbb{Z}}\cong\prod_p\mathbb{Z}_p$ の記号・用語が一貫していることを確認済み。
- **量子重力論文（`papers/dst-quantum-gravity.tex` / `papers/japanese/dst-quantum-gravity-ja.tex`、英日同期・PDF 再ビルド済）**:
  - 導入（EN L58 / JA L56）、存在論対応表 `tab:ontology-map`（EN L85 / JA L83）、第 2.2 節（見出し・平方 $+1$ 可換射影子と極小左イデアルの実次元 $4$ 境界；旧 $G(3,1,1)$ ヌル倍加を削除）、第 4.3 節 `subsec:two-body`（等時刻の関係的距離 $d_{\mathrm{rel}}(a,b)$ と単一事象ローターが遅延係数を定めない旨へ刷新）、第 8.3 節（$\mathrm{Cl}(3,1)$ の 6 バイベクトルが $\mathfrak{so}(3,1)$ として閉じる旨へ修正）、第 9.1 節（導入・比較表 `tab:qg-comparison`・創発重力比較の 3 箇所）、および参考文献（`\bibitem{dst-atg}` 追加）を英日対で改訂。
  - 本文に PGA 廃止経緯は一切記載せず、英語 38 頁・日本語 34 頁の PDF を未解決参照・引用ゼロで再ビルド済み。
- **元素別論文・共通片および生成スクリプト（英日同期・全 PDF 再ビルド済）**:
  - `papers/atoms/common/assumptions.tex` / `papers/atoms/japanese/common/assumptions.tex`（L20）、`papers/atoms/dst-002helium.tex` / `dst-002helium-ja.tex`、`papers/atoms/dst-008oxygen.tex` / `dst-008oxygen-ja.tex`、および `scripts/apply_foundation.py`（L425）の「equal-time motors／等時刻モーター」を、各論文の既存用語に揃えて「equal-time reduction／等時刻還元」へ置換。
  - 共通片 `assumptions.tex` を `\input` する英語元素論文 15 編（H–P）および日本語元素論文 11 編（H–Na）の PDF をすべて再ビルドし、未解決参照・引用ゼロおよび `python3 scripts/emit_data.py --check` の通過を確認。
- **その他分野別論文の孤立参照点検**:
  - `dst-galactic-rotation`、`dst-electron-shell`、`dst-elliptic-curve`、`dst-bec`、およびその他元素別論文を含め、`papers/`・`scripts/` 全体で PGA 関連語彙・削除済みラベル（`sec:pga` 等）の残存ゼロを全文検索で確認（`dst-009fluorine` の 4 電子エネルギー `E_4` のみ偽陽性）。

---

## 6. Lean 4 形式化の整理と削除（Phase 4）

※Lean 4の運用を継続する場合の手順（将来的にPython検証スイートへ移行する場合も、まずはビルドが通るクリーンな状態にする）。

- [x] `DoubleSpacetimeTheory/` 配下のPGA関連ファイル（$G(3,1,1)$、モーター、ポアンカレ・リー代数など）を削除する。
- [x] `DoubleSpacetimeTheory.lean`（および `Main.lean`）から、削除したモジュールの `import` 文を取り除く。
- [x] 他のLeanモジュールがPGAモジュールに依存していないか確認し、依存がある場合は $\mathrm{Cl}(3,1)$ のみの定義へ書き換える。
- [x] `lake build` を実行し、エラー・警告なくビルドが通ることを確認する。

### Phase 4 実施結果（Lean 形式化の PGA 削除）

作業ブランチ `pga_removal` 上で実施（2026-12-16）。`lake build` 成功（6896 jobs、エラー・警告なし）。`DoubleSpacetimeTheory/` 配下の PGA 関連語彙残存はゼロ。

#### 削除

| 対象 | 扱い |
| :--- | :--- |
| `DoubleSpacetimeTheory/Algebra/PGA.lean` | $G(3,1,1)$ コア（`structure PGA`、translator、motor、`scaleAut`）を削除 |
| `DoubleSpacetimeTheory/Algebra/PGA/MassCondition.lean` | 質量付き translator / 換算質量モーターを削除 |
| `DoubleSpacetimeTheory/Algebra/PGA/` ディレクトリ | 空になったツリーを削除 |

#### 移設（PGA 代数ではない定義の温存）

| 対象 | 移設先 | 内容 |
| :--- | :--- | :--- |
| 放物型ヌルローター `nullGen` / `nullRotor*` | `DoubleSpacetimeTheory/Algebra/NullRotor.lean`（新設） | 純粋に $\mathrm{Cl}(3,1)$ 内部の定理。`TwoBody` が参照 |
| `PoincareMoment.lean` | `DoubleSpacetimeTheory/Algebra/PoincareMoment.lean` | 元々 `Algebra.Cl31` のみ依存。世界線再構成 |

#### 依存モジュールの書き換え

| 対象 | 変更 |
| :--- | :--- |
| `DoubleSpacetimeTheory.lean` | `Algebra.PGA` / `PGA.MassCondition` を外し、`Algebra.NullRotor` / `Algebra.PoincareMoment` へ張り替え。`Main.lean` はルート import のみのため変更不要 |
| `Electromagnetism/TwoBody.lean` | `import Algebra.NullRotor`。コメントから相対モーター語彙を除去 |
| `Electromagnetism/DirectAction.lean` | コメントのみ（equal-time motors → boost and null rotor） |
| `Gravity/CosmologicalDynamics.lean` | `pga_relative_motor_global_invariance` と `pga_scale_automorphism` 再輸出を削除。関係的距離・尺度自由度対称性の本文・見出しへ同期 |
| `Comparison/ArithmeticTensorGeometry.lean` | 付録の `translator_commutes` / `null_translation_blocks_mod8` を削除。mod-4 / mod-8 切り捨て比較は残置 |
| `Quantum/PaperVerification.lean` | `pga_left_ideal_decomposition_corrected` を削除。第2節見出しを $\mathrm{Cl}(3,1)$ 射影子へ同期 |

---

## 7. ビルド・整合性検証（Phase 5）

すべての成果物がエラーなく生成でき、データ同期が保たれていることを検証する。

- [x] データ同期チェックを実行する。
  - `python3 scripts/emit_data.py --check`
- [x] 改訂したすべての英語論文を `pdflatex`（`latexmk -r latexmkrc <file>.tex`）でコンパイルし、エラーおよび未解決参照（`??`）がないことを確認する。
- [x] 改訂したすべての日本語論文を `lualatex`（`latexmk -r latexmkrc <file>-ja.tex`）でコンパイルし、エラーおよび未解決参照（`??`）がないことを確認する。
- [x] リポジトリ全体で再度 `grep` / `rg` を実行し、意図しないPGA関連用語の取り残しがないことを確認する。

### Phase 5 実施結果（ビルド・整合性検証）

作業ブランチ `pga_removal` 上で実施（2026-12-16）。データ同期・改訂論文の再ビルド・PGA 語彙再検索はすべて通過。

#### データ同期

`python3 scripts/emit_data.py --check` — 成功（exit 0）。

#### 英語論文ビルド（`pdflatex` / `latexmk -r latexmkrc -g`、未解決参照ゼロ）

| 対象 | 頁数 |
| :--- | ---: |
| `papers/double-spacetime-theory.tex` | 39 |
| `papers/dst-cosmological-repulsion.tex` | 19 |
| `papers/dst-arithmetic-tensor-geometry.tex` | 8 |
| `papers/dst-quantum-gravity.tex` | 38 |
| `papers/atoms/dst-001hydrogen.tex` … `dst-015phosphorus.tex`（15 編） | 14–26 |

#### 日本語論文ビルド（`lualatex` / `latexmk -r latexmkrc -g`、未解決参照ゼロ）

| 対象 | 頁数 |
| :--- | ---: |
| `papers/japanese/double-spacetime-theory-ja.tex` | 36 |
| `papers/japanese/dst-cosmological-repulsion-ja.tex` | 17 |
| `papers/japanese/dst-arithmetic-tensor-geometry-ja.tex` | 7 |
| `papers/japanese/dst-quantum-gravity-ja.tex` | 34 |
| `papers/atoms/japanese/dst-001hydrogen-ja.tex` … `dst-011sodium-ja.tex`（11 編） | 12–24 |

#### PGA 語彙再検索

- **論文ソース・`scripts/`・Lean 本体**（`papers/**/*.tex`、`scripts/`、`DoubleSpacetimeTheory/`、`DoubleSpacetimeTheory.lean`）: $G(3,1,1)$・`PGA`・相対モーター・等時刻モーター・`d_{\mathrm{PGA}}`・`sec:pga` 等の残存ゼロ。`PoincareMoment` は PGA 代数ではなく $\mathrm{Cl}(3,1)$ 側の温存定義としてヒットのみ。
- **意図的な残存（Phase 6 以降の管理対象）**:
  - `README.md` — 理論概要の $G(3,1,1)$・相対モーター記述（Phase 6 で更新）
  - `pga.md` — 本計画書
  - `note/dst-note-pga.tex` — PGA 質量条件の研究ノート（論文本文ではない）

---

## 8. 管理ドキュメントの更新と次フェーズへの移行（Phase 6）

- [x] `README.md` を更新する。
  - [x] 「理論の概要」から射影幾何代数 $G(3,1,1)$ の記述を削除し、$\mathrm{Cl}(3,1)$ コアと算術テンソル幾何学（関係的距離・非加法的射影・局所大域構造）を中心とした構成に書き換える。
  - [x] 必要に応じて「プロジェクトの位置づけ」等の管理セクションにのみ、PGAを廃止して $\mathrm{Cl}(3,1)$ と算術テンソル幾何学の連携へ純化した開発経緯を簡潔に記録する。
- [x] 変更差分（`git diff`）を最終レビューし、コミット・マージを行う。
- [ ] **次フェーズ（ワープ航法の検討）へ移行**: PGAの剛体並進の制約から解放された「$\mathrm{Cl}(3,1)$ ＋ $\Omega = \cos\beta$ ＋ 算術テンソル幾何学」の土台の上で、局所枠角制御や非加法的射影を用いたワープ航法のモデル検討を開始する。

### Phase 6.1 実施結果（README 更新）

`README.md` を更新（2026-12-16）。理論概要の本文には PGA 語彙を残さず、管理セクションのみに廃止経緯を記録。

- **プロジェクトの位置づけ**: キリング形式廃止に続く開発経緯として、$G(3,1,1)$（PGA）による関係的間隔記帳の廃止、$\mathrm{Cl}(3,1)$ へのコア純化、関係的距離・非加法的射影・局所大域構造の算術テンソル幾何学への委譲を一文で追記。継承リストの「射影幾何代数 $G(3,1,1)$」を「平坦通常図上の関係的距離（算術テンソル幾何学への接続）」へ置換。
- **理論の概要 §7**: ギガパーセクの溝の裏付けを相対モーターから関係的距離 $d_{\mathrm{rel}}(a,b)$ と非加法的射影へ置換。
- **理論の概要 §8**: 見出しを「電磁バイベクトル代数・関係的距離・算術テンソル幾何学・量子重力」へ変更。$e_4$・$G(3,1,1)$・モーター段落を削除し、放物型ヌルローターの保持と、関係的距離 $d_{\mathrm{rel}}$・非加法的射影・$\widehat{\mathbb{Z}}$ 局所大域構造の算術テンソル幾何学への接続記述へ置換。

### Phase 6.2 実施結果（差分レビューと main マージ）

作業ブランチ `pga_removal` を最終レビューし、`main` へマージ（2026-12-16）。

- **差分レビュー**: `main...pga_removal` は 9 コミット・61 ファイル（+650 / −1533）。論文（英日）・Lean（`PGA.lean` / `MassCondition.lean` 削除、`NullRotor` / `PoincareMoment` 移設）・`README.md`・PDF 再ビルドが Phase 1–6.1 と一致することを確認。
- **マージ**: `pga_removal` → `main`（fast-forward）。ワープ航法検討（Phase 6 残項目）は未着手。