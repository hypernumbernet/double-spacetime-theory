# Double Spacetime Theory (`double-spacetime-theory`)

二重時空理論（Double Spacetime Theory）の論文（英語・日本語）および Lean 4 による数学的形式化を管理するリポジトリです。

## プロジェクトの位置づけ

本リポジトリは、先行する未発表草稿群（`double-spacetime-doc`）で展開された二重時空理論プロジェクトの一環として、**ねじれ不整合の記述にキリング形式を使わない形**へと基礎理論を書き換え、Lean 4 で検証しながら再構築するためのリポジトリです。

- 重力（一次ポストニュートン試験、多層ねじれ星、地平線・特異点の不在）、核力（斥力ハードコア、核密度飽和、原始ねじれ星としての原子核）、クーロン力および電子殻（球面溝、共有結合、金属の自由電子、主殻収容数 `2, 8, 18, 32`、パウリの排他原理）など、二重時空理論の主要な理論的予測のほとんどは本定式化に継承されています。

## 理論の概要

1. **16次元双四元数代数と双対時空**
   各質量粒子は $\mathbb{H}\otimes_{\mathbb{R}}\mathbb{H} \cong \mathrm{Cl}(3,1)$ 内に、通常時空（双曲的・非コンパクト）と双対時空（楕円的・コンパクト・時間反転）のミンコフスキー枠の対を持ちます。双対写像 $X \mapsto Xi$ はミンコフスキーノルムを保ちつつ時間の矢を反転させます。
2. **符号付き時間因子 $\Omega = \cos\beta$ と負時間による引力・斥力反転**
   周囲の源が定める二つの枠の角度差を $\beta$ とし、静止場のベルソルの共役ノルムを絶対値を取らずそのまま符号付き因子 $\Omega = \cos\beta$ として読みます。
   - 静止時計は $d\tau = \Omega\,dt = \cos\beta\,dt$ であり、$\beta$ が $\pi/2$ を越えると**固有時はマイナス（$d\tau/dt < 0$）**になります。
   - 質量殻ハミルトニアン $H = \Omega\sqrt{\Omega^2 c^2 \mathbf{p}^2 + m^2 c^4}$ から普遍的放出法則 $a^i = -\Omega^3 c^2 \partial_i\Omega$ が導かれ、$\Omega < 0$（負時間）となることで $\Omega^3 < 0$ が速度応答を反転させ、**力が引力から斥力へ転じます**。
3. **双曲構成則と多層ねじれ星**
   重力チャンネルの構成則 $\sinh^2(\beta/\sqrt{2}) = U = -\Phi_N/c^2$ は、弱場で一次ポストニュートン試験（$\gamma = 1$, $\beta_{\mathrm{PPN}} = 1$, 光屈曲 $4GM/(c^2 b)$, シャピロ遅延, アインシュタイン近日点移動）をすべて満たしつつ、強場では $\beta$ が有界なく増加して交互の正時間・負時間層（引力層・斥力層）を形成します。離散双対格子 $\beta \in (2\pi/N)\mathbb{Z}$ ($N>4$) では $\cos\beta=0$ のヌル格子点が除外され、$|\Omega| \ge \sin\delta_N > 0$・$|d\mathbf{x}/dt| = c\Omega^2 \ge c\sin^2\delta_N > 0$ を保ちながら正時間と負時間の間を跳躍するため、事象の地平線も特異点も形成されず、外部光子球 $r_{\mathrm{ph}} \approx 1.083\,r_s$ を持つ多層ねじれ星となります。
4. **核力・クーロン力・電子殻への統一表現**
   同じ双曲構成則 $\sinh^2(\beta/\sqrt{2}) = \ell/r$ により、任意の相互作用チャンネルは有界な対ポテンシャル
   $$V(r) = \frac{k_{\mathrm{pair}}}{4\ell}\bigl(1 - \cos^4\beta(r)\bigr), \qquad F_r(r) = -\frac{dV}{dr} = \frac{\cos^2\beta\,\sin(2\beta)}{\sqrt{2}\sinh(\sqrt{2}\beta)}\,\frac{k_{\mathrm{pair}}}{r^2}$$
   を持ちます。
   - **核力（質量チャンネル、核スケール $\ell_{\mathrm{nuc}}$）**: 第一時間反転障壁 $\frac12\,\mathrm{fm} < r_{\mathrm{nuc},0}^{\mathrm{null}} < 1\,\mathrm{fm}$ の内側の負時間領域が核力の斥力ハードコアと核密度飽和を生み、原子核を天体ねじれ星と同一の無次元層比を持つ原始ねじれ星として記述します。
   - **クーロン力と電子殻（電荷チャンネル、電子換算コンプトン波長 $\ell_E = \hbar/(m_e c)$）**: 外側の正時間井戸（ボーア半径を含む）では通常のクーロン法則が成り立ち、第一障壁 $r_{E,0}^{\mathrm{null}} \approx 210.8\,\mathrm{fm}$ の内側の負時間層では異符号電荷が斥力・同符号電荷が引力へ反転します。各障壁は遠心力項やボーア円軌道なしに電子を復元する有限な**球面溝**を形成し、反転層の同符号引力が共有結合を支え、角モードと直交双対スピノル対が主殻収容数 $2n^2 = 2, 8, 18, 32$ とパウリの排他原理を与えます。

## ディレクトリ構成

```text
.
├── README.md                                 # 本ファイル（リポジトリ概要・執筆規則）
├── DoubleSpacetimeTheory.lean                # Lean 4 ライブラリのエントリポイント
├── DoubleSpacetimeTheory/
│   ├── Algebra/                              # 双四元数代数・Cl(3,1)同型・双対写像・乗算表
│   ├── Kinematics/                           # ローター・サンドイッチ積・有効ローレンツ因子
│   ├── Gravity/
│   │   ├── RestFrame.lean                    # 静止場ベルソルと二次形式 cos²β η
│   │   ├── Conformal.lean                    # 共形計量解釈の棄却（γ=-1, 近日点 -2/9）
│   │   ├── FourMomentum.lean                 # 符号付き Ω=cosβ による因数分解と質量殻
│   │   ├── Constitutive.lean                 # 双曲構成則と普遍的放出法則
│   │   ├── Light.lean                        # 屈折率・光屈曲・シャピロ遅延・1PN 係数
│   │   ├── Clock.lean                        # 符号付き動く時計・赤方偏移・反位相殻
│   │   ├── Continuation.lean                 # 負時間斥力層・交互層・代替案の棄却
│   │   ├── TorsionStar.lean                  # 多層ねじれ星・外部光子球・格子上地平線不在
│   │   ├── Channels.lean                     # 有界対ポテンシャル・核力・クーロン力・電子殻容量
│   │   └── Ledger.lean                       # 静的スカラー角の境界台帳
│   └── Discrete/                             # ディリクレ核・有限フーリエ変換・離散双対格子
└── papers/
    ├── double-spacetime-theory.tex / .pdf    # 英語論文
    ├── latexmkrc                             # 英語論文用 latexmk 設定（pdflatex）
    └── japanese/
        ├── double-spacetime-theory-ja.tex / .pdf  # 日本語論文
        └── latexmkrc                         # 日本語論文用 latexmkrc 設定（lualatex）
```

## ビルド・検証方法

### Lean 4 形式化の検証

```bash
lake build
```

### 論文 PDF のビルド

英語論文（`pdflatex`）:

```bash
cd papers
latexmk -r latexmkrc double-spacetime-theory.tex
```

日本語論文（`lualatex` / `luatexja`）:

```bash
cd papers/japanese
latexmk -r latexmkrc double-spacetime-theory-ja.tex
```

---

## リポジトリの執筆・編集規則（Repository Rules）

本リポジトリで論文および形式化を執筆・改訂する際は、以下の規則に従ってください。

1. **新論文にキリング形式の廃止・撤回について書かないこと**
   - 先行草稿群（キリング形式を用いた定式化や $1/\gamma_s$ 形式など）は**未発表**であり、論文としての撤回や訂正の告知は必要ありません。
   - したがって、本リポジトリの新論文（英語・日本語とも）本文中には「キリング形式を廃止した」「キリング形式を使わない」「以前の定式化とは異なり」といった旧草稿への言及や廃止宣言を記載せず、独立して完結した理論論文として記述すること。
   - 旧草稿群との開発経緯や関係性の記録は、論文本文ではなく本 `README.md` などの管理ドキュメントにのみ残すこと。

2. **符号付き時間因子 $\Omega = \cos\beta$ を保つこと**
   - $\Omega$ を $|\cos\beta|$ のように絶対値で定義せず、符号付き共役ノルム $\Omega = \cos\beta$ として扱い、$\cos\beta < 0$ において時間がマイナスとなり力が引力から斥力へ反転するという物理的予言（重力・核力・クーロン力・電子殻）を一貫して維持すること。

3. **英語論文・日本語論文・Lean 4 形式化の三者同期**
   - 理論の数式・数値・命題を更新した場合は、英語論文（`papers/double-spacetime-theory.tex`）、日本語論文（`papers/japanese/double-spacetime-theory-ja.tex`）、および対応する Lean 4 モジュール（`DoubleSpacetimeTheory/`）のすべてを同期させ、`lake build` と両 PDF のコンパイルがエラーなく完了することを確認すること。

4. **観測入力と理論的導出の境界を明確に保つこと**
   - 万有引力定数 $G$、微細構造定数 $\alpha$、核の反転尺度や MeV 束縛深さ、電子の換算コンプトン波長 $\ell_E$ など、代数から導出されない観測入力は、論文内の台帳（境界節）において入力として明示すること。
