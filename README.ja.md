# Formal Proofs of Linear Jaco Graph Conjectures in Lean 4

*Johan Kok（2025）の論文における Conjecture 2.5 および Conjecture 2.6 の Lean 4 機械検証済み形式証明*

[![Lean 4 Verification](https://github.com/kenharimadesu/jaco-graph-conjectures-lean4/actions/workflows/lean.yml/badge.svg)](https://github.com/kenharimadesu/jaco-graph-conjectures-lean4/actions/workflows/lean.yml)
[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.24585610.svg)](https://doi.org/10.5281/zenodo.24585610)
![Lean 4](https://img.shields.io/badge/Lean-v4.36.0-blue)
![Dependencies](https://img.shields.io/badge/Dependencies-None-brightgreen)
[![License: MIT](https://img.shields.io/badge/License-MIT-green.svg)](LICENSE)

[English README (README.md)](README.md)

---

## 概要

本リポジトリは、Johan Kok による論文 *"Integer sequences with conjectured relation with certain graph parameters of the family of linear Jaco graphs"*（[arXiv:2507.16500](https://arxiv.org/abs/2507.16500), 2025年7月）で提示された **Conjecture 2.5（(a), (b), (c)）** および **Conjecture 2.6** の、外部ライブラリ依存ゼロ（Pure Lean 4 `v4.36.0`）による自己完結した形式証明を提供します。副産物として最大次数公式 **Conjecture 2.2**（OEIS A319433）の証明も含まれています。

有限線形 Jaco グラフ $J_n(1)$ の帰納的定義と $\sqrt{5}$ の無理性から直接出発し、最大次数頂点集合（$\Delta$-set / Jaconian set）$X(n)$ の正確な区間表示と濃度に関するマスター公式を導出しています。すべての主定理は Mathlib 等の外部依存なし、`sorry`/`admit`/`native_decide` ゼロ、標準公理 `[propext, Classical.choice, Quot.sound]` のみに依存して Lean 4 カーネルにより検証されます。

---

## 数学的背景と形式化された予想

無限線形 Jaco グラフ $J_\infty(1)$（線形接続関数 $f(x) = x$、論文中では $J_\infty(x)$ と表記）は、各頂点 $v_i$（$i \ge 1$）に対して入次数 $d^-(i) = |\{k < i : v_k v_i \in E\}|$ と右到達点 $r(i) = 2i - d^-(i)$ を帰納的に定め、$v_i$ から $v_{i+1}, \dots, v_{r(i)}$ へ辺を貼ることで構成されます。有限線形 Jaco グラフ $J_n(1)$ はその $\{v_1, \dots, v_n\}$ への誘導部分グラフであり、$\Delta$-set は $X(n) = \{i \in \{1, \dots, n\} : \deg_{J_n(1)}(v_i) = \Delta(J_n(1))\}$ です。

黄金比 $\varphi = \frac{1+\sqrt{5}}{2}$ に対し $A(m) = \lfloor m\varphi \rfloor$（A000201）、$B(m) = \lfloor m\varphi^2 \rfloor$（A001950）、$C(m) = \lfloor m/\varphi \rfloor$ とおきます。

### 証明の核心（マスター公式）

任意の $n \ge 3$ に対し $m = n + 2$、$s = m - C(m)$、$M = C(m) - 1$ とおくと、$B(s-1) < m \le B(s)$ かつ $X(n) = \{M, M+1, \dots, A(s)-1\}$ が成り立ち、以下のマスター公式（[`deltaSet_card_master`](JacoConjectures.lean#L1011)）が得られます。

$$|X(n)| = A(s) - M = B(s) - m + 1 = \lfloor s\varphi^2 \rfloor - (n + 2) + 1.$$

### 主定理一覧

| 対象 | 数学的主張 | Lean 4 定理名 |
|---|---|---|
| 到達点の閉公式 | $\forall i \ge 1,\; r(i) = \lfloor (i+1)\varphi \rfloor - 1$ | [`jaco_reach_eq`](JacoConjectures.lean#L685) |
| Conjecture 2.2 (A319433) | $\forall n \ge 2,\; \Delta(J_n(1)) = \lfloor (n+2)/\varphi \rfloor - 1$ | [`jaco_maxDeg_eq`](JacoConjectures.lean#L929) |
| $\Delta$-set の区間表示 | $\forall n \ge 3,\; X(n) = \{M, \dots, A(s)-1\}$ | [`deltaSet_eq_range'`](JacoConjectures.lean#L966) |
| マスター公式 | $\forall n \ge 3,\; \|X(n)\| = B(n+2 - C(n+2)) - (n+2) + 1$ | [`deltaSet_card_master`](JacoConjectures.lean#L1011) |
| 濃度の三分律 | $\forall n \ge 3,\; \|X(n)\| \in \{1, 2, 3\}$ | [`deltaSet_card_range`](JacoConjectures.lean#L1068) |
| **Conjecture 2.5 (a)** | $\forall n \ge 3,\; \|X(n)\| = 1 \iff \exists t \ge 1,\; n = B(t+1) - 2$ | [`conjecture_2_5_a`](JacoConjectures.lean#L1082) |
| **Conjecture 2.5 (b)** ($n \ge 3$) | $\forall n \ge 3,\; \|X(n)\| = 2 \iff \exists t \ge 3,\; n = B(t) - 3$ | [`conjecture_2_5_b`](JacoConjectures.lean#L1106) |
| **Conjecture 2.5 (b)** ($n \ge 2$) | $\forall n \ge 2,\; \|X(n)\| = 2 \iff \exists t \ge 2,\; n = B(t) - 3$ | [`conjecture_2_5_b_ge2`](JacoConjectures.lean#L1165) |
| **Conjecture 2.5 (c)** | $\forall n \ge 3,\; \|X(n)\| = 3 \iff \exists t \ge 2,\; n = A(t) + B(t) - 2$ | [`conjecture_2_5_c`](JacoConjectures.lean#L1185) |
| **Conjecture 2.5 (c)**（同値形） | $\forall n \ge 3,\; \|X(n)\| = 3 \iff \exists t \ge 2,\; n = 2B(t) - (t + 2)$ | [`conjecture_2_5_c_alt`](JacoConjectures.lean#L1234) |
| **Conjecture 2.6** | $\forall i \ge 1,\; (\forall n \ge 1,\; X(n) \neq \{i\}) \iff \exists t \ge 2,\; i = B(t) - 1$ | [`conjecture_2_6`](JacoConjectures.lean#L1281) |

※ **Conjecture 2.5 (b) の境界条件に関する注記:** 原著論文は冒頭で $n \ge 3$ としながら $a(t) = \lfloor t\varphi^2 \rfloor - 3$ の範囲を $t = 2, 3, 4, \dots$ としています。$t = 2$ では $a(2) = 5 - 3 = 2 < 3$ となり、実際に $J_2(1) \cong K_2$ は $|X(2)| = 2$ を満たします。本リポジトリでは $n \ge 3 \iff t \ge 3$（`conjecture_2_5_b`）と $n \ge 2 \iff t \ge 2$（`conjecture_2_5_b_ge2`）の両方を厳密に形式化しています。詳細は [docs/conjecture-correspondence.md](docs/conjecture-correspondence.md) を参照してください。

---

## 再現・検証手順

[elan](https://github.com/leanprover/elan) が導入された環境で以下を実行してください。

```bash
git clone https://github.com/kenharimadesu/jaco-graph-conjectures-lean4.git
cd jaco-graph-conjectures-lean4
lake clean
lake build
```

ビルド時に全 10 個の主定理について `#print axioms` が実行され、標準公理 `[propext, Classical.choice, Quot.sound]` のみに依存することが出力されます。

---

## 先行研究・AI 利用の透明性

- **先行研究の整理:** `arXiv:2507.16500` の予想群のうち、Conjecture 2.2 は Shivam Patel（MathDB, 2026年8月）および Raso & Kok（`arXiv:2611.01554`, 2026年11月1日）により証明され、Conjecture 2.3・2.4 は Raso & Kok（`arXiv:2611.28060`, 2026年11月24日）で扱われ、Conjecture 2.9 は `trureturing` Issue #8569 で反証されています。2026年11月27日時点の公開検索では Conjecture 2.5・2.6 の既存証明や形式証明は確認されませんでしたが、直近プレプリント全文や未インデックス記録の存在可能性を考慮し、「世界初」等の主張は行わず **Conjecture 2.5・2.6 の機械検証済み形式化** として位置づけています（詳細は [docs/prior-work.md](docs/prior-work.md)）。
- **AI 利用の開示:** 本形式証明および文書は、2026年11月27日に **Google Antigravity** 上の **Gemini 4 Neon Extra High** を用いた AI 支援数学推論・形式証明生成ワークフローによって作成され、**Lean 4 (`v4.36.0`)** カーネルによって独立に機械検証されました。人間・AI・Lean カーネルの役割分担の詳細は [docs/ai-disclosure.md](docs/ai-disclosure.md) に記載しています。

---

## ドキュメント一覧

- [docs/mathematical-proof.md](docs/mathematical-proof.md) — 人間が読める完全な数学的証明（Lean 定理対応つき）
- [docs/conjecture-correspondence.md](docs/conjecture-correspondence.md) — 原著論文との一対一照合と境界条件の分析
- [docs/verification-report.md](docs/verification-report.md) — 独立監査レポートと公理依存性結果
- [docs/prior-work.md](docs/prior-work.md) — 先行研究調査と新規性評価
- [docs/ai-disclosure.md](docs/ai-disclosure.md) — AI 利用の透明性と帰属記録

---

## 引用・DOI

本リポジトリは Zenodo にアーカイブされており、以下の DOI が発行されています（詳細は [`CITATION.cff`](CITATION.cff) を参照してください）。

- **Concept DOI（全バージョン共通・最新版に解決）:** [10.5281/zenodo.24585610](https://doi.org/10.5281/zenodo.24585610)
- **Version DOI（`v1.0.1` 固定）:** [10.5281/zenodo.24585611](https://doi.org/10.5281/zenodo.24585611)（[Zenodo レコード](https://zenodo.org/records/24585611)）

---

## ライセンス

[MIT License](LICENSE) の下で公開されています。
