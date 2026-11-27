# Formal Proofs of Linear Jaco Graph Conjectures in Lean 4

*Machine-checked formalization of Conjectures 2.5 and 2.6 from Johan Kok's 2025 paper.*

[![Lean 4 Verification](https://github.com/kenharimadesu/jaco-graph-conjectures-lean4/actions/workflows/lean.yml/badge.svg)](https://github.com/kenharimadesu/jaco-graph-conjectures-lean4/actions/workflows/lean.yml)
[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.24585610.svg)](https://doi.org/10.5281/zenodo.24585610)
![Lean 4](https://img.shields.io/badge/Lean-v4.36.0-blue)
![Dependencies](https://img.shields.io/badge/Dependencies-None-brightgreen)
[![License: MIT](https://img.shields.io/badge/License-MIT-green.svg)](LICENSE)

[日本語版 README (README.ja.md)](README.ja.md)

---

## Abstract

This repository contains a self-contained, zero-dependency Lean 4 (`v4.36.0`) formalization and machine-checked proof of **Conjecture 2.5 (parts (a), (b), and (c))** and **Conjecture 2.6** from Johan Kok's paper *"Integer sequences with conjectured relation with certain graph parameters of the family of linear Jaco graphs"* ([arXiv:2507.16500](https://arxiv.org/abs/2507.16500), July 2025). As a preliminary lemma, the file also gives a self-contained proof of the maximum-degree formula **Conjecture 2.2** (OEIS A319433).

Starting directly from the inductive graph definition of the finite linear Jaco graphs $J_n(1)$ on $\{1, \dots, n\}$ and the irrationality of $\sqrt{5}$, we derive an exact interval characterization and master cardinality formula for the $\Delta$-set (Jaconian set) $X(n)$ of maximum-degree vertices, from which all parts of Conjecture 2.5 and Conjecture 2.6 follow. Every theorem compiles with zero external libraries (no Mathlib), zero `sorry`/`admit`, no `native_decide`, and depends only on the standard Lean axioms `[propext, Classical.choice, Quot.sound]`.

---

## Mathematical Background

Let $J_\infty(1)$ be the infinite linear Jaco graph (corresponding to the linear incidence function $f(x) = x$, denoted $J_\infty(x)$ in Kok's paper) on vertex set $\{v_1, v_2, \dots\}$. Its edges are defined inductively: for each $i \ge 1$, letting $d^-(i) = |\{k \in \{1, \dots, i-1\} : v_k v_i \in E\}|$ be the in-degree of $v_i$ from earlier vertices and setting the right-reach $r(i) = 2i - d^-(i)$, vertex $v_i$ is joined to $v_{i+1}, v_{i+2}, \dots, v_{r(i)}$ so that its total degree in $J_\infty(1)$ equals $i$.

The **finite linear Jaco graph** $J_n(1)$ of order $n \ge 1$ is the induced subgraph of $J_\infty(1)$ on $\{v_1, \dots, v_n\}$. Equivalently, starting from $G_2 = P_3 \cup N_{n-3}$ (for $n \ge 3$), at each step $i = 3, \dots, n-1$ one adds edges $v_i v_{i+1}, \dots, v_i v_{i+t}$ for the maximum $t \ge 0$ such that $i + t \le n$ and $\deg_{G_i}(v_i) \le i$.

Let $\Delta(J_n(1)) = \max_{1 \le i \le n} \deg_{J_n(1)}(v_i)$ be the maximum degree, and let the **$\Delta$-set** (Jaconian set) be
$$X(n) = \{i \in \{1, \dots, n\} : \deg_{J_n(1)}(v_i) = \Delta(J_n(1))\}.$$

Let $\varphi = \frac{1+\sqrt{5}}{2}$ be the golden ratio, and denote the Wythoff/Beatty sequences for $m \ge 1$:
- $A(m) = \lfloor m\varphi \rfloor$ (Lower Wythoff sequence, [OEIS A000201](https://oeis.org/A000201)),
- $B(m) = \lfloor m\varphi^2 \rfloor = m + \lfloor m\varphi \rfloor$ (Upper Wythoff sequence, [OEIS A001950](https://oeis.org/A001950)),
- $C(m) = \lfloor m/\varphi \rfloor = \lfloor m\varphi \rfloor - m$.

In Lean 4, `floorPhi m := (m + Nat.sqrt (5 * (m * m))) / 2` is proved via [`floorPhi_spec`](JacoConjectures.lean#L132) and [`eq_floorPhi_of_spec`](JacoConjectures.lean#L151) to be the unique natural number $q$ satisfying $m \le 2q$ and $(2q - m)^2 < 5m^2 < (2q + 2 - m)^2$, which is mathematically equivalent to $q = \lfloor m\varphi \rfloor$.

---

## Formalized Conjectures

We formalize and prove the following conjectures from Section 2 of Kok ([arXiv:2507.16500](https://arxiv.org/abs/2507.16500)):

1. **Conjecture 2.5 (a):** For $n \ge 3$, $|X(n)| = 1$ if and only if $n = B(t + 1) - 2$ for some $t \ge 1$ ($3, 5, 8, 11, 13, 16, 18, \dots$).
2. **Conjecture 2.5 (b):** For $n \ge 3$, $|X(n)| = 2$ if and only if $n = B(t) - 3$ for some $t \ge 3$ ($4, 7, 10, 12, 15, 17, 20, \dots$).
   - *Boundary-condition note:* Kok's statement sets $n \ge 3$ in the preamble while writing $t = 2, 3, 4, \dots$ for $a(t) = \lfloor t\varphi^2 \rfloor - 3$. At $t = 2$, $a(2) = 5 - 3 = 2 < 3$, and indeed $J_2(1) \cong K_2$ has $|X(2)| = 2$. We therefore prove both the strict $n \ge 3 \iff t \ge 3$ version ([`conjecture_2_5_b`](JacoConjectures.lean#L1106)) and the extended $n \ge 2 \iff t \ge 2$ version ([`conjecture_2_5_b_ge2`](JacoConjectures.lean#L1165)). See [docs/conjecture-correspondence.md](docs/conjecture-correspondence.md) for a complete analysis.
3. **Conjecture 2.5 (c):** For $n \ge 3$, $|X(n)| = 3$ if and only if $n = A(t) + B(t) - 2 = 2B(t) - (t + 2)$ for some $t \ge 2$ ([OEIS A134859](https://oeis.org/A134859) for $t \ge 2$: $6, 9, 14, 19, 22, 27, 30, \dots$). Moreover, $|X(n)| \in \{1, 2, 3\}$ for all $n \ge 3$ (no graph $J_n(1)$ with $n \ge 3$ has $|X(n)| \ge 4$).
4. **Conjecture 2.6:** For $i \ge 1$, vertex $v_i$ never forms a singleton $\Delta$-set $X(n) = \{i\}$ in any finite linear Jaco graph $J_n(1)$ ($n \ge 1$) if and only if $i = B(t) - 1$ for some $t \ge 2$ ([OEIS A003622](https://oeis.org/A003622) excluding the first term $1$, since $X(1) = \{1\}$: $4, 6, 9, 12, 14, 17, 19, \dots$).

---

## Proof Strategy

All Golden-ratio inequalities are derived over $\mathbb{N}$ and $\mathbb{Z}$ from the irrationality of $\sqrt{5}$ ([`five_mul_sq_ne_sq`](JacoConjectures.lean#L45)) via the single quadratic Galois connection ([`le_floorPhi_iff_floorInvPhi_lt`](JacoConjectures.lean#L273)):
$$j \le A(k) \iff j^2 < k^2 + jk \iff C(j) < k \qquad (k, j \ge 1).$$

From this, the proof proceeds in five steps (see [docs/mathematical-proof.md](docs/mathematical-proof.md) for full details):

1. **Reach closed form:** Strong induction on $i \ge 1$ yields $d^-(i) = i - C(i+1)$ and $r(i) = A(i+1) - 1$.
2. **Vertex degrees and maximum degree:** Setting $M = C(n+2) - 1$ for $n \ge 2$, we obtain $\deg_n(i) = i$ for $1 \le i \le M$ and $\deg_n(i) = n - C(i+1)$ for $M < i \le n$. Using the companion Galois connection $m - C(m) \le s \iff m \le B(s)$ ([`sub_floorInvPhi_le_iff_le_floorPhiSq`](JacoConjectures.lean#L303)), we show $n - M \le C(M+2)$, proving $\Delta(J_n(1)) = M$.
3. **Interval description and Master Cardinality Formula:** For all $n \ge 3$, let $m = n + 2 \ge 5$ and $s = m - C(m) \ge 2$. Then $B(s - 1) < m \le B(s)$ and $X(n) = \{M, M + 1, \dots, A(s) - 1\}$, yielding the **master formula** ([`deltaSet_card_master`](JacoConjectures.lean#L1011)):
   $$|X(n)| = A(s) - M = B(s) - m + 1 = \lfloor s\varphi^2 \rfloor - (n + 2) + 1.$$
4. **Conjecture 2.5:** Because $B(s) - B(s-1) \in \{2, 3\}$ ([`floorPhiSq_step_bounds`](JacoConjectures.lean#L482)), the master formula forces $|X(n)| \in \{1, 2, 3\}$, with $|X(n)| = 1, 2, 3$ occurring at $m = B(s), B(s)-1, B(s)-2$ respectively. Furthermore, $B(s) - B(s-1) = 3 \iff s = A(t) + 1$ ([`floorPhiSq_step_three_iff`](JacoConjectures.lean#L506)) and $A(A(t)+1) = B(t)+1$ ([`floorPhi_succ_floorPhi`](JacoConjectures.lean#L516)), giving $B(A(t)+1) - 4 = A(t) + B(t) - 2$.
5. **Conjecture 2.6:** Whenever $|X(n)| = 1$ ($n \ge 3$), $n + 2 = B(s)$ ($s \ge 2$) and the unique maximum-degree vertex is $M = C(B(s)) - 1 = A(s) - 1$ ([`floorInvPhi_floorPhiSq`](JacoConjectures.lean#L1268)). Combining $n = 1$ ($X(1) = \{1\}$) with the Beatty partition $\mathbb{Z}_{\ge 1} = \{A(s) : s \ge 1\} \sqcup \{B(t) : t \ge 1\}$ ([`beatty_partition`](JacoConjectures.lean#L474)) applied to $i + 1$ yields Conjecture 2.6.

---

## Main Theorems

| Paper Statement | Mathematical Formulation | Lean 4 Theorem |
|---|---|---|
| Reach formula | $\forall i \ge 1,\; r(i) = \lfloor (i+1)\varphi \rfloor - 1$ | [`jaco_reach_eq`](JacoConjectures.lean#L685) |
| Conjecture 2.2 (A319433) | $\forall n \ge 2,\; \Delta(J_n(1)) = \lfloor (n+2)/\varphi \rfloor - 1$ | [`jaco_maxDeg_eq`](JacoConjectures.lean#L929) |
| Exact $\Delta$-set interval | $\forall n \ge 3,\; X(n) = \{M, \dots, A(s) - 1\}$ | [`deltaSet_eq_range'`](JacoConjectures.lean#L966) |
| Master formula | $\forall n \ge 3,\; \|X(n)\| = B(n+2 - C(n+2)) - (n+2) + 1$ | [`deltaSet_card_master`](JacoConjectures.lean#L1011) |
| Cardinality trichotomy | $\forall n \ge 3,\; \|X(n)\| \in \{1, 2, 3\}$ | [`deltaSet_card_range`](JacoConjectures.lean#L1068) |
| **Conjecture 2.5 (a)** | $\forall n \ge 3,\; \|X(n)\| = 1 \iff \exists t \ge 1,\; n = B(t+1) - 2$ | [`conjecture_2_5_a`](JacoConjectures.lean#L1082) |
| **Conjecture 2.5 (b)** ($n \ge 3$) | $\forall n \ge 3,\; \|X(n)\| = 2 \iff \exists t \ge 3,\; n = B(t) - 3$ | [`conjecture_2_5_b`](JacoConjectures.lean#L1106) |
| **Conjecture 2.5 (b)** ($n \ge 2$) | $\forall n \ge 2,\; \|X(n)\| = 2 \iff \exists t \ge 2,\; n = B(t) - 3$ | [`conjecture_2_5_b_ge2`](JacoConjectures.lean#L1165) |
| **Conjecture 2.5 (c)** | $\forall n \ge 3,\; \|X(n)\| = 3 \iff \exists t \ge 2,\; n = A(t) + B(t) - 2$ | [`conjecture_2_5_c`](JacoConjectures.lean#L1185) |
| **Conjecture 2.5 (c)** (alt) | $\forall n \ge 3,\; \|X(n)\| = 3 \iff \exists t \ge 2,\; n = 2B(t) - (t + 2)$ | [`conjecture_2_5_c_alt`](JacoConjectures.lean#L1234) |
| **Conjecture 2.6** | $\forall i \ge 1,\; (\forall n \ge 1,\; X(n) \neq \{i\}) \iff \exists t \ge 2,\; i = B(t) - 1$ | [`conjecture_2_6`](JacoConjectures.lean#L1281) |

---

## Verification and Reproducibility

A full pre-publication audit is documented in [docs/verification-report.md](docs/verification-report.md), and every push and pull request is checked automatically by GitHub Actions ([`.github/workflows/lean.yml`](.github/workflows/lean.yml)):

- Exact toolchain pinning via [`lean-toolchain`](lean-toolchain) (`leanprover/lean4:v4.36.0`).
- Zero external package dependencies (`packages = []` in [`lake-manifest.json`](lake-manifest.json)).
- Automated scan rejecting `sorry`, `admit`, `axiom`, `unsafe`, `native_decide`, `implemented_by`, `extern`, and `partial` in `JacoConjectures.lean`.
- Automated `#print axioms` verification asserting that every main theorem depends only on `{propext, Classical.choice, Quot.sound}`.

---

## Installation and Build Instructions

### Prerequisites

Install [elan](https://github.com/leanprover/elan) (the Lean toolchain manager). Because `lean-toolchain` specifies `leanprover/lean4:v4.36.0`, `elan` automatically downloads the exact compiler version on first run.

### Build and Verify

```bash
git clone https://github.com/kenharimadesu/jaco-graph-conjectures-lean4.git
cd jaco-graph-conjectures-lean4
lake clean
lake build
```

A clean build completes in a few seconds and prints the `#print axioms` audit for all ten main theorems.

---

## Axiom Dependencies

Section 6 of [`JacoConjectures.lean`](JacoConjectures.lean#L1372) executes `#print axioms` on every main theorem. All ten theorems report exclusively the standard Lean 4 kernel axioms:

```text
'JacoConjectures.jaco_reach_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
'JacoConjectures.jaco_maxDeg_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
'JacoConjectures.deltaSet_card_master' depends on axioms: [propext, Classical.choice, Quot.sound]
'JacoConjectures.deltaSet_card_range' depends on axioms: [propext, Classical.choice, Quot.sound]
'JacoConjectures.conjecture_2_5_a' depends on axioms: [propext, Classical.choice, Quot.sound]
'JacoConjectures.conjecture_2_5_b' depends on axioms: [propext, Classical.choice, Quot.sound]
'JacoConjectures.conjecture_2_5_b_ge2' depends on axioms: [propext, Classical.choice, Quot.sound]
'JacoConjectures.conjecture_2_5_c' depends on axioms: [propext, Classical.choice, Quot.sound]
'JacoConjectures.conjecture_2_5_c_alt' depends on axioms: [propext, Classical.choice, Quot.sound]
'JacoConjectures.conjecture_2_6' depends on axioms: [propext, Classical.choice, Quot.sound]
```

No `sorryAx`, `Lean.ofReduceBool`, `Lean.trustCompiler`, or custom axioms are used.

---

## Prior Work

A detailed literature review is recorded in [docs/prior-work.md](docs/prior-work.md). In summary:

- **Johan Kok (2025)**, *"Integer sequences with conjectured relation with certain graph parameters of the family of linear Jaco graphs"*, [arXiv:2507.16500](https://arxiv.org/abs/2507.16500) — formulated Conjectures 2.2–2.6 and 2.9 experimentally.
- **Shivam Patel (August 2026)**, MathDB — posted an independent AI-assisted proof for the maximum-degree formula (Conjecture 2.2 / A319433), cited by Raso and Kok in `arXiv:2611.01554`.
- **Timothée Raso and Johan Kok (November 1, 2026)**, *"Short Paper No. 1: Relation between integer sequence A319433 and the maximum degrees of finite linear Jaco graphs"*, [arXiv:2611.01554](https://arxiv.org/abs/2611.01554) — proved Conjecture 2.2 (A319433).
- **Timothée Raso and Johan Kok (November 24, 2026)**, *"Short Paper No. 2: Relations between integer sequences A003622 & A035336 and two criteria in respect of maximum degrees within the family of finite linear Jaco graphs"*, [arXiv:2611.28060](https://arxiv.org/abs/2611.28060) — addressed the maximum-degree criteria corresponding to A003622 and A035336 (Conjectures 2.3 and 2.4).
- **Community refutation of Conjecture 2.9** (`the-omega-institute/trureturing`, Issue #8569) — disproved Conjecture 2.9 via the counterexample $J_{33}$.

In public web, arXiv, OEIS, and GitHub searches conducted on 2026-11-27, no prior published proof or machine-checked formalization (in Lean 4, Coq, Isabelle, etc.) of Conjecture 2.5 or Conjecture 2.6 was found. However, because newly posted preprints (such as the full text of `arXiv:2611.28060`) or unindexed database entries (such as MathDB submissions) cannot be exhaustively ruled out via public search indices alone, this repository makes no priority claims (such as "world-first proof") and presents this work simply as a **machine-checked formalization of Conjectures 2.5 and 2.6**.

---

## AI Assistance and Attribution

This repository was developed through an **AI-assisted mathematical reasoning and formalization workflow** using **Gemini 4 Neon Extra High** via **Google Antigravity** on **2026-11-27**.

- **Human user (`kenharimadesu`):** Initiated the research task, required prior open-status verification before solving, directed the publication audit and documentation standards, and reviewed/approved publication.
- **AI assistant (Gemini 4 Neon Extra High on Google Antigravity):** Conducted literature searches, conjectured and derived the mathematical proof (including the master formula), authored the Lean 4 formalization and documentation, and ran local build and audit commands.
- **Lean 4 kernel (`v4.36.0`):** Independently machine-checked every definition, lemma, and theorem without external libraries or non-standard axioms.

Full provenance details are documented in [docs/ai-disclosure.md](docs/ai-disclosure.md).

---

## Citation

This formalization is archived on Zenodo:

- **Concept DOI (all versions, resolves to latest):** [10.5281/zenodo.24585610](https://doi.org/10.5281/zenodo.24585610)
- **Version DOI (`v1.0.1`):** [10.5281/zenodo.24585611](https://doi.org/10.5281/zenodo.24585611) ([Zenodo record](https://zenodo.org/records/24585611))

If you reference this formalization, please cite both the original conjecture paper by Johan Kok and this archived repository (see [`CITATION.cff`](CITATION.cff)):

```bibtex
@misc{kok2025jaco,
  author        = {Johan Kok},
  title         = {Integer sequences with conjectured relation with certain graph parameters of the family of linear Jaco graphs},
  year          = {2025},
  eprint        = {2507.16500},
  archivePrefix = {arXiv},
  primaryClass  = {math.CO},
  url           = {https://arxiv.org/abs/2507.16500}
}

@software{jaco_graph_conjectures_lean4_2026,
  author    = {kenharimadesu},
  title     = {Formal Proofs of Linear Jaco Graph Conjectures in Lean 4},
  year      = {2026},
  version   = {1.0.1},
  publisher = {Zenodo},
  doi       = {10.5281/zenodo.24585611},
  url       = {https://doi.org/10.5281/zenodo.24585610}
}
```

---

## Documentation

- [docs/mathematical-proof.md](docs/mathematical-proof.md) — Human-readable complete mathematical proof with Lean theorem cross-references
- [docs/conjecture-correspondence.md](docs/conjecture-correspondence.md) — Statement-by-statement correspondence with `arXiv:2507.16500` and boundary-condition analysis
- [docs/verification-report.md](docs/verification-report.md) — Independent audit report, clean build log, and axiom check
- [docs/prior-work.md](docs/prior-work.md) — Literature survey and conservative novelty assessment
- [docs/ai-disclosure.md](docs/ai-disclosure.md) — AI assistance disclosure and attribution record

---

## License

This project is licensed under the [MIT License](LICENSE).
