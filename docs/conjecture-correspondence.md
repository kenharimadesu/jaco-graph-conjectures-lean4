# Correspondence Between Kok (2025) and the Lean 4 Formalization

This document audits the one-to-one correspondence between the definitions and conjectures in Johan Kok's paper ([arXiv:2507.16500](https://arxiv.org/abs/2507.16500), July 2025) and the Lean 4 definitions and theorems in [`JacoConjectures.lean`](../JacoConjectures.lean).

---

## 1. Equivalence of Core Definitions

### 1.1 Finite Linear Jaco Graph $J_n(x)$ (for $f(x) = x$, i.e. $J_n(1)$)

- **Paper (`arXiv:2507.16500`, Section 1–2):**
  Kok constructs the finite linear Jaco graph $J_n(x)$ on vertices $\{v_1, \dots, v_n\}$ as follows:
  - (a) Start with $G_2 = P_3 \cup N_{n-3}$ on $\{v_1, \dots, v_n\}$ (for $n \ge 3$, path $v_1 - v_2 - v_3$ plus isolated vertices $v_4, \dots, v_n$; and $K_1$ for $n=1$, $K_2$ for $n=2$).
  - (b) For $i = 3, 4, \dots, n-1$ consecutively, obtain $G_i$ by adding edges $v_i v_{i+1}, v_i v_{i+2}, \dots, v_i v_{i+t}$ where $t \ge 0$ is maximal such that $i + t \le n$ and $\deg_{G_i}(v_i) \le i$.
  - (c) Output $J_n(x) = G_{n-1}$, a simple undirected graph. Equivalently, $J_n(x)$ is the induced subgraph on $\{v_1, \dots, v_n\}$ of the infinite linear Jaco graph $J_\infty(x)$ in which $(v_i, v_j)$ ($i < j$) is an edge iff $j \le 2i - d^-(v_i)$.
- **Lean 4 ([`JacoConjectures.lean`](../JacoConjectures.lean#L653)):**
  - `reach i` is defined directly by strong recursion from the inductive rule `reach i = 2 * i - |{k ∈ {1, ..., i-1} | i ≤ reach k}|` (without assuming any golden-ratio formula).
  - `inDegree i` counts `{k ∈ {1, ..., i-1} | i ≤ reach k}`, and [`reach_eq_sub_inDegree`](../JacoConjectures.lean#L662) proves `reach i = 2 * i - inDegree i`.
  - `jacoAdj n i j` defines the undirected simple graph on `{1, ..., n}` with an edge between `i` and `j` iff `i < j ∧ j ≤ reach i` or `j < i ∧ i ≤ reach j`. Symmetry and irreflexivity are proved in [`jacoAdj_symm`](../JacoConjectures.lean#L743) and [`jacoAdj_irrefl`](../JacoConjectures.lean#L755).
  - `jacoDeg n i` counts all neighbors `j ∈ {1, ..., n}` of `i`, and [`jacoDeg_eq_in_add_out`](../JacoConjectures.lean#L765) proves `jacoDeg n i = inDegree i + (min (reach i) n - i)`.
- **Audit verdict:** Mathematically identical. Checking small steps confirms `reach 1 = 2` (edge `(1,2)`) and `reach 2 = 3` (edge `(2,3)`), reproducing $G_2 = P_3 \cup N_{n-3}$, and at every step $i \ge 3$ the maximal $t \ge 0$ with $d^-(i) + t \le i$ and $i + t \le n$ is $t = \min(2i - d^-(i), n) - i = \min(\text{reach } i, n) - i$.

### 1.2 Maximum Degree $\Delta(J_n(1))$ and $\Delta$-set $X(n)$

- **Paper:** $\Delta(J_n(x)) = \max_{v \in V} \deg(v)$, and the $\Delta$-set (Jaconian set) is $X = \{v \in V(J_n(x)) : \deg(v) = \Delta(J_n(x))\}$.
- **Lean 4:**
  - `jacoMaxDeg n := ((List.range' 1 n).map (jacoDeg n)).foldl max 0`. Using `foldl_max_le` and `mem_le_foldl_max`, `jacoMaxDeg n` is the exact maximum of `jacoDeg n i` over `1 ≤ i ≤ n` for all `n ≥ 1`.
  - `deltaSet n := (List.range' 1 n).filter (fun i => decide (jacoDeg n i = jacoMaxDeg n))`.
  - [`mem_deltaSet_iff`](../JacoConjectures.lean#L850) proves `i ∈ deltaSet n ↔ 1 ≤ i ∧ i ≤ n ∧ jacoDeg n i = jacoMaxDeg n`. Because `List.range' 1 n` is strictly increasing (hence duplicate-free), its filter `deltaSet n` is duplicate-free, so `(deltaSet n).length` equals the set cardinality $|X(n)|$, and `deltaSet n = [i]` holds iff $X(n) = \{i\}$.
- **Audit verdict:** Mathematically identical.

### 1.3 Golden-Ratio Floor Functions and Beatty/Wythoff Sequences

- **Paper:** Uses real-valued floor expressions involving $\varphi = \frac{1+\sqrt{5}}{2}$ and $\varphi^2 = \frac{(1+\sqrt{5})^2}{4} = \frac{3+\sqrt{5}}{2}$:
  - $\lfloor m\varphi \rfloor$ (A000201),
  - $w(m) = \lfloor m\varphi^2 \rfloor$ (A001950),
  - $\lfloor \frac{2m}{1+\sqrt{5}} \rfloor = \lfloor m/\varphi \rfloor$.
- **Lean 4:**
  - `floorPhi m := (m + Nat.sqrt (5 * (m * m))) / 2`,
  - `floorPhiSq m := m + floorPhi m`,
  - `floorInvPhi m := floorPhi m - m`.
- **Equivalence justification:** For any $m \ge 1$, over $\mathbb{R}$,
  $$q = \left\lfloor m \cdot \frac{1+\sqrt{5}}{2} \right\rfloor \iff q < m \cdot \frac{1+\sqrt{5}}{2} < q + 1 \iff 2q - m < m\sqrt{5} < 2q + 2 - m$$
  (strictness holds because $\sqrt{5} \notin \mathbb{Q}$). Since $m \cdot \frac{1+\sqrt{5}}{2} > m$, we have $2q \ge m$, so squaring yields the exact integer equivalence
  $$m \le 2q \;\land\; (2q - m)^2 < 5m^2 < (2q + 2 - m)^2.$$
  Theorems [`floorPhi_spec`](../JacoConjectures.lean#L132) and [`eq_floorPhi_of_spec`](../JacoConjectures.lean#L151) prove that `floorPhi m` is the unique natural number satisfying this characterization. Using $\varphi^2 = \varphi + 1$ and $\varphi^{-1} = \varphi - 1$, `floorPhiSq m = m + floorPhi m` equals $\lfloor m\varphi^2 \rfloor$ and `floorInvPhi m = floorPhi m - m` equals $\lfloor m/\varphi \rfloor$.
- **Audit verdict:** Mathematically identical (avoids importing real numbers while preserving exact equivalence with real floor functions).

---

## 2. Statement-by-Statement Comparison

| Paper Item (`arXiv:2507.16500`) | Original Paper Statement | Lean 4 Theorem | Exact Match / Nuance |
|---|---|---|---|
| **Conjecture 2.2** | For $n \ge 2$, $\Delta(J_n(x)) = \lfloor \frac{2(n+2)}{1+\sqrt{5}} \rfloor - 1$ (A319433). | [`jaco_maxDeg_eq`](../JacoConjectures.lean#L929) | **Exact match.** Note $\frac{2(n+2)}{1+\sqrt{5}} = \frac{n+2}{\varphi}$. |
| **Conjecture 2.5 (a)** | For $n \ge 3$, $|X(n)| = 1$ iff $n = w(t+1) - 2$, $t = 1, 2, 3, \dots$, where $w(k) = \lfloor k\varphi^2 \rfloor$ (A001950). | [`conjecture_2_5_a`](../JacoConjectures.lean#L1082) | **Exact match** (note: the upper Wythoff sequence A001950 is $w(k) = \lfloor k\varphi^2 \rfloor$: $2, 5, 7, 10, 13, \dots$, giving $w(t+1)-2 = 3, 5, 8, 11, 13, \dots$). |
| **Conjecture 2.5 (b)** | Preamble states $n \ge 3$, part (b) writes $a(t) = \lfloor \frac{t(1+\sqrt{5})^2}{4} \rfloor - 3$, $t = 2, 3, 4, \dots$ (cited in paper as A057843). | [`conjecture_2_5_b`](../JacoConjectures.lean#L1106) and [`conjecture_2_5_b_ge2`](../JacoConjectures.lean#L1165) | **Boundary discrepancy resolved explicitly** (see Section 3 below). Both $n \ge 3 \iff t \ge 3$ and $n \ge 2 \iff t \ge 2$ are formally proved. |
| **Conjecture 2.5 (c)** | For $n \ge 3$, $|X(n)| = 3$ iff $n = 2\lfloor \frac{t(1+\sqrt{5})^2}{4} \rfloor - (t + 2)$, $t = 2, 3, 4, \dots$ (adapted A134859). | [`conjecture_2_5_c`](../JacoConjectures.lean#L1185) and [`conjecture_2_5_c_alt`](../JacoConjectures.lean#L1234) | **Exact match.** Since $\lfloor t\varphi^2 \rfloor = t + \lfloor t\varphi \rfloor$, $2\lfloor t\varphi^2 \rfloor - (t+2) = \lfloor t\varphi \rfloor + \lfloor t\varphi^2 \rfloor - 2$. |
| **Conjecture 2.6** | Vertices $v_i$ that do not yield a $\Delta$-set $X$ with $|X| = 1$ in any finite $J_n(x)$ are given by A003622 excluding its first term: $\lfloor \frac{t(1+\sqrt{5})^2}{4} \rfloor - 1$, $t = 2, 3, 4, \dots$ | [`conjecture_2_6`](../JacoConjectures.lean#L1281) | **Exact match** after disambiguating the bound index variable (see Section 4 below). |

---

## 3. Detailed Note on Conjecture 2.5 (b) Boundary Condition

In `arXiv:2507.16500`, the preamble of Conjecture 2.5 restricts the graph order to $n \ge 3$, while item (b) specifies the formula
$$a(t) = \left\lfloor \frac{t(1+\sqrt{5})^2}{4} \right\rfloor - 3 = \lfloor t\varphi^2 \rfloor - 3 \quad \text{for } t = 2, 3, 4, \dots$$

Evaluating at $t = 2$ gives:
$$a(2) = \lfloor 2\varphi^2 \rfloor - 3 = 5 - 3 = 2,$$
which violates the preamble restriction $n \ge 3$. However, for the graph of order $n = 2$, $J_2(1) \cong K_2$ has $\deg_2(1) = \deg_2(2) = 1$, so its $\Delta$-set is $X(2) = \{1, 2\}$, which indeed has cardinality $|X(2)| = 2$ (proved in [`deltaSet_two`](../JacoConjectures.lean#L1149)).

Therefore, the exact mathematical correspondence has two strictly true readings, both of which are proved in `JacoConjectures.lean`:
1. **Strict $n \ge 3$ domain ([`conjecture_2_5_b`](../JacoConjectures.lean#L1106)):**
   $$\forall n \ge 3,\quad |X(n)| = 2 \iff \exists t \ge 3,\; n = \lfloor t\varphi^2 \rfloor - 3 \qquad (4, 7, 10, 12, 15, 17, 20, \dots).$$
2. **Extended $n \ge 2$ domain matching $t \ge 2$ ([`conjecture_2_5_b_ge2`](../JacoConjectures.lean#L1165)):**
   $$\forall n \ge 2,\quad |X(n)| = 2 \iff \exists t \ge 2,\; n = \lfloor t\varphi^2 \rfloor - 3 \qquad (2, 4, 7, 10, 12, 15, 17, 20, \dots).$$

*Note on OEIS citation:* Kok refers to the closed formula $a(t) = \lfloor t\varphi^2 \rfloor - 3$ alongside the label A057843. Our formalization proves the exact mathematical closed-form formula $\lfloor t\varphi^2 \rfloor - 3$ directly without relying on any OEIS metadata lookup.

---

## 4. Detailed Note on Conjecture 2.6 Index Variable and First Term

In `arXiv:2507.16500`, Conjecture 2.6 describes the vertices $v_i$ that never yield a singleton $\Delta$-set $X = \{v_i\}$ in any finite linear Jaco graph $J_n(x)$, writing the closed formula with the variable $i$ overloaded as both value and index ($i = \lfloor i\varphi^2 \rfloor - 1$, $i = 2, 3, 4, \dots$), and explicitly noting "sequence A003622 (excluding the first term)".

- In Lean 4 ([`conjecture_2_6`](../JacoConjectures.lean#L1281)), the vertex index is `i` (`1 ≤ i`) and the sequence parameter is separated as `t` (`2 ≤ t`):
  ```lean
  theorem conjecture_2_6 (i : Nat) (hi : 1 ≤ i) :
      (∀ n, 1 ≤ n → deltaSet n ≠ [i]) ↔ ∃ t, 2 ≤ t ∧ i = floorPhiSq t - 1
  ```
- Why the first term ($t = 1$, value $\lfloor \varphi^2 \rfloor - 1 = 1$) is excluded: for $n = 1$, $J_1(1) \cong K_1$ consists of the isolated vertex $v_1$ of degree $0$, so $X(1) = \{1\}$ ([`deltaSet_one`](../JacoConjectures.lean#L1136)). Thus $v_1$ *does* yield a singleton $\Delta$-set in $J_1(1)$, leaving precisely $\{ \lfloor t\varphi^2 \rfloor - 1 : t \ge 2 \} = \{4, 6, 9, 12, 14, 17, 19, \dots\}$.

---

## 5. Non-Circularity and Universality Audit

- **No finite-range substitution:** Every main theorem is universally quantified over all natural numbers (`∀ i ≥ 1`, `∀ n ≥ 2`, `∀ n ≥ 3`). Concrete small cases (`floorPhi_one`..`floorPhi_four`, `deltaSet_one`, `deltaSet_two`) are proved deductively from the general definitions/lemmas and used only for base inequalities (`n = 1, 2` and `s = 1, 2, 3`).
- **No theorem weakening:** All conjectures are proved as full biconditionals (`↔`), and `deltaSet_card_range` additionally rules out $|X(n)| \ge 4$ for all $n \ge 3$.
- **No circularity:** The graph reach `reach i` is defined directly from the inductive edge-counting rule; the golden-ratio formula `jaco_reach_eq` is derived as a theorem by strong induction.
