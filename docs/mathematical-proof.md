# Complete Mathematical Proof of Conjectures 2.5 and 2.6

This document presents a self-contained, human-readable mathematical proof of **Conjecture 2.5 (parts (a), (b), (c))** and **Conjecture 2.6** from Johan Kok, *"Integer sequences with conjectured relation with certain graph parameters of the family of linear Jaco graphs"* ([arXiv:2507.16500](https://arxiv.org/abs/2507.16500), 2025). Every lemma and theorem below corresponds directly to a machine-checked result in [`JacoConjectures.lean`](../JacoConjectures.lean).

---

## 1. Inductive Definition of Finite Linear Jaco Graphs

Let $J_\infty(1)$ be the infinite linear Jaco graph (corresponding to the linear incidence function $f(x) = x$, written $J_\infty(x)$ in Kok's paper) on vertex set $\{v_1, v_2, v_3, \dots\}$. For each $i \ge 1$, define inductively:
- the **in-degree** from earlier vertices,
  $$d^-(i) := \big|\{k \in \{1, \dots, i-1\} : r(k) \ge i\}\big|$$
  (Lean: [`inDegree`](../JacoConjectures.lean#L658)),
- the **right-reach** of vertex $v_i$,
  $$r(i) := 2i - d^-(i)$$
  (Lean: [`reach`](../JacoConjectures.lean#L653), [`reach_eq_sub_inDegree`](../JacoConjectures.lean#L662)).

An undirected edge connects $v_i$ and $v_j$ ($1 \le i < j$) in $J_\infty(1)$ if and only if $j \le r(i)$.

For any $n \ge 1$, the **finite linear Jaco graph** $J_n(1)$ is the induced subgraph of $J_\infty(1)$ on $\{v_1, \dots, v_n\}$ (Lean: [`jacoAdj`](../JacoConjectures.lean#L738), with symmetry [`jacoAdj_symm`](../JacoConjectures.lean#L743) and irreflexivity [`jacoAdj_irrefl`](../JacoConjectures.lean#L755)).

This coincides with Kok's step-by-step construction:
- For $i = 1$: $d^-(1) = 0$, $r(1) = 2$, yielding edge $v_1 v_2$.
- For $i = 2$: $d^-(2) = 1$, $r(2) = 3$, yielding edge $v_2 v_3$; hence on $n \ge 3$ vertices, step $2$ yields $G_2 = P_3 \cup N_{n-3}$.
- For each $i = 3, \dots, n-1$: prior to step $i$, vertex $v_i$ is adjacent to $d^-(i)$ earlier vertices, and adding edges $v_i v_{i+1}, \dots, v_i v_{i+t}$ up to the maximum $t \ge 0$ with $i + t \le n$ and $d^-(i) + t \le i$ sets $i + t = \min(2i - d^-(i), n) = \min(r(i), n)$.

Let $\deg_n(i)$ be the degree of $v_i$ in $J_n(1)$ (Lean: [`jacoDeg`](../JacoConjectures.lean#L760)), let $\Delta(J_n(1)) = \max_{1 \le i \le n} \deg_n(i)$ be its maximum degree (Lean: [`jacoMaxDeg`](../JacoConjectures.lean#L842)), and let the **$\Delta$-set** (Jaconian set) be
$$X(n) := \{i \in \{1, \dots, n\} : \deg_n(i) = \Delta(J_n(1))\}$$
(Lean: [`deltaSet`](../JacoConjectures.lean#L846), [`mem_deltaSet_iff`](../JacoConjectures.lean#L850)).

---

## 2. Golden Ratio and Beatty Sequence Fundamentals

Let $\varphi = \frac{1+\sqrt{5}}{2}$, which satisfies $\varphi^2 = \varphi + 1$ and $\varphi^{-1} = \varphi - 1$. For every integer $m \ge 1$, define:
$$A(m) := \lfloor m\varphi \rfloor, \qquad B(m) := \lfloor m\varphi^2 \rfloor = m + A(m), \qquad C(m) := \lfloor m/\varphi \rfloor = A(m) - m$$
(Lean: [`floorPhi`](../JacoConjectures.lean#L74), [`floorPhiSq`](../JacoConjectures.lean#L78), [`floorInvPhi`](../JacoConjectures.lean#L82)).

### Lemma 2.1 (Irrationality of $\sqrt{5}$ and Integer Characterization)
*Lean: [`five_mul_sq_ne_sq`](../JacoConjectures.lean#L45), [`floorPhi_spec`](../JacoConjectures.lean#L132), [`eq_floorPhi_of_spec`](../JacoConjectures.lean#L151).*

For all integers $m \ge 1$ and $k \ge 0$, $k^2 \neq 5m^2$. Consequently, for every $m \ge 1$, $q = A(m) = \lfloor (m + \lfloor\sqrt{5m^2}\rfloor)/2 \rfloor$ is the unique natural number satisfying
$$m \le 2q \quad\text{and}\quad (2q - m)^2 < 5m^2 < (2q + 2 - m)^2.$$

*Proof.* If $k^2 = 5m^2$, then $k^2 \equiv 0 \pmod 5 \implies 5 \mid k$, so $k = 5k'$ gives $m^2 = 5(k')^2$, hence $5 \mid m$, yielding $m = 5m'$ with $1 \le m' < m$ and $(k')^2 = 5(m')^2$, contradicting strong induction on $m$. Thus $s = \lfloor \sqrt{5m^2} \rfloor$ satisfies $s^2 < 5m^2 < (s+1)^2$. Since $s \ge 2m$, setting $q = \lfloor (m+s)/2 \rfloor$ gives $q \ge m$ and $2q - m \le s < s+1 \le 2q + 2 - m$, establishing the strict inequality; uniqueness follows by monotonicity of squaring. $\blacksquare$

### Lemma 2.2 (Quadratic Galois Connections)
*Lean: [`le_floorPhi_iff`](../JacoConjectures.lean#L200), [`floorInvPhi_lt_iff`](../JacoConjectures.lean#L240), [`le_floorPhi_iff_floorInvPhi_lt`](../JacoConjectures.lean#L273), [`floorPhi_lt_iff_le_floorInvPhi`](../JacoConjectures.lean#L278).*

For all $k \ge 1$ and $j \ge 1$:
$$j \le A(k) \iff j^2 < k^2 + jk \iff C(j) < k,$$
and equivalently,
$$A(k) < j \iff k \le C(j).$$

*Proof.* Using Lemma 2.1, $j \le A(k)$ holds iff either $2j \le k$ (in which case $j < k$, so $j^2 < k^2 + jk$) or $2j > k$ and $(2j - k)^2 < 5k^2$, which expands to $4(j^2 - jk - k^2) < 0 \iff j^2 < k^2 + jk$. Similarly, $C(j) < k \iff A(j) < j + k \iff (2k + j)^2 > 5j^2 \iff 4(k^2 + jk - j^2) > 0 \iff j^2 < k^2 + jk$. $\blacksquare$

### Lemma 2.3 (Block Galois Connection for $B$)
*Lean: [`quad_three_ne`](../JacoConjectures.lean#L284), [`sub_floorInvPhi_le_iff_le_floorPhiSq`](../JacoConjectures.lean#L303).*

For all $m \ge 1$ and $s \ge 1$:
$$m - C(m) \le s \iff m \le B(s).$$

*Proof.* If $m \le s$, both sides hold trivially since $B(s) \ge 2s \ge m$. If $s < m$, then $m - C(m) \le s \iff m - s \le C(m)$. By Lemma 2.2, this fails iff $m^2 < (m-s)^2 + m(m-s) \iff 3ms < m^2 + s^2$, whereas $m \le B(s) \iff m - s \le A(s) \iff (m-s)^2 < s^2 + (m-s)s \iff m^2 + s^2 < 3ms$. Equality $m^2 + s^2 = 3ms$ is impossible because $(2m - 3s)^2 = 5s^2$ contradicts Lemma 2.1. Hence both sides are equivalent. $\blacksquare$

### Lemma 2.4 (Monotonicity, Step Size, and Beatty Partition)
*Lean: [`floorInvPhi_lt`](../JacoConjectures.lean#L346), [`one_le_floorInvPhi`](../JacoConjectures.lean#L353), [`le_two_mul_floorInvPhi`](../JacoConjectures.lean#L361), [`floorInvPhi_mono`](../JacoConjectures.lean#L376), [`floorInvPhi_succ_le`](../JacoConjectures.lean#L399), [`floorInvPhi_succ_eq_iff`](../JacoConjectures.lean#L428), [`floorInvPhi_succ_eq_self_iff`](../JacoConjectures.lean#L448), [`beatty_partition`](../JacoConjectures.lean#L474).*

For every integer $m \ge 1$:
1. $C(m) \le C(m+1) \le C(m) + 1$.
2. $C(m+1) = C(m) + 1 \iff \exists t \ge 1,\; A(t) = m$.
3. $C(m+1) = C(m) \iff \exists t \ge 1,\; B(t) = m$.
4. **(Beatty Partition Theorem)** $(\neg \exists s \ge 1,\; A(s) = m) \iff (\exists t \ge 1,\; B(t) = m)$.
5. For all $m \ge 5$, $m \le 2 C(m)$.

*Proof.* (1) Monotonicity follows from Lemma 2.2. If $C(m+1) \ge C(m) + 2$, letting $c = C(m)$, Lemma 2.2 gives $(c+2)^2 + (m+1)(c+2) \le (m+1)^2$ and $m^2 < (c+1)^2 + m(c+1)$; subtracting forces $m \ge 3c + 4$, which contradicts $m^2 < (c+1)^2 + m(c+1)$.
(2) By Lemma 2.2, $A(t) = m \iff m \le A(t) < m+1 \iff C(m) < t \le C(m+1)$, which has a solution $t \ge 1$ iff $C(m+1) = C(m) + 1$.
(3) By Lemma 2.3, $B(t) = m \iff m \le B(t) < m+1 \iff m - C(m) \le t < (m+1) - C(m+1)$, which has a solution $t \ge 1$ iff $C(m+1) = C(m)$.
(4) Follows immediately from (1)–(3).
(5) If $2 C(m) < m$, then $2 A(m) + 2 - m \le 2m + 1$, so Lemma 2.1 yields $5m^2 < (2m+1)^2 = 4m^2 + 4m + 1$, giving $m^2 < 4m + 1$, impossible for $m \ge 5$. $\blacksquare$

### Lemma 2.5 (Steps of $B$ and Wythoff Compound Identity)
*Lean: [`floorPhiSq_step_bounds`](../JacoConjectures.lean#L482), [`floorPhiSq_step_three_iff`](../JacoConjectures.lean#L506), [`floorPhi_succ_floorPhi`](../JacoConjectures.lean#L516), [`floorPhiSq_succ_floorPhi`](../JacoConjectures.lean#L555).*

For every integer $s \ge 1$:
1. $B(s+1) - B(s) \in \{2, 3\}$.
2. $B(s+1) = B(s) + 3 \iff \exists t \ge 1,\; A(t) = s$.
3. For all $t \ge 1$, $A(A(t) + 1) = B(t) + 1$, and therefore
   $$B(A(t) + 1) = A(t) + B(t) + 2.$$

*Proof.* Since $B(s) = 2s + C(s)$, we have $B(s+1) - B(s) = 2 + (C(s+1) - C(s))$, so (1) and (2) follow immediately from Lemma 2.4(1)–(2). For (3), let $a = A(t)$. By Lemma 2.1, $(2a - t)^2 < 5t^2 < (2a + 2 - t)^2$. By Lemma 2.2, $B(t) + 1 \le A(a+1)$ is equivalent to
$$(a+1)^2 + (a+1)(a+t+1) - (a+t+1)^2 = a^2 - at - t^2 + 2a - t + 1 > 0,$$
and multiplying by $4$ yields $(2a + 2 - t)^2 - 5t^2 > 0$. Likewise, $A(a+1) < B(t) + 2$ is equivalent to
$$(a+t+2)^2 - (a+1)^2 - (a+1)(a+t+2) = (t^2 + at - a^2) + (3t - a) + 1 > 0,$$
which holds since $4(t^2 + at - a^2) = 5t^2 - (2a - t)^2 > 0$ and $a < 2t$. Hence $A(a+1) = B(t)+1$, and $B(a+1) = (a+1) + A(a+1) = A(t) + B(t) + 2$. $\blacksquare$

---

## 3. Closed Form for the Reach and In-Degree

### Theorem 3.1
*Lean: [`jaco_reach_eq`](../JacoConjectures.lean#L685), [`jaco_inDegree_eq`](../JacoConjectures.lean#L717).*

For every integer $i \ge 1$:
$$r(i) = A(i + 1) - 1 = \lfloor (i + 1)\varphi \rfloor - 1, \qquad d^-(i) = i - C(i + 1) = i - \lfloor (i + 1)/\varphi \rfloor.$$

*Proof.* We proceed by strong induction on $i \ge 1$. Assume $r(k) = A(k+1) - 1$ for all $1 \le k < i$. Then for any $k \in \{1, \dots, i-1\}$,
$$r(k) \ge i \iff A(k+1) \ge i + 1 \iff C(i+1) < k + 1 \iff C(i+1) \le k$$
by Lemma 2.2. Since $1 \le C(i+1) \le i$ for all $i \ge 1$, the set $\{k \in \{1, \dots, i-1\} : r(k) \ge i\}$ is precisely $\{C(i+1), \dots, i-1\}$, which has cardinality
$$d^-(i) = i - C(i+1).$$
Therefore,
$$r(i) = 2i - d^-(i) = i + C(i+1) = i + (A(i+1) - (i+1)) = A(i+1) - 1. \qquad\blacksquare$$

---

## 4. Vertex Degrees and Maximum Degree Formula

### Theorem 4.1 (Degree Formula)
*Lean: [`jacoDeg_eq_in_add_out`](../JacoConjectures.lean#L765), [`reach_le_iff`](../JacoConjectures.lean#L804), [`jacoDeg_formula`](../JacoConjectures.lean#L816).*

For every $n \ge 1$ and $1 \le i \le n$, letting $M := C(n+2) - 1$:
$$\deg_n(i) = d^-(i) + (\min(r(i), n) - i) = \begin{cases} i & \text{if } 1 \le i \le M, \\ n - C(i + 1) & \text{if } M < i \le n. \end{cases}$$

*Proof.* Partitioning $\{1, \dots, n\}$ into $\{1, \dots, i-1\}$, $\{i\}$, and $\{i+1, \dots, n\}$, and noting $i < r(i)$ ([`lt_reach`](../JacoConjectures.lean#L731)), gives $\deg_n(i) = d^-(i) + (\min(r(i), n) - i)$. By Theorem 3.1 and Lemma 2.2,
$$r(i) \le n \iff A(i+1) < n + 2 \iff i + 1 \le C(n+2) \iff i \le M.$$
If $i \le M$, then $\min(r(i), n) = r(i) = 2i - d^-(i)$, so $\deg_n(i) = i$. If $i > M$, then $\min(r(i), n) = n$, so $\deg_n(i) = (i - C(i+1)) + n - i = n - C(i+1)$. $\blacksquare$

### Theorem 4.2 (Maximum Degree — Conjecture 2.2 / OEIS A319433)
*Lean: [`key_M_bounds`](../JacoConjectures.lean#L894), [`jaco_maxDeg_eq`](../JacoConjectures.lean#L929).*

For every $n \ge 2$, setting $M = C(n+2) - 1 = \lfloor (n+2)/\varphi \rfloor - 1$:
1. $1 \le M < n$ and $n - M \le C(M + 2)$.
2. $\Delta(J_n(1)) = M$.

*Proof.* For $n \ge 2$, $n + 2 \ge 4$ gives $C(n+2) \ge C(4) = 2$, so $M \ge 1$. Moreover, $(n+2)^2 < (n+1)^2 + (n+2)(n+1)$ implies $C(n+2) < n + 1$ by Lemma 2.2, hence $M < n$.

Let $m = n + 2$ and $s = m - C(m)$. Since $C(m) < n + 1 = m - 1$, we have $s \ge 2$, so $s - 1 \ge 1$. Because $m - C(m) \not\le s - 1$, Lemma 2.3 implies $B(s-1) < m$, i.e.,
$$A(s-1) + (s-1) < m = C(m) + s \implies A(s-1) < C(m) + 1 = M + 2.$$
By Lemma 2.2, this gives $s - 1 \le C(M + 2)$. Since $s - 1 = m - C(m) - 1 = n - M$, we have $n - M \le C(M+2)$.

Now by Theorem 4.1:
- For $1 \le i \le M$, $\deg_n(i) = i \le M$, with equality at $i = M$.
- For $M < i \le n$, monotonicity of $C$ gives $C(i+1) \ge C(M+2) \ge n - M$, hence $\deg_n(i) = n - C(i+1) \le M$.

Thus $\Delta(J_n(1)) = M$. $\blacksquare$

---

## 5. Exact Interval Description of the $\Delta$-set $X(n)$

### Theorem 5.1
*Lean: [`deltaSet_eq_range'`](../JacoConjectures.lean#L966).*

For every $n \ge 3$, let $m = n + 2$, $M = C(m) - 1$, and $s = m - C(m)$. Then $1 \le M < A(s) \le n + 1$ and
$$X(n) = \{M, M + 1, \dots, A(s) - 1\}.$$

*Proof.* By Lemma 2.3, $m \le B(s) = s + A(s)$, so $M + 1 = C(m) = m - s \le A(s)$. Since $m \ge 5$, Lemma 2.4(5) yields $s = m - C(m) \le C(m)$, so Lemma 2.2 gives $A(s) < m = n + 2$, i.e., $A(s) \le n + 1$.

Now take any $i \in \{1, \dots, n\}$:
- If $i \le M$, then $\deg_n(i) = i = M \iff i = M$.
- If $i > M$, then $C(i+1) \ge C(M+2) \ge n - M$ by Theorem 4.2(1), so
  $$\deg_n(i) = n - C(i+1) = M \iff C(i+1) = n - M \iff C(i+1) < n - M + 1 = s.$$
  By Lemma 2.2, $C(i+1) < s \iff i + 1 \le A(s) \iff i < A(s)$.

Combining both cases, $i \in X(n) \iff M \le i < A(s)$. $\blacksquare$

---

## 6. Master Formula for $|X(n)|$

### Theorem 6.1 (Master Cardinality Formula and Trichotomy)
*Lean: [`deltaSet_card_master`](../JacoConjectures.lean#L1011), [`unique_block_of_ge5`](../JacoConjectures.lean#L1023), [`block_index_eq`](../JacoConjectures.lean#L1042), [`deltaSet_card_range`](../JacoConjectures.lean#L1068).*

For every $n \ge 3$, let $m = n + 2 \ge 5$ and $s = m - C(m)$. Then $s \ge 2$ is the unique integer satisfying
$$B(s - 1) < m \le B(s),$$
and
$$|X(n)| = B(s) - m + 1 = \lfloor s\varphi^2 \rfloor - (n + 2) + 1 \in \{1, 2, 3\}.$$

*Proof.* By Theorem 5.1, $|X(n)| = A(s) - M$. Substituting $M = C(m) - 1 = m - s - 1$ gives
$$|X(n)| = A(s) - (m - s - 1) = (A(s) + s) - m + 1 = B(s) - m + 1.$$
By Lemma 2.3, $s = m - C(m)$ is characterized uniquely by $B(s-1) < m \le B(s)$. Since $B(s) - B(s-1) \le 3$ by Lemma 2.5(1), we obtain $0 \le B(s) - m \le 2$, whence $|X(n)| = B(s) - m + 1 \in \{1, 2, 3\}$. $\blacksquare$

---

## 7. Proof of Conjecture 2.5 (a), (b), (c)

Let $n \ge 3$, $m = n + 2 \ge 5$, and $s = m - C(m) \ge 2$, so $B(s - 1) < m \le B(s)$ and $|X(n)| = B(s) - m + 1$.

### Part (a) (*Lean: [`conjecture_2_5_a`](../JacoConjectures.lean#L1082)*)
$$|X(n)| = 1 \iff B(s) - m + 1 = 1 \iff m = B(s).$$
Since $s \ge 2$ and $B(2) = 5$, every $s = t + 1$ ($t \ge 1$) yields $m = B(t+1) \ge 5$ lying in the $s$-th block $(B(s-1), B(s)]$ (as $B(s) - B(s-1) \ge 2$). Hence
$$|X(n)| = 1 \iff \exists t \ge 1,\; n = B(t + 1) - 2.$$

### Part (b) (*Lean: [`conjecture_2_5_b`](../JacoConjectures.lean#L1106), [`conjecture_2_5_b_ge2`](../JacoConjectures.lean#L1165)*)
$$|X(n)| = 2 \iff B(s) - m + 1 = 2 \iff m = B(s) - 1.$$
Since $B(s) - B(s-1) \ge 2$ for every $s \ge 2$, the value $B(s) - 1$ always lies strictly above $B(s-1)$. The condition $m = B(s) - 1 \ge 5$ holds iff $B(s) \ge 6 \iff s \ge 3$ (because $B(2) = 5$ and $B(3) = 7$). Thus, for $n \ge 3$:
$$|X(n)| = 2 \iff \exists t \ge 3,\; n = B(t) - 3.$$
Furthermore, for $n = 2$ ($J_2(1) \cong K_2$), $\deg_2(1) = \deg_2(2) = 1$ gives $X(2) = \{1, 2\}$ and $|X(2)| = 2$, matching $B(2) - 3 = 5 - 3 = 2$. Hence, for all $n \ge 2$:
$$|X(n)| = 2 \iff \exists t \ge 2,\; n = B(t) - 3.$$

### Part (c) (*Lean: [`conjecture_2_5_c`](../JacoConjectures.lean#L1185), [`conjecture_2_5_c_alt`](../JacoConjectures.lean#L1234)*)
$$|X(n)| = 3 \iff B(s) - m + 1 = 3 \iff m = B(s) - 2.$$
Because $B(s-1) < m = B(s) - 2$, this occurs if and only if $B(s) - B(s-1) = 3$ and $B(s) - 2 \ge 5$. By Lemma 2.5(2), $B(s) - B(s-1) = 3 \iff \exists t \ge 1,\; s - 1 = A(t)$, i.e., $s = A(t) + 1$. By Lemma 2.5(3),
$$B(s) = B(A(t) + 1) = A(t) + B(t) + 2,$$
so $n = m - 2 = B(s) - 4 = A(t) + B(t) - 2 = 2B(t) - (t + 2)$. Finally, $m = B(s) - 2 \ge 5 \iff B(s) \ge 7 \iff t \ge 2$ (at $t = 1$, $A(1) + B(1) - 2 = 1 + 2 - 2 = 1 < 3$, while at $t = 2$, $3 + 5 - 2 = 6 \ge 3$). Hence, for all $n \ge 3$:
$$|X(n)| = 3 \iff \exists t \ge 2,\; n = A(t) + B(t) - 2 = 2B(t) - (t + 2). \qquad\blacksquare$$

---

## 8. Proof of Conjecture 2.6

### Theorem 8.1 (*Lean: [`deltaSet_eq_singleton_iff`](../JacoConjectures.lean#L1248), [`floorInvPhi_floorPhiSq`](../JacoConjectures.lean#L1268), [`conjecture_2_6`](../JacoConjectures.lean#L1281)*)

For every integer $i \ge 1$:
$$(\forall n \ge 1,\; X(n) \neq \{i\}) \iff \exists t \ge 2,\; i = B(t) - 1 = \lfloor t\varphi^2 \rfloor - 1.$$

*Proof.* First, we determine the set of all $i \ge 1$ for which there *exists* $n \ge 1$ with $X(n) = \{i\}$:
- For $n = 1$, $J_1(1) \cong K_1$ has $\deg_1(1) = 0$, so $X(1) = \{1\}$ ([`deltaSet_one`](../JacoConjectures.lean#L1136)), giving $i = 1$.
- For $n = 2$, $X(2) = \{1, 2\}$ ([`deltaSet_two`](../JacoConjectures.lean#L1149)), which is not a singleton.
- For $n \ge 3$, by Theorem 5.1, $X(n) = \{i\}$ holds iff $|X(n)| = 1$ and $i = M = C(n + 2) - 1$. By Conjecture 2.5(a), $|X(n)| = 1$ iff $n + 2 = B(s)$ for some $s \ge 2$. Since $B(s)$ is the right endpoint of the $s$-th block, Theorem 6.1 gives $B(s) - C(B(s)) = s$, whence $C(B(s)) = B(s) - s = A(s)$ ([`floorInvPhi_floorPhiSq`](../JacoConjectures.lean#L1268)). Thus $i = C(B(s)) - 1 = A(s) - 1$.

Therefore, for any $i \ge 1$:
$$(\exists n \ge 1,\; X(n) = \{i\}) \iff (i = 1 \;\lor\; \exists s \ge 2,\; i = A(s) - 1) \iff (i + 1 = 2 \;\lor\; \exists s \ge 1,\; A(s) = i + 1),$$
where the second equivalence uses $A(1) = 1 < i + 1$.

Negating and applying the Beatty Partition Theorem (Lemma 2.4(4)) to $i + 1 \ge 2$:
$$\begin{aligned}
(\forall n \ge 1,\; X(n) \neq \{i\})
&\iff i + 1 \neq 2 \;\land\; \neg(\exists s \ge 1,\; A(s) = i + 1) \\
&\iff i + 1 \neq 2 \;\land\; (\exists t \ge 1,\; B(t) = i + 1) \\
&\iff \exists t \ge 2,\; i = B(t) - 1,
\end{aligned}$$
since $B(1) = 2$ and $B$ is strictly increasing. $\blacksquare$
