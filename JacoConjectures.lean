/-!
# Formal Proof of Conjectures 2.5 and 2.6 on Finite Linear Jaco Graphs

This file provides a completely self-contained, zero-dependency Lean 4 proof of
**Conjecture 2.5 (parts (a), (b), (c))** and **Conjecture 2.6** from Johan Kok's paper:

> Johan Kok, *"Integer sequences with conjectured relation with certain graph parameters
> of the family of linear Jaco graphs"*, arXiv:2507.16500 (July 2025).

## Summary of Main Theorems

Let `J_n(1)` be the finite linear Jaco graph of order `n` on vertex set `{1, ..., n}`
with linear incidence function `f(x) = x`, defined directly from its inductive graph
construction (`reach`, `inDegree`, `jacoAdj`, `jacoDeg`), and let `deltaSet n` be its
Δ-set (Jaconian set) `X(n) = {i ∈ {1, ..., n} | deg_{J_n(1)}(v_i) = Δ(J_n(1))}`.

Let `φ = (1 + √5) / 2` be the golden ratio, and denote:
- `floorPhi m    = ⌊m · φ⌋`     (Lower Wythoff sequence, OEIS A000201)
- `floorPhiSq m  = ⌊m · φ²⌋`    (Upper Wythoff sequence, OEIS A001950)
- `floorInvPhi m = ⌊m / φ⌋`

We prove:
1. `jaco_reach_eq`:        `∀ i ≥ 1, reach i = floorPhi (i + 1) - 1`.
2. `jaco_maxDeg_eq`:       `∀ n ≥ 2, jacoMaxDeg n = floorInvPhi (n + 2) - 1` (Conjecture 2.2 / A319433).
3. `deltaSet_eq_range'`:   Exact interval description of `X(n)` for all `n ≥ 3`.
4. `deltaSet_card_master`: `∀ n ≥ 3, (deltaSet n).length = floorPhiSq (n + 2 - floorInvPhi (n + 2)) - (n + 2) + 1`.
5. `deltaSet_card_range`:  `∀ n ≥ 3, (deltaSet n).length = 1 ∨ (deltaSet n).length = 2 ∨ (deltaSet n).length = 3`.
6. `conjecture_2_5_a`:     `∀ n ≥ 3, (deltaSet n).length = 1 ↔ ∃ t ≥ 1, n = floorPhiSq (t + 1) - 2`.
7. `conjecture_2_5_b`:     `∀ n ≥ 3, (deltaSet n).length = 2 ↔ ∃ t ≥ 3, n = floorPhiSq t - 3`
                           (and `conjecture_2_5_b_ge2`: `∀ n ≥ 2, (deltaSet n).length = 2 ↔ ∃ t ≥ 2, n = floorPhiSq t - 3`).
8. `conjecture_2_5_c`:     `∀ n ≥ 3, (deltaSet n).length = 3 ↔ ∃ t ≥ 2, n = floorPhi t + floorPhiSq t - 2`
                           (and `conjecture_2_5_c_alt`: `... ↔ ∃ t ≥ 2, n = 2 * floorPhiSq t - (t + 2)`, OEIS A134859).
9. `conjecture_2_6`:       `∀ i ≥ 1, (∀ n ≥ 1, deltaSet n ≠ [i]) ↔ ∃ t ≥ 2, i = floorPhiSq t - 1`
                           (OEIS A003622 excluding the first term `1`).
-/

namespace JacoConjectures

/-! ## Section 1: Irrationality of √5 and Exact Golden-Ratio Floor Arithmetic -/

private theorem sq_mod_five_eq_zero : ∀ r : Nat, r < 5 → (r * r) % 5 = 0 → r = 0 := by
  decide

/-- No square of a natural number equals `5 * m^2` for `m ≥ 1` (irrationality of `√5`). -/
theorem five_mul_sq_ne_sq (m : Nat) (hm : 1 ≤ m) (k : Nat) : k * k ≠ 5 * (m * m) := by
  intro hk
  have hk5 : k % 5 = 0 := by
    have hmod : (k * k) % 5 = 0 := by rw [hk]; omega
    rw [Nat.mul_mod] at hmod
    exact sq_mod_five_eq_zero (k % 5) (Nat.mod_lt k (by decide)) hmod
  let k' := k / 5
  have hk' : k = 5 * k' := by omega
  have hm2 : m * m = 5 * (k' * k') := by
    rw [hk'] at hk
    have : (5 * k') * (5 * k') = 25 * (k' * k') := by grind
    omega
  have hm5 : m % 5 = 0 := by
    have hmod : (m * m) % 5 = 0 := by rw [hm2]; omega
    rw [Nat.mul_mod] at hmod
    exact sq_mod_five_eq_zero (m % 5) (Nat.mod_lt m (by decide)) hmod
  let m' := m / 5
  have hm' : m = 5 * m' := by omega
  have hm'1 : 1 ≤ m' := by omega
  have hm'lt : m' < m := by omega
  have hrec : k' * k' = 5 * (m' * m') := by
    rw [hm'] at hm2
    have : (5 * m') * (5 * m') = 25 * (m' * m') := by grind
    omega
  exact five_mul_sq_ne_sq m' hm'1 k' hrec
termination_by m

/-- `floorPhi m = ⌊m · φ⌋` where `φ = (1 + √5) / 2`.
    Computable exact formula: `⌊(m + √(5m²)) / 2⌋ = (m + ⌊√(5m²)⌋) / 2`. -/
def floorPhi (m : Nat) : Nat :=
  (m + Nat.sqrt (5 * (m * m))) / 2

/-- `floorPhiSq m = ⌊m · φ²⌋ = m + ⌊m · φ⌋` (Upper Wythoff sequence, OEIS A001950). -/
def floorPhiSq (m : Nat) : Nat :=
  m + floorPhi m

/-- `floorInvPhi m = ⌊m / φ⌋ = ⌊m · (φ - 1)⌋ = ⌊m · φ⌋ - m`. -/
def floorInvPhi (m : Nat) : Nat :=
  floorPhi m - m

/-- `5 * m^2` is strictly trapped between `s^2` and `(s+1)^2` for `s = Nat.sqrt (5*m^2)`. -/
theorem sqrt_five_sq_bounds (m : Nat) (hm : 1 ≤ m) :
    Nat.sqrt (5 * (m * m)) * Nat.sqrt (5 * (m * m)) < 5 * (m * m) ∧
    5 * (m * m) < (Nat.sqrt (5 * (m * m)) + 1) * (Nat.sqrt (5 * (m * m)) + 1) := by
  have hle : Nat.sqrt (5 * (m * m)) * Nat.sqrt (5 * (m * m)) ≤ 5 * (m * m) :=
    Nat.sqrt_le (5 * (m * m))
  have hne : Nat.sqrt (5 * (m * m)) * Nat.sqrt (5 * (m * m)) ≠ 5 * (m * m) :=
    five_mul_sq_ne_sq m hm (Nat.sqrt (5 * (m * m)))
  have hlt : 5 * (m * m) < (Nat.sqrt (5 * (m * m)) + 1) * (Nat.sqrt (5 * (m * m)) + 1) :=
    Nat.lt_succ_sqrt (5 * (m * m))
  exact ⟨Nat.lt_of_le_of_ne hle hne, hlt⟩

/-- `2 * m ≤ Nat.sqrt (5 * m^2)` since `(2m)^2 = 4m^2 ≤ 5m^2`. -/
theorem two_mul_le_sqrt_five (m : Nat) : 2 * m ≤ Nat.sqrt (5 * (m * m)) := by
  rcases Nat.lt_or_ge (Nat.sqrt (5 * (m * m))) (2 * m) with hlt | hge
  · have h1 : Nat.sqrt (5 * (m * m)) + 1 ≤ 2 * m := hlt
    have h2 : (Nat.sqrt (5 * (m * m)) + 1) * (Nat.sqrt (5 * (m * m)) + 1) ≤ (2 * m) * (2 * m) :=
      Nat.mul_le_mul h1 h1
    have h3 : 5 * (m * m) < (Nat.sqrt (5 * (m * m)) + 1) * (Nat.sqrt (5 * (m * m)) + 1) :=
      Nat.lt_succ_sqrt (5 * (m * m))
    have h4 : (2 * m) * (2 * m) = 4 * (m * m) := by grind
    omega
  · exact hge

/-- `m ≤ floorPhi m` for all `m`. -/
theorem le_floorPhi (m : Nat) : m ≤ floorPhi m := by
  unfold floorPhi
  have h := two_mul_le_sqrt_five m
  omega

/-- `floorPhi m < 2 * m` for all `m ≥ 1`. -/
theorem floorPhi_lt_two_mul (m : Nat) (hm : 1 ≤ m) : floorPhi m < 2 * m := by
  unfold floorPhi
  have hlt : Nat.sqrt (5 * (m * m)) < 3 * m := by
    rcases Nat.lt_or_ge (Nat.sqrt (5 * (m * m))) (3 * m) with h | hge
    · exact h
    · have h1 : Nat.sqrt (5 * (m * m)) * Nat.sqrt (5 * (m * m)) ≤ 5 * (m * m) := Nat.sqrt_le _
      have h2 : (3 * m) * (3 * m) ≤ Nat.sqrt (5 * (m * m)) * Nat.sqrt (5 * (m * m)) :=
        Nat.mul_le_mul hge hge
      have h3 : (3 * m) * (3 * m) = 9 * (m * m) := by grind
      have hpos : 1 ≤ m * m := Nat.mul_le_mul hm hm
      omega
  omega

/-- Exact integer characterization of `floorPhi m = ⌊m · (1 + √5) / 2⌋`:
    for all `m ≥ 1`, letting `q = floorPhi m`, we have `m ≤ 2*q` and
    `(2*q - m)^2 < 5 * m^2 < (2*q + 2 - m)^2`, i.e., `q < m · φ < q + 1`. -/
theorem floorPhi_spec (m : Nat) (hm : 1 ≤ m) :
    m ≤ 2 * floorPhi m ∧
    (2 * floorPhi m - m) * (2 * floorPhi m - m) < 5 * (m * m) ∧
    5 * (m * m) < (2 * floorPhi m + 2 - m) * (2 * floorPhi m + 2 - m) := by
  have hmq : m ≤ floorPhi m := le_floorPhi m
  have h2q : m ≤ 2 * floorPhi m := by omega
  have ⟨hs_lt, hs_gt⟩ := sqrt_five_sq_bounds m hm
  have hle_s : 2 * floorPhi m - m ≤ Nat.sqrt (5 * (m * m)) := by
    unfold floorPhi; omega
  have hge_s : Nat.sqrt (5 * (m * m)) + 1 ≤ 2 * floorPhi m + 2 - m := by
    unfold floorPhi; omega
  have h1 : (2 * floorPhi m - m) * (2 * floorPhi m - m) ≤
      Nat.sqrt (5 * (m * m)) * Nat.sqrt (5 * (m * m)) := Nat.mul_le_mul hle_s hle_s
  have h2 : (Nat.sqrt (5 * (m * m)) + 1) * (Nat.sqrt (5 * (m * m)) + 1) ≤
      (2 * floorPhi m + 2 - m) * (2 * floorPhi m + 2 - m) := Nat.mul_le_mul hge_s hge_s
  exact ⟨h2q, Nat.lt_of_le_of_lt h1 hs_lt, Nat.lt_of_lt_of_le hs_gt h2⟩

/-- Uniqueness of `floorPhi m`: any `q` satisfying `m ≤ 2*q` and
    `(2*q - m)^2 < 5m^2 < (2*q + 2 - m)^2` equals `floorPhi m`. -/
theorem eq_floorPhi_of_spec (m q : Nat) (hm : 1 ≤ m)
    (h1 : m ≤ 2 * q)
    (h2 : (2 * q - m) * (2 * q - m) < 5 * (m * m))
    (h3 : 5 * (m * m) < (2 * q + 2 - m) * (2 * q + 2 - m)) :
    q = floorPhi m := by
  have ⟨hf1, hf2, hf3⟩ := floorPhi_spec m hm
  rcases Nat.lt_trichotomy q (floorPhi m) with hlt | heq | hgt
  · have hle : 2 * q + 2 - m ≤ 2 * floorPhi m - m := by omega
    have hsq : (2 * q + 2 - m) * (2 * q + 2 - m) ≤ (2 * floorPhi m - m) * (2 * floorPhi m - m) :=
      Nat.mul_le_mul hle hle
    omega
  · exact heq
  · have hle : 2 * floorPhi m + 2 - m ≤ 2 * q - m := by omega
    have hsq : (2 * floorPhi m + 2 - m) * (2 * floorPhi m + 2 - m) ≤ (2 * q - m) * (2 * q - m) :=
      Nat.mul_le_mul hle hle
    omega

/-- Concrete small values of `floorPhi`, `floorPhiSq`, `floorInvPhi` proved directly from `eq_floorPhi_of_spec`. -/
theorem floorPhi_one : floorPhi 1 = 1 :=
  (eq_floorPhi_of_spec 1 1 (by omega) (by omega) (by omega) (by omega)).symm
theorem floorPhi_two : floorPhi 2 = 3 :=
  (eq_floorPhi_of_spec 2 3 (by omega) (by omega) (by omega) (by omega)).symm
theorem floorPhi_three : floorPhi 3 = 4 :=
  (eq_floorPhi_of_spec 3 4 (by omega) (by omega) (by omega) (by omega)).symm
theorem floorPhi_four : floorPhi 4 = 6 :=
  (eq_floorPhi_of_spec 4 6 (by omega) (by omega) (by omega) (by omega)).symm

theorem floorPhiSq_one : floorPhiSq 1 = 2 := by unfold floorPhiSq; rw [floorPhi_one]
theorem floorPhiSq_two : floorPhiSq 2 = 5 := by unfold floorPhiSq; rw [floorPhi_two]
theorem floorPhiSq_three : floorPhiSq 3 = 7 := by unfold floorPhiSq; rw [floorPhi_three]
theorem floorInvPhi_four : floorInvPhi 4 = 2 := by unfold floorInvPhi; rw [floorPhi_four]

/-- Helper: `(a.natAbs : Int) * (a.natAbs : Int) = a * a`. -/
theorem natAbs_mul_self_int (a : Int) : (a.natAbs : Int) * (a.natAbs : Int) = a * a := by
  cases a with
  | ofNat n => rfl
  | negSucc n =>
    show ((n + 1 : Nat) : Int) * ((n + 1 : Nat) : Int) = Int.negSucc n * Int.negSucc n
    grind

private theorem nat_lt_to_int {a b : Nat} (h : a < b) : (a : Int) < (b : Int) :=
  Int.ofNat_lt.mpr h

private theorem int_lt_to_nat {a b : Nat} (h : (a : Int) < (b : Int)) : a < b :=
  Int.ofNat_lt.mp h

/-- Key quadratic characterization of `j ≤ floorPhi k`:
    for all `k ≥ 1` and `j : Nat`,
    `j ≤ floorPhi k ↔ j * j < k * k + j * k`. -/
theorem le_floorPhi_iff (k j : Nat) (hk : 1 ≤ k) :
    j ≤ floorPhi k ↔ j * j < k * k + j * k := by
  have ⟨h1, h2, h3⟩ := floorPhi_spec k hk
  constructor
  · intro hj
    rcases Nat.lt_or_ge k (2 * j) with hjk | hjk
    · have hle : 2 * j - k ≤ 2 * floorPhi k - k := by omega
      have hsq : (2 * j - k) * (2 * j - k) < 5 * (k * k) :=
        Nat.lt_of_le_of_lt (Nat.mul_le_mul hle hle) h2
      have hcast : ((2 * j - k : Nat) : Int) * ((2 * j - k : Nat) : Int) <
          (5 : Int) * ((k : Int) * (k : Int)) := by
        simpa [Int.natCast_mul] using nat_lt_to_int hsq
      have hsub : ((2 * j - k : Nat) : Int) = 2 * (j : Int) - (k : Int) := by omega
      rw [hsub] at hcast
      have hint : (j : Int) * (j : Int) < (k : Int) * (k : Int) + (j : Int) * (k : Int) := by
        have : 4 * ((j : Int) * j - k * k - j * k) < 0 := by grind
        omega
      exact int_lt_to_nat (by simpa [Int.natCast_add, Int.natCast_mul] using hint)
    · have hjlt : j < k := by omega
      have hsq : j * j < k * k := Nat.mul_lt_mul_of_lt_of_lt hjlt hjlt
      omega
  · intro hquad
    rcases Nat.lt_or_ge (floorPhi k) j with hgt | hj
    · have hle : 2 * floorPhi k + 2 - k ≤ 2 * j - k := by omega
      have hsq : 5 * (k * k) < (2 * j - k) * (2 * j - k) :=
        Nat.lt_of_lt_of_le h3 (Nat.mul_le_mul hle hle)
      have hcast : (5 : Int) * ((k : Int) * (k : Int)) <
          ((2 * j - k : Nat) : Int) * ((2 * j - k : Nat) : Int) := by
        simpa [Int.natCast_mul] using nat_lt_to_int hsq
      have hsub : ((2 * j - k : Nat) : Int) = 2 * (j : Int) - (k : Int) := by omega
      rw [hsub] at hcast
      have hqi : (j : Int) * (j : Int) < (k : Int) * (k : Int) + (j : Int) * (k : Int) := by
        simpa [Int.natCast_add, Int.natCast_mul] using nat_lt_to_int hquad
      have : 0 < 4 * ((j : Int) * j - k * k - j * k) := by grind
      omega
    · exact hj

/-- Key quadratic characterization of `floorInvPhi j < k`:
    for all `j ≥ 1` and `k : Nat`,
    `floorInvPhi j < k ↔ j * j < k * k + j * k`. -/
theorem floorInvPhi_lt_iff (j k : Nat) (hj : 1 ≤ j) :
    floorInvPhi j < k ↔ j * j < k * k + j * k := by
  have hle : j ≤ floorPhi j := le_floorPhi j
  have ⟨h1, h2, h3⟩ := floorPhi_spec j hj
  unfold floorInvPhi
  constructor
  · intro hlt
    have hstep : 2 * floorPhi j + 2 - j ≤ 2 * k + j := by omega
    have hsq : 5 * (j * j) < (2 * k + j) * (2 * k + j) :=
      Nat.lt_of_lt_of_le h3 (Nat.mul_le_mul hstep hstep)
    have hcast : (5 : Int) * ((j : Int) * (j : Int)) <
        (2 * (k : Int) + (j : Int)) * (2 * (k : Int) + (j : Int)) := by
      simpa [Int.natCast_add, Int.natCast_mul] using nat_lt_to_int hsq
    have hint : (j : Int) * (j : Int) < (k : Int) * (k : Int) + (j : Int) * (k : Int) := by
      have : 0 < 4 * ((k : Int) * k + j * k - j * j) := by grind
      omega
    exact int_lt_to_nat (by simpa [Int.natCast_add, Int.natCast_mul] using hint)
  · intro hquad
    rcases Nat.lt_or_ge (floorPhi j - j) k with hlt | hge
    · exact hlt
    · have hstep : 2 * k + j ≤ 2 * floorPhi j - j := by omega
      have hsq : (2 * k + j) * (2 * k + j) < 5 * (j * j) :=
        Nat.lt_of_le_of_lt (Nat.mul_le_mul hstep hstep) h2
      have hcast : (2 * (k : Int) + (j : Int)) * (2 * (k : Int) + (j : Int)) <
          (5 : Int) * ((j : Int) * (j : Int)) := by
        simpa [Int.natCast_add, Int.natCast_mul] using nat_lt_to_int hsq
      have hqi : (j : Int) * (j : Int) < (k : Int) * (k : Int) + (j : Int) * (k : Int) := by
        simpa [Int.natCast_add, Int.natCast_mul] using nat_lt_to_int hquad
      have : 4 * ((k : Int) * k + j * k - j * j) < 0 := by grind
      omega

/-- Fundamental Galois connection between `floorPhi` and `floorInvPhi`:
    for all `k ≥ 1` and `j ≥ 1`, `j ≤ floorPhi k ↔ floorInvPhi j < k`. -/
theorem le_floorPhi_iff_floorInvPhi_lt (k j : Nat) (hk : 1 ≤ k) (hj : 1 ≤ j) :
    j ≤ floorPhi k ↔ floorInvPhi j < k := by
  rw [le_floorPhi_iff k j hk, floorInvPhi_lt_iff j k hj]

/-- Contrapositive form: for `k ≥ 1, j ≥ 1`, `floorPhi k < j ↔ k ≤ floorInvPhi j`. -/
theorem floorPhi_lt_iff_le_floorInvPhi (k j : Nat) (hk : 1 ≤ k) (hj : 1 ≤ j) :
    floorPhi k < j ↔ k ≤ floorInvPhi j := by
  have h := le_floorPhi_iff_floorInvPhi_lt k j hk hj
  omega

/-- Strict inequality: `m^2 + s^2 ≠ 3 * m * s` for `s ≥ 1` (since `(2m - 3s)^2 = 5s^2` is impossible). -/
theorem quad_three_ne (m s : Nat) (hs : 1 ≤ s) :
    m * m + s * s ≠ 3 * m * s := by
  intro heq
  have hcast : (m : Int) * (m : Int) + (s : Int) * (s : Int) = 3 * (m : Int) * (s : Int) := by
    have := congrArg (fun x : Nat => (x : Int)) heq
    simpa [Int.natCast_add, Int.natCast_mul] using this
  have hsq : (2 * (m : Int) - 3 * (s : Int)) * (2 * (m : Int) - 3 * (s : Int)) =
      5 * ((s : Int) * (s : Int)) := by grind
  have habs_i : ((Int.natAbs (2 * (m : Int) - 3 * s) : Nat) : Int) *
      ((Int.natAbs (2 * (m : Int) - 3 * s) : Nat) : Int) = 5 * ((s : Int) * (s : Int)) := by
    rw [natAbs_mul_self_int, hsq]
  have habs : (Int.natAbs (2 * (m : Int) - 3 * s)) * (Int.natAbs (2 * (m : Int) - 3 * s)) =
      5 * (s * s) := by
    apply Int.ofNat.inj
    simpa [Int.natCast_mul] using habs_i
  exact five_mul_sq_ne_sq s hs _ habs

/-- Fundamental Galois connection between `floorPhiSq` (`B`) and `m - floorInvPhi m`:
    for all `m ≥ 1` and `s ≥ 1`, `m - floorInvPhi m ≤ s ↔ m ≤ floorPhiSq s`. -/
theorem sub_floorInvPhi_le_iff_le_floorPhiSq (m s : Nat) (hm : 1 ≤ m) (hs : 1 ≤ s) :
    m - floorInvPhi m ≤ s ↔ m ≤ floorPhiSq s := by
  unfold floorPhiSq
  rcases Nat.lt_or_ge s m with hs_lt_m | hms
  · have hL : m - floorInvPhi m ≤ s ↔ m - s ≤ floorInvPhi m := by omega
    have hR : m ≤ s + floorPhi s ↔ m - s ≤ floorPhi s := by omega
    rw [hL, hR]
    have h1 : m - s ≤ floorInvPhi m ↔ ¬ (m * m < (m - s) * (m - s) + m * (m - s)) := by
      have := floorInvPhi_lt_iff m (m - s) hm
      omega
    have h2 : m - s ≤ floorPhi s ↔ (m - s) * (m - s) < s * s + (m - s) * s :=
      le_floorPhi_iff s (m - s) hs
    rw [h1, h2]
    have hne := quad_three_ne m s hs
    have hsub : ((m - s : Nat) : Int) = (m : Int) - (s : Int) := by omega
    constructor
    · intro hnot
      have hge : (m - s) * (m - s) + m * (m - s) ≤ m * m := by omega
      have hge_i : ((m : Int) - s) * (m - s) + m * (m - s) ≤ m * m := by
        have := Int.ofNat_le.mpr hge
        simp only [Int.natCast_add, Int.natCast_mul, hsub] at this
        exact this
      have hne_i : (m : Int) * m + s * s ≠ 3 * m * s := by
        intro h; apply hne; apply Int.ofNat.inj; simpa [Int.natCast_add, Int.natCast_mul] using h
      have hlt_i : ((m : Int) - s) * (m - s) < s * s + (m - s) * s := by grind
      apply int_lt_to_nat
      simp only [Int.natCast_add, Int.natCast_mul, hsub]
      exact hlt_i
    · intro hlt hlt2
      have hlt_i : ((m : Int) - s) * (m - s) < s * s + (m - s) * s := by
        have := nat_lt_to_int hlt
        simp only [Int.natCast_add, Int.natCast_mul, hsub] at this
        exact this
      have hlt2_i : (m : Int) * m < ((m : Int) - s) * (m - s) + m * (m - s) := by
        have := nat_lt_to_int hlt2
        simp only [Int.natCast_add, Int.natCast_mul, hsub] at this
        exact this
      grind
  · have h1 : m - floorInvPhi m ≤ s := by omega
    have h2 : m ≤ s + floorPhi s := by omega
    exact ⟨fun _ => h2, fun _ => h1⟩

/-- Basic upper bound: for `m ≥ 1`, `floorInvPhi m < m`. -/
theorem floorInvPhi_lt (m : Nat) (hm : 1 ≤ m) : floorInvPhi m < m := by
  unfold floorInvPhi
  have h1 := le_floorPhi m
  have h2 := floorPhi_lt_two_mul m hm
  omega

/-- For `m ≥ 2`, `1 ≤ floorInvPhi m`. -/
theorem one_le_floorInvPhi (m : Nat) (hm : 2 ≤ m) : 1 ≤ floorInvPhi m := by
  rcases Nat.lt_or_ge (floorInvPhi m) 1 with hlt | hge
  · have hq := (floorInvPhi_lt_iff m 1 (by omega)).mp hlt
    have hmm : 2 * m ≤ m * m := Nat.mul_le_mul_right m hm
    omega
  · exact hge

/-- For `m ≥ 5`, `m ≤ 2 * floorInvPhi m`. -/
theorem le_two_mul_floorInvPhi (m : Nat) (hm : 5 ≤ m) : m ≤ 2 * floorInvPhi m := by
  unfold floorInvPhi
  have h1 := le_floorPhi m
  have ⟨_, _, h3⟩ := floorPhi_spec m (by omega)
  rcases Nat.lt_or_ge (2 * (floorPhi m - m)) m with hlt | h
  · have hq_le : 2 * floorPhi m + 2 - m ≤ 2 * m + 1 := by omega
    have hsq : 5 * (m * m) < (2 * m + 1) * (2 * m + 1) :=
      Nat.lt_of_lt_of_le h3 (Nat.mul_le_mul hq_le hq_le)
    have hexp : (2 * m + 1) * (2 * m + 1) = 4 * (m * m) + 4 * m + 1 := by grind
    rw [hexp] at hsq
    have h5m : 5 * m ≤ m * m := Nat.mul_le_mul_right m hm
    omega
  · exact h

/-- `floorInvPhi` is monotone non-decreasing on positive integers. -/
theorem floorInvPhi_mono {a b : Nat} (ha : 1 ≤ a) (hab : a ≤ b) :
    floorInvPhi a ≤ floorInvPhi b := by
  have hb : 1 ≤ b := Nat.le_trans ha hab
  rcases Nat.lt_or_ge (floorInvPhi b) (floorInvPhi a) with hlt | h
  · have hq := (floorInvPhi_lt_iff b (floorInvPhi a) hb).mp hlt
    have hna : ¬ (a * a < floorInvPhi a * floorInvPhi a + a * floorInvPhi a) := by
      intro h
      have := (floorInvPhi_lt_iff a (floorInvPhi a) ha).mpr h
      omega
    have hca : floorInvPhi a < a := floorInvPhi_lt a ha
    have h1 : (b : Int) * b < (floorInvPhi a : Int) * floorInvPhi a + b * floorInvPhi a := by
      simpa [Int.natCast_add, Int.natCast_mul] using nat_lt_to_int hq
    have h2 : (floorInvPhi a : Int) * floorInvPhi a + a * floorInvPhi a ≤ (a : Int) * a := by
      have : floorInvPhi a * floorInvPhi a + a * floorInvPhi a ≤ a * a := by omega
      simpa [Int.natCast_add, Int.natCast_mul] using Int.ofNat_le.mpr this
    have hba : (a : Int) ≤ b := Int.ofNat_le.mpr hab
    have hca_i : (floorInvPhi a : Int) < a := nat_lt_to_int hca
    have hdiff : ((b : Int) - a) * (b + a - floorInvPhi a) ≥ 0 :=
      Int.mul_nonneg (by omega) (by omega)
    grind
  · exact h

/-- `floorInvPhi (m + 1) ≤ floorInvPhi m + 1` for all `m ≥ 1`. -/
theorem floorInvPhi_succ_le (m : Nat) (hm : 1 ≤ m) :
    floorInvPhi (m + 1) ≤ floorInvPhi m + 1 := by
  rcases Nat.lt_or_ge (floorInvPhi m + 1) (floorInvPhi (m + 1)) with hlt | h
  · have hnot1 : ¬ (floorInvPhi (m + 1) < floorInvPhi m + 2) := by omega
    have hq1 : ¬ ((m + 1) * (m + 1) <
        (floorInvPhi m + 2) * (floorInvPhi m + 2) + (m + 1) * (floorInvPhi m + 2)) := by
      intro h
      exact hnot1 ((floorInvPhi_lt_iff (m + 1) (floorInvPhi m + 2) (by omega)).mpr h)
    have hq2 : m * m < (floorInvPhi m + 1) * (floorInvPhi m + 1) + m * (floorInvPhi m + 1) :=
      (floorInvPhi_lt_iff m (floorInvPhi m + 1) hm).mp (by omega)
    have h1 : ((floorInvPhi m : Int) + 2) * (floorInvPhi m + 2) + (m + 1) * (floorInvPhi m + 2) ≤
        ((m : Int) + 1) * (m + 1) := by
      have : (floorInvPhi m + 2) * (floorInvPhi m + 2) + (m + 1) * (floorInvPhi m + 2) ≤
          (m + 1) * (m + 1) := by omega
      simpa [Int.natCast_add, Int.natCast_mul] using Int.ofNat_le.mpr this
    have h2 : (m : Int) * m < ((floorInvPhi m : Int) + 1) * (floorInvPhi m + 1) +
        m * (floorInvPhi m + 1) := by
      simpa [Int.natCast_add, Int.natCast_mul] using nat_lt_to_int hq2
    have hc_lt : (floorInvPhi m : Int) < m := nat_lt_to_int (floorInvPhi_lt m hm)
    have hlin : 3 * (floorInvPhi m : Int) + 4 ≤ (m : Int) := by grind
    have hpos1 : ((m : Int) - (3 * floorInvPhi m + 4)) *
        ((m : Int) + 2 * floorInvPhi m + 3) ≥ 0 :=
      Int.mul_nonneg (by omega) (by omega)
    have hpos2 : (floorInvPhi m : Int) * floorInvPhi m ≥ 0 :=
      Int.mul_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _)
    grind
  · exact h

/-- `floorInvPhi (m + 1) = floorInvPhi m + 1 ↔ ∃ t ≥ 1, floorPhi t = m` for `m ≥ 1`. -/
theorem floorInvPhi_succ_eq_iff (m : Nat) (hm : 1 ≤ m) :
    floorInvPhi (m + 1) = floorInvPhi m + 1 ↔ ∃ t, 1 ≤ t ∧ floorPhi t = m := by
  have hmono : floorInvPhi m ≤ floorInvPhi (m + 1) := floorInvPhi_mono hm (by omega)
  have hsucc := floorInvPhi_succ_le m hm
  constructor
  · intro heq
    have ht1 : 1 ≤ floorInvPhi (m + 1) := one_le_floorInvPhi (m + 1) (by omega)
    refine ⟨floorInvPhi (m + 1), ht1, ?_⟩
    have hge : m ≤ floorPhi (floorInvPhi (m + 1)) :=
      (le_floorPhi_iff_floorInvPhi_lt (floorInvPhi (m + 1)) m ht1 hm).mpr (by omega)
    have hlt : floorPhi (floorInvPhi (m + 1)) < m + 1 :=
      (floorPhi_lt_iff_le_floorInvPhi (floorInvPhi (m + 1)) (m + 1) ht1 (by omega)).mpr (Nat.le_refl _)
    omega
  · rintro ⟨t, ht1, hft⟩
    have h1 : floorInvPhi m < t := (le_floorPhi_iff_floorInvPhi_lt t m ht1 hm).mp (by omega)
    have h2 : t ≤ floorInvPhi (m + 1) :=
      (floorPhi_lt_iff_le_floorInvPhi t (m + 1) ht1 (by omega)).mp (by omega)
    omega

/-- `floorInvPhi (m + 1) = floorInvPhi m ↔ ∃ t ≥ 1, floorPhiSq t = m` for `m ≥ 1`. -/
theorem floorInvPhi_succ_eq_self_iff (m : Nat) (hm : 1 ≤ m) :
    floorInvPhi (m + 1) = floorInvPhi m ↔ ∃ t, 1 ≤ t ∧ floorPhiSq t = m := by
  have hmono : floorInvPhi m ≤ floorInvPhi (m + 1) := floorInvPhi_mono hm (by omega)
  have hsucc := floorInvPhi_succ_le m hm
  have hlt_m := floorInvPhi_lt m hm
  constructor
  · intro heq
    have ht1 : 1 ≤ m - floorInvPhi m := by omega
    refine ⟨m - floorInvPhi m, ht1, ?_⟩
    have hge : m ≤ floorPhiSq (m - floorInvPhi m) :=
      (sub_floorInvPhi_le_iff_le_floorPhiSq m (m - floorInvPhi m) hm ht1).mp (Nat.le_refl _)
    have hlt : ¬ (m + 1 ≤ floorPhiSq (m - floorInvPhi m)) := by
      intro hle
      have := (sub_floorInvPhi_le_iff_le_floorPhiSq (m + 1) (m - floorInvPhi m) (by omega) ht1).mpr hle
      omega
    omega
  · rintro ⟨t, ht1, hbt⟩
    have h1 : m - floorInvPhi m ≤ t := (sub_floorInvPhi_le_iff_le_floorPhiSq m t hm ht1).mpr (by omega)
    have h2 : ¬ (m + 1 - floorInvPhi (m + 1) ≤ t) := by
      intro hle
      have := (sub_floorInvPhi_le_iff_le_floorPhiSq (m + 1) t (by omega) ht1).mp hle
      omega
    omega

/-- Beatty partition theorem for Wythoff sequences `floorPhi` (A000201) and `floorPhiSq` (A001950):
    every positive integer `m ≥ 1` belongs to exactly one of the two ranges. -/
theorem beatty_partition (m : Nat) (hm : 1 ≤ m) :
    (¬ ∃ s, 1 ≤ s ∧ floorPhi s = m) ↔ (∃ t, 1 ≤ t ∧ floorPhiSq t = m) := by
  have hmono : floorInvPhi m ≤ floorInvPhi (m + 1) := floorInvPhi_mono hm (by omega)
  have hsucc := floorInvPhi_succ_le m hm
  rw [← floorInvPhi_succ_eq_iff m hm, ← floorInvPhi_succ_eq_self_iff m hm]
  omega

/-- Step bounds for `floorPhiSq`: `floorPhiSq s + 2 ≤ floorPhiSq (s + 1) ≤ floorPhiSq s + 3` for `s ≥ 1`. -/
theorem floorPhiSq_step_bounds (s : Nat) (hs : 1 ≤ s) :
    floorPhiSq s + 2 ≤ floorPhiSq (s + 1) ∧ floorPhiSq (s + 1) ≤ floorPhiSq s + 3 := by
  have h1 : floorInvPhi s ≤ floorInvPhi (s + 1) := floorInvPhi_mono hs (by omega)
  have h2 := floorInvPhi_succ_le s hs
  have hls := le_floorPhi s
  have hls1 := le_floorPhi (s + 1)
  unfold floorPhiSq
  unfold floorInvPhi at h1 h2
  omega

/-- Strict monotonicity of `floorPhiSq` on positive integers. -/
theorem floorPhiSq_strictMono {a b : Nat} (ha : 1 ≤ a) (hab : a < b) :
    floorPhiSq a < floorPhiSq b := by
  induction b with
  | zero => omega
  | succ b ih =>
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hab) with rfl | hlt
    · have ⟨h1, _⟩ := floorPhiSq_step_bounds a ha
      omega
    · have hprev := ih hlt
      have ⟨h1, _⟩ := floorPhiSq_step_bounds b (by omega)
      omega

/-- `floorPhiSq (s + 1) = floorPhiSq s + 3 ↔ ∃ t ≥ 1, floorPhi t = s` for `s ≥ 1`. -/
theorem floorPhiSq_step_three_iff (s : Nat) (hs : 1 ≤ s) :
    floorPhiSq (s + 1) = floorPhiSq s + 3 ↔ ∃ t, 1 ≤ t ∧ floorPhi t = s := by
  have hls := le_floorPhi s
  have hls1 := le_floorPhi (s + 1)
  have heq : floorPhiSq (s + 1) = floorPhiSq s + 3 ↔ floorInvPhi (s + 1) = floorInvPhi s + 1 := by
    unfold floorPhiSq floorInvPhi
    omega
  rw [heq, floorInvPhi_succ_eq_iff s hs]

/-- Wythoff compound identity: `floorPhi (floorPhi t + 1) = floorPhiSq t + 1` for all `t ≥ 1`. -/
theorem floorPhi_succ_floorPhi (t : Nat) (ht : 1 ≤ t) :
    floorPhi (floorPhi t + 1) = floorPhiSq t + 1 := by
  have ha1 : 1 ≤ floorPhi t + 1 := by omega
  have hta : t ≤ floorPhi t := le_floorPhi t
  have ha_lt : floorPhi t < 2 * t := floorPhi_lt_two_mul t ht
  have ⟨_, hlow, hhigh⟩ := floorPhi_spec t ht
  have hlow_i : (2 * (floorPhi t : Int) - t) * (2 * floorPhi t - t) < 5 * ((t : Int) * t) := by
    have hsub : ((2 * floorPhi t - t : Nat) : Int) = 2 * (floorPhi t : Int) - t := by omega
    have := nat_lt_to_int hlow
    simp only [Int.natCast_mul, hsub] at this
    exact this
  have hhigh_i : 5 * ((t : Int) * t) <
      (2 * (floorPhi t : Int) + 2 - t) * (2 * floorPhi t + 2 - t) := by
    have hsub : ((2 * floorPhi t + 2 - t : Nat) : Int) = 2 * (floorPhi t : Int) + 2 - t := by omega
    have := nat_lt_to_int hhigh
    simp only [Int.natCast_mul, hsub] at this
    exact this
  have hge : floorPhiSq t + 1 ≤ floorPhi (floorPhi t + 1) := by
    rw [le_floorPhi_iff (floorPhi t + 1) (floorPhiSq t + 1) ha1]
    unfold floorPhiSq
    have h_i : ((t : Int) + floorPhi t + 1) * (t + floorPhi t + 1) <
        (floorPhi t + 1) * (floorPhi t + 1) + (t + floorPhi t + 1) * (floorPhi t + 1) := by
      grind
    apply int_lt_to_nat
    simpa [Int.natCast_add, Int.natCast_mul] using h_i
  have hlt : ¬ (floorPhiSq t + 2 ≤ floorPhi (floorPhi t + 1)) := by
    rw [le_floorPhi_iff (floorPhi t + 1) (floorPhiSq t + 2) ha1]
    unfold floorPhiSq
    intro hbad
    have hbad_i : ((t : Int) + floorPhi t + 2) * (t + floorPhi t + 2) <
        (floorPhi t + 1) * (floorPhi t + 1) + (t + floorPhi t + 2) * (floorPhi t + 1) := by
      simpa [Int.natCast_add, Int.natCast_mul] using nat_lt_to_int hbad
    have ha_lt_i : (floorPhi t : Int) < 2 * t := by
      simpa [Int.natCast_mul] using nat_lt_to_int ha_lt
    have ht_i : (1 : Int) ≤ t := Int.ofNat_le.mpr ht
    grind
  omega

/-- Corollary for OEIS A134859: `floorPhiSq (floorPhi t + 1) = floorPhi t + floorPhiSq t + 2` for `t ≥ 1`. -/
theorem floorPhiSq_succ_floorPhi (t : Nat) (ht : 1 ≤ t) :
    floorPhiSq (floorPhi t + 1) = floorPhi t + floorPhiSq t + 2 := by
  unfold floorPhiSq
  rw [floorPhi_succ_floorPhi t ht]
  unfold floorPhiSq
  omega

/-! ## Section 2: List Counting & Interval Helpers -/

theorem mem_range'_iff {s n x : Nat} :
    x ∈ List.range' s n ↔ s ≤ x ∧ x < s + n := by
  rw [List.mem_range']
  constructor
  · rintro ⟨i, hi, rfl⟩; omega
  · rintro ⟨h1, h2⟩; exact ⟨x - s, by omega, by omega⟩

theorem range'_add (s a b : Nat) :
    List.range' s (a + b) = List.range' s a ++ List.range' (s + a) b := by
  have h := List.range'_append (s := s) (m := a) (n := b) (step := 1)
  simpa only [Nat.one_mul] using h.symm

theorem filter_range'_eq_nil {s n : Nat} {p : Nat → Bool}
    (h : ∀ x, s ≤ x → x < s + n → p x = false) :
    (List.range' s n).filter p = [] := by
  induction n generalizing s with
  | zero => simp
  | succ n ih =>
    rw [List.range'_succ, List.filter_cons]
    have hs : p s = false := h s (Nat.le_refl s) (by omega)
    rw [hs]
    exact ih (fun x h1 h2 => h x (by omega) (by omega))

theorem filter_range'_eq_self {s n : Nat} {p : Nat → Bool}
    (h : ∀ x, s ≤ x → x < s + n → p x = true) :
    (List.range' s n).filter p = List.range' s n := by
  induction n generalizing s with
  | zero => simp
  | succ n ih =>
    rw [List.range'_succ, List.filter_cons]
    have hs : p s = true := h s (Nat.le_refl s) (by omega)
    rw [hs]
    exact congrArg (List.cons s) (ih (fun x h1 h2 => h x (by omega) (by omega)))

/-- If `p x` holds on `[s, s+n)` precisely for `lo ≤ x < hi` (with `s ≤ lo ≤ hi ≤ s + n`),
    then `(List.range' s n).filter p = List.range' lo (hi - lo)`. -/
theorem filter_range'_interval {s n lo hi : Nat} {p : Nat → Bool}
    (h1 : s ≤ lo) (h2 : lo ≤ hi) (h3 : hi ≤ s + n)
    (hp : ∀ x, s ≤ x → x < s + n → p x = decide (lo ≤ x ∧ x < hi)) :
    (List.range' s n).filter p = List.range' lo (hi - lo) := by
  have hsplit1 : n = (lo - s) + ((hi - lo) + (s + n - hi)) := by omega
  rw [hsplit1, range'_add, range'_add]
  simp only [List.filter_append]
  have hmid_start : s + (lo - s) = lo := by omega
  have hright_start : lo + (hi - lo) = hi := by omega
  rw [hmid_start, hright_start]
  have hleft : (List.range' s (lo - s)).filter p = [] :=
    filter_range'_eq_nil (fun x hx1 hx2 => by
      rw [hp x hx1 (by omega)]
      simp only [decide_eq_false_iff_not]; omega)
  have hmid : (List.range' lo (hi - lo)).filter p = List.range' lo (hi - lo) :=
    filter_range'_eq_self (fun x hx1 hx2 => by
      rw [hp x (by omega) (by omega)]
      simp only [decide_eq_true_eq]; omega)
  have hright : (List.range' hi (s + n - hi)).filter p = [] :=
    filter_range'_eq_nil (fun x hx1 hx2 => by
      rw [hp x (by omega) (by omega)]
      simp only [decide_eq_false_iff_not]; omega)
  rw [hleft, hmid, hright]
  simp

/-- Counting version of `filter_range'_interval`. -/
theorem countP_range'_interval {s n lo hi : Nat} {p : Nat → Bool}
    (h1 : s ≤ lo) (h2 : lo ≤ hi) (h3 : hi ≤ s + n)
    (hp : ∀ x, s ≤ x → x < s + n → p x = decide (lo ≤ x ∧ x < hi)) :
    (List.range' s n).countP p = hi - lo := by
  rw [List.countP_eq_length_filter, filter_range'_interval h1 h2 h3 hp, List.length_range']

/-! ## Section 3: Inductive Definition of Finite Linear Jaco Graphs `J_n(1)` -/

/-- Bounded-domain counter used for well-founded strong recursion on `Nat`. -/
def countBelow : (m : Nat) → ((k : Nat) → k < m → Bool) → Nat
  | 0, _ => 0
  | m + 1, p =>
    (if p m (Nat.lt_succ_self m) then 1 else 0) +
    countBelow m (fun k hk => p k (Nat.lt_trans hk (Nat.lt_succ_self m)))

theorem countBelow_eq_countP (m : Nat) (p : Nat → Bool) :
    countBelow m (fun k _ => p k) = (List.range' 0 m).countP p := by
  induction m with
  | zero => simp [countBelow]
  | succ m ih =>
    rw [countBelow, ih, List.range'_concat, List.countP_append]
    simp only [Nat.one_mul, Nat.zero_add, List.countP_cons, List.countP_nil]
    omega

/-- The right-reach `r(i) = 2i - d^-(i)` of vertex `v_i` in the infinite linear Jaco graph `J_∞(1)`,
    defined directly from the inductive rule:
    `d^-(i) = |{k ∈ {1, ..., i-1} | i ≤ r(k)}|`, `r(i) = 2i - d^-(i)`. -/
def reach (i : Nat) : Nat :=
  2 * i - countBelow i (fun k _ => decide (1 ≤ k ∧ i ≤ reach k))
termination_by i

/-- In-degree `d^-(i)` of vertex `v_i` in `J_∞(1)` (and hence in `J_n(1)` for all `n ≥ i`). -/
def inDegree (i : Nat) : Nat :=
  (List.range' 1 (i - 1)).countP (fun k => decide (i ≤ reach k))

/-- `reach i = 2 * i - inDegree i` for all `i ≥ 1`. -/
theorem reach_eq_sub_inDegree (i : Nat) (hi : 1 ≤ i) :
    reach i = 2 * i - inDegree i := by
  rw [reach, countBelow_eq_countP]
  unfold inDegree
  cases i with
  | zero => omega
  | succ m =>
    rw [List.range'_succ, List.countP_cons]
    simp only [Nat.not_le.mpr (Nat.zero_lt_one), false_and, decide_false, Bool.false_eq_true,
      ↓reduceIte, Nat.add_zero, Nat.add_sub_cancel]
    have hcongr : (List.range' 1 m).countP (fun k => decide (1 ≤ k ∧ m + 1 ≤ reach k)) =
        (List.range' 1 m).countP (fun k => decide (m + 1 ≤ reach k)) := by
      rw [List.countP_eq_length_filter, List.countP_eq_length_filter]
      congr 1
      apply List.filter_congr
      intro x hx
      rw [mem_range'_iff] at hx
      have hx1 : 1 ≤ x := hx.1
      simp [hx1]
    rw [hcongr]

/-- **Theorem 1 (Closed form of `reach`)**:
    For every `i ≥ 1`, `reach i = floorPhi (i + 1) - 1`. -/
theorem jaco_reach_eq (i : Nat) (hi : 1 ≤ i) :
    reach i = floorPhi (i + 1) - 1 := by
  rw [reach_eq_sub_inDegree i hi]
  have hind : inDegree i = i - floorInvPhi (i + 1) := by
    unfold inDegree
    have hlo1 : 1 ≤ floorInvPhi (i + 1) := one_le_floorInvPhi (i + 1) (by omega)
    have hlo2 : floorInvPhi (i + 1) ≤ i := by
      have := floorInvPhi_lt (i + 1) (by omega)
      omega
    exact countP_range'_interval (s := 1) (n := i - 1)
      (lo := floorInvPhi (i + 1)) (hi := i)
      hlo1 hlo2 (by omega)
      (p := fun k => decide (i ≤ reach k))
      (fun k hk1 hk2 => by
        have hklt : k < i := by omega
        have hrec : reach k = floorPhi (k + 1) - 1 := jaco_reach_eq k hk1
        rw [hrec]
        have hfk : 1 ≤ floorPhi (k + 1) := by
          have := le_floorPhi (k + 1); omega
        have hiff : i ≤ floorPhi (k + 1) - 1 ↔ floorInvPhi (i + 1) ≤ k ∧ k < i := by
          have h1 : i ≤ floorPhi (k + 1) - 1 ↔ i + 1 ≤ floorPhi (k + 1) := by omega
          rw [h1, le_floorPhi_iff_floorInvPhi_lt (k + 1) (i + 1) (by omega) (by omega)]
          omega
        exact decide_eq_decide.mpr hiff)
  rw [hind]
  unfold floorInvPhi
  have hle1 : i + 1 ≤ floorPhi (i + 1) := le_floorPhi (i + 1)
  have hlt1 : floorPhi (i + 1) < 2 * (i + 1) := floorPhi_lt_two_mul (i + 1) (by omega)
  omega
termination_by i

/-- Closed form of `inDegree i`: for all `i ≥ 1`, `inDegree i = i - floorInvPhi (i + 1)`. -/
theorem jaco_inDegree_eq (i : Nat) (hi : 1 ≤ i) :
    inDegree i = i - floorInvPhi (i + 1) := by
  have hr := jaco_reach_eq i hi
  have hsub := reach_eq_sub_inDegree i hi
  have hin_le : inDegree i ≤ i - 1 := by
    unfold inDegree
    have := List.countP_le_length (l := List.range' 1 (i - 1)) (p := fun k => decide (i ≤ reach k))
    rw [List.length_range'] at this
    exact this
  unfold floorInvPhi
  have hle1 := le_floorPhi (i + 1)
  omega

/-- Every vertex `v_i` (`i ≥ 1`) reaches strictly past itself: `i < reach i`. -/
theorem lt_reach (i : Nat) (hi : 1 ≤ i) : i < reach i := by
  rw [jaco_reach_eq i hi]
  have h1 : 1 ≤ floorInvPhi (i + 1) := one_le_floorInvPhi (i + 1) (by omega)
  unfold floorInvPhi at h1
  omega

/-- Adjacency predicate of the finite linear Jaco graph `J_n(1)` on `{1, ..., n}`. -/
def jacoAdj (n i j : Nat) : Bool :=
  decide (1 ≤ i ∧ i ≤ n ∧ 1 ≤ j ∧ j ≤ n ∧
    ((i < j ∧ j ≤ reach i) ∨ (j < i ∧ i ≤ reach j)))

/-- `jacoAdj n` is symmetric (undirected graph). -/
theorem jacoAdj_symm (n i j : Nat) : jacoAdj n i j = jacoAdj n j i := by
  unfold jacoAdj
  apply decide_eq_decide.mpr
  constructor
  · rintro ⟨h1, h2, h3, h4, h5 | h5⟩
    · exact ⟨h3, h4, h1, h2, Or.inr h5⟩
    · exact ⟨h3, h4, h1, h2, Or.inl h5⟩
  · rintro ⟨h1, h2, h3, h4, h5 | h5⟩
    · exact ⟨h3, h4, h1, h2, Or.inr h5⟩
    · exact ⟨h3, h4, h1, h2, Or.inl h5⟩

/-- `jacoAdj n` is irreflexive (simple graph, no self-loops). -/
theorem jacoAdj_irrefl (n i : Nat) : jacoAdj n i i = false := by
  unfold jacoAdj
  simp

/-- Degree of vertex `v_i` in the finite linear Jaco graph `J_n(1)`. -/
def jacoDeg (n i : Nat) : Nat :=
  (List.range' 1 n).countP (fun j => jacoAdj n i j)

/-- Explicit formula for `jacoDeg n i` from the adjacency definition:
    for `1 ≤ i ≤ n`, `jacoDeg n i = inDegree i + (min (reach i) n - i)`. -/
theorem jacoDeg_eq_in_add_out (n i : Nat) (hi : 1 ≤ i) (hin : i ≤ n) :
    jacoDeg n i = inDegree i + (min (reach i) n - i) := by
  unfold jacoDeg
  have hrange : List.range' 1 n =
      List.range' 1 (i - 1) ++ (List.range' i 1 ++ List.range' (i + 1) (n - i)) := by
    have hsplit : n = (i - 1) + (1 + (n - i)) := by omega
    conv => lhs; rw [hsplit, range'_add, range'_add]
    have h1s : 1 + (i - 1) = i := by omega
    rw [h1s]
  rw [hrange]
  simp only [List.countP_append]
  have hleft : (List.range' 1 (i - 1)).countP (fun j => jacoAdj n i j) = inDegree i := by
    unfold inDegree
    rw [List.countP_eq_length_filter, List.countP_eq_length_filter]
    congr 1
    apply List.filter_congr
    intro j hj
    rw [mem_range'_iff] at hj
    unfold jacoAdj
    apply decide_eq_decide.mpr
    omega
  have hmid : (List.range' i 1).countP (fun j => jacoAdj n i j) = 0 := by
    simp [jacoAdj_irrefl]
  have hright : (List.range' (i + 1) (n - i)).countP (fun j => jacoAdj n i j) =
      min (reach i) n - i := by
    have hri : i < reach i := lt_reach i hi
    have hcnt := countP_range'_interval (s := i + 1) (n := n - i)
      (lo := i + 1) (hi := min (reach i) n + 1)
      (Nat.le_refl _) (by omega) (by omega)
      (p := fun j => jacoAdj n i j)
      (fun j hj1 hj2 => by
        unfold jacoAdj
        apply decide_eq_decide.mpr
        omega)
    omega
  rw [hleft, hmid, hright]
  omega

/-- For `1 ≤ i`, `reach i ≤ n ↔ i ≤ floorInvPhi (n + 2) - 1`. -/
theorem reach_le_iff (n i : Nat) (hi : 1 ≤ i) :
    reach i ≤ n ↔ i ≤ floorInvPhi (n + 2) - 1 := by
  rw [jaco_reach_eq i hi]
  have h1 : 1 ≤ floorPhi (i + 1) := by have := le_floorPhi (i + 1); omega
  have h2 : floorPhi (i + 1) - 1 ≤ n ↔ floorPhi (i + 1) < n + 2 := by omega
  rw [h2, floorPhi_lt_iff_le_floorInvPhi (i + 1) (n + 2) (by omega) (by omega)]
  have h3 : 1 ≤ floorInvPhi (n + 2) := one_le_floorInvPhi (n + 2) (by omega)
  omega

/-- Piecewise exact formula for `jacoDeg n i` (`1 ≤ i ≤ n`):
    - if `i ≤ floorInvPhi (n + 2) - 1`, then `jacoDeg n i = i`;
    - if `i > floorInvPhi (n + 2) - 1`, then `jacoDeg n i = n - floorInvPhi (i + 1)`. -/
theorem jacoDeg_formula (n i : Nat) (hi : 1 ≤ i) (hin : i ≤ n) :
    jacoDeg n i =
      if i ≤ floorInvPhi (n + 2) - 1 then i else n - floorInvPhi (i + 1) := by
  rw [jacoDeg_eq_in_add_out n i hi hin]
  by_cases h : i ≤ floorInvPhi (n + 2) - 1
  · simp only [h, ↓reduceIte]
    have hrle : reach i ≤ n := (reach_le_iff n i hi).mpr h
    have hmin : min (reach i) n = reach i := Nat.min_eq_left hrle
    rw [hmin, reach_eq_sub_inDegree i hi]
    have hin_le : inDegree i ≤ i := by
      rw [jaco_inDegree_eq i hi]; omega
    omega
  · simp only [h, ↓reduceIte]
    have hrgt : n < reach i := by
      rcases Nat.lt_or_ge n (reach i) with hlt | hle
      · exact hlt
      · exact absurd ((reach_le_iff n i hi).mp hle) h
    have hmin : min (reach i) n = n := Nat.min_eq_right (Nat.le_of_lt hrgt)
    rw [hmin, jaco_inDegree_eq i hi]
    have hfl : floorInvPhi (i + 1) ≤ i := by
      have := floorInvPhi_lt (i + 1) (by omega); omega
    omega

/-! ## Section 4: Maximum Degree `Δ(J_n(1))` and Exact Structure of the Δ-set `X(n)` -/

/-- Maximum degree `Δ(J_n(1))`. -/
def jacoMaxDeg (n : Nat) : Nat :=
  ((List.range' 1 n).map (jacoDeg n)).foldl max 0

/-- The Δ-set (Jaconian set) `X(n) = {i ∈ {1, ..., n} | deg_{J_n(1)}(v_i) = Δ(J_n(1))}`. -/
def deltaSet (n : Nat) : List Nat :=
  (List.range' 1 n).filter (fun i => decide (jacoDeg n i = jacoMaxDeg n))

/-- Membership characterization of `deltaSet n`. -/
theorem mem_deltaSet_iff (n i : Nat) :
    i ∈ deltaSet n ↔ 1 ≤ i ∧ i ≤ n ∧ jacoDeg n i = jacoMaxDeg n := by
  unfold deltaSet
  rw [List.mem_filter, mem_range'_iff]
  simp only [decide_eq_true_eq]
  omega

/-- Foldl-max helpers. -/
theorem foldl_max_le (l : List Nat) (init M : Nat)
    (hinit : init ≤ M) (hall : ∀ x ∈ l, x ≤ M) :
    l.foldl max init ≤ M := by
  induction l generalizing init with
  | nil => exact hinit
  | cons a t ih =>
    simp only [List.foldl_cons]
    apply ih
    · have ha : a ≤ M := hall a (List.mem_cons_self ..)
      omega
    · intro x hx
      exact hall x (List.mem_cons_of_mem a hx)

theorem le_foldl_max_init (l : List Nat) (init : Nat) : init ≤ l.foldl max init := by
  induction l generalizing init with
  | nil => exact Nat.le_refl init
  | cons a t ih =>
    simp only [List.foldl_cons]
    have h1 : init ≤ max init a := by omega
    exact Nat.le_trans h1 (ih (max init a))

theorem mem_le_foldl_max (l : List Nat) (init x : Nat) (hx : x ∈ l) :
    x ≤ l.foldl max init := by
  induction l generalizing init with
  | nil => cases hx
  | cons a t ih =>
    simp only [List.foldl_cons]
    cases hx with
    | head =>
      have h1 : x ≤ max init x := by omega
      exact Nat.le_trans h1 (le_foldl_max_init t (max init x))
    | tail _ hmem =>
      exact ih (max init a) hmem

/-- Key bound: for `n ≥ 2`, letting `M = floorInvPhi (n + 2) - 1`,
    we have `1 ≤ M < n` and `n - M ≤ floorInvPhi (M + 2)`. -/
theorem key_M_bounds (n : Nat) (hn : 2 ≤ n) :
    1 ≤ floorInvPhi (n + 2) - 1 ∧
    floorInvPhi (n + 2) - 1 < n ∧
    n - (floorInvPhi (n + 2) - 1) ≤ floorInvPhi (floorInvPhi (n + 2) - 1 + 2) := by
  have h1 : 2 ≤ floorInvPhi (n + 2) := by
    have hmono := floorInvPhi_mono (a := 4) (b := n + 2) (by omega) (by omega)
    rw [floorInvPhi_four] at hmono
    exact hmono
  have hlt : floorInvPhi (n + 2) < n + 1 := by
    rw [floorInvPhi_lt_iff (n + 2) (n + 1) (by omega)]
    have h_i : ((n : Int) + 2) * (n + 2) < (n + 1) * (n + 1) + (n + 2) * (n + 1) := by
      have hn_i : (2 : Int) ≤ n := Int.ofNat_le.mpr hn
      grind
    apply int_lt_to_nat
    simpa [Int.natCast_add, Int.natCast_mul] using h_i
  have hM1 : 1 ≤ floorInvPhi (n + 2) - 1 := by omega
  have hMn : floorInvPhi (n + 2) - 1 < n := by omega
  have hstep : n - (floorInvPhi (n + 2) - 1) ≤ floorInvPhi (floorInvPhi (n + 2) - 1 + 2) := by
    have hfm_lt : floorInvPhi (n + 2) < n + 2 := floorInvPhi_lt (n + 2) (by omega)
    have hs1 : 1 ≤ (n + 2 - floorInvPhi (n + 2)) - 1 := by omega
    have hnot_le : ¬ ((n + 2) - floorInvPhi (n + 2) ≤ (n + 2 - floorInvPhi (n + 2)) - 1) := by omega
    have hB_lt : floorPhiSq ((n + 2 - floorInvPhi (n + 2)) - 1) < n + 2 := by
      have hiff := sub_floorInvPhi_le_iff_le_floorPhiSq (n + 2)
        ((n + 2 - floorInvPhi (n + 2)) - 1) (by omega) hs1
      omega
    have hA_lt : floorPhi ((n + 2 - floorInvPhi (n + 2)) - 1) < floorInvPhi (n + 2) - 1 + 2 := by
      unfold floorPhiSq at hB_lt
      omega
    have hle_inv := (floorPhi_lt_iff_le_floorInvPhi
      ((n + 2 - floorInvPhi (n + 2)) - 1) (floorInvPhi (n + 2) - 1 + 2) hs1 (by omega)).mp hA_lt
    omega
  exact ⟨hM1, hMn, hstep⟩

/-- **Theorem 2 (Maximum degree of `J_n(1)`, Conjecture 2.2 / OEIS A319433)**:
    For all `n ≥ 2`, `jacoMaxDeg n = floorInvPhi (n + 2) - 1`. -/
theorem jaco_maxDeg_eq (n : Nat) (hn : 2 ≤ n) :
    jacoMaxDeg n = floorInvPhi (n + 2) - 1 := by
  have ⟨hM1, hMn, hbound⟩ := key_M_bounds n hn
  have hle : jacoMaxDeg n ≤ floorInvPhi (n + 2) - 1 := by
    unfold jacoMaxDeg
    apply foldl_max_le
    · omega
    · intro x hx
      rw [List.mem_map] at hx
      obtain ⟨i, hi_mem, rfl⟩ := hx
      rw [mem_range'_iff] at hi_mem
      have hi1 : 1 ≤ i := hi_mem.1
      have hin : i ≤ n := by omega
      rw [jacoDeg_formula n i hi1 hin]
      by_cases hleM : i ≤ floorInvPhi (n + 2) - 1
      · simp only [hleM, ↓reduceIte]
      · simp only [hleM, ↓reduceIte]
        have hmono : floorInvPhi (floorInvPhi (n + 2) - 1 + 2) ≤ floorInvPhi (i + 1) :=
          floorInvPhi_mono (by omega) (by omega)
        omega
  have hge : floorInvPhi (n + 2) - 1 ≤ jacoMaxDeg n := by
    unfold jacoMaxDeg
    have hM_deg : jacoDeg n (floorInvPhi (n + 2) - 1) = floorInvPhi (n + 2) - 1 := by
      rw [jacoDeg_formula n (floorInvPhi (n + 2) - 1) hM1 (by omega)]
      simp
    rw [← hM_deg]
    apply mem_le_foldl_max
    rw [List.mem_map]
    refine ⟨floorInvPhi (n + 2) - 1, ?_, rfl⟩
    rw [mem_range'_iff]
    omega
  omega

/-- **Theorem 3 (Exact interval form of the Δ-set `X(n)`)**:
    For all `n ≥ 3`, letting `M = floorInvPhi (n + 2) - 1` and `s = (n + 2) - floorInvPhi (n + 2)`,
    the Δ-set `X(n)` is precisely the consecutive integer interval
    `List.range' M (floorPhi s - M)`. -/
theorem deltaSet_eq_range' (n : Nat) (hn : 3 ≤ n) :
    deltaSet n = List.range' (floorInvPhi (n + 2) - 1)
      (floorPhi (n + 2 - floorInvPhi (n + 2)) - (floorInvPhi (n + 2) - 1)) := by
  have ⟨hM1, hMn, hbound⟩ := key_M_bounds n (by omega)
  have hmax : jacoMaxDeg n = floorInvPhi (n + 2) - 1 := jaco_maxDeg_eq n (by omega)
  have hfm_lt : floorInvPhi (n + 2) < n + 2 := floorInvPhi_lt (n + 2) (by omega)
  have hs_pos : 1 ≤ n + 2 - floorInvPhi (n + 2) := by omega
  have hB_ge : n + 2 ≤ floorPhiSq (n + 2 - floorInvPhi (n + 2)) :=
    (sub_floorInvPhi_le_iff_le_floorPhiSq (n + 2) (n + 2 - floorInvPhi (n + 2))
      (by omega) hs_pos).mp (Nat.le_refl _)
  have hA_ge : floorInvPhi (n + 2) ≤ floorPhi (n + 2 - floorInvPhi (n + 2)) := by
    unfold floorPhiSq at hB_ge
    omega
  have hs_le_fm : n + 2 - floorInvPhi (n + 2) ≤ floorInvPhi (n + 2) := by
    have := le_two_mul_floorInvPhi (n + 2) (by omega)
    omega
  have hA_lt : floorPhi (n + 2 - floorInvPhi (n + 2)) < n + 2 :=
    (floorPhi_lt_iff_le_floorInvPhi (n + 2 - floorInvPhi (n + 2)) (n + 2) hs_pos (by omega)).mpr hs_le_fm
  unfold deltaSet
  rw [hmax]
  exact filter_range'_interval (s := 1) (n := n)
    (lo := floorInvPhi (n + 2) - 1) (hi := floorPhi (n + 2 - floorInvPhi (n + 2)))
    hM1 (by omega) (by omega)
    (fun i hi1 hi2 => by
      have hin : i ≤ n := by omega
      rw [jacoDeg_formula n i hi1 hin]
      apply decide_eq_decide.mpr
      by_cases hiM : i ≤ floorInvPhi (n + 2) - 1
      · simp only [hiM, ↓reduceIte]
        omega
      · simp only [hiM, ↓reduceIte]
        have hmono : floorInvPhi (floorInvPhi (n + 2) - 1 + 2) ≤ floorInvPhi (i + 1) :=
          floorInvPhi_mono (by omega) (by omega)
        have hle_n : floorInvPhi (i + 1) ≤ n := by
          have := floorInvPhi_lt (i + 1) (by omega); omega
        have heq_iff : n - floorInvPhi (i + 1) = floorInvPhi (n + 2) - 1 ↔
            floorInvPhi (i + 1) < n + 2 - floorInvPhi (n + 2) := by
          omega
        rw [heq_iff, ← le_floorPhi_iff_floorInvPhi_lt
          (n + 2 - floorInvPhi (n + 2)) (i + 1) hs_pos (by omega)]
        omega)

/-- **Master Cardinality Formula**:
    For all `n ≥ 3`, setting `m = n + 2` and `s = m - floorInvPhi m`,
    `(deltaSet n).length = floorPhiSq s - m + 1`. -/
theorem deltaSet_card_master (n : Nat) (hn : 3 ≤ n) :
    (deltaSet n).length = floorPhiSq (n + 2 - floorInvPhi (n + 2)) - (n + 2) + 1 := by
  rw [deltaSet_eq_range' n hn, List.length_range']
  have h1 : 1 ≤ floorInvPhi (n + 2) := one_le_floorInvPhi (n + 2) (by omega)
  have h2 : floorInvPhi (n + 2) < n + 2 := floorInvPhi_lt (n + 2) (by omega)
  have hB : n + 2 ≤ floorPhiSq (n + 2 - floorInvPhi (n + 2)) :=
    (sub_floorInvPhi_le_iff_le_floorPhiSq (n + 2) (n + 2 - floorInvPhi (n + 2))
      (by omega) (by omega)).mp (Nat.le_refl _)
  unfold floorPhiSq at hB ⊢
  omega

/-- Helper: characterizing `s = m - floorInvPhi m` by `floorPhiSq (s - 1) < m ≤ floorPhiSq s`. -/
theorem unique_block_of_ge5 (m : Nat) (hm : 5 ≤ m) :
    2 ≤ m - floorInvPhi m ∧
    floorPhiSq (m - floorInvPhi m - 1) < m ∧
    m ≤ floorPhiSq (m - floorInvPhi m) := by
  have hlt : floorInvPhi m < m - 1 := by
    have ⟨_, hMn, _⟩ := key_M_bounds (m - 2) (by omega)
    have heq : m - 2 + 2 = m := by omega
    rw [heq] at hMn
    have h1 := one_le_floorInvPhi m (by omega)
    omega
  have hs2 : 2 ≤ m - floorInvPhi m := by omega
  have hB_ge : m ≤ floorPhiSq (m - floorInvPhi m) :=
    (sub_floorInvPhi_le_iff_le_floorPhiSq m (m - floorInvPhi m) (by omega) (by omega)).mp (Nat.le_refl _)
  have hB_lt : floorPhiSq (m - floorInvPhi m - 1) < m := by
    have hiff := sub_floorInvPhi_le_iff_le_floorPhiSq m (m - floorInvPhi m - 1) (by omega) (by omega)
    have hnot : ¬ (m - floorInvPhi m ≤ m - floorInvPhi m - 1) := by omega
    omega
  exact ⟨hs2, hB_lt, hB_ge⟩

theorem block_index_eq {m s : Nat} (hm : 5 ≤ m) (hs : 2 ≤ s)
    (h1 : floorPhiSq (s - 1) < m) (h2 : m ≤ floorPhiSq s) :
    m - floorInvPhi m = s := by
  have hle : m - floorInvPhi m ≤ s :=
    (sub_floorInvPhi_le_iff_le_floorPhiSq m s (by omega) (by omega)).mpr h2
  have hgt : ¬ (m - floorInvPhi m ≤ s - 1) := by
    intro h
    have := (sub_floorInvPhi_le_iff_le_floorPhiSq m (s - 1) (by omega) (by omega)).mp h
    omega
  omega

/-- Helper: `floorPhiSq s - floorInvPhi (floorPhiSq s) = s` for all `s ≥ 2`. -/
theorem block_index_of_floorPhiSq (s : Nat) (hs : 2 ≤ s) :
    floorPhiSq s - floorInvPhi (floorPhiSq s) = s := by
  have hBs : 5 ≤ floorPhiSq s := by
    rcases Nat.eq_or_lt_of_le hs with rfl | hgt
    · rw [floorPhiSq_two]; exact Nat.le_refl 5
    · have := floorPhiSq_strictMono (a := 2) (b := s) (by omega) hgt
      rw [floorPhiSq_two] at this; omega
  have hstep := (floorPhiSq_step_bounds (s - 1) (by omega)).1
  have hs_eq : s - 1 + 1 = s := by omega
  rw [hs_eq] at hstep
  exact block_index_eq hBs hs (by omega) (Nat.le_refl _)

/-- **Cardinality Range Theorem**:
    For all `n ≥ 3`, the Δ-set `X(n)` has cardinality `1`, `2`, or `3` (never `≥ 4`). -/
theorem deltaSet_card_range (n : Nat) (hn : 3 ≤ n) :
    (deltaSet n).length = 1 ∨ (deltaSet n).length = 2 ∨ (deltaSet n).length = 3 := by
  rw [deltaSet_card_master n hn]
  have ⟨hs2, hlt, hge⟩ := unique_block_of_ge5 (n + 2) (by omega)
  have ⟨_, hstep⟩ := floorPhiSq_step_bounds (n + 2 - floorInvPhi (n + 2) - 1) (by omega)
  have hs_eq : n + 2 - floorInvPhi (n + 2) - 1 + 1 = n + 2 - floorInvPhi (n + 2) := by omega
  rw [hs_eq] at hstep
  omega

/-! ## Section 5: Proofs of Conjecture 2.5 (a), (b), (c) and Conjecture 2.6 -/

/-- **Conjecture 2.5 (a)** (Johan Kok, arXiv:2507.16500):
    For `n ≥ 3`, the linear Jaco graph `J_n(1)` has `|X(n)| = 1` if and only if
    `n = w(t + 1) - 2` for some `t ≥ 1`, where `w(k) = floorPhiSq k = ⌊k · φ²⌋` is OEIS A001950. -/
theorem conjecture_2_5_a (n : Nat) (hn : 3 ≤ n) :
    (deltaSet n).length = 1 ↔ ∃ t, 1 ≤ t ∧ n = floorPhiSq (t + 1) - 2 := by
  rw [deltaSet_card_master n hn]
  have ⟨hs2, hlt, hge⟩ := unique_block_of_ge5 (n + 2) (by omega)
  constructor
  · intro h1
    have hBs : floorPhiSq (n + 2 - floorInvPhi (n + 2)) = n + 2 := by omega
    refine ⟨n + 2 - floorInvPhi (n + 2) - 1, by omega, ?_⟩
    have hs_eq : n + 2 - floorInvPhi (n + 2) - 1 + 1 = n + 2 - floorInvPhi (n + 2) := by omega
    rw [hs_eq, hBs]
    omega
  · rintro ⟨t, ht1, rfl⟩
    have hBt : 5 ≤ floorPhiSq (t + 1) := by
      rcases Nat.eq_or_lt_of_le ht1 with rfl | hgt
      · rw [floorPhiSq_two]; exact Nat.le_refl 5
      · have := floorPhiSq_strictMono (a := 2) (b := t + 1) (by omega) (by omega)
        rw [floorPhiSq_two] at this; omega
    have hm_eq : floorPhiSq (t + 1) - 2 + 2 = floorPhiSq (t + 1) := by omega
    rw [hm_eq, block_index_of_floorPhiSq (t + 1) (by omega)]
    omega

/-- **Conjecture 2.5 (b)** (Johan Kok, arXiv:2507.16500):
    For `n ≥ 3`, the linear Jaco graph `J_n(1)` has `|X(n)| = 2` if and only if
    `n = ⌊t · φ²⌋ - 3` for some `t ≥ 3`. -/
theorem conjecture_2_5_b (n : Nat) (hn : 3 ≤ n) :
    (deltaSet n).length = 2 ↔ ∃ t, 3 ≤ t ∧ n = floorPhiSq t - 3 := by
  rw [deltaSet_card_master n hn]
  have ⟨hs2, hlt, hge⟩ := unique_block_of_ge5 (n + 2) (by omega)
  constructor
  · intro h2
    have hBs : floorPhiSq (n + 2 - floorInvPhi (n + 2)) = n + 3 := by omega
    have hs3 : 3 ≤ n + 2 - floorInvPhi (n + 2) := by
      rcases Nat.eq_or_lt_of_le hs2 with h_eq | h_gt
      · rw [← h_eq, floorPhiSq_two] at hBs
        omega
      · exact h_gt
    exact ⟨n + 2 - floorInvPhi (n + 2), hs3, by omega⟩
  · rintro ⟨t, ht3, rfl⟩
    have hBt : 7 ≤ floorPhiSq t := by
      rcases Nat.eq_or_lt_of_le ht3 with rfl | hgt
      · rw [floorPhiSq_three]; exact Nat.le_refl 7
      · have := floorPhiSq_strictMono (a := 3) (b := t) (by omega) hgt
        rw [floorPhiSq_three] at this; omega
    have hm_eq : floorPhiSq t - 3 + 2 = floorPhiSq t - 1 := by omega
    rw [hm_eq]
    have hstep := (floorPhiSq_step_bounds (t - 1) (by omega)).1
    have ht_eq : t - 1 + 1 = t := by omega
    rw [ht_eq] at hstep
    have hidx : (floorPhiSq t - 1) - floorInvPhi (floorPhiSq t - 1) = t :=
      block_index_eq (by omega) (by omega) (by omega) (by omega)
    rw [hidx]
    omega

/-- Concrete values of `deltaSet 1` and `deltaSet 2` (proved from `jacoDeg_formula` and `jaco_maxDeg_eq`). -/
theorem deltaSet_one : deltaSet 1 = [1] := by
  have hd1 : jacoDeg 1 1 = 0 := by
    rw [jacoDeg_formula 1 1 (by omega) (by omega)]
    have hinv3 : floorInvPhi 3 = 1 := by unfold floorInvPhi; rw [floorPhi_three]
    have hinv2 : floorInvPhi 2 = 1 := by unfold floorInvPhi; rw [floorPhi_two]
    rw [hinv3, hinv2]
    simp
  have hm1 : jacoMaxDeg 1 = 0 := by
    unfold jacoMaxDeg
    simp [List.range'_succ, hd1]
  unfold deltaSet
  simp [List.range'_succ, hd1, hm1]

theorem deltaSet_two : deltaSet 2 = [1, 2] := by
  have hinv4 : floorInvPhi 4 = 2 := floorInvPhi_four
  have hinv3 : floorInvPhi 3 = 1 := by unfold floorInvPhi; rw [floorPhi_three]
  have hd1 : jacoDeg 2 1 = 1 := by
    rw [jacoDeg_formula 2 1 (by omega) (by omega), hinv4]
    simp
  have hd2 : jacoDeg 2 2 = 1 := by
    rw [jacoDeg_formula 2 2 (by omega) (by omega), hinv4, hinv3]
    simp
  have hm2 : jacoMaxDeg 2 = 1 := by
    rw [jaco_maxDeg_eq 2 (by omega), hinv4]
  unfold deltaSet
  simp [List.range'_succ, hd1, hd2, hm2]

/-- Extended version of Conjecture 2.5 (b) for all `n ≥ 2` (matching `t ≥ 2` in Kok's paper,
    since `J_2(1) = K_2` has `|X(2)| = 2` and `floorPhiSq 2 - 3 = 5 - 3 = 2`). -/
theorem conjecture_2_5_b_ge2 (n : Nat) (hn : 2 ≤ n) :
    (deltaSet n).length = 2 ↔ ∃ t, 2 ≤ t ∧ n = floorPhiSq t - 3 := by
  rcases Nat.eq_or_lt_of_le hn with rfl | hgt
  · constructor
    · intro _
      exact ⟨2, Nat.le_refl 2, by rw [floorPhiSq_two]⟩
    · intro _
      rw [deltaSet_two]; rfl
  · rw [conjecture_2_5_b n hgt]
    constructor
    · rintro ⟨t, ht3, rfl⟩
      exact ⟨t, by omega, rfl⟩
    · rintro ⟨t, ht2, hnt⟩
      rcases Nat.eq_or_lt_of_le ht2 with rfl | ht3
      · rw [floorPhiSq_two] at hnt; omega
      · exact ⟨t, ht3, hnt⟩

/-- **Conjecture 2.5 (c)** (Johan Kok, arXiv:2507.16500):
    For `n ≥ 3`, the linear Jaco graph `J_n(1)` has `|X(n)| = 3` if and only if
    `n = ⌊t · φ⌋ + ⌊t · φ²⌋ - 2` for some `t ≥ 2` (OEIS A134859 for `t ≥ 2`). -/
theorem conjecture_2_5_c (n : Nat) (hn : 3 ≤ n) :
    (deltaSet n).length = 3 ↔ ∃ t, 2 ≤ t ∧ n = floorPhi t + floorPhiSq t - 2 := by
  rw [deltaSet_card_master n hn]
  have ⟨hs2, hlt, hge⟩ := unique_block_of_ge5 (n + 2) (by omega)
  constructor
  · intro h3
    have hBs : floorPhiSq (n + 2 - floorInvPhi (n + 2)) = n + 4 := by omega
    have hstep_bounds := floorPhiSq_step_bounds (n + 2 - floorInvPhi (n + 2) - 1) (by omega)
    have hs_eq : n + 2 - floorInvPhi (n + 2) - 1 + 1 = n + 2 - floorInvPhi (n + 2) := by omega
    have hstep3 : floorPhiSq (n + 2 - floorInvPhi (n + 2) - 1 + 1) =
        floorPhiSq (n + 2 - floorInvPhi (n + 2) - 1) + 3 := by
      rw [hs_eq] at hstep_bounds ⊢
      omega
    obtain ⟨t, ht1, hft⟩ := (floorPhiSq_step_three_iff (n + 2 - floorInvPhi (n + 2) - 1) (by omega)).mp hstep3
    have hs_val : n + 2 - floorInvPhi (n + 2) = floorPhi t + 1 := by omega
    have hB_id := floorPhiSq_succ_floorPhi t ht1
    rw [← hs_val, hBs] at hB_id
    have ht2 : 2 ≤ t := by
      rcases Nat.eq_or_lt_of_le ht1 with rfl | hgt
      · rw [floorPhi_one, floorPhiSq_one] at hB_id; omega
      · exact hgt
    exact ⟨t, ht2, by omega⟩
  · rintro ⟨t, ht2, rfl⟩
    have ht1 : 1 ≤ t := by omega
    have hft_ge : 3 ≤ floorPhi t := by
      have hinv := floorInvPhi_mono (a := 2) (b := t) (by omega) ht2
      unfold floorInvPhi at hinv
      rw [floorPhi_two] at hinv
      omega
    have hBt_ge : 5 ≤ floorPhiSq t := by
      unfold floorPhiSq; omega
    have hB_id : floorPhiSq (floorPhi t + 1) = floorPhi t + floorPhiSq t + 2 :=
      floorPhiSq_succ_floorPhi t ht1
    have hstep3 : floorPhiSq (floorPhi t + 1) = floorPhiSq (floorPhi t) + 3 :=
      (floorPhiSq_step_three_iff (floorPhi t) (by omega)).mpr ⟨t, ht1, rfl⟩
    have hm_eq : (floorPhi t + floorPhiSq t - 2) + 2 = floorPhiSq (floorPhi t + 1) - 2 := by omega
    rw [hm_eq]
    have hidx : (floorPhiSq (floorPhi t + 1) - 2) -
        floorInvPhi (floorPhiSq (floorPhi t + 1) - 2) = floorPhi t + 1 := by
      apply block_index_eq (by omega) (by omega)
      · have hsub1 : floorPhi t + 1 - 1 = floorPhi t := by omega
        rw [hsub1]
        omega
      · omega
    rw [hidx]
    omega

/-- Equivalent formula for Conjecture 2.5 (c) matching OEIS A134859:
    `n = 2 * ⌊t · φ²⌋ - (t + 2)`. -/
theorem conjecture_2_5_c_alt (n : Nat) (hn : 3 ≤ n) :
    (deltaSet n).length = 3 ↔ ∃ t, 2 ≤ t ∧ n = 2 * floorPhiSq t - (t + 2) := by
  rw [conjecture_2_5_c n hn]
  constructor
  · rintro ⟨t, ht, rfl⟩
    refine ⟨t, ht, ?_⟩
    unfold floorPhiSq
    omega
  · rintro ⟨t, ht, rfl⟩
    refine ⟨t, ht, ?_⟩
    unfold floorPhiSq
    omega

/-- Helper: for `n ≥ 3`, `deltaSet n = [i]` iff `i = floorInvPhi (n + 2) - 1` and `(deltaSet n).length = 1`. -/
theorem deltaSet_eq_singleton_iff (n i : Nat) (hn : 3 ≤ n) :
    deltaSet n = [i] ↔ i = floorInvPhi (n + 2) - 1 ∧ (deltaSet n).length = 1 := by
  have hr := deltaSet_eq_range' n hn
  rw [hr]
  constructor
  · intro h
    have hlen : (List.range' (floorInvPhi (n + 2) - 1)
        (floorPhi (n + 2 - floorInvPhi (n + 2)) - (floorInvPhi (n + 2) - 1))).length = 1 := by
      rw [h]; rfl
    rw [List.length_range'] at hlen
    rw [hlen] at h
    simp only [List.range'_succ, List.range'_zero] at h
    have hMi : floorInvPhi (n + 2) - 1 = i := (List.cons.inj h).1
    exact ⟨hMi.symm, by rw [List.length_range']; exact hlen⟩
  · rintro ⟨rfl, hlen⟩
    rw [List.length_range'] at hlen
    rw [hlen]
    simp

/-- Helper: for `s ≥ 2`, `floorInvPhi (floorPhiSq s) = floorPhi s`. -/
theorem floorInvPhi_floorPhiSq (s : Nat) (hs : 2 ≤ s) :
    floorInvPhi (floorPhiSq s) = floorPhi s := by
  have hidx := block_index_of_floorPhiSq s hs
  have hlt : floorInvPhi (floorPhiSq s) < floorPhiSq s := by
    have hBs : 1 ≤ floorPhiSq s := by unfold floorPhiSq; omega
    exact floorInvPhi_lt (floorPhiSq s) hBs
  have hdef : floorPhiSq s = s + floorPhi s := rfl
  omega

/-- **Conjecture 2.6** (Johan Kok, arXiv:2507.16500):
    The vertex indices `i ≥ 1` that NEVER yield a singleton Δ-set `X(n) = {v_i}` in any finite
    linear Jaco graph `J_n(1)` (`n ≥ 1`) are precisely the terms of OEIS A003622 excluding the
    first term `1`, i.e., `i = ⌊t · φ²⌋ - 1` for `t ≥ 2` (`4, 6, 9, 12, 14, 17, 19, ...`). -/
theorem conjecture_2_6 (i : Nat) (hi : 1 ≤ i) :
    (∀ n, 1 ≤ n → deltaSet n ≠ [i]) ↔ ∃ t, 2 ≤ t ∧ i = floorPhiSq t - 1 := by
  have hex_iff : (∃ n, 1 ≤ n ∧ deltaSet n = [i]) ↔ (i = 1 ∨ ∃ s, 2 ≤ s ∧ i = floorPhi s - 1) := by
    constructor
    · rintro ⟨n, hn1, hsing⟩
      rcases Nat.lt_or_ge n 3 with hlt | hn3
      · have hcases : n = 1 ∨ n = 2 := by omega
        rcases hcases with rfl | rfl
        · rw [deltaSet_one] at hsing
          left
          exact (List.cons.inj hsing).1.symm
        · rw [deltaSet_two] at hsing
          cases hsing
      · obtain ⟨hiM, hlen1⟩ := (deltaSet_eq_singleton_iff n i hn3).mp hsing
        obtain ⟨t, ht1, hnt⟩ := (conjecture_2_5_a n hn3).mp hlen1
        right
        refine ⟨t + 1, by omega, ?_⟩
        have hBt : 5 ≤ floorPhiSq (t + 1) := by
          rcases Nat.eq_or_lt_of_le ht1 with rfl | hgt
          · rw [floorPhiSq_two]; exact Nat.le_refl 5
          · have := floorPhiSq_strictMono (a := 2) (b := t + 1) (by omega) (by omega)
            rw [floorPhiSq_two] at this; omega
        have hm_eq : n + 2 = floorPhiSq (t + 1) := by omega
        rw [hm_eq, floorInvPhi_floorPhiSq (t + 1) (by omega)] at hiM
        exact hiM
    · rintro (rfl | ⟨s, hs2, rfl⟩)
      · exact ⟨1, Nat.le_refl 1, deltaSet_one⟩
      · have hBs : 5 ≤ floorPhiSq s := by
          rcases Nat.eq_or_lt_of_le hs2 with rfl | hgt
          · rw [floorPhiSq_two]; exact Nat.le_refl 5
          · have := floorPhiSq_strictMono (a := 2) (b := s) (by omega) hgt
            rw [floorPhiSq_two] at this; omega
        refine ⟨floorPhiSq s - 2, by omega, ?_⟩
        rw [deltaSet_eq_singleton_iff (floorPhiSq s - 2) (floorPhi s - 1) (by omega)]
        constructor
        · have hm_eq : floorPhiSq s - 2 + 2 = floorPhiSq s := by omega
          rw [hm_eq, floorInvPhi_floorPhiSq s hs2]
        · rw [conjecture_2_5_a (floorPhiSq s - 2) (by omega)]
          refine ⟨s - 1, by omega, ?_⟩
          have hs_eq : s - 1 + 1 = s := by omega
          rw [hs_eq]
  have hneg : (∀ n, 1 ≤ n → deltaSet n ≠ [i]) ↔ ¬ (∃ n, 1 ≤ n ∧ deltaSet n = [i]) := by
    constructor
    · rintro hall ⟨n, hn, heq⟩; exact hall n hn heq
    · intro hnot n hn heq; exact hnot ⟨n, hn, heq⟩
  rw [hneg, hex_iff]
  have hshift : (i = 1 ∨ ∃ s, 2 ≤ s ∧ i = floorPhi s - 1) ↔
      (i + 1 = 2 ∨ ∃ s, 1 ≤ s ∧ floorPhi s = i + 1) := by
    constructor
    · rintro (rfl | ⟨s, hs2, hfs⟩)
      · left; rfl
      · right
        have hfs1 : 1 ≤ floorPhi s := by have := le_floorPhi s; omega
        exact ⟨s, by omega, by omega⟩
    · rintro (hi1 | ⟨s, hs1, hfs⟩)
      · left; omega
      · right
        have hs2 : 2 ≤ s := by
          rcases Nat.eq_or_lt_of_le hs1 with rfl | hgt
          · rw [floorPhi_one] at hfs; omega
          · exact hgt
        exact ⟨s, hs2, by omega⟩
  rw [hshift]
  constructor
  · intro hnot
    have hnotA : ¬ ∃ s, 1 ≤ s ∧ floorPhi s = i + 1 := fun h => hnot (Or.inr h)
    have hne2 : i + 1 ≠ 2 := fun h => hnot (Or.inl h)
    obtain ⟨t, ht1, hbt⟩ := (beatty_partition (i + 1) (by omega)).mp hnotA
    have ht2 : 2 ≤ t := by
      rcases Nat.eq_or_lt_of_le ht1 with rfl | hgt
      · rw [floorPhiSq_one] at hbt; omega
      · exact hgt
    exact ⟨t, ht2, by omega⟩
  · rintro ⟨t, ht2, rfl⟩ hbad
    have hBt_ge : 5 ≤ floorPhiSq t := by
      rcases Nat.eq_or_lt_of_le ht2 with rfl | hgt
      · rw [floorPhiSq_two]; exact Nat.le_refl 5
      · have := floorPhiSq_strictMono (a := 2) (b := t) (by omega) hgt
        rw [floorPhiSq_two] at this; omega
    have hBt1 : 1 ≤ floorPhiSq t := Nat.le_trans (by decide : 1 ≤ 5) hBt_ge
    have ht1 : 1 ≤ t := Nat.le_trans (by decide : 1 ≤ 2) ht2
    have hplus : floorPhiSq t - 1 + 1 = floorPhiSq t := Nat.sub_add_cancel hBt1
    rw [hplus] at hbad
    rcases hbad with h2 | hA
    · rw [h2] at hBt_ge; exact Nat.not_le.mpr (by decide : 2 < 5) hBt_ge
    · exact ((beatty_partition (floorPhiSq t) hBt1).mpr ⟨t, ht1, rfl⟩) hA

end JacoConjectures

/-! ## Section 6: Axiom Audit -/

#print axioms JacoConjectures.jaco_reach_eq
#print axioms JacoConjectures.jaco_maxDeg_eq
#print axioms JacoConjectures.deltaSet_card_master
#print axioms JacoConjectures.deltaSet_card_range
#print axioms JacoConjectures.conjecture_2_5_a
#print axioms JacoConjectures.conjecture_2_5_b
#print axioms JacoConjectures.conjecture_2_5_b_ge2
#print axioms JacoConjectures.conjecture_2_5_c
#print axioms JacoConjectures.conjecture_2_5_c_alt
#print axioms JacoConjectures.conjecture_2_6
