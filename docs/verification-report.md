# Independent Verification & Audit Report

- **Audit date:** 2026-11-27
- **Repository:** `jaco-graph-conjectures-lean4`
- **Main Lean file:** [`JacoConjectures.lean`](../JacoConjectures.lean)
- **Toolchain:** `leanprover/lean4:v4.36.0` (exact commit `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`)
- **External dependencies:** None (`packages = []` in `lake-manifest.json`)

---

## 1. Clean Build Verification

Executed:
```bash
lake clean
lake build
```

Result:
- Exit code: `0`
- Warnings: `0`
- Errors: `0`
- Summary: `Build completed successfully (4 jobs).`

---

## 2. Forbidden Construct Audit

Scanned [`JacoConjectures.lean`](../JacoConjectures.lean) with:
```bash
grep -nE '\b(sorry|admit|axiom|unsafe|native_decide|implemented_by|extern|partial)\b' JacoConjectures.lean
```

| Check Item | Matches Found | Status |
|---|---|---|
| `sorry` | 0 | PASS |
| `admit` | 0 | PASS |
| `axiom` (custom axioms) | 0 | PASS |
| `unsafe` | 0 | PASS |
| `native_decide` | 0 | PASS |
| `implemented_by` | 0 | PASS |
| `extern` | 0 | PASS |
| `partial` | 0 | PASS |

Note: Only `#print axioms` audit commands appear in Section 6 (which inspect axioms rather than declaring any).

---

## 3. Axiom Dependency Audit (`#print axioms`)

Every main theorem was audited via `#print axioms` during the clean build:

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

- All 10 theorems depend strictly on the standard Lean 4 axioms `{propext, Classical.choice, Quot.sound}`.
- Zero occurrences of `sorryAx`, `Lean.ofReduceBool`, `Lean.trustCompiler`, or user-defined axioms.

---

## 4. Mathematical & Formal Integrity Checklist

- [x] Inductive Jaco graph definition matches `arXiv:2507.16500` (see [conjecture-correspondence.md](conjecture-correspondence.md)).
- [x] `floorPhi`, `floorPhiSq`, `floorInvPhi` are proved equivalent to $\lfloor m\varphi \rfloor$, $\lfloor m\varphi^2 \rfloor$, $\lfloor m/\varphi \rfloor$ via `floorPhi_spec` and `eq_floorPhi_of_spec`.
- [x] No circular definitions (golden-ratio reach formula is proved as `jaco_reach_eq`, not assumed).
- [x] No finite-range numerical substitution (all main theorems are universally quantified over $\mathbb{N}$).
- [x] Conjecture 2.5 (b) boundary nuance ($n \ge 3 \iff t \ge 3$ vs. $n \ge 2 \iff t \ge 2$) is explicitly documented and proved in both forms.
- [x] No personal data, API keys, local absolute paths, build artifacts, or cache files are tracked in the repository.

---

## 5. Independent Reproduction

Any third party can reproduce this exact audit from a fresh clone:

```bash
git clone https://github.com/kenharimadesu/jaco-graph-conjectures-lean4.git
cd jaco-graph-conjectures-lean4
lake clean && lake build
```

The identical build, forbidden-construct check, and `#print axioms` verification are enforced automatically on every push and pull request via [`.github/workflows/lean.yml`](../.github/workflows/lean.yml).
