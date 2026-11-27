# AI Assistance and Provenance Disclosure

In the interest of research integrity and full transparency, this document records the exact roles of the human user, the AI system, and the formal verification kernel in producing this repository.

---

## 1. System and Environment Metadata

- **Date of work:** 2026-11-27
- **Platform:** Google Antigravity
- **AI model:** Gemini 4 Neon Extra High
- **Proof assistant:** Lean 4 (`leanprover/lean4:v4.36.0`, commit `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`)
- **External Lean libraries:** None (Pure Lean 4 core/standard library only)

---

## 2. Explicit Separation of Responsibilities

| Activity | Performed By | Notes |
|---|---|---|
| Research task prompt and methodological constraints (verifying open status prior to solving; Lean 4 formalization; publication audit and transparency rules) | Human user (`kenharimadesu`) | Defined scope, ethical constraints, and publication approval gates. |
| Literature search for candidate open problems and prior-work checks | AI assistant (Gemini 4 Neon Extra High on Google Antigravity) | Conducted via web search queries on 2026-11-27. |
| Exploratory numerical computation (Python verification of $J_n(1)$ up to $n = 5000$) | AI assistant | Used strictly for conjecture exploration and sanity checks; none of the Lean proofs rely on numerical search. |
| Mathematical proof derivation (Galois connections, interval formula, master cardinality formula, proofs of Conjectures 2.5 and 2.6) | AI assistant | Derived and structured entirely in this session; no human-written mathematical proof was claimed. |
| Lean 4 formalization (`JacoConjectures.lean`), documentation (`README.md`, `docs/*`), and CI configuration | AI assistant | Authored and iterated against the Lean 4 compiler until zero errors and zero warnings were achieved. |
| Independent formal verification of every definition, lemma, and theorem | Lean 4 kernel (`v4.36.0`) | Machine-checked from first principles with zero `sorry`/`admit`/`native_decide` and only standard axioms `[propext, Classical.choice, Quot.sound]`. |
| Pre-publication review, license approval, and GitHub release authorization | Human user (`kenharimadesu`) | Reviewed audit summary and authorized publication. |

---

## 3. Recorded Workflow Summary

The observable workflow conducted on 2026-11-27 proceeded as follows:

1. **Problem selection & open-status check:** Surveyed recent open problems in combinatorics and number theory; identified Johan Kok's `arXiv:2507.16500` and verified which conjectures had already been resolved (`2.2`, `2.3`, `2.4`, `2.9`) versus those appearing open (`2.5`, `2.6`).
2. **Mathematical analysis:** Verified the inductive definition of $J_n(1)$ numerically up to $n = 5000$ in Python, discovered the exact interval form $X(n) = \{M, \dots, A(s)-1\}$ and master cardinality formula $|X(n)| = B(s) - (n+2) + 1$, and constructed a complete elementary proof using quadratic integer characterizations of $\lfloor m\varphi \rfloor$.
3. **Formalization:** Implemented the graph definitions, Golden-ratio floor arithmetic, Beatty partition theorem, and all main theorems in [`JacoConjectures.lean`](../JacoConjectures.lean) using only the Lean 4 standard library.
4. **Independent audit:** Executed `lake clean && lake build`, audited forbidden constructs (`sorry`, `admit`, `axiom`, `unsafe`, `native_decide`, `implemented_by`, `extern`, `partial`), verified `#print axioms` on all 10 main theorems, checked one-to-one correspondence with `arXiv:2507.16500` (explicitly documenting the Conjecture 2.5(b) boundary condition), and re-audited prior work (`arXiv:2611.01554`, `arXiv:2611.28060`, MathDB, GitHub).
5. **Packaging & CI:** Prepared documentation, `CITATION.cff`, `LICENSE`, and GitHub Actions workflow `.github/workflows/lean.yml` for reproducible verification.

---

## 4. Statement on Attribution

The mathematical proof and Lean 4 formalization were generated with AI assistance (Gemini 4 Neon Extra High on Google Antigravity) under human direction, and formally verified by the Lean 4 kernel (`v4.36.0`). No mathematical proof or independent human-conducted formal verification that was not actually performed by a human is attributed to the human maintainer. The correctness of the theorems rests on the Lean 4 kernel's machine check and the audited correspondence between the formal definitions and Kok's paper.
