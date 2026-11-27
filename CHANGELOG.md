# Changelog

All notable changes to this project will be documented in this file.

The format is based on [Keep a Changelog](https://keepachangelog.com/en/1.1.0/),
and this project adheres to [Semantic Versioning](https://semver.org/spec/v2.0.0.html).

## [1.0.1] - 2026-11-27

### Added
- `.zenodo.json` metadata file for Zenodo archiving and DOI minting (Resource type: Software, License: MIT, structured arXiv citations, prior-work references, and explicit separation of AI proof generation and human research orchestration).

### Changed
- Updated `CITATION.cff` to `version: "1.0.1"`, aligned author syntax for strict CFF 1.2.0 and GitHub citation rendering, clarified AI-generation vs. human-orchestration roles in `abstract`, and added references to prior related proof reports (`arXiv:2611.01554`, `arXiv:2611.28060`, and Shivam Patel's MathDB proof).

## [1.0.0] - 2026-11-27

### Added
- Complete, self-contained, zero-dependency Lean 4 (`v4.36.0`) formalization in `JacoConjectures.lean`:
  - Inductive definition of finite linear Jaco graphs $J_n(1)$, adjacency, vertex degrees, maximum degree $\Delta(J_n(1))$, and $\Delta$-set $X(n)$.
  - Exact integer-arithmetic Golden-ratio floor library (`floorPhi`, `floorPhiSq`, `floorInvPhi`) proved from the irrationality of $\sqrt{5}$ (`five_mul_sq_ne_sq`).
  - Formal proofs of `jaco_reach_eq`, `jaco_maxDeg_eq` (Conjecture 2.2), `deltaSet_eq_range'`, `deltaSet_card_master`, `deltaSet_card_range`, `conjecture_2_5_a`, `conjecture_2_5_b`, `conjecture_2_5_b_ge2`, `conjecture_2_5_c`, `conjecture_2_5_c_alt`, and `conjecture_2_6`.
- Human-readable proof and audit documentation under `docs/`:
  - `docs/mathematical-proof.md`
  - `docs/conjecture-correspondence.md`
  - `docs/verification-report.md`
  - `docs/prior-work.md`
  - `docs/ai-disclosure.md`
- English and Japanese READMEs (`README.md`, `README.ja.md`), `LICENSE` (MIT), `CITATION.cff`, and `.gitignore`.
- GitHub Actions CI workflow (`.github/workflows/lean.yml`) performing clean build, forbidden-keyword scan, and `#print axioms` audit on every push and pull request.
