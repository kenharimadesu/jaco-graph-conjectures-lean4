# Prior Work and Novelty Assessment

*Last verified via public web, arXiv, OEIS, and GitHub searches on 2026-11-27.*

---

## 1. Source Paper

- **Johan Kok (2025)**, *"Integer sequences with conjectured relation with certain graph parameters of the family of linear Jaco graphs"*, [arXiv:2507.16500](https://arxiv.org/abs/2507.16500) [math.CO], July 2025.
  - Presents experimental connections between graph parameters of the finite linear Jaco graphs $J_n(x)$ (with $f(x) = x$) and OEIS integer sequences involving golden-ratio floor functions.
  - States numbered conjectures **Conjectures 2.2, 2.3, 2.4, 2.5 (a, b, c), 2.6, and 2.9** (together with Claim 2.10).

---

## 2. Related Proofs and Refutations of Other Conjectures from `arXiv:2507.16500`

### Conjecture 2.2 (Maximum Degree Formula — OEIS A319433)
- **Shivam Patel (August 2026)**, MathDB — *"Maximum-degree formula conjecture for finite linear Jaco graphs"*. Independently posted an AI-assisted proof for the maximum-degree formula linking $\Delta(J_n(x))$ to OEIS A319433 ($\lfloor \frac{2(n+2)}{1+\sqrt{5}} \rfloor - 1$).
- **Timothée Raso and Johan Kok (November 1, 2026)**, *"Short Paper No. 1: Relation between integer sequence A319433 and the maximum degrees of finite linear Jaco graphs"*, [arXiv:2611.01554](https://arxiv.org/abs/2611.01554) [math.CO]. Proves Conjecture 2.2 (Theorem 4.8) via AI-assisted mathematical reasoning and credits Shivam Patel's independent MathDB proof.

### Conjectures 2.3 and 2.4 (Unique Maximum Degrees — OEIS A003622 and A035336)
- **Timothée Raso and Johan Kok (November 24, 2026)**, *"Short Paper No. 2: Relations between integer sequences A003622 & A035336 and two criteria in respect of maximum degrees within the family of finite linear Jaco graphs"*, [arXiv:2611.28060](https://arxiv.org/abs/2611.28060) [math.CO]. Investigates the relations between OEIS A003622 and A035336 and maximum-degree criteria corresponding to Conjectures 2.3 and 2.4.

### Conjecture 2.9 (Diameter Path vs. Primary Minimal Domination Path)
- **Disproved** in the `the-omega-institute/trureturing` GitHub repository (Issue #8569), which reports the finite linear Jaco graph $J_{33}$ as a counterexample where $|P_d| - |\operatorname{diam}(J_{33})| = 2 > 1$.

---

## 3. Search Results for Conjectures 2.5 and 2.6

On 2026-11-27, targeted searches were performed across arXiv, OEIS, GitHub, and general web indices covering:
- `arXiv:2611.01554` and `arXiv:2611.28060`,
- Shivam Patel / MathDB entries mentioning Jaco graphs, Conjecture 2.5, or Conjecture 2.6,
- OEIS sequences A001950, A057843, A134859, and A003622 in connection with Jaco graphs,
- Existing machine-checked formalizations in Lean 4, Coq, or Isabelle.

**Findings:**
1. No published proof or refutation of **Conjecture 2.5 (a, b, c)** or **Conjecture 2.6** was located in the public search indices as of 2026-11-27.
2. No existing **Lean 4, Coq, or Isabelle** formalization of Conjectures 2.5 or 2.6 (or of linear Jaco graphs in general) was located in public repositories or preprints.

---

## 4. Conservative Novelty Assessment

Although public search indices show no prior published proof or formalization of Conjectures 2.5 and 2.6 as of 2026-11-27, two limitations of web-index verification must be acknowledged:
- `arXiv:2611.28060` (*Short Paper No. 2*) was posted only three days prior (November 24, 2026), and its full PDF text was not directly downloaded and inspected line-by-line during this audit; in particular, both Conjecture 2.3 and Conjecture 2.6 reference OEIS A003622.
- Entries on platforms such as MathDB or private/recently updated repositories may not be exhaustively indexed by public search engines.

Accordingly, out of adherence to scholarly standards, this repository **does not claim** "world-first mathematical proof" or "world-first formalization." Instead, it presents this contribution conservatively and accurately as a **self-contained, machine-checked Lean 4 formalization of Conjectures 2.5 and 2.6** (with a self-contained proof of Conjecture 2.2 included as an internal lemma). If any prior informal or formal proof of Conjecture 2.5 or 2.6 exists or is published, we welcome pull requests or issues so that it can be properly cited here.
