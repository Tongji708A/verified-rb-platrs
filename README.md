# Verified RB-PLATRS: A Preliminary Analysis of PLATRS (`arXiv:2611.30453v1`), Candidate Ring-Bound Repair & Lean 4 Algebraic Checks [Preliminary Work]

> [!WARNING]
> **Status: unreviewed preliminary analysis.** This work has not been peer reviewed, and the original authors have not yet been contacted. The findings, threat-model interpretations, and benchmark figures may still contain errors; several C11 evaluations use our own local simulation of the paper's equations alongside tests against the original library, and the Lean 4.31.0 files verify simplified scalar algebraic identities rather than a full cryptographic reduction. Corrections and feedback from the original authors and the research community are welcome via GitHub issues.

[![Lean CI](https://github.com/Tongji708A/verified-rb-platrs/actions/workflows/lean_action_ci.yml/badge.svg?branch=main)](https://github.com/Tongji708A/verified-rb-platrs/actions/workflows/lean_action_ci.yml)

> [!NOTE]
> **Mandatory `"AS IS"` Disclaimer & Original Authors' Rights Notice**: All rights, intellectual property, cryptographic designs, protocol specifications, any applicable patent rights, and academic credit for external baseline constructions analyzed in this repository—specifically *PLATRS: A Lattice-Based Linkable Accountable Ring Signature for Permissioned Blockchains* ([arXiv:2611.30453v1](https://arxiv.org/abs/2611.30453), [`JackAugust/PLATRS`](https://github.com/JackAugust/PLATRS)) by Jie Zhang, Xiaohong Li, Honglin Mao, Ruitao Feng, Lingyun Yuan, and Guangdong Bai—belong **exclusively to their respective original authors and rightsholders**. This repository is an independent, non-commercial academic research artifact by Hao Xu (College of Electronic and Information Engineering, Tongji University, `hxu@tongji.edu.cn`) provided strictly **"AS IS"**, without warranty of any kind, express or implied, for academic study and educational verification only; it claims no ownership, endorsement, affiliation, or license over any external work, and is not intended for production cryptographic deployment.

---

## Overview

This repository accompanies the revised preliminary working paper:

- **Preliminary Manuscript PDF**: [`paper/RB-PLATRS-Preliminary-Draft.pdf`](paper/RB-PLATRS-Preliminary-Draft.pdf) — *A Preliminary Analysis of PLATRS: Specification and Implementation Issues and a Candidate Repair* by Hao Xu (College of Electronic and Information Engineering, Tongji University, December 2026).
- **LaTeX Source & Figure**: [`paper/main.tex`](paper/main.tex), [`paper/refs.bib`](paper/refs.bib), [`paper/figures/fig_latency_scaling.pdf`](paper/figures/fig_latency_scaling.pdf).
- **Native C11 Evaluation Harness & Data**: [`experiments/rb_platrs_eval.c`](experiments/rb_platrs_eval.c), [`experiments/plot_figures.py`](experiments/plot_figures.py), and [`experiments/benchmark_results.json`](experiments/benchmark_results.json).
- **Lean 4.31.0 Scalar Algebraic Checks**: [`VerifiedRBPLATRS/`](VerifiedRBPLATRS) (`28` zero-`sorry` declarations pinned to `Lean 4.31.0` and `mathlib v4.31.0`, axiom-audited in [`VerifiedRBPLATRS/Audit/Axioms.lean`](VerifiedRBPLATRS/Audit/Axioms.lean)).

Following an independent second review of our initial December 2026 draft, we narrowed three overstated claims, credited limitations and implementation status notes that the original authors had already disclosed in `arXiv:2611.30453v1` and `JackAugust/PLATRS`, corrected misnumbered theorem/proposition references to the original paper, and clarified the exact scope of our local C11 prototype (`RB-PLATRS`) and Lean 4.31.0 files.

---

## Summary of Findings After Second Review

| Claim | Status after second review | True scope |
|---|---|---|
| **`ATK-2`** (Selection-layer binarity check) | **Confirmed** | Omitting `A_bin` (and its high bits) from the Fiat–Shamir hash `H_3` in Algorithm 1 and `src/sel.c` while invoking `sel_open(..., 1 << (KA - 1))` in `src/platrs2.c` (lines 399, 416) creates an algebraic tautology: centered reduction modulo `2^{K_A}` satisfies `\|lo\| <= 2^{K_A - 1}` identically for every integer, so unmodified `platrs2_verify_at` and `platrs2_verify` accept non-binary selector digits (`b_{j,1} in {2..6}`, losing Lemma 11 soundness). In addition, Algorithm 2 line 11 asks the public verifier to read a formal degree-`kappa` leading coefficient of Eq. (11) from a single evaluated ring challenge `x = c in R_q`, which is undefined without `a_{j,r}`. (Note: the authors documented in `include/sel.h` why the tighter slack bound `2^{K_A-1} - omega * 2^{K_B-1}` caused ~87% carry-boundary restarts.) |
| **`ATK-3`** (`src/lin2.c` ciphertext witness decoupling) | **Confirmed** (C11 code vs. paper Eq. (7)) | Section V-B Eq. (7) of `arXiv:2611.30453v1` specifies linear inline coupling `encode(B s_2 + e_2)` in row 5, whereas `src/lin2.c` (lines 53–57, 111–125) and `src/platrs2.c` (line 244) split the plaintext into `p * t + e_t` over unconstrained witness blocks `L2_T` and `L2_ET` absent from rows 1–4. At Set-III (`q = 8,380,417, p = 16,383`), any enrolled member's `P_{2,v}` decomposes within the witness bound (`\|t\| <= 256`, `\|e_t\| <= 8,191`), letting a corrupt member `pi` produce linked signatures (`platrs2_link == 1`) accepted by `platrs2_verify_at` at `pi` whose `platrs2_open` outputs are `P_{2,pi} != P_{2,v}` (violating Definition 4(2) `Link_hon`, Theorem 16). Note that `platrs2_judge` subsequently re-runs `platrs2_verify_at` at `v`, fails, and returns `acquit` rather than convicting `v`. |
| **`ATK-1`** (Unbound public verification & ledger admission) | **Overstated -> Narrowed** | The original authors *explicitly* define `Verify` as a well-formedness check that omits ring membership from Eq. (9) (`arXiv:2611.30453v1` lines 263–266, 530–533, Algorithm 2 line 18), require `Confirm(i, sigma, rho) = 1` in Definition 6 (`Unforgeability`, Theorem 18), note in Appendix B-E (line 1069) that keys outside `R` cause `Judge` to return `acquit`, and explicitly disclose in `include/platrs2.h` (lines 4–12) and the Table IV footnote (line 812) that `platrs2_verify` returns `PLATRS2_ENOBIND (-4)` while benchmarks measure `platrs2_verify_at` at a known index. Thus an outsider signature does *not* break Definition 6. The surviving issue is a **model/deployment gap** between Section III-B's ledger `Endorse` rule (which admits submissions on `Verify = 1` alone while `rho` is withheld from `sigma`) and Section V-C's deferral of ring membership to `Confirm`. |
| **`ATK-4`** (Noise-inflation double-signing) | **Overstated -> Narrowed** | Definition 5 (`Authority-only opening`, Theorem 17) is strictly a *non-frameability* game requiring `Judge = convict` on a non-signer; forcing `Judge = acquit` does *not* violate Definition 5. The surviving observation is that uniform response norm bounds (`819,100` vs. `beta_trace = 1,051` in `src/params.c`, or `B = 500` vs. `beta_trace = 1,296` in Appendix B-J) let a modified client substitute fresh short `e'_tag` (`Link = independent`) and inflate `(r, e_3, e_4)` so `Judge` returns `acquit`, bypassing the **Tier-2 retrospective dispute attribution** workflow described in Sections III-B, VI-C, and VIII. (The authors also noted `params.c`'s v1 `beta_etag` bound inflation in `src/platrs.c` lines 242–247.) |
| **`ATK-5`** (Cyclotomic division norm bound in Proposition 22) | **Overstated -> Narrowed** | Valid mathematical counterexample to a *proof-reduction bound*, not an active protocol forgery exploit. Although the original authors rightly noted in Section VI-A (lines 634–636) that `(c - c')^{-1}` need not preserve norms and remarked that three transcripts remove division, Appendix B-G Proposition 22 (`prop:sim-ext`, lines 1131–1138) defines `w = (z - z')/(c* - c')` and asserts `\|w\|_inf <= 2B = 1,000` (used in the Appendix B-J Lattice Estimator bound `2 * beta_zk`). Explicit weight-20 ternary units `c*, c' in R_q^x` with `c* - c' = 1 + X in R_q^x` and `z = 1, z' = 0` give `\|w\|_inf = (q - 1)/2 = 4,190,208 > 1,000`. |

---

## What the C11 Harness Actually Checks

[`experiments/rb_platrs_eval.c`](experiments/rb_platrs_eval.c) links directly against the unmodified `JackAugust/PLATRS` C11 modules at Set-III (`d = 256, q = 8,380,417, k = 5, l = 6, eta = 3, omega = 20`) and separates three evaluation scopes:

1. **Direct execution against unmodified `JackAugust/PLATRS` functions**:
   - Deterministic verification that `platrs2_verify` returns the documented `PLATRS2_ENOBIND (-4)` status code.
   - `ATK-2`: `500/500` full Fiat–Shamir signatures with `B_hi` absorbed before challenge derivation and non-binary digits `b_{j,1} in {2,3,4,5,6}` accepted by unmodified `platrs2_verify_at` and the selection checks of `platrs2_verify` (`max |lo| = 4,096 = 2^{K_A - 1}`).
   - `ATK-3`: `500/500` linked signature pairs accepted by unmodified `platrs2_verify_at` and `platrs2_link` where `platrs2_open` returns an innocent ring member's `P_{2,v}` (`platrs2_judge` subsequently returns `acquit`).
   - `ATK-4a`: `500/500` unlinked second signatures with `e_4` shifted within `params.c`'s bound accepted by `platrs2_verify_at` and acquitted by `platrs2_judge`.
2. **Local C11 simulation of Paper Algorithms 1–2 & CRT-NTT counterexamples**:
   - Because `platrs2.c` does not implement `u_hat = encode(P_1, P_2) + H * rho`, `ATK-1` (`500/500` outsider acceptances under `Verify = 1`) and `ATK-4b` (`500/500` `y = 0` noise-inflated signatures at `B = 500, beta_trace = 1,296`, mean residual `4,607.4`) run on our local C11 implementation of Paper Algorithms 1–2.
   - `ATK-5` verifies in `R_q` via CRT-NTT that explicit weight-20 ternary units `c*, c'` with `c* - c' = 1 + X` yield `\|(1+X)^{-1}\|_inf = 4,190,208 > 1,000`, and that `500/500` random sparse challenge pairs exceed `1,000` (mean norm `4,173,885.3`).
3. **Candidate repair prototype (`RB-PLATRS`)**:
   - Evaluates a candidate Set-III construction combining a padded 2D bilinear ring accumulator (`B_0 x B_1 >= N`, padded with `ring[0]`), untruncated `A_bin` transcript reconstruction, inline `c_2` coupling (matching Eq. (7) of the paper), and per-block `l_2`/`l_inf` encryption gates (`beta_trace_rb = 350,000`).
   - **Prototype boundaries**: At Set-III's single 23-bit prime `q = 8,380,417`, only the short Gaussian blocks (`B_enc = 6,120`, `B_f = 480`) stay sub-modulus after challenge multiplication; instantiating a complete multi-transcript division-free M-SIS proof for the `gamma = 2^{21}-1` commitment and accumulator responses requires lifting `(H, G)` to a larger auxiliary commitment modulus `q_com >> q` (e.g., 48–64 bits), alongside exact zero-sum lattice Gaussian sampling and an explicit NIZK proof `pi_dec` for `Open`.

### Single-Core Native C11 Benchmark Summary (Set-III, 20 Repetitions After 3 Warm-Ups)

| Ring Size `N` | Official `PLATRS` Size (KiB) | Candidate `RB-PLATRS` Size (KiB) | Official `PLATRS` Sign (ms) | Official `PLATRS` `Verify-At` (known index, ms) | Candidate `RB-PLATRS` Sign (ms) | Candidate `RB-PLATRS` Public `Verify` (index-free, ms) |
|---:|---:|---:|---:|---:|---:|---:|
| `4` | `83.25` | `86.41` | `9.72 ± 0.05` | `3.84 ± 0.04` | `36.79 ± 29.83` | `3.29 ± 0.02` |
| `16` | `89.25` | `87.66` | `10.37 ± 0.06` | `3.99 ± 0.03` | `44.16 ± 34.92` | `3.67 ± 0.04` |
| `64` | `95.25` | `90.16` | `11.08 ± 0.17` | `4.25 ± 0.34` | `55.38 ± 52.71` | `4.75 ± 0.02` |
| `256` | `101.25` | `95.16` | `11.77 ± 0.09` | `4.34 ± 0.07` | `99.01 ± 113.21` | `8.45 ± 0.12` |
| `1024` | `107.25` | `105.16` | `12.52 ± 0.13` | `4.57 ± 0.24` | `303.35 ± 299.42` | `22.00 ± 0.22` |

---

## What the Lean 4.31.0 Files Actually Check

The four modules in [`VerifiedRBPLATRS/`](VerifiedRBPLATRS) (`28` zero-`sorry` theorems, audited by [`VerifiedRBPLATRS/Audit/Axioms.lean`](VerifiedRBPLATRS/Audit/Axioms.lean) to depend only on `propext`, `Classical.choice`, and `Quot.sound`) verify **simplified scalar commutative-ring (`[CommRing R]`) identities and finite integer inequalities**; they do **not** formalize probabilistic games, random oracles, discrete Gaussian rejection sampling, the forking lemma, or module-lattice (`M-LWE` / `M-SIS`) hardness reductions:

| File | Decls | Exact Simplified Algebraic Scope (and Historical Naming Notes) |
|---|---:|---|
| [`ZqCyclotomicExtraction.lean`](VerifiedRBPLATRS/ZqCyclotomicExtraction.lean) | `7` | Explicit coefficient-level verification that `(1 + X) * w(X) = 1` in `Z_q[X]/(X^{256}+1)` at `q = 8,380,417` with `\|w\|_inf = 4,190,208 > 1,000` (`set_iii_prop4_division_falsified`, whose legacy identifier/docstring refers to Proposition 22 of `arXiv:2611.30453v1` as "Proposition 4"), scalar `[CommRing R]` two/three-transcript identities, and scalar integer bound `2 * 6,120 + 2 * 20 * 3 = 12,360 < q`. |
| [`UnboundRingAndFramingAttacks.lean`](VerifiedRBPLATRS/UnboundRingAndFramingAttacks.lean) | `7` | 1D integer models of `cdecompLo` (`\|cdecompLo val K\| <= 2^K` for all `val : Int`), `encodeSplitT` / `encodeSplitEt` at `p = 16,383, q = 8,380,417`, arithmetic constants from `src/params.c` and `src/platrs.c`, scalar `[CommRing R]` single-point mask ambiguity, and a 1D existential integer witness for decryption residual `> 1,296` (whose legacy docstring cites "Theorem 4" rather than Tier-2 attribution relative to Theorem 17). |
| [`RingBoundAccumulator.lean`](VerifiedRBPLATRS/RingBoundAccumulator.lean) | `7` | Scalar `[CommRing R]` identities for untruncated masked-bit `A_bin` reconstruction, degree-2 bilinear expansion `(a_0 + c b_0)(a_1 + c b_1)`, accumulator completeness, 3-point Vandermonde elimination, `Nat` grid index padding `padRingIdx idx N < N`, and an arithmetic byte-count check `two_dim_grid_sublinear_element_saving` (which uses an earlier `mH = 11` bit-packing layout of `108,064` bytes at `N = 1024`, superseded by `mH = 16` and `107,680` bytes in `rb_platrs_eval.c`). |
| [`PerBlockNormAndInlineTrace.lean`](VerifiedRBPLATRS/PerBlockNormAndInlineTrace.lean) | `7` | Scalar `[CommRing R]` inline ciphertext coupling and relaxed decryption identities, 1D triangle-inequality key separation, and concrete integer comparisons (`2 * 350,000 + 1 < q / 11` and `133 * 6,120 < 819,100`). |

To build and verify the Lean 4.31.0 modules:

```bash
lake build
lake env lean VerifiedRBPLATRS/Audit/Axioms.lean
```

---

## Revision Note (December 2026 Second Review)

Relative to the initial December 2026 public working draft, this repository was revised as follows:

1. **Narrowed overstated claims and credited original authors' disclosures**: Retitled the manuscript neutrally; narrowed `ATK-1`, `ATK-4`, and `ATK-5`; and explicitly credited the original authors' disclosures of `PLATRS2_ENOBIND`, index-known Table IV verification timings, Definition 5's non-frameability scope, Definition 6's `Confirm` requirement, Section VI-A's remark on non-norm-preserving ring division, and `src/platrs.c`'s note on v1 `beta_etag` inflation.
2. **Corrected citations**: Fixed eight misnumbered theorem/lemma/proposition/equation references to `arXiv:2611.30453v1` (caused by its shared `[theorem]` counter, e.g., citing Lemma 11, Theorems 16–18, and Propositions 22–23 as "Lemma 2", "Theorems 3–5", and "Propositions 4–5") and corrected the fifth author's surname in `esgin2019oneoutofmany` (`Liu, Dongxi`).
3. **Clarified and upgraded C11 measurements**: Separated unmodified `JackAugust/PLATRS` library tests from our local C11 model of Paper Algorithms 1–2, removed the trivial stub-call row from the empirical trials table, and upgraded `ATK-2` and all four `RB-PLATRS` defense checks in `experiments/rb_platrs_eval.c` to full active end-to-end Fiat–Shamir transcripts.
4. **Calibrated candidate repair and Lean 4.31.0 scope**: Withdrew the erroneous single-modulus inequality `4,194,302 < q/2`, explicitly documented that full multi-transcript M-SIS extraction for `RB-PLATRS`'s commitment/accumulator responses requires a larger auxiliary commitment modulus `q_com >> q`, and documented the simplified scalar scope and legacy identifiers of the untouched zero-`sorry` Lean 4.31.0 modules.
