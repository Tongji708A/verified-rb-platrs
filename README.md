# Verified RB-PLATRS: Cryptanalysis of Unbound Index-Free PLATRS (arXiv:2611.30453v1), 2D Bilinear Ring-Accumulator Repair & Lean 4 Formalization [Preliminary Work]

> [!WARNING]
> **Status: unreviewed preliminary analysis.** This work has not been peer reviewed, and the original authors have not yet been contacted. The findings, attack models, and benchmark figures may contain errors or overstatements; the C11 baselines are mostly our own reimplementation of the original scheme, and the Lean proofs cover simplified algebraic models, not the full protocol. Corrections from the original authors and the community are welcome via GitHub issues.


[![Lean CI](https://github.com/Tongji708A/verified-rb-platrs/actions/workflows/lean_action_ci.yml/badge.svg?branch=main)](https://github.com/Tongji708A/verified-rb-platrs/actions/workflows/lean_action_ci.yml)

> [!WARNING]
> **Preliminary Work Status Notice**: This repository hosts **preliminary academic research work** (December 2026), including an **unrefereed preliminary working manuscript** ([`paper/RB-PLATRS-Preliminary-Draft.pdf`](paper/RB-PLATRS-Preliminary-Draft.pdf)), reproducible native C11 cryptanalysis and benchmark harnesses ([`experiments/rb_platrs_eval.c`](experiments/rb_platrs_eval.c)), and mechanized Lean 4.31.0 formal proofs ([`VerifiedRBPLATRS/`](VerifiedRBPLATRS)). All theoretical analyses, protocol parameters, and empirical measurements represent ongoing preliminary research that has **not yet undergone peer review** and may be revised in subsequent versions.

> [!NOTE]
> **Mandatory Disclaimer & Original Authors' Rights Notice**: All rights, intellectual property, cryptographic designs, protocol specifications, any applicable patent rights, and academic credit for external baseline constructions analyzed in this repository—specifically *PLATRS: A Lattice-Based Linkable Accountable Ring Signature for Permissioned Blockchains* ([arXiv:2611.30453v1](https://arxiv.org/abs/2611.30453), [`JackAugust/PLATRS`](https://github.com/JackAugust/PLATRS)) by Jie Zhang, Xiaohong Li, Honglin Mao, Ruitao Feng, Lingyun Yuan, and Guangdong Bai—belong **exclusively to their respective original authors and rightsholders**. This repository is an independent, non-commercial academic effort provided strictly **"AS IS"**, without warranty of any kind, express or implied, for academic research and educational verification only; it claims no ownership, endorsement, affiliation, or license over any external work, and is not intended for production cryptographic deployment without independent security review.

---

## Preliminary Working Paper & Reproducible Artifacts

- **Preliminary Manuscript PDF**: [**`paper/RB-PLATRS-Preliminary-Draft.pdf`**](paper/RB-PLATRS-Preliminary-Draft.pdf) — *Ring-Bound Accountable Lattice Ring Signatures via Unbound-Verification Cryptanalysis and Bilinear Accumulator Repair* by Hao Xu (College of Electronic and Information Engineering, Tongji University, December 2026, Preliminary Working Draft).
- **LaTeX Source & Vector Figures**: [`paper/main.tex`](paper/main.tex), [`paper/refs.bib`](paper/refs.bib), [`paper/figures/fig_latency_scaling.pdf`](paper/figures/fig_latency_scaling.pdf).
- **Native C11 Cryptanalysis & `RB-PLATRS` Benchmark Driver**: [`experiments/rb_platrs_eval.c`](experiments/rb_platrs_eval.c) and [`experiments/benchmark_results.json`](experiments/benchmark_results.json) (compiled via `clang 22.1.4 -O3 -std=c11` linked directly against unmodified `JackAugust/PLATRS`).
- **Zero-`sorry` Lean 4.31.0 Formalization**: [`VerifiedRBPLATRS/`](VerifiedRBPLATRS) (`28` machine-checked declarations pinned to `Lean 4.31.0` + `mathlib v4.31.0`, audited in [`VerifiedRBPLATRS/Audit/Axioms.lean`](VerifiedRBPLATRS/Audit/Axioms.lean)).

---

## What Problems Were Identified in `PLATRS` (`arXiv:2611.30453v1`) & How We Improved Them in `RB-PLATRS`

While attempting to mechanize the main security claims (Proposition 4 and Theorems 2–5) of `PLATRS` ([arXiv:2611.30453v1](https://arxiv.org/abs/2611.30453)) and auditing its open-source C11 library ([`JackAugust/PLATRS`](https://github.com/JackAugust/PLATRS)) at Set-III (`d = 256, q = 8,380,417, k = 5, l = 6, eta = 3, omega = 20`), we identified **five protocol, proof-reduction, and implementation breakdowns**, and constructed **`RB-PLATRS`** to repair every one of them:

1. **`ATK-1` — Unbound Public Verification (`PLATRS2_ENOBIND`) & Probability-`1` Outsider Endorsement Forgery**:
   - **Problem in `PLATRS`**: Section V-C and Algorithm 2 intentionally omit ring membership from the proved relation `R`, checking `M_tilde z - c u_hat = T_tilde` against prover-supplied `u_hat = (P_1, P_2) + H rho` without binding `u_hat` or the selector digits to the ring `R` (deferring membership to `Confirm`, which requires secret `rho` never sent in `sigma`, and `Judge`, which runs only on conflicts). Consequently, **any unauthenticated outsider holding zero keys in `R`** generates an independent lattice keypair `(pk_out, sk_out)` outside `R`, passes Algorithm 2 `Verify = 1` in **`500/500` (`100.0%`)** trials (admitted as `ENDORSED` on the ledger), and causes `Judge` to return `acquit` in **`500/500` (`100.0%`)** trials. Meanwhile, the reference C11 entry `platrs2_verify` returns `PLATRS2_ENOBIND` (`-4`) on **`500/500` (`100.0%`)** honest signatures (benchmarking `platrs2_verify_at` with the secret signer index passed in plaintext instead).
   - **Improvement in `RB-PLATRS`**: Introduces a **padded quadratic 2D bilinear ring accumulator** (`kappa = 2`, `B_0 x B_1 >= N`, padding `[N, B_0 B_1)` with enrolled `ring[0] in R`) that verifies `sum_{r0,r1} f_{0,r0} f_{1,r1} p_{(r0,r1)} + H z_acc - c E_1 - c^2 u_hat = E_0` directly inside public index-free `Verify` (reconstructing `E_0` into `H_3` at `0` extra signature bytes), blocking **`500/500` (`100.0%`)** of outsider forgeries without needing any `Confirm` secret opening.

2. **`ATK-2` — Selection-Layer `cdecomp` Remainder Tautology & Missing `A_bin` Transcript Binding**:
   - **Problem in `PLATRS`**: Algorithm 1 omits `A_bin` from both `sigma` and `H_3`, and `src/platrs2.c` (line 399) calls `sel_open(..., 1 << (KA - 1))`, testing whether the centered remainder modulo `2^{K_A}` satisfies `|lo| <= 2^{K_A - 1}`. Because centered reduction modulo `2^{K_A}` satisfies `|lo| <= 2^{K_A - 1}` **identically for every integer**, unmodified `sel_rowsum_ok` + `sel_open` accepts **`500/500` (`100.0%`)** of forged non-binary selector proofs (`b_{j,1} in {2..6}`). Moreover, Algorithm 2 line 11 asks the public verifier to read a formal degree-`kappa` leading coefficient from a single ring evaluation `f_{j,r} in R_q`, which is mathematically undefined without `a_{j,r}`.
   - **Improvement in `RB-PLATRS`**: Transmits untruncated `B_bin = G(r_b, b, c_bin)` (`k = 5` ring elements), computes `g_{j,r} = f_{j,r}(c - f_{j,r})` locally (eliminating `g` from `sigma`!), and reconstructs exact `A_bin_hat = G(z_b, f, g) - c B_bin` directly inside `H_3`—eliminating `87%` carry-boundary restarts and rejecting **`500/500` (`100.0%`)** of non-binary perturbations.

3. **`ATK-3` — Uncoupled `L2_T / L2_ET` Ciphertext Witness Blocks Permitting `100%` Innocent-Member Framing (`Link_hon` Break)**:
   - **Problem in `PLATRS`**: In `src/lin2.c` (lines 111–125), row 5 replaces `encode(B s_2 + e_2)` with `p * t + e_t` over two unconstrained witness blocks `L2_T` and `L2_ET` that appear in no other row. At Set-III (`q = 8,380,417, p = 16,383`), any innocent victim's public key `P_{2,v}` splits into `|t| <= 512` and `|e_t| <= 8,191` within the verifier bound. Thus a corrupt member `pi` signs twice on the same event with the **identical keyed tag** (`platrs2_link == 1`) while encrypting `P_{2,pi}` in `sigma_1` and victim `P_{2,v}` in `sigma_2`, passing `platrs2_verify_at == 0` and winning the paper's own Definition 4(2) (`Link_hon`) game in **`500/500` (`100.0%`)** trials.
   - **Improvement in `RB-PLATRS`**: Evaluates row 5 **inline** as `T_{c2} = P_TA^T z_r + z_{e4} + encode(B z_{s2} + z_{e2}) - c c_2` directly on `(z_{s2}, z_{e2})`, algebraically locking the decrypted key to the tag secret (`500/500 = 100.0%` framing attempts rejected) while deleting `12` witness polynomials.

4. **`ATK-4` — Noise-Inflation Accountability & Traceability Evasion (`Theorem 4` Break)**:
   - **Problem in `PLATRS`**: Checking one global infinity norm `||z||_inf <= B` across all witness blocks (`B = 819,100` vs `beta_trace = 1,051` in `params.c`; `B = 500` vs `beta_trace = 1,296` in the paper) lets a double-signer pick fresh `e'_tag` (`Link = 0`) and moderate `(r, e_3, e_4)` satisfying `||c r||_inf <= B` whose decryption residual exceeds `beta_trace` (mean residual `4564.3 > 1,296` even under strict `||z||_inf <= 500`), causing `Judge` to acquit in **`500/500` (`100.0%`)** C11 trials and **`500/500` (`100.0%`)** paper-bound trials.
   - **Improvement in `RB-PLATRS`**: Pairs ternary authority encryption with **per-block Gaussian `l_2 + l_inf` norm gates** (`||z_r||_2^2 + ||z_{e3}||_2^2 <= 64,000^2`, `||z_enc||_inf <= 6,120`—over `133×` tighter than `PLATRS` C11) and a matched `Judge` radius `beta_trace_rb = 350,000` (non-signer collision `< 2^{-4570}`), attributing **`500/500` (`100.0%`)** of norm-saturating signatures accurately.

5. **`ATK-5` — Falsification of `Proposition 4` (`Simulation Extractability`) Over `R_q` & Division-Free Repair**:
   - **Problem in `PLATRS`**: Proposition 4 (lines 1131–1137) claims that dividing `z - z'` (`||z - z'||_inf <= 2B = 1,000`) by an invertible challenge difference `c* - c' in R_q^x` yields `w = (z - z')/(c* - c')` satisfying `||w||_inf <= 2B = 1,000`. At Set-III (`d = 256, q = 8,380,417`), we prove in Lean 4 and C11 that `1 + X in R_q^x` is a unit whose inverse `(1 + X)^{-1}` has **`||w||_inf = (q - 1)/2 = 4,190,208`** (`4,190.2×` above `2B = 1,000`), and **`500/500` (`100.0%`)** of random invertible sparse challenge pairs violate `||w||_inf <= 1,000` (mean norm `4,173,643.6`).
   - **Improvement in `RB-PLATRS`**: Eliminates cyclotomic ring division entirely, proving unforgeability, linkability soundness, and 3-point Vandermonde accumulator binding via **division-free relaxed M-SIS kernel vectors** (`w* = z_bar - c_bar w_i`, `||w*||_inf <= 4,194,302 < q / 2`).

---

## What We Accomplished & Native C11 Benchmark Summary

| Ring Size `N` | `PLATRS` Size (KiB) | `RB-PLATRS` Size (KiB) | `PLATRS` Public `Verify` | `PLATRS` `Verify-At` (leaks `pi`) | `RB-PLATRS` Sign (ms) | `RB-PLATRS` Public Index-Free `Verify` (ms) |
|---:|---:|---:|---|---:|---:|---:|
| `16` | `89.25` | `87.66` | `ENOBIND (-4)` | `4.00 ± 0.08` | `34.04 ± 28.20` | `3.68 ± 0.03` |
| `64` | `95.25` | `90.16` | `ENOBIND (-4)` | `4.15 ± 0.05` | `40.46 ± 36.32` | `4.78 ± 0.03` |
| `256` | `101.25` | `95.16` | `ENOBIND (-4)` | `4.36 ± 0.06` | `152.45 ± 120.91` | `8.58 ± 0.20` |
| `1024` | `107.25` | `105.16` | `ENOBIND (-4)` | `4.49 ± 0.02` | `324.79 ± 277.71` | `22.12 ± 0.80` |

### Lean 4.31.0 Mechanized Declaration Map (`28` Zero-`sorry` Theorems)

| Module Focus | Key Declarations | File |
|---|---|---|
| Refutation of `PLATRS` Proposition 4 (`(1+X)^{-1}` norm `(q-1)/2 = 4,190,208 > 2B = 1,000` in `ℤ_q[X]/(X^256+1)`) and 2/3-transcript division-free relaxed M-SIS kernel extraction | `one_plus_X_alternating_mul_identity`, `set_iii_prop4_division_falsified`, `relaxed_two_transcript_relation`, `division_free_honest_key_msis_kernel`, `division_free_cross_tag_msis_kernel`, `three_transcript_homogeneous_msis`, `set_iii_relaxed_norm_strictly_submodulus` | [`ZqCyclotomicExtraction.lean`](VerifiedRBPLATRS/ZqCyclotomicExtraction.lean) |
| Formal proofs of `PLATRS` Algorithm 2 outsider ring forgery, `cdecomp` remainder tautology (`|lo| <= 2^{K_A-1}`), unlinked `L2_T/L2_ET` innocent-member framing (`Link_hon` break), and noise-inflation traceability evasion | `platrs_alg2_outsider_forgery`, `centered_decomp_remainder_tautology`, `missing_Abin_accepts_nonbinary_selector`, `unlinked_c2_witness_victim_framing`, `c11_params_msis_bound_overflow`, `uniform_norm_gate_permits_traceability_evasion`, `evaluated_selector_product_hides_degree_coeff` | [`UnboundRingAndFramingAttacks.lean`](VerifiedRBPLATRS/UnboundRingAndFramingAttacks.lean) |
| Exact untruncated masked-bit `A_bin` commitment reconstruction, quadratic 2D bilinear ring-accumulator completeness, non-power-of-two enrolled-key padding, and 3-point Vandermonde membership extraction | `exact_masked_bit_quadratic_identity`, `exact_abin_reconstruction_completeness`, `bilinear_2d_selector_expansion`, `rb_platrs_accumulator_completeness`, `padded_grid_maps_into_enrolled_ring`, `vandermonde_3point_quadratic_extraction`, `two_dim_grid_sublinear_element_saving` | [`RingBoundAccumulator.lean`](VerifiedRBPLATRS/RingBoundAccumulator.lean) |
| Inline linear ciphertext coupling (`c_2` bound directly to tag secret `s_2`), per-block norm bounds (`> 133×` tighter than `PLATRS` C11), unique `Judge` attribution, and absorbed commitment M-SIS binding | `inline_ciphertext_verification_identity`, `inline_ciphertext_locks_tag_to_decryption`, `relaxed_extracted_decryption_identity`, `judge_uniqueness_triangle_exclusion`, `rb_platrs_trace_radius_non_wrapping`, `per_block_enc_norm_strictly_tighter_than_platrs`, `absorbed_commitment_opening_msis_bridge` | [`PerBlockNormAndInlineTrace.lean`](VerifiedRBPLATRS/PerBlockNormAndInlineTrace.lean) |

---

## Open Problems Encountered During Verification & Our Solutions

1. **Non-Power-of-Two Ring Padding Out-of-Range Slot Escape ([`RingBoundAccumulator.lean`](VerifiedRBPLATRS/RingBoundAccumulator.lean))**:
   - **Open Problem During Verification**: When `N` is not an exact product `B_0 * B_1` (e.g., `N = 1000 < 32 * 32 = 1024`), leaving grid slots `[N, B_0 * B_1)` zero-filled allows a cheating prover to select an out-of-range index `pi* in [N, B_0 * B_1)`, collapsing `c^2 * p_{pi*}` to `0`!
   - **Our Solution**: `RB-PLATRS` pads every cell `idx in [N, B_0 * B_1)` with `ring[0] in R`, and Theorem `padded_grid_maps_into_enrolled_ring` proves that **100% of selectable 2D grid coordinates map strictly into an enrolled consortium public key**.
2. **Sign Orientation of the 3-Point Quadratic Vandermonde Eliminator ([`RingBoundAccumulator.lean`](VerifiedRBPLATRS/RingBoundAccumulator.lean))**:
   - **Open Problem During Verification**: Eliminating `E_0 + c_t E_1` across three challenges `(c_0, c_1, c_2)` via cyclic differences `(c_2 - c_1), (c_0 - c_2), (c_1 - c_0)` flips sign relative to the standard Vandermonde matrix determinant if ordered inconsistently.
   - **Our Solution**: Lean 4's `ring` kernel verified the exact sign identity `(c_2 - c_1) c_0^2 + (c_0 - c_2) c_1^2 + (c_1 - c_0) c_2^2 = +(c_1 - c_0)(c_2 - c_0)(c_2 - c_1)` in Theorem `vandermonde_3point_quadratic_extraction`.
3. **Preventing `f^2 mod q` Modular Wraparound in Quadratic Selector Extraction (`rb_platrs_eval.c` & `main.tex`)**:
   - **Open Problem During Verification**: When reconstructing `g_{j,r} = f_{j,r}(c - f_{j,r})` for `A_bin_hat = G(z_b, f, g) - c B_bin`, large uniform selector masks (`2^{16}`) cause `||f_{j,r}^2||_inf` to wrap modulo `q = 8,380,417`, making extracted vectors non-short for M-SIS on `G`, while naive row-sum negation `a_{j,0} = -sum_{r>=1} a_{j,r}` inflates `||f_{j,0}||_2` by `sqrt(B_j - 1)`.
   - **Our Solution**: `RB-PLATRS` projects `B_j` independent discrete Gaussians (`sigma_sel = 76`) onto the zero-sum hyperplane `sum_r a_{j,r} = 0` so `r = 0` has the **exact same standard deviation** as `r >= 1`, and enforces `||f_{j,r}||_inf <= 480` and `||f_{j,r}||_2 <= 1,440` across all `r in [0, B_j)`, deterministically bounding `||g_{j,r}||_inf <= 2,080,800 < q / 4` without modular wraparound.

---

## Verification Guarantees & Build Instructions

- **Zero `sorry` / `admit` / custom `axiom` / `unsafe` / `native_decide`**: Audited by [`VerifiedRBPLATRS/Audit/Axioms.lean`](VerifiedRBPLATRS/Audit/Axioms.lean).
- **Build & Audit**:
  ```bash
  lake build
  lake env lean VerifiedRBPLATRS/Audit/Axioms.lean
  ```
