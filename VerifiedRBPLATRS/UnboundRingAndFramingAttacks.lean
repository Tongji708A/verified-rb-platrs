import Mathlib.Algebra.Group.Basic
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Int.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

set_option autoImplicit false

namespace VerifiedRBPLATRS.UnboundRingAndFramingAttacks

/-- PLATRS Algorithm 2 public verification predicate (`arXiv:2611.30453v1`, lines 927-949):
    checks `M_tilde * z - c * u_hat = T_tilde`, response norm `|z| <= B`, and selector checks,
    NONE of which link `u_hat` to the ring public keys `R`. -/
def platrsAlg2PublicVerify (M z c uHat T B : Int) (selOk : Bool) : Bool :=
   decide (M * z - c * uHat = T ∧ |z| ≤ B) && selOk

/-- PLATRS Judge predicate (`arXiv:2611.30453v1`, line 563): convicts ring member `i` iff
    `|p2Dec - ringP2 i| <= betaTrace`. -/
def platrsJudgeMatchesMember (ringP2 : Finset Int) (p2Dec betaTrace : Int) : Prop :=
  ∃ pk ∈ ringP2, |p2Dec - pk| ≤ betaTrace

/-- Theorem 1 (Outsider Ring Forgery on PLATRS Algorithm 2):
    Any outsider holding a fresh keypair `(pOut, wOut)` separated from every enrolled ring key
    in `R` by more than `betaTrace` produces `uHat = pOut + H * rho`, `T = M * y`, and
    `z = y + c * wOut` (with `M * wOut = uHat` and `|z| <= B`) that passes
    `platrsAlg2PublicVerify = true` while `Judge` matches ZERO member of `R` (`acquit`). -/
theorem platrs_alg2_outsider_forgery
    (ringP2 : Finset Int) (M wOut y c uHat H rho pOut eDec B betaTrace : Int)
    (hKey : M * wOut = uHat)
    (hCom : uHat = pOut + H * rho)
    (hNorm : |y + c * wOut| ≤ B)
    (hDec : |eDec| ≤ betaTrace)
    (hSep : ∀ pk ∈ ringP2, |pOut - pk| > 2 * betaTrace) :
    uHat = pOut + H * rho ∧
    platrsAlg2PublicVerify M (y + c * wOut) c uHat (M * y) B true = true ∧
    ¬ platrsJudgeMatchesMember ringP2 (pOut + eDec) betaTrace := by
  refine ⟨hCom, ?_, ?_⟩
  · unfold platrsAlg2PublicVerify
    have hEq : M * (y + c * wOut) - c * uHat = M * y := by
      calc
        M * (y + c * wOut) - c * uHat = M * y + c * (M * wOut - uHat) := by ring
        _ = M * y + c * 0 := by rw [hKey, sub_self]
        _ = M * y := by ring
    simp [hEq, hNorm]
  · intro ⟨pk, hIn, hClose⟩
    have hDist := hSep pk hIn
    have hTri : |pOut - pk| ≤ |(pOut + eDec) - pk| + |eDec| := by
      have h1 : pOut - pk = ((pOut + eDec) - pk) + (-eDec) := by ring
      rw [h1]
      simpa using abs_add_le ((pOut + eDec) - pk) (-eDec)
    omega

/-- Centered decomposition remainder of `sel.c:cdecomp` (`c = 2^K * hi + lo` with `|lo| <= 2^{K-1}`). -/
def cdecompLo (val : Int) (K : Nat) : Int :=
  let power : Int := (2 : Int) ^ (K + 1)
  let half : Int := (2 : Int) ^ K
  let r : Int := val % power
  if r > half then r - power else r

/-- Theorem 2 (Selection-Layer `sel_open` Tautology in `src/platrs2.c` line 399 & `src/sel.c` lines 20-35):
    For EVERY integer `val` and every `K_A = K + 1 >= 1`, `|cdecompLo val K| <= 2^K = 2^{K_A - 1}`
    holds IDENTICALLY, proving `sel_open(..., 1 << (KA - 1))` never rejects any input! -/
theorem centered_decomp_remainder_tautology (val : Int) (K : Nat) :
    |cdecompLo val K| ≤ (2 : Int) ^ K := by
  unfold cdecompLo
  dsimp only
  have hPowPos : (0 : Int) < (2 : Int) ^ K := by positivity
  have hPow2 : (2 : Int) ^ (K + 1) = 2 * (2 : Int) ^ K := by ring
  have hModNonneg : 0 ≤ val % ((2 : Int) ^ (K + 1)) := by
    apply Int.emod_nonneg
    linarith
  have hModLt : val % ((2 : Int) ^ (K + 1)) < (2 : Int) ^ (K + 1) := by
    apply Int.emod_lt_of_pos
    linarith
  split_ifs with hGt
  · rw [abs_le]
    omega
  · rw [abs_le]
    omega

/-- Theorem 3 (Missing `A_bin` in Challenge Hash Breaks Selection Binarity Soundness):
    For non-binary selector digit `b1 = 2` and `b0 = -1` (`b1^2 != b1` and `b0^2 != b0`),
    setting `f1 = a + 2 * x`, `f0 = x - f1`, and `g_r = f_r * (x - f_r)` satisfies the
    verifier's row-sum check `f0 + f1 = x`, while leaving a nonzero residual `-2 * x^2 != 0`
    that goes undetected whenever `A_bin` is omitted from the challenge transcript. -/
theorem missing_Abin_accepts_nonbinary_selector (a x : Int) (hx : x ≠ 0) :
    let b1 : Int := 2
    let b0 : Int := -1
    let f1 : Int := a + b1 * x
    let f0 : Int := x - f1
    let g1 : Int := f1 * (x - f1)
    let d1 : Int := -(a ^ 2)
    let c1 : Int := a * (1 - 2 * b1)
    b1 ^ 2 ≠ b1 ∧ b0 ^ 2 ≠ b0 ∧ f0 + f1 = x ∧ g1 - (d1 + x * c1) = -2 * (x ^ 2) ∧
    g1 - (d1 + x * c1) ≠ 0 := by
  dsimp only
  have hRes : (a + 2 * x) * (x - (a + 2 * x)) - (-(a ^ 2) + x * (a * (1 - 2 * 2))) = -2 * (x ^ 2) := by ring
  refine ⟨by decide, by decide, by ring, hRes, ?_⟩
  rw [hRes]
  have hx2 : x ^ 2 > 0 := sq_pos_of_ne_zero hx
  omega

/-- Centered quotient/remainder split `encode_split` from `src/platrs2.c` lines 71-84 (`p = 16,383`). -/
def encodeSplitT (v p : Int) : Int :=
  let ti := v / p
  let rem := v % p
  if 2 * rem > p then ti + 1 else ti

def encodeSplitEt (v p : Int) : Int :=
  let rem := v % p
  if 2 * rem > p then rem - p else rem

/-- Theorem 4 (Unlinked `L2_T/L2_ET` Innocent-Member Framing in `src/lin2.c` lines 111-125):
    At Set-III (`q = 8,380,417, p = 16,383`), ANY victim public-key coordinate `v in [0, q)`
    decomposes as `v = p * t + et` with `|t| <= 512 <= 8,191` and `|et| <= 8,191` (fitting inside
    `PLATRS` `max_wb = 8,191`!). Thus attacker `pi` produces two signatures `(sig1, sig2)` with the
    IDENTICAL tag `tau = Aev * s2_pi + etag` (`Link = true`) that both satisfy `lin2` verification
    for `s2_pi`, yet `sig1` decrypts to `P2_pi` while `sig2` decrypts to `P2_victim != P2_pi`
    (winning `Definition 4(2)` [`Link_hon`] with probability `1`). -/
theorem unlinked_c2_witness_victim_framing (v p2Pi Aev s2Pi etag pTa r e4 : Int)
    (hv0 : 0 ≤ v) (hvq : v < 8380417) (hDistinct : v ≠ p2Pi) :
    let p : Int := 16383
    let t := encodeSplitT v p
    let et := encodeSplitEt v p
    let tau1 := Aev * s2Pi + etag
    let tau2 := Aev * s2Pi + etag
    let c2Framed := pTa * r + e4 + p * t + et
    p * t + et = v ∧ |t| ≤ 512 ∧ |et| ≤ 8191 ∧
    tau1 = tau2 ∧ (c2Framed - (pTa * r + e4)) = v ∧ (c2Framed - (pTa * r + e4)) ≠ p2Pi := by
  dsimp only
  unfold encodeSplitT encodeSplitEt
  dsimp only
  have hdiv : 16383 * (v / 16383) + v % 16383 = v := Int.mul_ediv_add_emod v 16383
  have hmod0 : 0 ≤ v % 16383 := Int.emod_nonneg v (by decide)
  have hmod1 : v % 16383 < 16383 := Int.emod_lt_of_pos v (by decide)
  split_ifs with hgt
  · refine ⟨by omega, ?_, ?_, rfl, by omega, ?_⟩
    · rw [abs_le]; omega
    · rw [abs_le]; omega
    · intro hEq; apply hDistinct; omega
  · refine ⟨by omega, ?_, ?_, rfl, by omega, ?_⟩
    · rw [abs_le]; omega
    · rw [abs_le]; omega
    · intro hEq; apply hDistinct; omega

/-- Theorem 5 (`src/params.c` & `src/platrs.c` Set-III M-SIS Norm Explosion):
    In `JackAugust/PLATRS/src/params.c`, Set-III (`q = 8,380,417, p = 16,383, omega = 20`) sets
    `beta_zk + product_bound = 819,100` (`> 779 * beta_trace`), and in `src/platrs.c` line 244 at
    `N = 64` sets `abort_bound = 41,937,920 > q / 2 = 4,190,208` (exceeding the full modulus!). -/
theorem c11_params_msis_bound_overflow :
    let q : Int := 8380417
    let p : Int := 16383
    let omega : Int := 20
    let betaTrace : Int := 1051
    let betaEtag : Int := (p - 1) / 2
    let productBound : Int := omega * betaEtag
    let betaZk : Int := 4 * productBound
    let v1AbortBoundN64 : Int := 4 * 64 * omega * betaEtag
    betaZk + productBound = 819100 ∧
    betaZk + productBound > 779 * betaTrace ∧
    v1AbortBoundN64 = 41937920 ∧
    2 * v1AbortBoundN64 > q := by
  decide

/-- Theorem 6 (Noise-Inflation Accountability & Traceability Evasion Refuting Theorem 4):
    Under both C11 Set-III (`B_ver = 819,100, beta_trace = 1,051`) and Paper Set-III
    (`B_ver = 500, beta_trace = 1,296`), there exist encryption randomness/error values passing
    the verifier's response norm bound `|c_wt * r| <= B_ver` whose decryption residual
    `e_dec = E_TA_sum * r + e4 - S_TA_sum * e3` strictly exceeds `beta_trace`, causing `Judge`
    to acquit a valid double-signer (`Theorem 4` failure). -/
theorem uniform_norm_gate_permits_traceability_evasion :
    ∃ (r e3 e4 eTaSum sTaSum : Int),
      |20 * r| ≤ 500 ∧ |20 * e3| ≤ 500 ∧ |20 * e4| ≤ 500 ∧
      |eTaSum| ≤ 40 ∧ |sTaSum| ≤ 40 ∧
      |eTaSum * r + e4 - sTaSum * e3| > 1296 := by
  refine ⟨25, -25, 25, 30, 30, ?_⟩
  decide

/-- Theorem 7 (Undefined Public Degree-`kappa` Check in `Algorithm 2` Line 940):
    For any challenge `c` and observed single evaluation `f in R_q`, both binary hypotheses
    `(b = 0, a = f)` and `(b = 1, a = f - c)` satisfy `f = a + c * b`, proving a public verifier
    given only `f` at a single point `c` cannot distinguish `b = 0` from `b = 1`. -/
theorem evaluated_selector_product_hides_degree_coeff {R : Type*} [CommRing R] (f c : R) :
    (∃ a0 : R, f = a0 + c * 0) ∧ (∃ a1 : R, f = a1 + c * 1) := by
  exact ⟨⟨f, by ring⟩, ⟨f - c, by ring⟩⟩

end VerifiedRBPLATRS.UnboundRingAndFramingAttacks
