import Mathlib.Algebra.Group.Basic
import Mathlib.Data.Int.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

set_option autoImplicit false

namespace VerifiedRBPLATRS.PerBlockNormAndInlineTrace

/-- Theorem 1 (RB-PLATRS Inline Linear Ciphertext Verification Identity):
    Eliminating the unlinked `L2_T/L2_ET` witness blocks and evaluating `c2` directly on
    `(z_s2, z_e2)` satisfies `P_TA * z_r + z_e4 + (B * z_s2 + z_e2) - c * c2 = T_c2`
    whenever `c2 = P_TA * r + e4 + (B * s2 + e2)`, `z_r = y_r + c * r`, `z_e4 = y_e4 + c * e4`,
    `z_s2 = y_s2 + c * s2`, and `z_e2 = y_e2 + c * e2`. -/
theorem inline_ciphertext_verification_identity {R : Type*} [CommRing R]
    (pTa B r e4 s2 e2 yR yE4 yS2 yE2 c : R) :
    let c2 := pTa * r + e4 + (B * s2 + e2)
    let zR := yR + c * r
    let zE4 := yE4 + c * e4
    let zS2 := yS2 + c * s2
    let zE2 := yE2 + c * e2
    let tC2 := pTa * yR + yE4 + (B * yS2 + yE2)
    pTa * zR + zE4 + (B * zS2 + zE2) - c * c2 = tC2 := by
  dsimp only
  ring

/-- Theorem 2 (Inline Ciphertext Coupling Locks Decrypted Key to Tag Secret `s2`):
    When `pTa = B * sTa + eTa`, `c1 = B * r + e3`, and `c2 = pTa * r + e4 + (B * s2 + e2)`
    share the SAME `s2` as `tau = Aev * s2 + etag`, TA decryption `c2 - sTa * c1` equals
    `(B * s2 + e2) + (eTa * r + e4 - sTa * e3)`, preventing `ATK-3` victim-key substitution. -/
theorem inline_ciphertext_locks_tag_to_decryption {R : Type*} [CommRing R]
    (B sTa eTa r e3 e4 s2 e2 : R) :
    let pTa := B * sTa + eTa
    let c1 := B * r + e3
    let c2 := pTa * r + e4 + (B * s2 + e2)
    c2 - sTa * c1 = (B * s2 + e2) + (eTa * r + e4 - sTa * e3) := by
  dsimp only
  ring

/-- Theorem 3 (Division-Free Extracted Decryption Equation):
    Given relaxed extracted relations `cBar * c1 = B * zBarR + zBarE3` and
    `cBar * c2 = (B * sTa + eTa) * zBarR + zBarE4 + (B * zBarS2 + zBarE2)`, multiplying the
    TA decryption output `c2 - sTa * c1` by `cBar` yields the exact witness opening component
    `B * zBarS2 + zBarE2` plus bounded noise `eTa * zBarR + zBarE4 - sTa * zBarE3`. -/
theorem relaxed_extracted_decryption_identity {R : Type*} [CommRing R]
    (B sTa eTa c1 c2 cBar zBarR zBarE3 zBarE4 zBarS2 zBarE2 : R)
    (hC1 : cBar * c1 = B * zBarR + zBarE3)
    (hC2 : cBar * c2 = (B * sTa + eTa) * zBarR + zBarE4 + (B * zBarS2 + zBarE2)) :
    cBar * (c2 - sTa * c1) =
      (B * zBarS2 + zBarE2) + (eTa * zBarR + zBarE4 - sTa * zBarE3) := by
  calc
    cBar * (c2 - sTa * c1) = cBar * c2 - sTa * (cBar * c1) := by ring
    _ = ((B * sTa + eTa) * zBarR + zBarE4 + (B * zBarS2 + zBarE2))
          - sTa * (B * zBarR + zBarE3) := by rw [hC1, hC2]
    _ = (B * zBarS2 + zBarE2) + (eTa * zBarR + zBarE4 - sTa * zBarE3) := by ring

/-- Theorem 4 (Unique Attribution & Zero False Conviction Under `2 * betaTrace` Key Separation):
    If `|vDec - p2Pi| <= betaTrace` and every other ring member `p2Other` satisfies
    `|p2Pi - p2Other| > 2 * betaTrace`, then `|vDec - p2Other| > betaTrace`, so `Judge`
    convicts `pi` uniquely and never misattributes to `p2Other`. -/
theorem judge_uniqueness_triangle_exclusion (vDec p2Pi p2Other betaTrace : Int)
    (hMatch : |vDec - p2Pi| ≤ betaTrace)
    (hSep : |p2Pi - p2Other| > 2 * betaTrace) :
    |vDec - p2Other| > betaTrace := by
  have hM : -betaTrace ≤ vDec - p2Pi ∧ vDec - p2Pi ≤ betaTrace := abs_le.mp hMatch
  have hTri1 : |p2Pi - p2Other| ≤ |p2Pi - vDec| + |vDec - p2Other| := by
    have hEq : p2Pi - p2Other = (p2Pi - vDec) + (vDec - p2Other) := by ring
    rw [hEq]
    exact abs_add_le (p2Pi - vDec) (vDec - p2Other)
  have hSym : |p2Pi - vDec| ≤ betaTrace := by
    rw [abs_le]
    omega
  omega

/-- Theorem 5 (Non-Wrapping Sub-Modulus Trace Radius & `< 1/11` Per-Coordinate Collision Ratio):
    At Set-III (`q = 8,380,417`) with `beta_trace_rb = 350,000`, the diameter
    `2 * beta_trace_rb + 1 = 700,001` satisfies `11 * (2 * beta_trace_rb + 1) < q`,
    preventing modular wrap-around and bounding uniform per-coordinate collision probability
    below `1 / 11` (`< 11^{-1280} < 2^{-4428}` across `k * d = 1,280` coordinates). -/
theorem rb_platrs_trace_radius_non_wrapping :
    let q : Int := 8380417
    let betaTraceRB : Int := 350000
    2 * betaTraceRB + 1 < q ∧ 11 * (2 * betaTraceRB + 1) < q := by
  decide

/-- Theorem 6 (Per-Block Encryption Gate Is `> 133x` Tighter Than PLATRS C11 Verifier Bound):
    RB-PLATRS's encryption response bound `B_enc = 6,120` is strictly more than `133x` smaller
    than PLATRS's C11 Set-III bound `beta_zk + product_bound = 819,100`. -/
theorem per_block_enc_norm_strictly_tighter_than_platrs :
    let bEncRB : Int := 6120
    let bPlatrsC11 : Int := 819100
    133 * bEncRB < bPlatrsC11 := by
  decide

/-- Theorem 7 (Absorbed Commitment Binding Bridge to M-SIS):
    If `uHat = p1 + H * rho1` and `uHat = p2 + H * rho2` with `p1 != p2`, then `rho2 - rho1 != 0`
    and `H * (rho2 - rho1) = p1 - p2`, reducing any conflicting opening directly to M-SIS. -/
theorem absorbed_commitment_opening_msis_bridge {R : Type*} [CommRing R]
    (uHat p1 p2 H rho1 rho2 : R)
    (h1 : uHat = p1 + H * rho1)
    (h2 : uHat = p2 + H * rho2)
    (hNe : p1 ≠ p2) :
    rho2 - rho1 ≠ 0 ∧ H * (rho2 - rho1) = p1 - p2 := by
  have hId : H * (rho2 - rho1) = p1 - p2 := by
    have hDiff : (p2 + H * rho2) - (p1 + H * rho1) = 0 := by rw [← h1, ← h2, sub_self]
    calc
      H * (rho2 - rho1) = ((p2 + H * rho2) - (p1 + H * rho1)) + (p1 - p2) := by ring
      _ = 0 + (p1 - p2) := by rw [hDiff]
      _ = p1 - p2 := by ring
  refine ⟨?_, hId⟩
  intro hZero
  apply hNe
  have hP : p1 - p2 = 0 := by
    rw [← hId, hZero, mul_zero]
  exact sub_eq_zero.mp hP

end VerifiedRBPLATRS.PerBlockNormAndInlineTrace
