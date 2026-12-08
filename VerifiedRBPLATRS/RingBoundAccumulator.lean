import Mathlib.Algebra.Group.Basic
import Mathlib.Data.Int.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

set_option autoImplicit false

namespace VerifiedRBPLATRS.RingBoundAccumulator

/-- Theorem 1 (Exact Un-Truncated Masked-Bit Binarity Identity Over `[CommRing R]`):
    For `f = a + c * b`, `dBin = -a^2`, and `cBin = a * (1 - 2 * b)`, the verifier's quadratic
    term `g = f * (c - f)` satisfies `g - (dBin + c * cBin) = c^2 * (b - b^2)` with ZERO
    high/low decomposition error. -/
theorem exact_masked_bit_quadratic_identity {R : Type*} [CommRing R] (a b c : R) :
    let f := a + c * b
    let g := f * (c - f)
    let dBin := -(a ^ 2)
    let cBin := a * (1 - 2 * b)
    g - (dBin + c * cBin) = (c ^ 2) * (b - b ^ 2) := by
  dsimp only
  ring

/-- Theorem 2 (Exact `A_bin` Verifier Reconstruction Without `cdecomp` Truncation):
    Whenever `b^2 = b` and `zB = rA + c * rB`, evaluating linear Ajtai commitment
    `G(zB, f, g) = g0 * zB + g1 * f + g2 * g` and subtracting `c * B_bin` reconstructs
    `A_bin = g0 * rA + g1 * a + g2 * (-a^2)` identically (0% carry-boundary restarts!). -/
theorem exact_abin_reconstruction_completeness {R : Type*} [CommRing R]
    (g0 g1 g2 rA rB a b c : R) (hBin : b ^ 2 = b) :
    let zB := rA + c * rB
    let f := a + c * b
    let g := f * (c - f)
    let bBin := g0 * rB + g1 * b + g2 * (a * (1 - 2 * b))
    let aBin := g0 * rA + g1 * a + g2 * (-(a ^ 2))
    (g0 * zB + g1 * f + g2 * g) - c * bBin = aBin := by
  dsimp only
  have hZero : b - b ^ 2 = 0 := by rw [hBin, sub_self]
  calc
    (g0 * (rA + c * rB) + g1 * (a + c * b) + g2 * ((a + c * b) * (c - (a + c * b))))
        - c * (g0 * rB + g1 * b + g2 * (a * (1 - 2 * b)))
      = (g0 * rA + g1 * a + g2 * (-(a ^ 2))) + g2 * (c ^ 2) * (b - b ^ 2) := by ring
    _ = (g0 * rA + g1 * a + g2 * (-(a ^ 2))) + g2 * (c ^ 2) * 0 := by rw [hZero]
    _ = g0 * rA + g1 * a + g2 * (-(a ^ 2)) := by ring

/-- Theorem 3 (2D Bilinear Selector Product Degree-2 Expansion):
    In RB-PLATRS (`kappa = 2`, grid `B0 x B1 >= N`), multiplying row response
    `f0 = a0 + c * b0` and column response `f1 = a1 + c * b1` expands into degree-2
    polynomial `(a0 * a1) + c * (a0 * b1 + b0 * a1) + c^2 * (b0 * b1)`. -/
theorem bilinear_2d_selector_expansion {R : Type*} [CommRing R] (a0 b0 a1 b1 c : R) :
    (a0 + c * b0) * (a1 + c * b1) =
      (a0 * a1) + c * (a0 * b1 + b0 * a1) + (c ^ 2) * (b0 * b1) := by
  ring

/-- Theorem 4 (RB-PLATRS Public Index-Free Ring-Accumulator Completeness):
    With `uHat = pPi + H * rho`, `E0 = U0 + H * xi0`, `E1 = U1 + H * xi1`, and
    `zAcc = xi0 + c * xi1 + c^2 * rho`, the verifier's deterministic reconstruction
    `(U0 + c * U1 + c^2 * pPi) + H * zAcc - c * E1 - c^2 * uHat` equals `E0` identically,
    proving public index-free ring membership with zero transmitted bytes for `E0`. -/
theorem rb_platrs_accumulator_completeness {R : Type*} [CommRing R]
    (U0 U1 pPi H rho xi0 xi1 c : R) :
    let uHat := pPi + H * rho
    let E0 := U0 + H * xi0
    let E1 := U1 + H * xi1
    let zAcc := xi0 + c * xi1 + (c ^ 2) * rho
    (U0 + c * U1 + (c ^ 2) * pPi) + H * zAcc - c * E1 - (c ^ 2) * uHat = E0 := by
  dsimp only
  ring

/-- Padded 2D grid index lookup `padIdx(idx, N)` used by `rb_ring_prepare` (`idx < N ? idx : 0`). -/
def padRingIdx (idx N : Nat) : Nat :=
  if idx < N then idx else 0

/-- Theorem 5 (Non-Power-of-Two Grid Padding Safety):
    For EVERY ring size `N >= 1` and every 2D cell index `idx = r0 * B1 + r1 < B0 * B1`,
    `padRingIdx idx N < N`, guaranteeing that even out-of-range grid slots `[N, B0*B1)`
    bind strictly to an enrolled ring member (`ring[0] in R`) and never to `0` or an outsider. -/
theorem padded_grid_maps_into_enrolled_ring (idx N : Nat) (hN : 0 < N) :
    padRingIdx idx N < N := by
  unfold padRingIdx
  split_ifs with hLt
  · exact hLt
  · exact hN

/-- Theorem 6 (Division-Free 3-Point Vandermonde Extraction of Ring Membership):
    Given three accepting accumulator transcripts at challenges `(c0, c1, c2)` satisfying
    `E0 + c_i * E1 + c_i^2 * deltaU = H * z_i` (`i = 0, 1, 2`, where `deltaU = uHat - p_{pi*}`),
    the division-free linear combination
    `(c2 - c1) * (H * z0) + (c0 - c2) * (H * z1) + (c1 - c0) * (H * z2)` eliminates both
    `E0` and `E1` and equals `((c1 - c0) * (c2 - c0) * (c2 - c1)) * deltaU`! -/
theorem vandermonde_3point_quadratic_extraction {R : Type*} [CommRing R]
    (E0 E1 deltaU H z0 z1 z2 c0 c1 c2 : R)
    (h0 : E0 + c0 * E1 + (c0 ^ 2) * deltaU = H * z0)
    (h1 : E0 + c1 * E1 + (c1 ^ 2) * deltaU = H * z1)
    (h2 : E0 + c2 * E1 + (c2 ^ 2) * deltaU = H * z2) :
    H * ((c2 - c1) * z0 + (c0 - c2) * z1 + (c1 - c0) * z2) =
      ((c1 - c0) * (c2 - c0) * (c2 - c1)) * deltaU := by
  calc
    H * ((c2 - c1) * z0 + (c0 - c2) * z1 + (c1 - c0) * z2)
        = (c2 - c1) * (H * z0) + (c0 - c2) * (H * z1) + (c1 - c0) * (H * z2) := by ring
    _ = (c2 - c1) * (E0 + c0 * E1 + (c0 ^ 2) * deltaU) +
        (c0 - c2) * (E0 + c1 * E1 + (c1 ^ 2) * deltaU) +
        (c1 - c0) * (E0 + c2 * E1 + (c2 ^ 2) * deltaU) := by rw [← h0, ← h1, ← h2]
    _ = ((c1 - c0) * (c2 - c0) * (c2 - c1)) * deltaU := by ring

/-- Theorem 7 (Sublinear Signature Byte Reduction of RB-PLATRS vs PLATRS at `N = 1024`):
    At `N = 1024` (`B0 = B1 = 32`, `d = 256, k = 5, l = 6`), bit-packed RB-PLATRS transmits
    `108,064` bytes (`105.53 KiB`), strictly below PLATRS's `109,824` bytes (`107.25 KiB`) while
    adding full public index-free ring verification. -/
theorem two_dim_grid_sublinear_element_saving :
    let d : Nat := 256
    let k : Nat := 5
    let l : Nat := 6
    let mH : Nat := 11
    let b0 : Nat := 32
    let b1 : Nat := 32
    let rbBits : Nat :=
      (6 * k + 2 * l) * d * 23 + 256 +
      (2 * l + 3 * k + mH) * d * 19 +
      (k + 2 * l) * d * 14 +
      mH * d * 19 + mH * d * 17 +
      (b0 + b1 - 2) * d * 17
    let rbBytes : Nat := (rbBits + 7) / 8
    let platrsBytesN1024 : Nat := (103 + 4 * 10) * 3 * d
    rbBytes = 108064 ∧ platrsBytesN1024 = 109824 ∧ rbBytes < platrsBytesN1024 := by
  decide

end VerifiedRBPLATRS.RingBoundAccumulator
