import StationaryStates.Common.GaussianSquares

/-! The ordinary weighted trace controls real eigenvalues. Symmetry for the
distinct KMS inner product then gives the sign on every complex matrix. -/
noncomputable section
namespace StationaryStates.Common

open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.Elementwise

variable {ι α : Type} [Fintype ι] [Nonempty ι] [DecidableEq ι] [Fintype α]
variable (β κ : ℝ) (E : ι → ℝ) (F : α → Obs ι) (hF : ∀ a, (F a).IsHermitian)
include hF

/-- Stationarity eliminates the first term in the weighted defect. -/
theorem energyGen_weighted_dissipation (A : Obs ι) :
    ((energyGibbs β E).mat * (Aᴴ * energyGen β κ E F A)).trace.re ≤ 0 := by
  let γ := energyGibbs β E
  let L := energyGen β κ E F
  have hz : (γ.mat * L (Aᴴ * A)).trace = 0 := by
    rw [← energyGen_dual β κ E F, energyPreGen_stationary β κ E F hF,
      Matrix.zero_mul, Matrix.trace_zero]
  have hadj : (γ.mat * ((L A)ᴴ * A)).trace.re = (γ.mat * (Aᴴ * L A)).trace.re := by
    rw [← Complex.conj_re (γ.mat * (Aᴴ * L A)).trace, ← Complex.star_def,
      ← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose, γ.positive.isHermitian.eq, Matrix.trace_mul_comm]
  have hpos : 0 ≤ (γ.mat * (L (Aᴴ * A) - (L A)ᴴ * A - Aᴴ * L A)).trace.re := by
    rw [energyGen_commutator_squares β κ E F, Matrix.mul_sum, Matrix.trace_sum, Complex.re_sum]
    apply Finset.sum_nonneg
    intro a _
    exact weightedTrace_integral_square_nonneg γ
      (fun s => A * energyJump β κ s E (F a) - energyJump β κ s E (F a) * A)
      (energyComm_integrable β κ E (F a) A)
  rw [mul_sub, mul_sub, Matrix.trace_sub, Matrix.trace_sub, hz, Complex.sub_re,
    Complex.sub_re, Complex.zero_re, hadj] at hpos
  change (γ.mat * (Aᴴ * L A)).trace.re ≤ 0
  linarith only [hpos]

/-- The KMS quadratic form is real by symmetry and conjugate symmetry. -/
theorem energyGen_kms_im (A : Obs ι) :
    (kmsForm (energyGibbs β E) A (energyGen β κ E F A)).im = 0 := by
  apply Complex.conj_eq_iff_im.mp
  exact (kmsForm_conj (energyGibbs β E) A (energyGen β κ E F A)).trans
    (energyGen_kms β κ E F hF A A).symm

/-- A real eigenvalue has the sign of the ordinary weighted quadratic form. -/
theorem energyGen_realEigenvalue_nonpos (r : ℝ) (A : Obs ι) (ha : A ≠ 0)
    (he : energyGen β κ E F A = (r : ℂ) • A) : r ≤ 0 := by
  have hw := energyGen_weighted_dissipation β κ E F hF A
  rw [he, Matrix.mul_smul, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul,
    Complex.re_ofReal_mul] at hw
  have hpos := weightedTrace_pos (energyGibbs β E) (energyGibbs_faithful β E) ha
  exact le_of_not_gt fun hr => (not_lt_of_ge hw) (mul_pos hr hpos)

/-- A L503 and B L1831 in the energy basis. ComplexOrder expresses both
nonpositivity of the real part and vanishing of the imaginary part. -/
theorem energyGen_kms_nonpos (A : Obs ι) :
    kmsForm (energyGibbs β E) A (energyGen β κ E F A) ≤ 0 := by
  obtain ⟨p, hp⟩ := kmsForm_isInnerProduct (energyGibbs β E) (energyGibbs_faithful β E)
  refine Complex.nonpos_iff.mpr ⟨?_, energyGen_kms_im β κ E F hF A⟩
  rw [← hp]
  refine core_re_nonpos_of_eigenvectors p (energyGen β κ E F) ?_
    (energyGen_realEigenvalue_nonpos β κ E F hF) A
  rw [hp]
  exact energyGen_kms β κ E F hF

end StationaryStates.Common
