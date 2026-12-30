import StationaryStates.Common.TraceSpectrum
import StationaryStates.Common.OrbitFaithfulKMS

/-! Regularizing a finite state by adding a Gibbs component. The input
may be singular. The estimates hold for arbitrary mixing weights. -/
noncomputable section
namespace StationaryStates.Common
open Matrix
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder

variable {ι : Type} [Fintype ι] [DecidableEq ι]
    (ρ γ : Density ι) (η : ℝ) (hη : 0 ≤ η) (h1 : η ≤ 1)

def densityMix (ρ γ : Density ι) (η : ℝ) (hη : 0 ≤ η) (h1 : η ≤ 1) : Density ι where
  mat := (1-η) • ρ.mat + η • γ.mat
  positive := (ρ.positive.smul (sub_nonneg.mpr h1)).add (γ.positive.smul hη)
  normalized := by
    rw [Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul, ρ.normalized,
      γ.normalized, ← add_smul, sub_add_cancel, one_smul]

theorem densityMix_lower {c : ℝ} (hγ : c • (1 : Obs ι) ≤ γ.mat) :
    (η*c) • (1 : Obs ι) ≤ (densityMix ρ γ η hη h1).mat := by
  rw [← smul_smul]
  exact (smul_le_smul_of_nonneg_left hγ hη).trans
    (le_add_of_nonneg_left (smul_nonneg (sub_nonneg.mpr h1) ρ.positive.nonneg))

theorem densityMix_posDef {c : ℝ} (hγ : c • (1 : Obs ι) ≤ γ.mat)
    (hc : 0 < c) (hp : 0 < η) : (densityMix ρ γ η hη h1).mat.PosDef :=
  posDef_of_positive_scalar_lower (mul_pos hp hc) (densityMix_lower ρ γ η hη h1 hγ)

theorem densityMix_diff (A : Obs ι) :
    ‖((densityMix ρ γ η hη h1).mat * A).trace - (ρ.mat * A).trace‖ ≤ 2*η*‖A‖ := by
  change ‖(((1-η) • ρ.mat + η • γ.mat) * A).trace - (ρ.mat * A).trace‖ ≤ _
  rw [Matrix.add_mul, Matrix.smul_mul, Matrix.smul_mul, Matrix.trace_add,
    Matrix.trace_smul,Matrix.trace_smul,sub_smul,one_smul,sub_add_eq_add_sub,
    sub_right_comm, add_sub_cancel_left, ← smul_sub, norm_smul,
    Real.norm_eq_abs, abs_of_nonneg hη]
  refine (mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans
    (add_le_add (density_trace_bound γ A) (density_trace_bound ρ A))) hη).trans_eq ?_
  ring

omit [DecidableEq ι] in
theorem densityMix_invariant {L : Obs ι →ₗ[ℂ] Obs ι} (hγ : L γ.mat = 0) :
    L (densityMix ρ γ η hη h1).mat = (1-η) • L ρ.mat := by
  change L ((1-η) • ρ.mat + η • γ.mat) = _
  rw [map_add,L.map_smul_of_tower,L.map_smul_of_tower,hγ,smul_zero,add_zero]

end StationaryStates.Common
