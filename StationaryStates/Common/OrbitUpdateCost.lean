import StationaryStates.Common.OrbitBalance
import StationaryStates.Common.PinskerBound

/-! For a clock update, entropy production dominates the relative entropy
of the updated state with respect to its input. Pinsker gives the squared
defect for every observable, including non-Hermitian ones. -/
open Filter Topology
noncomputable section
namespace StationaryStates.Common
open Matrix
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder

variable {ι : Type} [Fintype ι] [DecidableEq ι]
    {L P : Obs ι →ₗ[ℂ] Obs ι} (hd : IsTraceDual L P) (hg : GKForm L)
    (σ γ : Density ι)
    [Nonempty ι] (hσ : σ.mat.PosDef) (hγ : γ.mat.PosDef) (hp : P γ.mat = 0)
    (hr : ∀ ρ : Density ι, ρ.mat.PosDef → 0 ≤ observableRate L ρ γ)

include hd hg hσ hγ hp hr

theorem update_cost {t : ℝ} (ht : 0 ≤ t) :
    let J := opExp t L - LinearMap.id
    let ρ := gkDensity hd hg σ t
    relativeEntropy ρ σ ≤ observableRate J σ γ ∧
      matrixTraceNorm (ρ.mat - σ.mat)^2 ≤ 2 * observableRate J σ γ := by
  intro J ρ
  have hρ : ρ.mat.PosDef := gkDensity_posDef hd hg σ γ hσ hγ hp ht
  have hj : IsTraceDual J (opExp t P - LinearMap.id) := by
    intro R A
    simp only [J,LinearMap.sub_apply,LinearMap.id_apply,Matrix.sub_mul,Matrix.mul_sub,
      Matrix.trace_sub,opExp_dual t L P hd R A]
  have h : relativeEntropy ρ σ ≤ observableRate J σ γ := by
    rw [observableRate_dual _ _ hj,relativeEntropy_update σ γ ρ _ (gkDensity_mat hd hg σ ht).symm]
    exact le_add_of_nonneg_left
      (sub_nonneg.mpr (gkDensity_entropy_le hd hg σ γ hσ hγ hp hr ht))
  exact ⟨h,(relativeEntropy_pinsker ρ σ hρ hσ).trans (mul_le_mul_of_nonneg_left h (by norm_num))⟩

theorem update_trace_sq {t : ℝ} (ht : 0 ≤ t) :
    let J := opExp t L - LinearMap.id
    0 ≤ observableRate J σ γ ∧
    ∀ A : Obs ι, ‖(σ.mat * J A).trace‖^2 ≤
      (Real.sqrt 2 * ‖A‖)^2 * observableRate J σ γ := by
  intro J
  let ρ := gkDensity hd hg σ t
  obtain ⟨he,hm⟩ := update_cost hd hg σ γ hσ hγ hp hr ht
  refine ⟨(relativeEntropy_nonneg ρ σ (gkDensity_posDef hd hg σ γ hσ hγ hp ht) hσ).trans he,
    fun A => ?_⟩
  have h := matrixTraceNorm_pair _ (ρ.positive.isHermitian.sub σ.positive.isHermitian) A
  rw [Matrix.sub_mul,Matrix.trace_sub,gkDensity_pair hd hg σ ht,← Matrix.trace_sub,
    ← Matrix.mul_sub] at h
  refine (pow_le_pow_left₀ (norm_nonneg _) h 2).trans ?_
  rw [mul_pow,mul_pow,Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  exact (mul_le_mul_of_nonneg_right hm (sq_nonneg ‖A‖)).trans_eq
    (mul_right_comm (2:ℝ) (observableRate J σ γ) (‖A‖^2))

end StationaryStates.Common
