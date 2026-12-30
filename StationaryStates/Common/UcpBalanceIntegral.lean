import StationaryStates.Common.OrbitBalance
import StationaryStates.Common.RelativeContinuity

/-! Integration of the exact entropy derivative along faithful finite
semigroup trajectories, including the right endpoint derivative at zero. -/
noncomputable section
namespace StationaryStates.Common
open Matrix Filter Topology MeasureTheory
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder
variable {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {L P : Obs ι →ₗ[ℂ] Obs ι} (hd : IsTraceDual L P) (hg : GKForm L)
    (σ γ : Density ι) (hσ : σ.mat.PosDef) (hγ : γ.mat.PosDef) (hp : P γ.mat = 0)

include hσ hγ hp

theorem gkDensity_rate_continuous (J : Obs ι →ₗ[ℂ] Obs ι) :
    ContinuousOn (fun s => observableRate J (gkDensity hd hg σ s) γ) (Set.Ici 0) := by
  intro t ht
  have hm := (gkDensity_deriv hd hg σ ht).continuousWithinAt
  have hc := entropyX_tendsto (σ := gkDensity hd hg σ) γ
    (fun _ hu => gkDensity_posDef hd hg σ γ hσ hγ hp hu) t ht hm
  have he := hm.tendsto.mul ((J.continuous_of_finiteDimensional.tendsto _).comp hc)
  exact ((realTrace_continuous.tendsto _).comp he).neg

theorem gkDensity_integrated {t : ℝ} (ht : 0 ≤ t) :
    (∫ s in (0:ℝ)..t, observableRate L (gkDensity hd hg σ s) γ) =
      relativeEntropy σ γ - relativeEntropy (gkDensity hd hg σ t) γ := by
  have hc : ContinuousOn (fun s => relativeEntropy (gkDensity hd hg σ s) γ) (Set.Ici 0) :=
    fun _ hs => (gkDensity_entropy_deriv hd hg σ γ hσ hγ hp hs).continuousWithinAt
  have hi := ContinuousOn.intervalIntegrable_of_Icc (μ := volume) ht
    ((gkDensity_rate_continuous hd hg σ γ hσ hγ hp L).mono Set.Icc_subset_Ici_self)
  have he : (∫ s in (0:ℝ)..t, -observableRate L (gkDensity hd hg σ s) γ) =
      relativeEntropy (gkDensity hd hg σ t) γ - relativeEntropy (gkDensity hd hg σ 0) γ := by
    refine intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le ht
      (hc.mono Set.Icc_subset_Ici_self) ?_ hi.neg
    exact fun s hs => (gkDensity_entropy_deriv hd hg σ γ hσ hγ hp hs.1.le).mono
      (Set.Ioi_subset_Ici_self.trans (Set.Ici_subset_Ici.mpr hs.1.le))
  rw [intervalIntegral.integral_neg,show gkDensity hd hg σ 0 = σ from
    Density.eq_of_mat (gkDensity_zero hd hg σ)] at he
  exact neg_injective (he.trans (neg_sub _ _).symm)

theorem gkDensity_sum_integrated {α : Type} (I : Finset α) (J : α → Obs ι →ₗ[ℂ] Obs ι)
    (he : L = ∑ x ∈ I, J x) {t : ℝ} (ht : 0 ≤ t) :
    (∫ s in (0:ℝ)..t, ∑ x ∈ I, observableRate (J x) (gkDensity hd hg σ s) γ) =
      relativeEntropy σ γ - relativeEntropy (gkDensity hd hg σ t) γ := by
  rw [← gkDensity_integrated hd hg σ γ hσ hγ hp ht]
  refine intervalIntegral.integral_congr fun s _ => ?_
  exact (observableRate_sum _ _ I J).symm.trans
    (congrArg (fun A => observableRate A (gkDensity hd hg σ s) γ) he.symm)

end StationaryStates.Common
