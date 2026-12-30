import StationaryStates.Common.OrbitPreFlow
import StationaryStates.Common.OrbitEntropyWindow

/-! A faithful invariant density makes every faithful initial density
stay faithful. The estimate on regularized inputs is uniform for all times. -/
open Filter Topology
noncomputable section
namespace StationaryStates.Common
open Matrix
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder

variable {ι : Type} [Fintype ι] [DecidableEq ι]
    {L P : Obs ι →ₗ[ℂ] Obs ι} (hd : IsTraceDual L P) (hg : GKForm L)
    (σ γ : Density ι)

set_option maxHeartbeats 900000 in
theorem density_positive_scalar [Nonempty ι] (hσ : σ.mat.PosDef) :
    ∃ c : ℝ, 0 < c ∧ c • (1 : Obs ι) ≤ σ.mat := by
  have hs := σ.positive.nonneg.isSelfAdjoint
  obtain ⟨c,hc,h⟩ := (CFC.exists_pos_algebraMap_le_iff hs).mpr
    ((StarOrderedRing.isStrictlyPositive_iff_spectrum_pos σ.mat hs).mp hσ.isStrictlyPositive)
  exact ⟨c,hc,by rwa [Algebra.algebraMap_eq_smul_one] at h⟩

set_option maxHeartbeats 900000 in
theorem density_le_one [Nonempty ι] : γ.mat ≤ 1 := by
  have ha : IsSelfAdjoint γ.mat := γ.positive.nonneg.isSelfAdjoint
  have hh : cfc (id : ℝ → ℝ) γ.mat ≤ cfc (fun _ : ℝ => 1) γ.mat :=
    (cfc_le_iff _ _ _ continuousOn_id continuousOn_const ha).mpr
      fun x hx => (Real.le_norm_self x).trans
        ((spectrum.norm_le_norm_of_mem hx).trans (density_opNorm_le γ))
  rwa [cfc_id ℝ _ ha,cfc_const 1 _ ha,map_one] at hh

theorem gkDensity_posDef [Nonempty ι] (hσ : σ.mat.PosDef) (hγ : γ.mat.PosDef)
    (hp : P γ.mat = 0) {t : ℝ} (ht : 0 ≤ t) :
    (gkDensity hd hg σ t).mat.PosDef := by
  obtain ⟨c,hc,hl⟩ := density_positive_scalar σ hσ
  have hw := gkDensity_lower hd hg σ γ hp
    ((smul_le_smul_of_nonneg_left (density_le_one γ) hc.le).trans hl) ht
  have ha := (hγ.smul hc).add_posSemidef (Matrix.le_iff.mp hw)
  rwa [add_comm,sub_add_cancel] at ha

omit [DecidableEq ι] in
theorem volumeMix_faithful (hγ : γ.mat.PosDef) (n : ℕ) : (volumeMix σ γ n).mat.PosDef :=
  by
    have hp := (hγ.smul (volumeMix_pos n)).add_posSemidef
      (σ.positive.smul (sub_nonneg.mpr (volumeMix_le_one n)))
    rw [add_comm] at hp
    exact hp

theorem gkDensity_mix_diff (n : ℕ) {t : ℝ} (ht : 0 ≤ t) (A : Obs ι) :
    ‖((gkDensity hd hg (volumeMix σ γ n) t).mat * A).trace -
      (σ.mat * opExp t L A).trace‖ ≤ 2 * volumeMixWeight n * ‖A‖ := by
  rw [gkDensity_pair hd hg _ ht]
  exact (volumeMix_diff σ γ n _).trans
    (mul_le_mul_of_nonneg_left (gkForm_contract hg ht A) (by
      exact mul_nonneg (by norm_num) (volumeMix_pos n).le))

end StationaryStates.Common
