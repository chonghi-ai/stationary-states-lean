import StationaryStates.Common.DpiTrajectory
import StationaryStates.Common.RelativeDerivative

/-! B §6, T₂. Differentiate the frozen-reference bound from the right.
The marginal correction has derivative zero at its initial state. -/
noncomputable section
namespace StationaryStates.Common
open Matrix
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder

variable {S : Type} [DecidableEq S] {D Y : Finset S} {q : ℕ} [NeZero q]
    (h : D ⊆ Y) (ρ : Density (Config D q))

    (σ : Density (Config Y q)) (γ : Density (Config D q))
    {L P : LocalObs D q →ₗ[ℂ] LocalObs D q} {M Q : LocalObs Y q →ₗ[ℂ] LocalObs Y q}
    (hd : IsTraceDual L P) (hg : GKForm L) (hd' : IsTraceDual M Q) (hg' : GKForm M)
    (hL : ∀ A, M (regionEmbed h q A) = regionEmbed h q (L A))
    (hP : ∀ A, Q (regionEmbed h q A) = regionEmbed h q (P A))
    (hinv : P γ.mat = 0) (hγ : γ.mat.PosDef)
    (hm : restrictState h σ = ρ) (hρ : ρ.mat.PosDef) (hσ : σ.mat.PosDef)

open Filter Topology

theorem dpi_deriv_nonpos {f : ℝ → ℝ} {a : ℝ}
    (hd : HasDerivWithinAt f a (Set.Ici 0) 0) (h : ∀ t, 0 ≤ t → f t ≤ f 0) : a ≤ 0 := by
  have hs : Set.Ioi (0:ℝ) ⊆ Set.Ici 0 \ {(0:ℝ)} :=
    by
      intro t ht
      change 0 < t at ht
      exact ⟨ht.le, ht.ne'⟩
  have hh := (hasDerivWithinAt_iff_tendsto_slope.mp hd).mono_left (nhdsWithin_mono _ hs)
  apply le_of_tendsto hh
  filter_upwards [self_mem_nhdsWithin] with t ht
  have hp : 0 < t := ht
  rw [slope_def_module, sub_zero, smul_eq_mul]
  exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (sub_nonpos.mpr (h t hp.le))

include hd hg hd' hg' hL hP hm hinv hγ hρ hσ in
theorem dpi_nested_log :
    0 ≤ -(σ.mat * M (cfc Real.log σ.mat - regionEmbed h q (cfc Real.log ρ.mat))).trace.re := by
  have ho := relativeEntropy_hasDerivWithinAt (gkDensity hd' hg' σ) (dpiLift h ρ)
    (fun _ ht => gkDensity_posDef hd' hg' σ (dpiLift h γ) hσ (dpiLift_posDef h γ hγ)
      (dpiLift_invariant h γ hP hinv) ht) 0 le_rfl _ (gkDensity_deriv hd' hg' σ le_rfl)
  have hi := relativeEntropy_hasDerivWithinAt (gkDensity hd hg ρ) ρ
    (fun _ ht => gkDensity_posDef hd hg ρ γ hρ hγ hinv ht) 0 le_rfl _
    (gkDensity_deriv hd hg ρ le_rfl)
  have he := ho.sub hi
  rw [gkDensity_zero hd' hg' σ, gkDensity_zero hd hg ρ, hd', dpiLift_log_test h ρ M hg'.1 σ hρ,
    show entropyX ρ.mat ρ.mat = 0 from sub_self _, Matrix.mul_zero, Matrix.trace_zero,
    Complex.zero_re, sub_zero] at he
  apply neg_nonneg.mpr
  apply dpi_deriv_nonpos he
  intro t ht
  have ho0 : gkDensity hd' hg' σ 0 = σ := Density.eq_of_mat (gkDensity_zero hd' hg' σ)
  have hi0 : gkDensity hd hg ρ 0 = ρ := Density.eq_of_mat (gkDensity_zero hd hg ρ)
  simp only [Pi.sub_apply, ho0, hi0, relativeEntropy_self, sub_zero]
  exact dpi_flow_comparison h ρ σ γ hd hg hd' hg' hL hP hinv hγ hm hρ hσ ht

end StationaryStates.Common
