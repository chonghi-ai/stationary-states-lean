import StationaryStates.Common.DpiSSA
import StationaryStates.Common.OrbitPreFaithful

/-! Relative entropy under an embedded finite GK generator. The dual
preserves the lifted invariant state. Both trajectories therefore stay
faithful, including at the time at which we differentiate. -/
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

include hP hinv in
theorem dpiLift_invariant : Q (dpiLift h γ).mat = 0 := by
  dsimp only [dpiLift]
  rw [LinearMap.map_smul_of_tower, hP, hinv, map_zero, smul_zero]

omit [NeZero q] in
include hL hm in
theorem dpi_flow_marginal {t : ℝ} (ht : 0 ≤ t) :
    restrictState h (gkDensity hd' hg' σ t) = gkDensity hd hg ρ t := by
  apply Density.eq_of_mat
  apply eq_of_trace_tests
  intro A
  rw [restrictState_pairing, gkDensity_pair hd' hg' σ ht, gkDensity_pair hd hg ρ ht]
  have he : opExp t M (regionEmbed h q A) = regionEmbed h q (opExp t L A) :=
    opExp_intertwine t L M (regionEmbed h q).toAlgHom.toLinearMap hL A
  rw [he, ← restrictState_pairing, hm]

include hP in
theorem dpi_flow_lift {t : ℝ} (ht : 0 ≤ t) :
    (dpiLift h (gkDensity hd hg ρ t)).mat = opExp t Q (dpiLift h ρ).mat := by
  dsimp only [dpiLift]
  rw [LinearMap.map_smul_of_tower, gkDensity_mat hd hg ρ ht]
  exact congrArg (fun A => (Fintype.card (Config (Y \ D) q) : ℝ)⁻¹ • A)
    (opExp_intertwine t P Q (regionEmbed h q).toAlgHom.toLinearMap hP ρ.mat).symm

include hL hP hm hinv hγ hρ hσ in
theorem dpi_flow_comparison {t : ℝ} (ht : 0 ≤ t) :
    relativeEntropy (gkDensity hd' hg' σ t) (dpiLift h ρ) -
      relativeEntropy (gkDensity hd hg ρ t) ρ ≤ relativeEntropy σ (dpiLift h ρ) :=
  dpi_frozen_reference h ρ σ _ _ (opExp t M) (opExp t Q) (opExp_dual t M Q hd')
    (gkForm_cp hg' ht) (gkForm_unital hg' t) (gkDensity_mat hd' hg' σ ht)
    (dpi_flow_lift h ρ hd hg hP ht) (dpi_flow_marginal h ρ σ hd hg hd' hg' hL hm ht)
    hρ hσ (gkDensity_posDef hd hg ρ γ hρ hγ hinv ht)
    (gkDensity_posDef hd' hg' σ (dpiLift h γ) hσ (dpiLift_posDef h γ hγ)
      (dpiLift_invariant h γ hP hinv) ht)

end StationaryStates.Common
