import StationaryStates.Common.MatchedBound

noncomputable section
namespace StationaryStates.Common
open scoped Matrix.Norms.L2Operator
open Filter Topology UniformSpace

open Matrix
open scoped ComplexOrder MatrixOrder
variable {d q : ℕ} [NeZero q] {α : Type} [Fintype α]
    (β κ : ℝ) (hβ : 0 < β) (hκ : 0 < κ)
    (Φ : (Z : Finset (Fin d → ℤ)) → LocalObs Z q) (hΦ : ∀ Z, (Φ Z).IsHermitian)
    (F : (x : Fin d → ℤ) → α → LocalObs {x} q) (hd : 1 ≤ d) (hq : 1 ≤ q)
    (R : ℕ) (hR : 1 ≤ R) (hr : InteractionRange Φ R) (htr : InteractionTranslates Φ)
    (hf : SiteTranslates F) (hF : ∀ x a, (F x a).IsHermitian)
    (h0 : Φ ∅ = 0) (θ : ℝ) (hθ : 0 < θ)

include hβ hr htr in
theorem divergence_box_rate (k : ℝ)
    (hg : BoxDivergenceDecay (lindbladBoxes β κ hκ Φ hΦ F) (gibbsBoxes β Φ hΦ) k) :
    BoxMixingRate (lindbladBoxes β κ hκ Φ hΦ F) (gibbsBoxes β Φ hΦ)
      (Real.sqrt (2 * gibbsVolumeRate q β (originInteractionNorm Φ))) (1/2) (k/2) := by
  intro N hN t ht ρ
  let Λ := latticeBox d N
  have hp := gibbsVolumeRate_nonneg (q:=q) hβ.le (originInteractionNorm_nonneg Φ)
  obtain ⟨σ,hσ⟩ := lindbladPreSum_density (Finset.Subset.refl Λ) q β κ hκ _
    (boxHamiltonian_hermitian Λ q Φ hΦ) (fun x => F x.val) ht ρ
  change σ.mat = opExp t (lindbladBoxes β κ hκ Φ hΦ F N) ρ.mat at hσ
  rw [← hσ]
  apply trace_sqrt_decay (by positivity) hp
  have hf : (gibbsBoxes β Φ hΦ N).mat.PosDef := boxGibbs_faithful _ _ _
  exact (pinsker_semidefinite σ _ hf).trans (mul_le_mul_of_nonneg_left
    ((hg N hN t ht ρ σ hσ).trans (mul_le_mul_of_nonneg_left
      (box_initial_entropy β hβ Φ hΦ R hr htr N ρ) (Real.exp_pos _).le)) zero_le_two)

def clockFactor (β κ θ : ℝ) (S : α → Obs (Config ({0} : Finset (Fin d → ℤ)) q)) :=
  let M := (1 + 2 * kernelMass (kKernel β)) * jumpBudget β κ (∑ a, ‖S a‖^2)
  (1 - Real.exp (-θ * M)) / M

include hβ h0 hr htr hF hf hθ in
theorem renyi_box_rate (k : ℝ)
    (hg : BoxRenyiDecay (lindbladBoxes β κ hκ Φ hΦ F) (gibbsBoxes β Φ hΦ) k) :
    BoxMixingRate (clockBoxes β κ hκ Φ hΦ F θ) (gibbsBoxes β Φ hΦ)
      (2 * Real.sqrt (gibbsVolumeRate q β (originInteractionNorm Φ))) (1/2)
      (clockFactor β κ θ (F 0)*k/2) := by
  intro N hN t ht ρ
  have hu := (proposition87 (latticeBox d N) β κ hβ.le hκ Φ hΦ h0 hr htr F hF hf θ hθ.le k
    (hg N hN) ρ t ht).2
  rw [Real.sqrt_mul (Nat.cast_nonneg _)] at hu
  refine hu.trans_eq ?_
  rw [← Real.sqrt_eq_rpow,clockFactor,gibbsVolumeRate]
  rw [show ∀ x : ℝ, -x*t/2 = -(x/2)*t by intro x;ring]
  ring

end StationaryStates.Common
