import StationaryStates.Common.UcpDlrPhases
import StationaryStates.Common.BalanceClassification

/-! B Corollary 2.3 for the two actual generators with arbitrary
translated self-adjoint generating couplings. -/
noncomputable section
namespace StationaryStates.Common
open scoped Matrix.Norms.L2Operator
variable {α : Type} [Fintype α]
    (β κ J : ℝ) (hβ : 0 < β) (hκ : 0 < κ)
    (F : (x : Fin 2 → ℤ) → α → LocalObs {x} 2) (hf : SiteTranslates F)
    (hF : ∀ x a, (F x a).IsHermitian)
    (hgen : ∀ x, Algebra.adjoin ℂ (Set.range (F x)) = ⊤)
    (θ : ℝ) (hθ : 0 < θ)

include hβ hf hF hgen hθ

theorem ising_stationary_dlr (ν : QuasiLocal 2 2 →L[ℂ] ℂ) :
    let Φ := isingInteraction J
    let hΦ := isingInteraction_hermitian J
    let h := QuasiState ν ∧ ∃ p, DlrProbability p ∧ IsingDLR β J p ∧ DlrRepresents p ν
    (QuasiStationary (lindbladSystem 2 β κ hκ Φ hΦ F) ν ↔ h) ∧
    (QuasiStationary (clockSystem 2 β κ hκ Φ hΦ F θ) ν ↔ h) := by
  have he := theoremB21 β κ hβ hκ (isingInteraction J) (isingInteraction_hermitian J) F
    (by decide) (by decide) 1 le_rfl (isingInteraction_range J) (isingInteraction_translates J)
    hf hF hgen (isingInteraction_empty J) θ hθ (.inr ⟨rfl,isingInteraction_commutes J⟩) ν
  exact ⟨he.1.trans ising_entireKMS_iff,he.2.trans ising_entireKMS_iff⟩

theorem corollaryB23 {plus minus : DlrLaw} (hah : AizenmanHiguchi β J plus minus)
    (ν : QuasiLocal 2 2 →L[ℂ] ℂ) :
    let Φ := isingInteraction J
    let hΦ := isingInteraction_hermitian J
    (QuasiStationary (lindbladSystem 2 β κ hκ Φ hΦ F) ν ↔ IsingSegment plus minus ν) ∧
    (QuasiStationary (clockSystem 2 β κ hκ Φ hΦ F θ) ν ↔ IsingSegment plus minus ν) := by
  obtain ⟨hL,hC⟩ := ising_stationary_dlr β κ J hβ hκ F hf hF hgen θ hθ ν
  have he := ising_entireKMS_iff.symm.trans (hah.kms_iff ν)
  exact ⟨hL.trans he,hC.trans he⟩

theorem ising_phase_stationary {plus minus : DlrLaw} (hah : AizenmanHiguchi β J plus minus)
    {a : ℝ} (ha : a ∈ Set.Icc (0:ℝ) 1) :
    let Φ := isingInteraction J
    let hΦ := isingInteraction_hermitian J
    ∃! ν, DlrRepresents (dlrBlend a plus minus) ν ∧
      QuasiStationary (lindbladSystem 2 β κ hκ Φ hΦ F) ν ∧
      QuasiStationary (clockSystem 2 β κ hκ Φ hΦ F θ) ν := by
  obtain ⟨ν,_,hr⟩ := (hah.phase_lift ha).exists
  obtain ⟨hL,hC⟩ := corollaryB23 β κ J hβ hκ F hf hF hgen θ hθ hah ν
  have hs : IsingSegment plus minus ν := ⟨a,ha,hr⟩
  exact ⟨ν,⟨hr,hL.mpr hs,hC.mpr hs⟩,fun _ hw => hw.1.unique hr⟩

end StationaryStates.Common
