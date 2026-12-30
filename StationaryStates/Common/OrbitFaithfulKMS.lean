import StationaryStates.Common.OrbitMarginalLimit
import StationaryStates.Common.KmsEntireEquiv

/-! B, Lemma 6.1. One and the same KMS state has the stated lower
bound on every finite region, including the empty region. -/
open Filter Topology
noncomputable section
namespace StationaryStates.Common
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder

theorem posDef_of_positive_scalar_lower {ι : Type} [Fintype ι] [DecidableEq ι]
    {A : Obs ι} {c : ℝ} (hc : 0 < c) (h : c • (1 : Obs ι) ≤ A) : A.PosDef := by
  have hp : (c • (1 : Obs ι)).PosDef := Matrix.PosDef.one.smul hc
  have hn := Matrix.le_iff.mp h
  have ha := hp.add_posSemidef hn
  rwa [add_comm, sub_add_cancel] at ha

variable {d q : ℕ} [NeZero q] (β : ℝ) (hβ : 0 ≤ β)
    (Φ : (Z : Finset (Fin d → ℤ)) → LocalObs Z q) (hΦ : ∀ Z, (Φ Z).IsHermitian)
    (R : ℕ) (hr : InteractionRange Φ R) (hR : 1 ≤ R) (htr : InteractionTranslates Φ)

include hΦ hβ hr hR htr

theorem faithful_kms_exists :
    let τ := thermalLimit (quasiInclusion d q) Φ
    ∃ ω : QuasiLocal d q →L[ℂ] ℂ, ∃ hω : QuasiState ω,
      GaussianKMS β τ ω ∧ EntireKMS β τ ω ∧
      ∀ X : Finset (Fin d → ℤ),
        (((q : ℝ)^X.card)⁻¹ * Real.exp (-2*β*((X.card : ℝ) * originInteractionNorm Φ))) •
          (1 : LocalObs X q) ≤ (hω.density X).mat ∧ (hω.density X).mat.PosDef := by
  intro τ
  obtain ⟨F,ω,hF,ht,h,hk⟩ := gibbsBoxes_gaussianKMS_exists β Φ hΦ (NeZero.pos q) R hr hR htr
  have ha := thermalAction_lattice Φ hΦ (NeZero.pos q) R hr hR htr
  refine ⟨ω,h.state,hk,hk.entire ha,fun X => ?_⟩
  have hb := h.marginal β hβ Φ hΦ (originInteractionNorm_strength Φ hr htr) ht X
  exact ⟨hb,posDef_of_positive_scalar_lower (gibbsLowerWeight_pos _ _ _) hb⟩

end StationaryStates.Common
