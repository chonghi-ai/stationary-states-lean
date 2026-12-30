import StationaryStates.Common.OrbitMeanOrigin
import StationaryStates.Common.OrbitDensityCover
import StationaryStates.Common.ThermalShift
import StationaryStates.Common.KmsEntireDense

/-! Site tests determine the states in the compactness argument.
An entire continuation for a translated observable is unique. -/
open Filter Topology
noncomputable section
namespace StationaryStates.Common
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder

variable {d q : ℕ} [NeZero q] {T : FiniteSystem d q} {β : ℝ}
    {Φ : (Z : Finset (Fin d → ℤ)) → LocalObs Z q}
    {ν ω : QuasiLocal d q →L[ℂ] ℂ}
    {P : ℝ → QuasiLocal d q →L[ℂ] QuasiLocal d q}
    (hp : QuasiDynamics T P) (ht : QuasiTranslation P)
    (hc : SystemCompatible T) {M : ℝ} (hb : SystemBound T M) (hcov : SystemShift T)

def KMSInDensity (β : ℝ) (τ : QuasiLocal d q → ℝ → QuasiLocal d q)
    (ν : QuasiLocal d q →L[ℂ] ℂ) : Prop :=
  let σ := latticeShift (quasiInclusion d q)
  ∀ (A : QuasiLocal d q) (B : ℂ → QuasiLocal d q),
    Differentiable ℂ B → (∀ t : ℝ, τ (B 0) t = B t) → ∀ h : ℝ, 0 < h →
      UpperBanachZero {x | h ≤ ‖ν (σ x A * σ x (B ((β : ℂ) * Complex.I))) - ν (σ x (B 0) * σ x A)‖}

theorem KMSInDensity.shifted_entire (hΦ : ∀ Z, (Φ Z).IsHermitian)
    {R : ℕ} (hr : InteractionRange Φ R) (hR : 1 ≤ R) (htr : InteractionTranslates Φ)
    (hν : KMSInDensity β (thermalLimit (quasiInclusion d q) Φ) ν)
    (A : QuasiLocal d q) (B : ℂ → QuasiLocal d q)
    (hd : Differentiable ℂ B)
    (ht : ∀ t : ℝ, thermalLimit (quasiInclusion d q) Φ (B 0) t = B t)
    (G : (Fin d → ℤ) → ℂ → QuasiLocal d q)
    (hg : ∀ x, Differentiable ℂ (G x))
    (he : ∀ x (t : ℝ), thermalLimit (quasiInclusion d q) Φ
      (latticeShift (quasiInclusion d q) x (B 0)) t = G x t) {h : ℝ} (hh : 0 < h) :
    let σ := latticeShift (quasiInclusion d q)
    UpperBanachZero {x | h ≤ ‖ν (σ x A * G x ((β : ℂ) * Complex.I)) - ν (σ x (B 0) * σ x A)‖} := by
  intro σ
  have hG : G = fun x => σ x ∘ B := by
    funext x
    apply entire_eq_of_real (hg x) ((σ x).differentiable.comp hd)
    intro t
    rw [Function.comp_apply,← ht, ← he, thermalLimit_shift Φ hΦ R hr hR htr]
  rw [hG]
  exact hν A B hd ht h hh

include hp hc hb hcov in
theorem QuasiDynamics.site_of_sparse
    (hs : ∀ (r : ℕ) (A : LocalObs (latticeBox d r) q),
      SparseDefect ν (siteLimit (quasiInclusion d q) T 0 (quasiInclusion d q r A)))
    (hw : ∀ U, SparseDefect ν U → ω U = 0) : QuasiSiteStationary T ω := by
  let ι := quasiInclusion d q
  intro x A
  have he : (ω.comp (latticeShift ι x)).comp (siteLimit ι T 0) = 0 := by
    apply denseBoxes_ext ι (quasiInclusion_dense d q)
    exact fun r B => hw _ ((hs r B).shift x)
  have ha : ω (latticeShift ι x (siteLimit ι T 0 (latticeShift ι (-x) A))) = 0 :=
    DFunLike.congr_fun he _
  rw [hp.site_shift hc hb hcov,zero_add,latticeShift_add ι quasiInclusion_norm
    quasiInclusion_comp (quasiInclusion_dense d q),add_neg_cancel,latticeShift_zero ι
    quasiInclusion_norm quasiInclusion_comp (quasiInclusion_dense d q)] at ha
  exact ha

theorem kmsInDensity_of_cover {τ : QuasiLocal d q → ℝ → QuasiLocal d q}
    (hν : QuasiState ν)
    (hcover : ∀ ω, QuasiState ω → (∀ U, SparseDefect ν U → ω U = 0) → EntireKMS β τ ω) :
    KMSInDensity β τ ν := by
  intro A B hd ht h hh
  let ι := quasiInclusion d q
  let G := A * B ((β : ℂ) * Complex.I) - B 0 * A
  have hs : SparseDefect ν G := by
    apply sparseDefect_of_cover hν
    intro ω hω hw
    unfold G
    rw [map_sub,(hcover ω hω hw).2 A B hd ht,sub_self]
  apply (hs h hh).mono
  intro x hx
  change h ≤ ‖ν (latticeShift ι x G)‖
  unfold G
  rw [map_sub,latticeShift_mul ι quasiInclusion_norm quasiInclusion_comp (quasiInclusion_dense d q),
    latticeShift_mul ι quasiInclusion_norm quasiInclusion_comp (quasiInclusion_dense d q),map_sub]
  exact hx

end StationaryStates.Common
