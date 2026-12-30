import StationaryStates.Common.OrbitSquareBounds

/-! A Theorem 2.5. Weak-star limit points satisfy the KMS condition
on a dense invariant star algebra of entire elements. -/
open Filter Topology
noncomputable section
namespace StationaryStates.Common
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder

variable {d q : ℕ} [NeZero q] {α : Type} [Fintype α]
    (β κ : ℝ) (hβ : 0 < β) (hκ : 0 < κ)
    (Φ : (Z : Finset (Fin d → ℤ)) → LocalObs Z q) (hΦ : ∀ Z, (Φ Z).IsHermitian)
    (F : (x : Fin d → ℤ) → α → LocalObs {x} q) (hd : 1 ≤ d) (hq : 1 ≤ q)
    (R : ℕ) (hR : 1 ≤ R) (hr : InteractionRange Φ R) (htr : InteractionTranslates Φ)
    (hf : SiteTranslates F)

    (hF : ∀ x a, (F x a).IsHermitian)
    (θ : ℝ) (hθ : 0 ≤ θ)
    {P Q : ℝ → QuasiLocal d q →L[ℂ] QuasiLocal d q}
    (hp : QuasiDynamics (lindbladSystem q β κ hκ Φ hΦ F) P)
    (ht : QuasiTranslation P)
    (hw : QuasiDynamics (clockSystem q β κ hκ Φ hΦ F θ) Q)
    (ht' : QuasiTranslation Q)
    {ν : QuasiLocal d q →L[ℂ] ℂ} (hν : QuasiState ν) (hv : QuasiInvariant ν)

def KMSAttraction (β : ℝ) (τ : QuasiLocal d q → ℝ → QuasiLocal d q)
    (T : FiniteSystem d q) (P : ℝ → QuasiLocal d q →L[ℂ] QuasiLocal d q) : Prop :=
  QuasiDynamics T P ∧
  (∀ ω, DenseKMS β τ ω → QuasiSiteStationary T ω) ∧
  ∀ ν, QuasiState ν → QuasiInvariant ν → ∀ ω, QuasiCluster P ν ω →
    QuasiInvariant ω ∧ DenseKMS β τ ω

variable (hgen : ∀ x, Algebra.adjoin ℂ (Set.range (F x)) = ⊤)

include hβ hF hd hq hR hr htr hf hgen

include hp ht in
theorem translated_lindblad_attraction :
    KMSAttraction β (thermalLimit (quasiInclusion d q) Φ)
      (lindbladSystem q β κ hκ Φ hΦ F) P := by
  refine ⟨hp,fun _ => DenseKMS.lindblad_site β κ hβ hκ Φ hΦ F hq R hR hr htr hf hF,
    fun ν hn hi ω h => ⟨h.invariant ht hi,?_⟩⟩
  have hb := translated_lindblad_bound β κ hβ hκ Φ hΦ F hd hq R hR hr htr hf hF hp ht hn hi
  have hh := h.half_shift β κ hκ Φ hΦ F hq R hR hr htr hf hp ht hi hb
  exact hh.denseKMS (h.state hp hn) hκ hΦ R hr hR htr hF hgen

include hw ht' in
theorem translated_clock_attraction (hpos : 0 < θ) (h0 : Φ ∅ = 0) :
    KMSAttraction β (thermalLimit (quasiInclusion d q) Φ)
      (clockSystem q β κ hκ Φ hΦ F θ) Q := by
  refine ⟨hw,fun _ => DenseKMS.clock_site β κ hβ hκ Φ hΦ F hq R hR hr htr hf hF θ hpos.le,
    fun ν hn hi ω h => ⟨h.invariant ht' hi,?_⟩⟩
  have hb := translated_clock_bound β κ hβ hκ Φ hΦ F hd hq R hR hr htr hf hF θ hpos.le
    hw ht' hn hi
  obtain ⟨e,K,c,hK,hc,_,he,hb',_,_,hl⟩ := translated_finiteRange_locality
    β κ hκ Φ hΦ F hβ hq R hR hr htr hf θ hpos.le
  have hlim := siteWeight_tendsto d e he (decay_moment d K c hK hc e he hb')
  have hm := (translated_system_bounds q hq β κ hκ Φ hΦ F hf θ hpos.le).2
  have hcomp := (clockSystem_structural q β κ hκ Φ hΦ F θ).2.2
  have hs := clockSystem_shift β κ hκ Φ hΦ F htr hf θ
  have hC := h.clock_site hw ht' hi hcomp hm hl hlim hs hb
  exact (translated_clock_iff_denseKMS β κ hβ hκ Φ hΦ F hd hq R hR hr htr hf hF hgen θ
    hpos h0 (h.state hw hn)).mp hC

end StationaryStates.Common
