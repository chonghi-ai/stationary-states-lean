import StationaryStates.Common.OrbitDensityTests
import StationaryStates.Common.OrbitCovariantModel

/-! A Proposition 7.5 for both actual systems, from the uniform
mean balance estimate. Translation invariance is imposed only on the
interaction and the family of couplings. -/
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

include hp ht hc hb hcov in
theorem MeanDecay.density (hΦ : ∀ Z, (Φ Z).IsHermitian) (hβ : 0 ≤ β)
    (R : ℕ) (hr : InteractionRange Φ R) (hR : 1 ≤ R)
    (htr : InteractionTranslates Φ) (h0 : Φ ∅ = 0)
    {b : ℝ} (hsmall : FiniteRateBound T β Φ b)
    (heq : ∀ ω, QuasiState ω → (QuasiSiteStationary T ω ↔
      DenseKMS β (thermalLimit (quasiInclusion d q) Φ) ω))
    (hm : MeanDecay T β Φ) (hn : QuasiStationary T ν) :
    KMSInDensity β (thermalLimit (quasiInclusion d q) Φ) ν := by
  obtain ⟨ω,hω,_,hk,hfaith⟩ := faithful_kms_exists β hβ Φ hΦ R hr hR htr
  have hτ := thermalAction_lattice Φ hΦ (NeZero.pos q) R hr hR htr
  have hw := (heq ω hω).mpr (hk.dense hτ)
  apply kmsInDensity_of_cover hn.1
  intro μ hμ hu
  apply (denseKMS_iff_entireKMS hτ).mp
  apply (heq μ hμ).mp
  refine hp.site_of_sparse hc hb hcov ?_ hu
  intro r A h hh
  exact hm.origin hp ht hc hb hcov hβ hr htr h0 hsmall hω hw (fun Y => (hfaith Y).1) hn A hh

end StationaryStates.Common

namespace StationaryStates.Common
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder

variable {d q : ℕ} [NeZero q] {α : Type} [Fintype α]
    (β κ : ℝ) (hβ : 0 < β) (hκ : 0 < κ)
    (Φ : (Z : Finset (Fin d → ℤ)) → LocalObs Z q) (hΦ : ∀ Z, (Φ Z).IsHermitian)
    (F : (x : Fin d → ℤ) → α → LocalObs {x} q) (hd : 1 ≤ d) (hq : 1 ≤ q)
    (R : ℕ) (hR : 1 ≤ R) (hr : InteractionRange Φ R) (htr : InteractionTranslates Φ)
    (hf : SiteTranslates F)

    (hF : ∀ x a, (F x a).IsHermitian)
    (hgen : ∀ x, Algebra.adjoin ℂ (Set.range (F x)) = ⊤)
    (h0 : Φ ∅ = 0) (θ : ℝ) (hθ : 0 < θ)
    {ν : QuasiLocal d q →L[ℂ] ℂ}

include hβ hκ hd hq hR hr htr hf hF hgen h0

theorem lindblad_density_of_mean
    (hm : MeanDecay (lindbladSystem q β κ hκ Φ hΦ F) β Φ)
    (hn : QuasiStationary (lindbladSystem q β κ hκ Φ hΦ F) ν) :
    KMSInDensity β (thermalLimit (quasiInclusion d q) Φ) ν := by
  obtain ⟨_,_,⟨hp,_,ht⟩,_⟩ := translated_dynamics_unique β κ hβ hκ Φ hΦ F hd hq R hR hr htr hf 0 le_rfl
  have hc := (lindbladSystem_structural q β κ hκ Φ hΦ F).2.2
  have hb := (translated_system_bounds q hq β κ hκ Φ hΦ F hf 0 le_rfl).1
  exact hm.density hp ht hc hb (lindbladSystem_shift β κ hκ Φ hΦ F htr hf)
    hΦ hβ.le R hr hR htr h0 (lindblad_rate_bound β κ hβ hκ Φ hΦ F hf hF)
    (fun _ => translated_lindblad_iff_denseKMS β κ hβ hκ Φ hΦ F hd hq R hR hr htr hf hF hgen) hn

include hθ in
theorem clock_density_of_mean
    (hm : MeanDecay (clockSystem q β κ hκ Φ hΦ F θ) β Φ)
    (hn : QuasiStationary (clockSystem q β κ hκ Φ hΦ F θ) ν) :
    KMSInDensity β (thermalLimit (quasiInclusion d q) Φ) ν := by
  obtain ⟨_,_,_,hp,_,ht⟩ := translated_dynamics_unique β κ hβ hκ Φ hΦ F hd hq R hR hr htr hf θ hθ.le
  have hc := (clockSystem_structural q β κ hκ Φ hΦ F θ).2.2
  have hb := (translated_system_bounds q hq β κ hκ Φ hΦ F hf θ hθ.le).2
  exact hm.density hp ht hc hb (clockSystem_shift β κ hκ Φ hΦ F htr hf θ)
    hΦ hβ.le R hr hR htr h0 (clock_rate_bound β κ hβ hκ Φ hΦ F hF θ hθ.le)
    (fun _ => translated_clock_iff_denseKMS β κ hβ hκ Φ hΦ F hd hq R hR hr htr hf hF hgen θ
      hθ h0) hn

end StationaryStates.Common
