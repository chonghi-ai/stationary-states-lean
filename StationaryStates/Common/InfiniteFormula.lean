import StationaryStates.Common.ThermalDissipator
import StationaryStates.Common.UcpClockModel
import StationaryStates.Common.QuasiFormula

noncomputable section
namespace StationaryStates.Common
open scoped Matrix.Norms.L2Operator
open Filter Topology UniformSpace

variable {d q : ℕ} [NeZero q] {α : Type} [Fintype α]
    (β κ : ℝ) (hβ : 0 < β) (hκ : 0 < κ)
    (Φ : (Z : Finset (Fin d → ℤ)) → LocalObs Z q) (hΦ : ∀ Z, (Φ Z).IsHermitian)
    (F : (x : Fin d → ℤ) → α → LocalObs {x} q) (hd : 1 ≤ d) (hq : 1 ≤ q)
    (R : ℕ) (hR : 1 ≤ R) (hr : InteractionRange Φ R) (htr : InteractionTranslates Φ)
    (hf : SiteTranslates F) (θ : ℝ) (hθ : 0 ≤ θ)

include hβ hq hR hr htr hf

theorem siteLimit_formula (x : Fin d → ℤ) (A : QuasiLocal d q) :
    siteLimit (quasiInclusion d q) (lindbladSystem q β κ hκ Φ hΦ F) x A =
    flowLindblad β κ (thermalLimit (quasiInclusion d q) Φ) (ambientSpin F x) A := by
  obtain ⟨S,hs,ht⟩ := exists_siteStrength_translate Φ hr htr.norm_eq
  obtain ⟨_,_,_,_,_,_,_,_,_,h,_⟩ :=
    translated_quasiLocality β κ hβ hκ Φ hΦ F hq R hR hr htr hf 0 le_rfl
  have ha : Continuous (fun G : QuasiLocal d q →L[ℂ] QuasiLocal d q => G A) := continuous_id.clm_apply continuous_const
  refine tendsto_nhds_unique_of_eventuallyEq ((ha.tendsto _).comp (h.1 x))
    (thermal_dissipator_limit (quasiInclusion d q) quasiInclusion_norm quasiInclusion_comp (quasiInclusion_dense d q) Φ hΦ hq R hr hR S hs ht β κ hκ
      (ambientSpin F x) A) ?_
  filter_upwards [eventually_ge_atTop ({x} : Finset (Fin d → ℤ))] with D hD
  exact finite_formula β κ hκ Φ hΦ F hq hf (Finset.singleton_subset_iff.mp hD) A

include hθ in
theorem sampler_formulas (x : Fin d → ℤ) :
    let I := quasiInclusion d q
    let L := siteLimit I (lindbladSystem q β κ hκ Φ hΦ F) x
    let C := siteLimit I (clockSystem q β κ hκ Φ hΦ F θ) x
    (∀ A, L A = flowLindblad β κ (thermalLimit I Φ) (ambientSpin F x) A) ∧
      C = NormedSpace.exp (θ • L) - ContinuousLinearMap.id ℂ (QuasiLocal d q) :=
  ⟨siteLimit_formula β κ hβ hκ Φ hΦ F hq R hR hr htr hf x,
    translated_clock_limit β κ hβ hκ Φ hΦ F hq R hR hr htr hf θ hθ x⟩

end StationaryStates.Common
