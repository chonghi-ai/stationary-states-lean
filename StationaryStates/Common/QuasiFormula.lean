import StationaryStates.Common.SiteLimitModels
import StationaryStates.Common.DissipatorContinuous
import StationaryStates.Common.ThermalEmbedding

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

def ambientSpin (x : Fin d → ℤ) (a : α) : QuasiLocal d q :=
  regionToAmbient (quasiInclusion d q) {x} (F x a)

include hq hf
theorem finite_formula_on_large {D Y : Finset (Fin d → ℤ)} {x : Fin d → ℤ}
    (h : D ⊆ Y) (hx : x ∈ D) (A : LocalObs Y q) :
    quasiSite (quasiInclusion d q) (lindbladSystem q β κ hκ Φ hΦ F) D x
      (regionToAmbient (quasiInclusion d q) Y A) =
    flowLindblad β κ (thermalFinite (quasiInclusion d q) Φ D) (ambientSpin F x)
      (regionToAmbient (quasiInclusion d q) Y A) := by
  have hc := (lindbladSystem_structural q β κ hκ Φ hΦ F).2.2
  have hb := (translated_system_bounds q hq β κ hκ Φ hΦ F hf 0 le_rfl).1
  rw [quasiSite_region (quasiInclusion d q) quasiInclusion_norm quasiInclusion_comp (quasiInclusion_dense d q) _ hc hb hx h, system_expanded β κ hκ Φ hΦ F h hx,
    thermalLindblad_outer (quasiInclusion d q) quasiInclusion_comp Φ hΦ β κ hκ h]
  have he : (fun a => regionToAmbient (quasiInclusion d q) Y (outerSpin F (h hx) a)) =
      ambientSpin F x := by
    funext a
    exact regionToAmbient_comp _ quasiInclusion_comp (Finset.singleton_subset_iff.mpr (h hx)) _
  rw [he]

theorem finite_formula {D : Finset (Fin d → ℤ)} {x : Fin d → ℤ}
    (hx : x ∈ D) (A : QuasiLocal d q) :
    quasiSite (quasiInclusion d q) (lindbladSystem q β κ hκ Φ hΦ F) D x A =
    flowLindblad β κ (thermalFinite (quasiInclusion d q) Φ D) (ambientSpin F x) A := by
  let P := quasiSite (quasiInclusion d q) (lindbladSystem q β κ hκ Φ hΦ F) D x
  let Q := flowLindblad β κ (thermalFinite (quasiInclusion d q) Φ D) (ambientSpin F x)
  have hc : Continuous Q := flowLindblad_continuous β κ hκ _
    (thermalFinite_norm _ Φ hΦ D) (thermalFinite_continuous _ quasiInclusion_norm Φ hq D) _
  suffices h : (P : QuasiLocal d q → QuasiLocal d q) = Q from congrFun h A
  apply (quasiInclusion_dense d q).denseRange_val.equalizer P.continuous hc
  funext z
  obtain ⟨n,B,hB⟩ := Set.mem_iUnion.mp z.property
  change P (z : QuasiLocal d q) = Q (z : QuasiLocal d q)
  let Y := D ∪ latticeBox d n
  have hD : D ⊆ Y := Finset.subset_union_left
  have hn : latticeBox d n ⊆ Y := Finset.subset_union_right
  rw [← hB, ← regionToAmbient_box (quasiInclusion d q) quasiInclusion_comp n B,
    ← regionToAmbient_comp (quasiInclusion d q) quasiInclusion_comp hn]
  exact finite_formula_on_large β κ hκ Φ hΦ F hq hf hD hx _

end StationaryStates.Common
