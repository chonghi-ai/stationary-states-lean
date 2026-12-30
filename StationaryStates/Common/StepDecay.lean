import StationaryStates.Common.WeightedRegion
import StationaryStates.Common.OrbitStepCount
import StationaryStates.Common.StepLocal
import StationaryStates.Common.StepBoundary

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
    (h0 : Φ ∅ = 0) (hF : ∀ x a, (F x a).IsHermitian)
    (x : Fin d → ℤ) (D : Finset (Fin d → ℤ)) (hx : x ∈ D)

include hβ hd hq hR hr htr hf hθ h0 hF in
theorem stepOperator_decay (r : ℕ) (A : LocalObs (latticeBox d r) q) :
    Tendsto (fun n : ℕ =>
      (stepOperator (siteLimit (quasiInclusion d q) (lindbladSystem q β κ hκ Φ hΦ F) x) θ ^ ((latticeBall n x).card^2)) ((quasiInclusion d q) r A))
      atTop (𝓝 0) := by
  obtain ⟨C,c,_,hc,_,hl⟩ := translated_boundary β κ hβ hκ Φ hΦ F hq R hR hr htr hf θ hθ
  obtain ⟨S,_,hS⟩ := exists_siteStrength_translate Φ hr htr.norm_eq
  have ht := (stepCount_square_decay d hd (3 * Real.log (q : ℝ) + β*S) C c θ hc x).mul_const ‖A‖
  rw [zero_mul] at ht
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ ht
  filter_upwards [stepCount_ball_cover x (latticeBox d r),eventually_ge_atTop 1] with n hn hn'
  let D' := latticeBall n x
  let j := D'.card^2
  let U := quasiSite (quasiInclusion d q) (lindbladSystem q β κ hκ Φ hΦ F) D' x
  have hx' : x ∈ D' := (mem_latticeBall n x x).mpr (by simp)
  have hb := stepRegion_bound β κ hβ hκ Φ hΦ F hq hf θ hθ h0 hF x D' hx' hS j
    (regionEmbed hn q A)
  rw [regionToAmbient_comp (quasiInclusion d q) quasiInclusion_comp hn,regionToAmbient_box (quasiInclusion d q) quasiInclusion_comp,
      regionEmbed_norm hn hq] at hb
  have ha := stepOperator_power_compare (siteLimit (quasiInclusion d q) (lindbladSystem q β κ hκ Φ hΦ F) x) U θ
    (stepOperator_site_contract β κ hβ hκ Φ hΦ F hq R hR hr htr hf θ hθ x)
    (stepOperator_region_contract β κ hκ Φ hΦ F hq hf θ hθ x D' hx') j ((quasiInclusion d q) r A)
  rw [quasiInclusion_norm] at ha
  rw [add_mul]
  exact ha.trans (add_le_add hb (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (stepOperator_ball_diff β κ hβ hκ Φ hΦ F hq R hR hr htr hf θ hθ x hl n hn') (Nat.cast_nonneg j))
    (norm_nonneg A)))

include hβ hd hq hR hr htr hf h0 hF in
theorem translated_one_update (ν : QuasiLocal d q →L[ℂ] ℂ) (hpos : 0 < θ) :
    (∀ A, ν (ambientExp (siteLimit (quasiInclusion d q) (lindbladSystem q β κ hκ Φ hΦ F) x) θ A) = ν A) ↔
      ∀ A, ν (siteLimit (quasiInclusion d q) (lindbladSystem q β κ hκ Φ hΦ F) x A) = 0 := by
  apply stepInvariant_local_iff (quasiInclusion d q) (quasiInclusion_dense d q) _ ν _ hpos
  intro s hs r A
  exact ⟨_,stepOperator_decay β κ hβ hκ Φ hΦ F hd hq R hR hr htr hf s hs.le h0 hF x r A⟩

include hβ hd hq hR hr htr hf h0 hF in
theorem translated_clock_kernel (ν : QuasiLocal d q →L[ℂ] ℂ) (hpos : 0 < θ) :
    (∀ A, ν (siteLimit (quasiInclusion d q) (clockSystem q β κ hκ Φ hΦ F θ) x A) = 0) ↔ ∀ A, ν (siteLimit (quasiInclusion d q) (lindbladSystem q β κ hκ Φ hΦ F) x A) = 0 := by
  rw [translated_clock_limit β κ hβ hκ Φ hΦ F hq R hR hr htr hf θ hpos.le x,
    ← translated_one_update β κ hβ hκ Φ hΦ F hd hq R hR hr htr hf θ h0 hF x ν hpos]
  simp only [ContinuousLinearMap.sub_apply,ContinuousLinearMap.id_apply,map_sub,sub_eq_zero]

end StationaryStates.Common
