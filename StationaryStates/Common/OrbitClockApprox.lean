import StationaryStates.Common.OrbitClockRate
import StationaryStates.Common.OrbitRateTest

/-! A Proposition 9.1, finite representatives of the clock test.
The convergence input is the ordinary fixed-site limit from Proposition 2.4. -/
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

include hθ hβ hF hq hf htr

theorem clock_rate_test {P : ℝ → QuasiLocal d q →L[ℂ] QuasiLocal d q}
    (hP : QuasiDynamics (clockSystem q β κ hκ Φ hΦ F θ) P)
    (Y : Finset (Fin d → ℤ)) (A : LocalObs Y q) :
    let T := clockSystem q β κ hκ Φ hΦ F θ
    let ι := quasiInclusion d q
    FiniteRateTest T (gibbsBoxes β Φ hΦ) (siteLimit ι T 0 (regionToAmbient ι Y A))
      (Real.sqrt 2 * ‖A‖) := by
  intro T ι
  let C := regionToAmbient ι Y A
  let U := fun D => quasiSite ι T D 0 C
  have hc : SystemCompatible T := (clockSystem_structural q β κ hκ Φ hΦ F θ).2.2
  have hb := (translated_system_bounds q hq β κ hκ Φ hΦ F hf θ hθ).2
  have hs : SystemShift T := clockSystem_shift β κ hκ Φ hΦ F htr hf θ
  have hu : Tendsto U atTop (𝓝 (siteLimit ι T 0 C)) :=
    ((ContinuousLinearMap.apply ℂ (QuasiLocal d q) C).continuous.tendsto _).comp
      (hP.2.2.2.2.2.2.1 0)
  refine finiteRateTest_of_origin U hu ?_
  filter_upwards [halfBox_rep A] with n h
  intro ι' D x hx
  have hx' : x ∈ D := latticeBox_mono (show n ≤ 2*n by omega) hx
  have hz : 0 ∈ shiftRegion (-x) D := by
    rw [shiftRegion_mem,zero_sub,neg_neg]
    exact hx'
  obtain ⟨B,hB,hn⟩ := h x hx
  refine ⟨T D D x B,?_,?_⟩
  · unfold U
    rw [quasiSite_shift ι quasiInclusion_norm quasiInclusion_comp (quasiInclusion_dense d q)
        T hc hb hs x hz,shiftRegion_recover,zero_add]
    change ι (2*n) _ = quasiSite ι T D x (latticeShift ι x (regionToAmbient ι Y A))
    rw [← hB,quasiSite_apply ι quasiInclusion_norm quasiInclusion_comp
      (quasiInclusion_dense d q) T hc hb hx' (Finset.Subset.refl D)]
  · intro σ hσ
    rw [← hn]
    exact (clock_trace_sq β κ hβ hκ Φ hΦ F hF θ hθ hx' σ hσ).2 B

end StationaryStates.Common
