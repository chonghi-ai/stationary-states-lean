import StationaryStates.Common.OrbitFiniteSpin
import StationaryStates.Common.OrbitLindbladRate

/-! A Proposition 9.1, finite representatives for the two shifted
Gaussian tests in the Lindblad case. -/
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

include hβ hF hq hR hr htr hf

theorem lindblad_rate_test (a : α) (r : ℝ) (Y : Finset (Fin d → ℤ)) (A : LocalObs Y q) :
    FiniteRateTest (lindbladSystem q β κ hκ Φ hΦ F) (gibbsBoxes β Φ hΦ)
      (lindbladTest β κ Φ F 0 a r (regionToAmbient (quasiInclusion d q) Y A))
      (2 * defectConstant β r * ‖A‖) := by
  let ι := quasiInclusion d q
  let C := regionToAmbient ι Y A
  let U := fun D => C * finiteDefectSpin β κ Φ F a r D - finiteDefectSpin (-β) κ Φ F a r D * C
  have hu : Tendsto U atTop (𝓝 (lindbladTest β κ Φ F 0 a r C)) :=
    (tendsto_const_nhds.mul (finiteDefectSpin_tendsto β κ hκ Φ hΦ F hq R hR hr htr a r)).sub
      ((finiteDefectSpin_tendsto (-β) κ hκ Φ hΦ F hq R hR hr htr a r).mul tendsto_const_nhds)
  refine finiteRateTest_of_origin U hu ?_
  filter_upwards [halfBox_rep A] with n h
  intro ι' D x hx
  have hx' : x ∈ D := latticeBox_mono (show n ≤ 2*n by omega) hx
  obtain ⟨B,hB,hn⟩ := h x hx
  let V := fun b => boxAverage (boxHamiltonian D q Φ) (defectKernel b κ r) (outerSpin F hx' a)
  have he (b : ℝ) : latticeShift ι x (finiteDefectSpin b κ Φ F a r (shiftRegion (-x) D)) =
      ι (2*n) (V b) := by
    rw [finiteDefectSpin_shift b κ hκ Φ hΦ F hq htr hf a r hx',
      regionToAmbient_box ι quasiInclusion_comp]
  refine ⟨B * V β - V (-β) * B,?_,?_⟩
  · unfold U
    rw [map_sub,map_mul,map_mul,map_sub,latticeShift_mul ι quasiInclusion_norm
      quasiInclusion_comp (quasiInclusion_dense d q),latticeShift_mul ι quasiInclusion_norm
      quasiInclusion_comp (quasiInclusion_dense d q),he,he]
    rw [hB]
  · intro σ hσ
    rw [← hn]
    exact lindblad_trace_sq β κ hβ hκ Φ hΦ F hF hx' a r B σ hσ

end StationaryStates.Common
