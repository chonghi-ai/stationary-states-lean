import StationaryStates.Common.OrbitGibbsMarginal
import StationaryStates.Common.OrbitGibbsExistence
import StationaryStates.Common.OrbitDensity

/-! A fixed-region restriction of the subnet has the same uniform scalar
lower bound as the finite Gibbs marginals. -/
open Filter Topology
noncomputable section
namespace StationaryStates.Common
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder

variable {d q : ℕ} [NeZero q] {γ : BoxEquilibrium d q}
    {ω : QuasiLocal d q →L[ℂ] ℂ} {F : Filter ℕ}

theorem QuasiState.density_restrict (hω : QuasiState ω)
    {X Y : Finset (Fin d → ℤ)} (h : X ⊆ Y) :
    restrictState h (hω.density Y) = hω.density X := by
  apply Density.eq_of_mat
  apply eq_of_trace_tests
  intro A
  rw [restrictState_pairing, hω.density_pair, hω.density_pair,
    regionToAmbient_comp _ quasiInclusion_comp]

theorem BoxLimitAlong.local_lower [F.NeBot] (hf : F ≤ atTop) (h : BoxLimitAlong γ F ω)
    (X : Finset (Fin d → ℤ)) (c : ℝ)
    (hb : ∀ n (hx : X ⊆ latticeBox d n) (ρ : Density (Config X q)),
      c ≤ ((γ n).mat * regionEmbed hx q ρ.mat).trace.re) :
    c • (1 : LocalObs X q) ≤ (h.state.density X).mat := by
  apply density_scalar_lower
  intro ρ
  let B := fun n => if hx : X ⊆ latticeBox d n then regionEmbed hx q ρ.mat else 0
  have hB : Tendsto (fun n => quasiInclusion d q n (B n)) atTop
      (𝓝 (regionToAmbient (quasiInclusion d q) X ρ.mat)) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [ambient_cover_eventually X] with n hn
    rw [regionToAmbient_eq _ quasiInclusion_comp hn]
    simp only [B,dif_pos hn]
  rw [h.state.density_pair]
  apply ge_of_tendsto ((Complex.continuous_re.tendsto _).comp (h _ B hB))
  filter_upwards [(ambient_cover_eventually X).filter_mono hf] with n hn
  simpa only [Function.comp_apply, B,dif_pos hn] using hb n hn ρ

variable (β : ℝ) (hβ : 0 ≤ β) (Φ : (Z : Finset (Fin d → ℤ)) → LocalObs Z q)
    (hΦ : ∀ Z, (Φ Z).IsHermitian) {S : ℝ} (hS : SiteStrength Φ S)

include hβ hS in
theorem BoxLimitAlong.marginal [F.NeBot] (hf : F ≤ atTop)
    (h : BoxLimitAlong (gibbsBoxes β Φ hΦ) F ω) (X : Finset (Fin d → ℤ)) :
    gibbsLowerWeight q X.card β S • (1 : LocalObs X q) ≤ (h.state.density X).mat :=
  h.local_lower hf X _ (fun _ hx => gibbsLocal_expectation β hβ Φ hΦ hS hx)

end StationaryStates.Common
