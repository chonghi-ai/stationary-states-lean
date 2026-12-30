import StationaryStates.Common.OrbitGaussianFinite
import StationaryStates.Common.ThermalEmbedding
import StationaryStates.Common.KmsApprox

noncomputable section
namespace StationaryStates.Common
open scoped Matrix.Norms.L2Operator
open Filter Topology UniformSpace

variable {d q : ℕ} [NeZero q] {β : ℝ} {τ : QuasiLocal d q → ℝ → QuasiLocal d q}
    {ω : QuasiLocal d q →L[ℂ] ℂ}
variable (Φ : (Z : Finset (Fin d → ℤ)) → LocalObs Z q) (hΦ : ∀ Z, (Φ Z).IsHermitian)
    (hq : 1 ≤ q) (R : ℕ) (hr : InteractionRange Φ R)
    (hR : 1 ≤ R) (htr : InteractionTranslates Φ)

/-- B = τ_{iβ}(Y), tested with every Gaussian width, without applying an
unbounded imaginary-time map to arbitrary observables. -/
def GaussianPair {E : Type} [CStarAlgebra E] (β : ℝ) (τ : E → ℝ → E)
    (Y B : E) : Prop :=
  ∀ κ : ℝ, 0 < κ → flowFilter τ (fKernel (4*β) κ) Y = flowFilter τ (fKernel 0 κ) B

theorem GaussianKMS.move (h : GaussianKMS β τ ω) (ht : ThermalAction τ)
    {Y B : QuasiLocal d q} (hp : GaussianPair β τ Y B) (A : QuasiLocal d q) :
    ω (A * B) = ω (Y * A) := by
  have hb := (ω.continuous.tendsto _).comp
    ((tendsto_const_nhds (x := A)).mul (flowFilter_approx ht B))
  have hy := (ω.continuous.tendsto _).comp
    ((flowFilter_approx ht Y).mul (tendsto_const_nhds (x := A)))
  apply tendsto_nhds_unique_of_eventuallyEq hb hy
  filter_upwards [eventually_gt_atTop (0:ℝ)] with κ hκ
  simp only [Function.comp_apply,← hp κ hκ,h.2 κ hκ A Y]

include hΦ in
theorem finite_gaussian_pair (D : Finset (Fin d → ℤ)) (Y B : LocalObs D q)
    (hp : (boxGibbs β (boxHamiltonian D q Φ) (boxHamiltonian_hermitian D q Φ hΦ)).mat * Y =
      B * (boxGibbs β (boxHamiltonian D q Φ) (boxHamiltonian_hermitian D q Φ hΦ)).mat) :
    GaussianPair β (thermalFinite (quasiInclusion d q) Φ D) (regionToAmbient (quasiInclusion d q) D Y)
      (regionToAmbient (quasiInclusion d q) D B) := by
  intro κ hκ
  rw [← thermalFilter_outer (quasiInclusion d q) quasiInclusion_comp Φ hΦ (Finset.Subset.refl D) _
        (fKernel_integrable _ _ hκ),
      ← thermalFilter_outer (quasiInclusion d q) quasiInclusion_comp Φ hΦ (Finset.Subset.refl D) _
        (fKernel_integrable _ _ hκ)]
  simp only [outerHam,regionEmbed_self]
  exact congrArg _ (boxGaussian_pair β κ hκ _ _ Y B hp)

include hΦ hq hr hR htr in
theorem gaussianPair_limit {Y B : Finset (Fin d → ℤ) → QuasiLocal d q}
    {Y₀ B₀ : QuasiLocal d q} (hy : Tendsto Y atTop (𝓝 Y₀)) (hb : Tendsto B atTop (𝓝 B₀))
    (hp : ∀ᶠ D in atTop, GaussianPair β (thermalFinite (quasiInclusion d q) Φ D) (Y D) (B D)) :
    GaussianPair β (thermalLimit (quasiInclusion d q) Φ) Y₀ B₀ := by
  obtain ⟨S,hs,ht⟩ := exists_siteStrength_translate Φ hr htr.norm_eq
  intro κ hκ
  exact tendsto_nhds_unique_of_eventuallyEq
    (thermal_filter_limit (quasiInclusion d q) quasiInclusion_norm quasiInclusion_comp (quasiInclusion_dense d q) Φ hΦ hq R hr hR S hs ht hy _ (fKernel_integrable _ _ hκ))
    (thermal_filter_limit (quasiInclusion d q) quasiInclusion_norm quasiInclusion_comp (quasiInclusion_dense d q) Φ hΦ hq R hr hR S hs ht hb _ (fKernel_integrable _ _ hκ))
    (hp.mono fun _ h => h κ hκ)

end StationaryStates.Common
