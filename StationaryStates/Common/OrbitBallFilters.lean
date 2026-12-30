import StationaryStates.Common.OrbitBallDecay
import StationaryStates.Common.ThermalEmbedding
import StationaryStates.Common.OrbitTestSpin

/-! A Section 6, Step 2. The shifted tests on a ball converge in norm
to the corresponding infinite-volume test. -/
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
    {ν : QuasiLocal d q →L[ℂ] ℂ} (hν : QuasiState ν)
    (hstat : QuasiSiteStationary (lindbladSystem q β κ hκ Φ hΦ F) ν)
    {x : Fin d → ℤ} {D : Finset (Fin d → ℤ)} (hx : x ∈ D)


def ballDefectSpin (x : Fin d → ℤ) (n : ℕ) (a : α) (r : ℝ) :
    LocalObs (latticeBall n x) q :=
  boxAverage (boxHamiltonian (latticeBall n x) q Φ) (defectKernel β κ r)
    (outerSpin F (ball_center x n) a)

include hκ hΦ hq hR hr htr in
omit [Fintype α] in
theorem ballDefectSpin_tendsto (x : Fin d → ℤ) (a : α) (r : ℝ) :
    Tendsto (fun n => regionToAmbient (quasiInclusion d q) (latticeBall n x)
      (ballDefectSpin β κ Φ F x n a r)) atTop (𝓝 (defectSpin β κ Φ F x a r)) := by
  obtain ⟨S,hs,ht⟩ := exists_siteStrength_translate Φ hr htr.norm_eq
  have h := thermal_filter_limit (quasiInclusion d q) quasiInclusion_norm quasiInclusion_comp
    (quasiInclusion_dense d q) Φ hΦ hq R hr hR S hs ht
    (tendsto_const_nhds (x := ambientSpin F x a)) (defectKernel β κ r)
    (defectKernel_integrable β κ r hκ)
  have hc : Tendsto (fun n => latticeBall n x) atTop atTop :=
    tendsto_atTop.2 (fun Y => stepCount_ball_cover x Y)
  apply (h.comp hc).congr'
  filter_upwards with n
  have he := thermalFilter_outer (quasiInclusion d q) quasiInclusion_comp Φ hΦ
    (Finset.Subset.refl (latticeBall n x)) (defectKernel β κ r)
    (defectKernel_integrable β κ r hκ) (outerSpin F (ball_center x n) a)
  rw [outerHam, regionEmbed_self, outerSpin_ambient] at he
  exact he.symm

end StationaryStates.Common
