import StationaryStates.Common.OrbitFilterMoving
import StationaryStates.Common.OrbitGaussianFinite
import StationaryStates.Common.KmsGaussian

/-! The Gaussian KMS identity passes from the true finite Gibbs states to
their local thermodynamic limit. Both arguments may be quasi-local. -/
open Filter Topology MeasureTheory
noncomputable section
namespace StationaryStates.Common
open scoped Matrix.Norms.L2Operator

variable {d q : ℕ} [NeZero q] (β : ℝ) (Φ : (Z : Finset (Fin d → ℤ)) → LocalObs Z q)
    (hΦ : ∀ Z, (Φ Z).IsHermitian) (hq : 1 ≤ q) (R : ℕ)
    (hr : InteractionRange Φ R) (hR : 1 ≤ R) (htr : InteractionTranslates Φ)

include hq hr hR htr

theorem BoxGibbsConvergence.gaussianKMS {ω : QuasiLocal d q →L[ℂ] ℂ}
    (h : BoxGibbsConvergence (gibbsBoxes β Φ hΦ) ω) :
    GaussianKMS β (thermalLimit (quasiInclusion d q) Φ) ω := by
  refine ⟨h.state,fun κ hκ A B => ?_⟩
  obtain ⟨X,hX⟩ := quasiApprox_seq A
  obtain ⟨Y,hY⟩ := quasiApprox_seq B
  let D := fun (r : ℝ) n => boxAverage (boxHamiltonian (latticeBox d n) q Φ) (fKernel r κ) (Y n)
  have hd (r : ℝ) := quasiInclusion_filter_limit Φ hΦ hq R hr hR htr hY
    (fKernel r κ) (fKernel_integrable _ _ hκ)
  have h₁ : Tendsto (fun n => quasiInclusion d q n (X n * D (4*β) n)) atTop
      (𝓝 (A * flowFilter (thermalLimit (quasiInclusion d q) Φ) (fKernel (4*β) κ) B)) := by
    simp only [map_mul]
    exact hX.mul (hd (4*β))
  have h₂ : Tendsto (fun n => quasiInclusion d q n (D 0 n * X n)) atTop
      (𝓝 (flowFilter (thermalLimit (quasiInclusion d q) Φ) (fKernel 0 κ) B * A)) := by
    simp only [map_mul]
    exact (hd 0).mul hX
  apply tendsto_nhds_unique_of_eventuallyEq
    (h.moving (B := fun n => X n * D (4*β) n) h₁)
    (h.moving (B := fun n => D 0 n * X n) h₂)
  exact Eventually.of_forall fun n => boxGaussianKMS β κ hκ _
    (boxHamiltonian_hermitian (latticeBox d n) q Φ hΦ) (X n) (Y n)

end StationaryStates.Common
