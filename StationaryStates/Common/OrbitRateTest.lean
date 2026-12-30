import StationaryStates.Common.OrbitEntropyRate
import StationaryStates.Common.OrbitBulkTranslations

/-! Finite representatives of a test need only converge at the origin.
Translation covariance then gives uniform approximation on the half box. -/
open Filter Topology
noncomputable section
namespace StationaryStates.Common
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder

variable {d q : ℕ} [NeZero q]
    {T : FiniteSystem d q} {γ : BoxEquilibrium d q} {W : QuasiLocal d q} {b : ℝ}

def FiniteRateTest (T : FiniteSystem d q) (γ : BoxEquilibrium d q)
    (W : QuasiLocal d q) (b : ℝ) : Prop :=
  let ι := quasiInclusion d q
  ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
    let Y := latticeBox d (2*n)
    ∀ x ∈ latticeBox d n, ∃ B : LocalObs Y q,
      ‖ι (2*n) B - latticeShift ι x W‖ < ε ∧
      ∀ σ : Density (Config Y q), σ.mat.PosDef →
        ‖(σ.mat * B).trace‖^2 ≤ b^2 * observableRate (T Y Y x) σ (γ (2*n))

theorem finiteRateTest_of_origin
    (U : Finset (Fin d → ℤ) → QuasiLocal d q) (hu : Tendsto U atTop (𝓝 W))
    (h : ∀ᶠ n : ℕ in atTop,
      let ι := quasiInclusion d q
      let Y := latticeBox d (2*n)
      ∀ x ∈ latticeBox d n, ∃ B : LocalObs Y q,
        ι (2*n) B = latticeShift ι x (U (shiftRegion (-x) Y)) ∧
        ∀ σ : Density (Config Y q), σ.mat.PosDef →
          ‖(σ.mat * B).trace‖^2 ≤ b^2 * observableRate (T Y Y x) σ (γ (2*n))) :
    FiniteRateTest T γ W b := by
  unfold FiniteRateTest
  intro ι ε hε
  filter_upwards [h,halfBox_cofinal _ (Metric.tendsto_nhds.mp hu ε hε)] with n hn hm
  intro Y x hx
  obtain ⟨B,hB,hσ⟩ := hn x hx
  refine ⟨B,?_,hσ⟩
  rw [hB,← map_sub,latticeShift_norm ι quasiInclusion_norm quasiInclusion_comp
    (quasiInclusion_dense d q),← dist_eq_norm]
  exact hm x hx

theorem halfBox_rep {Y : Finset (Fin d → ℤ)} (A : LocalObs Y q) :
    let ι := quasiInclusion d q
    ∀ᶠ n : ℕ in atTop, ∀ x ∈ latticeBox d n, ∃ B : LocalObs (latticeBox d (2*n)) q,
      ι (2*n) B = latticeShift ι x (regionToAmbient ι Y A) ∧ ‖B‖ = ‖A‖ := by
  intro ι
  filter_upwards [halfBox_subset Y] with n h x hx
  let B := regionEmbed (h x hx) q (interactionTransport Y (-x) q A)
  have he : ι (2*n) B = latticeShift ι x (regionToAmbient ι Y A) := by
    rw [latticeShift_region ι quasiInclusion_norm quasiInclusion_comp (quasiInclusion_dense d q),
      regionToAmbient_eq ι quasiInclusion_comp (h x hx)]
  refine ⟨B,he,?_⟩
  rw [← quasiInclusion_norm (2*n) B,he,latticeShift_norm ι quasiInclusion_norm
    quasiInclusion_comp (quasiInclusion_dense d q),regionToAmbient_norm ι quasiInclusion_norm
      (NeZero.pos q)]

end StationaryStates.Common
