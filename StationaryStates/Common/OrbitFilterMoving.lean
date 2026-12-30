import StationaryStates.Common.ThermalEmbedding
import StationaryStates.Common.OrbitBoxMoving

/-! Convergence of the embedded finite spectral multiplier on arbitrary
norm-convergent inputs. The same theorem applies to all integrable kernels. -/
open Filter Topology MeasureTheory
noncomputable section
namespace StationaryStates.Common
open scoped Matrix.Norms.L2Operator

variable {d q : ℕ} [NeZero q] (Φ : (Z : Finset (Fin d → ℤ)) → LocalObs Z q)
    (hΦ : ∀ Z, (Φ Z).IsHermitian) (hq : 1 ≤ q) (R : ℕ)
    (hr : InteractionRange Φ R) (hR : 1 ≤ R) (htr : InteractionTranslates Φ)

include hΦ in
theorem quasiInclusion_filter (n : ℕ) (φ : ℝ → ℂ) (hφ : Integrable φ volume)
    (A : LocalObs (latticeBox d n) q) :
    quasiInclusion d q n (boxAverage (boxHamiltonian (latticeBox d n) q Φ) φ A) =
      flowFilter (thermalFinite (quasiInclusion d q) Φ (latticeBox d n)) φ
        (quasiInclusion d q n A) := by
  have h := thermalFilter_outer (quasiInclusion d q) quasiInclusion_comp Φ hΦ
    (Finset.Subset.refl (latticeBox d n)) φ hφ A
  rwa [outerHam, regionEmbed_self, regionToAmbient_box _ quasiInclusion_comp,
    regionToAmbient_box _ quasiInclusion_comp] at h

include hΦ hq hr hR htr

theorem quasiInclusion_filter_limit {A : QuasiLocal d q}
    {B : ∀ n : ℕ, LocalObs (latticeBox d n) q}
    (hb : Tendsto (fun n => quasiInclusion d q n (B n)) atTop (𝓝 A))
    (φ : ℝ → ℂ) (hφ : Integrable φ volume) :
    Tendsto (fun n => quasiInclusion d q n
      (boxAverage (boxHamiltonian (latticeBox d n) q Φ) φ (B n))) atTop
        (𝓝 (flowFilter (thermalLimit (quasiInclusion d q) Φ) φ A)) := by
  obtain ⟨S,hs,ht⟩ := exists_siteStrength_translate Φ hr htr.norm_eq
  let ι := quasiInclusion d q
  let U := fun n => thermalFinite ι Φ (latticeBox d n) (ι n (B n))
  simp only [quasiInclusion_filter Φ hΦ _ φ hφ, flowFilter]
  refine weighted_tendsto (U := U) φ hφ
    (fun n => thermalFinite_continuous ι quasiInclusion_norm Φ hq _ _)
    (B := ‖A‖ + 1) ?_ ?_
  · filter_upwards [norm_eventual_cap hb] with n hn t
    unfold U
    rw [thermalFinite_norm ι Φ hΦ]
    exact hn
  · intro t
    have h := (thermal_tendsto ι quasiInclusion_norm quasiInclusion_comp
      (quasiInclusion_dense d q) Φ hΦ hq R hr hR S hs ht A t).comp (siteBoxes_cofinal d)
    refine Metric.tendsto_nhds.mpr fun ε hε => ?_
    filter_upwards [Metric.tendsto_nhds.mp hb _ (half_pos hε),
      Metric.tendsto_nhds.mp h _ (half_pos hε)] with n h₁ h₂
    refine (dist_triangle _ (thermalFinite ι Φ (latticeBox d n) A t) _).trans_lt
      ((add_lt_add ?_ h₂).trans_eq (add_halves ε))
    unfold U
    rw [thermalFinite_dist ι Φ hΦ]
    exact h₁

end StationaryStates.Common
