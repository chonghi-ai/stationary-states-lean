import StationaryStates.Common.ThermalCauchy

noncomputable section
namespace StationaryStates.Common
open scoped Matrix.Norms.L2Operator
open Filter Topology UniformSpace

variable {d q : ℕ} {E : Type} [CStarAlgebra E]
    (ι : ∀ n : ℕ, LocalObs (latticeBox d n) q →⋆ₐ[ℂ] E)
    (hiso : ∀ n A, ‖ι n A‖ = ‖A‖)
    (hcomp : ∀ {m n : ℕ} (h : m ≤ n) (A : LocalObs (latticeBox d m) q),
      ι n (regionEmbed (latticeBox_mono h) q A) = ι m A)
    (hdense : Dense (⋃ n, Set.range (ι n)))
    (Φ : (Z : Finset (Fin d → ℤ)) → LocalObs Z q) (hΦ : ∀ Z, (Φ Z).IsHermitian)
    (hq : 1 ≤ q) {X D D' : Finset (Fin d → ℤ)}
    (R : ℕ) (hr : InteractionRange Φ R) (hR : 1 ≤ R) (S : ℝ) (hs : 0 ≤ S)
    (ht : SiteStrength Φ S)

/-- Limit taken along the directed set of all finite regions. -/
def thermalLimit (A : E) (t : ℝ) : E :=
  limUnder atTop fun D => thermalFinite ι Φ D A t

include hiso hq in
theorem thermalFinite_continuous (D : Finset (Fin d → ℤ)) (A : E) :
    Continuous (thermalFinite ι Φ D A) := by
  have he : Isometry (regionToAmbient ι D) := by
    apply Isometry.of_dist_eq
    intro a b
    rw [dist_eq_norm, dist_eq_norm, ← map_sub]
    unfold regionToAmbient
    rw [StarAlgHom.comp_apply, hiso, regionEmbed_norm _ hq]
  have hp : Continuous (thermalPhase ι Φ D) := by
    unfold thermalPhase relativePhase
    apply he.continuous.comp
    let +nondep : NormedAlgebra ℚ (LocalObs D q) := .restrictScalars ℚ ℂ _
    exact NormedSpace.exp_continuous.comp (continuous_id.smul continuous_const)
  exact (hp.mul continuous_const).mul (hp.comp continuous_neg)

include hiso hcomp hdense hΦ hq hr hR hs ht

theorem thermal_tendsto (A : E) (t : ℝ) :
    Tendsto (fun D => thermalFinite ι Φ D A t) atTop (𝓝 (thermalLimit ι Φ A t)) :=
  ((thermal_cauchy ι hiso hcomp hdense Φ hΦ hq R hr hR S hs ht A |t|).cauchySeq
    (show t ∈ Set.Icc (-|t|) |t| from abs_le.mp le_rfl)).tendsto_limUnder

theorem thermal_uniform (A : E) (t₀ : ℝ) :
    TendstoUniformlyOn (fun D => thermalFinite ι Φ D A) (thermalLimit ι Φ A)
      atTop (Set.Icc (-t₀) t₀) :=
  (thermal_cauchy ι hiso hcomp hdense Φ hΦ hq R hr hR S hs ht A t₀).tendstoUniformlyOn_of_tendsto
    (fun t _ => thermal_tendsto ι hiso hcomp hdense Φ hΦ hq R hr hR S hs ht A t)

theorem thermal_continuous (A : E) : Continuous (thermalLimit ι Φ A) := by
  rw [continuous_iff_continuousAt]
  intro t
  have hc := (thermal_uniform ι hiso hcomp hdense Φ hΦ hq R hr hR S hs ht A (|t| + 1)).continuousOn
    (Eventually.frequently (Eventually.of_forall
      (fun D => (thermalFinite_continuous ι hiso Φ hq D A).continuousOn)))
  exact hc.continuousAt (Icc_mem_nhds (by linarith [neg_abs_le t]) (by linarith [le_abs_self t]))

theorem thermal_LR (hX : X ⊆ D) (i : ℕ)
    (hz : ∀ z ∉ D, ∀ y ∈ X, (i:ℝ) ≤ dist z y) (t : ℝ) (A : LocalObs X q) :
    ‖thermalLimit ι Φ (regionToAmbient ι X A) t -
      regionToAmbient ι D (boxEvolution (boxHamiltonian D q Φ) t (regionEmbed hX q A))‖ ≤
        2 * Real.exp R * (X.card:ℝ) * ‖A‖ * Real.exp (propagationSpeed d R S * |t| - i) := by
  rw [← dist_eq_norm, ← thermalFinite_local ι hcomp Φ hX]
  apply le_of_tendsto ((thermal_tendsto ι hiso hcomp hdense Φ hΦ hq R hr hR S hs ht _ t).dist tendsto_const_nhds)
  filter_upwards [eventually_ge_atTop D] with D' h
  exact thermalFinite_compare ι hiso hcomp Φ hΦ hq R hr hR S hs ht hX h i
    (fun z hz' => hz z (Finset.mem_sdiff.mp hz').2) t A

end StationaryStates.Common
