import StationaryStates.Batch52

/-! B v4 Appendix A, Lemma A.1. Average over the full finite unitary
group with normalized Haar measure. Its action preserves the ambient norm. -/
noncomputable section
namespace StationaryStates.Common

open Matrix MeasureTheory TopologicalSpace
open scoped Matrix.Norms.L2Operator

variable {α ι : Type} [Fintype α] [DecidableEq α] [Nonempty α]
    [Fintype ι] [DecidableEq ι]

theorem matrix_unitary_compact : CompactSpace (unitary (Obs α)) := by
  apply isCompact_iff_compactSpace.mp
  have hc : IsClosed (unitary (Obs α) : Set (Obs α)) :=
    (isClosed_eq (continuous_id.star.mul continuous_id) continuous_const).inter
      (isClosed_eq (continuous_id.mul continuous_id.star) continuous_const)
  refine (isCompact_closedBall 0 1).of_isClosed_subset hc fun U hu => ?_
  rw [Metric.mem_closedBall, dist_zero_right, CStarRing.norm_of_mem_unitary hu]

theorem matrix_unitary_twirl (j : Obs α →⋆ₐ[ℂ] Obs ι) (T : Obs ι) (δ : ℝ)
    (hc : ∀ A : Obs α, ‖T * j A - j A * T‖ ≤ δ * ‖A‖) :
    ∃ S : Obs ι, ‖T - S‖ ≤ δ ∧ ∀ U : unitary (Obs α), Commute S (j U.val) := by
  let G := unitary (Obs α)
  letI : CompactSpace G := matrix_unitary_compact
  letI : ContinuousInv G := ⟨continuous_induced_rng.mpr continuous_subtype_val.star⟩
  letI : IsTopologicalGroup G := {}
  letI : MeasurableSpace G := borel G
  letI : BorelSpace G := ⟨rfl⟩
  let K : PositiveCompacts G := ⟨⟨Set.univ,isCompact_univ⟩, by simp⟩
  let μ := Measure.haarMeasure K
  have hμ : μ Set.univ = 1 := Measure.haarMeasure_self (K₀ := K)
  have hreal : μ.real Set.univ = 1 := by rw [Measure.real_def, hμ, ENNReal.toReal_one]
  let f : G → Obs ι := fun U => j U.val * T * star (j U.val)
  have hj : Continuous (fun U : G => j U.val) :=
    j.toAlgHom.toLinearMap.continuous_of_finiteDimensional.comp continuous_subtype_val
  have hf : Continuous f := (hj.mul continuous_const).mul hj.star
  have hi : Integrable f μ := hf.integrable_of_hasCompactSupport (.of_compactSpace f)
  have hu (U : G) : j U.val ∈ unitary (Obs ι) := by
    constructor
    · rw [← map_star, ← map_mul, U.property.1, map_one]
    · rw [← map_star, ← map_mul, U.property.2, map_one]
  refine ⟨∫ U, f U ∂μ, ?_, ?_⟩
  · have hnorm (U : G) : ‖T - f U‖ ≤ δ := by
      rw [← CStarRing.norm_mul_mem_unitary (T - f U) (hu U)]
      unfold f
      rw [Matrix.sub_mul, Matrix.mul_assoc (j U.val * T), (hu U).1, Matrix.mul_one]
      simpa only [CStarRing.norm_coe_unitary U, mul_one] using hc U.val
    have he := norm_integral_le_of_norm_le_const (μ := μ) (f := fun U => T - f U)
      (Filter.Eventually.of_forall hnorm)
    rwa [integral_sub (integrable_const T) hi, integral_const, hreal, one_smul, mul_one] at he
  · intro V
    let e := ((LinearMap.mulRight ℝ (star (j V.val))).comp
      (LinearMap.mulLeft ℝ (j V.val))).toContinuousLinearMap
    have he (U : G) : e (f U) = f (V * U) := by
      change j V.val * (j U.val * T * star (j U.val)) * star (j V.val) =
        j (V.val * U.val) * T * star (j (V.val * U.val))
      simp only [map_mul, Matrix.star_mul, Matrix.mul_assoc]
    have hv : j V.val * (∫ U, f U ∂μ) * star (j V.val) = ∫ U, f U ∂μ := by
      refine (e.integral_comp_comm hi).symm.trans ?_
      simp_rw [he]
      exact integral_mul_left_eq_self f V
    have h := congrArg (fun X => X * j V.val) hv
    dsimp only at h
    rw [Matrix.mul_assoc _ (star _), (hu V).1, Matrix.mul_one] at h
    exact h.symm

end StationaryStates.Common
