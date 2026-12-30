import StationaryStates.Common.StepDyadic

/-! A Lemma 3.3. Differentiate directly along positive dyadic times, then use the exponential series. -/

noncomputable section
namespace StationaryStates.Common

open Filter
open scoped Topology

variable {E : Type} [CStarAlgebra E] (L : E →L[ℂ] E)

variable (ν : E →L[ℂ] ℂ)

theorem ambientExp_invariant_of_generator (h : ∀ A : E, ν (L A) = 0)
    (t : ℝ) (A : E) : ν (ambientExp L t A) = ν A := by
  let f := fun n : ℕ => ν (((n.factorial : ℝ)⁻¹ * t^n) • (L^n) A)
  have hs : HasSum f (ν (ambientExp L t A)) := ν.hasSum (ambientExp_hasSum L A t)
  have hsingle : HasSum f (f 0) := by
    apply hasSum_single 0
    intro n hn
    cases n with
    | zero => contradiction
    | succ n =>
      unfold f
      rw [pow_succ' L, ContinuousLinearMap.mul_apply,
        ν.map_smul_of_tower, h, smul_zero]
  rw [hs.unique hsingle]
  simp only [f, Nat.factorial_zero, Nat.cast_one, inv_one, pow_zero, one_mul, one_smul]
  rfl

theorem dyadicPositive_tendsto {θ : ℝ} (hθ : 0 < θ) :
    Tendsto (fun k : ℕ => θ * (1/2 : ℝ)^k) atTop (𝓝[>] 0) := by
  apply tendsto_nhdsWithin_iff.mpr
  constructor
  · simpa only [mul_zero] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
        (by norm_num : (1:ℝ)/2 < 1)).const_mul θ
  · exact Eventually.of_forall (fun n => show 0 < θ * (1/2:ℝ)^n by positivity)

theorem stepInvariant_generator
    (hhalf : ∀ s : ℝ, 0 < s → (∀ A, ν (ambientExp L (2*s) A) = ν A) →
      ∀ A, ν (ambientExp L s A) = ν A)
    {θ : ℝ} (hθ : 0 < θ) (hθinv : ∀ A, ν (ambientExp L θ A) = ν A) (A : E) :
    ν (L A) = 0 := by
  have hd : HasDerivAt (fun t => ν (ambientExp L t A)) (ν (L A)) 0 := by
    have h := (ν.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt (0 : ℝ) (ambientExp_deriv L A 0)
    rw [ambientExp_zero, ContinuousLinearMap.id_apply] at h
    exact h
  have ht := hd.tendsto_slope_zero_right.comp (dyadicPositive_tendsto hθ)
  apply tendsto_nhds_unique ht
  apply tendsto_const_nhds.congr'
  refine Eventually.of_forall fun n => ?_
  simp only [Function.comp_apply, zero_add, stepInvariant_dyadic L ν hhalf hθ hθinv n,
    ambientExp_zero, ContinuousLinearMap.id_apply, sub_self, smul_zero]

theorem stepInvariant_iff
    (hdecay : ∀ s : ℝ, 0 < s → ∀ A : E,
      Tendsto (fun j : ℕ => (stepOperator L s ^ j) A) atTop (𝓝 0))
    {θ : ℝ} (hθ : 0 < θ) :
    (∀ A, ν (ambientExp L θ A) = ν A) ↔ (∀ A, ν (L A) = 0) :=
  ⟨stepInvariant_generator L ν (fun s hs => stepInvariant_halve L ν s (hdecay s hs)) hθ,
    fun h => ambientExp_invariant_of_generator L ν h θ⟩

end StationaryStates.Common
