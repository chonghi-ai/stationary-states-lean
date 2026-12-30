import StationaryStates.Batch42

/-! Integrate a path speed bounded by B exp(v |t|) in either time direction.
A real scalar barrier avoids any extra hypothesis on continuity of the derivative. -/
noncomputable section
namespace StationaryStates.Common

theorem path_exp_speed_bound {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℝ → E) (hf : Differentiable ℝ f) (B v : ℝ) (hB : 0 ≤ B) (hv : 0 < v)
    (hspeed : ∀ u : ℝ, ‖deriv f u‖ ≤ B * Real.exp (v * |u|)) (t : ℝ) :
    ‖f t - f 0‖ ≤ B / v * Real.exp (v * |t|) := by
  obtain ⟨σ, hσ, hσt⟩ : ∃ σ : ℝ, |σ| = 1 ∧ σ * |t| = t := by
    rcases le_total 0 t with h | h
    · exact ⟨1, abs_one, by rw [abs_of_nonneg h, one_mul]⟩
    · exact ⟨-1, by simp, by rw [abs_of_nonpos h, neg_mul_neg, one_mul]⟩
  let g := fun u : ℝ => f (σ * u) - f 0
  let g' := fun u : ℝ => σ • deriv f (σ * u)
  have hd (u : ℝ) : HasDerivAt g (g' u) u := by
    have hσd : HasDerivAt (fun x : ℝ => σ * x) σ u := by
      simpa using (hasDerivAt_id' u).const_mul σ
    exact ((hf (σ * u)).hasDerivAt.scomp u hσd).sub_const (f 0)
  have hbar (u : ℝ) : HasDerivAt (fun x => B / v * Real.exp (v * x))
      (B * Real.exp (v * u)) u := by
    refine (((hasDerivAt_id' u).const_mul v).exp.const_mul (B / v)).congr_deriv ?_
    field_simp
  have hinit : ‖g 0‖ ≤ B / v * Real.exp (v * 0) := by
    simp only [g, mul_zero, sub_self, norm_zero]
    positivity
  have hle (u : ℝ) (hu : u ∈ Set.Ico 0 |t|) : ‖g' u‖ ≤ B * Real.exp (v * u) := by
    rw [show g' u = σ • deriv f (σ * u) from rfl, norm_smul,
      Real.norm_eq_abs, hσ, one_mul]
    have h := hspeed (σ * u)
    rwa [abs_mul, hσ, one_mul, abs_of_nonneg hu.1] at h
  have h := image_norm_le_of_norm_deriv_right_le_deriv_boundary
    (fun x _ => (hd x).continuousAt.continuousWithinAt)
    (fun x _ => (hd x).hasDerivWithinAt) hinit hbar hle (Set.right_mem_Icc.mpr (abs_nonneg t))
  simpa only [g, hσt] using h

end StationaryStates.Common
