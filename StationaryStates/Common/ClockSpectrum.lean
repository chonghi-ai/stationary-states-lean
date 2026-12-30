import StationaryStates.Batch16

/-! A finite-dimensional sign argument for a clock update in a specified inner product. -/
noncomputable section
namespace StationaryStates.Common

open scoped InnerProductSpace ComplexConjugate

/-- Expand the second argument in an eigenbasis of L. Its eigenvalues are nonpositive
by the quadratic form test, so the clock multipliers minus one are nonpositive. -/
theorem core_clock_nonpos {E : Type} [AddCommGroup E] [Module ℂ E] [FiniteDimensional ℂ E]
    (p : InnerProductSpace.Core ℂ E) (L U : E →ₗ[ℂ] E) (θ : ℝ) (hθ : 0 ≤ θ)
    (hs : ∀ v w, p.inner v (L w) = p.inner (L v) w)
    (hn : ∀ v, (p.inner v (L v)).re ≤ 0)
    (he : ∀ (r : ℝ) (v : E), L v = (r : ℂ) • v → U v = (Real.exp (θ * r) : ℂ) • v)
    (x : E) : (p.inner x (U x - x)).re ≤ 0 := by
  letI : NormedAddCommGroup E := p.toNormedAddCommGroup
  letI : InnerProductSpace ℂ E := InnerProductSpace.ofCore p.toCore
  have h : L.IsSymmetric := fun v w => (hs v w).symm
  let b := h.eigenvectorBasis rfl
  let D := U - LinearMap.id
  change (⟪x, D x⟫_ℂ).re ≤ 0
  rw [← congrArg (fun y : E => ⟪x, D y⟫_ℂ) (b.sum_repr' x)]
  simp only [map_sum, map_smul, inner_sum, inner_smul_right, Complex.re_sum]
  apply Finset.sum_nonpos
  intro i _
  let r := h.eigenvalues rfl i
  have hb : L (b i) = (r : ℂ) • b i := h.apply_eigenvectorBasis rfl i
  have hp : 0 < (⟪b i, b i⟫_ℂ).re :=
    (re_inner_self_pos (𝕜 := ℂ)).mpr (h.hasEigenvector_eigenvectorBasis rfl i).2
  have hr : r ≤ 0 := by
    have hn' : (⟪b i, L (b i)⟫_ℂ).re ≤ 0 := hn (b i)
    rw [hb, inner_smul_right, Complex.re_ofReal_mul] at hn'
    exact le_of_not_gt fun hr => (not_lt_of_ge hn') (mul_pos hr hp)
  have hd : D (b i) = ((Real.exp (θ * r) - 1 : ℝ) : ℂ) • b i := by
    rw [Complex.ofReal_sub, Complex.ofReal_one, sub_smul, one_smul, ← he r (b i) hb]
    rfl
  have hd' : Real.exp (θ * r) - 1 ≤ 0 :=
    sub_nonpos.mpr (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos hθ hr))
  rw [hd, inner_smul_right, mul_left_comm, ← inner_conj_symm x (b i), Complex.mul_conj,
    ← Complex.ofReal_mul, Complex.ofReal_re]
  exact mul_nonpos_of_nonpos_of_nonneg hd' (Complex.normSq_nonneg _)

end StationaryStates.Common
