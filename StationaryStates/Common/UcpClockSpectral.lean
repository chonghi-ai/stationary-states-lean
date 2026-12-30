import StationaryStates.Common.UcpClockRate

/-! B v4 Lemma 8.6. Spectral comparison in a chosen inner product.
The eigenvalue bound comes from an independent norm on the matrix space. -/
noncomputable section
namespace StationaryStates.Common

open scoped InnerProductSpace ComplexConjugate

theorem core_clock_comparison {E : Type} [AddCommGroup E] [Module ℂ E] [FiniteDimensional ℂ E]
    (p : InnerProductSpace.Core ℂ E) (L U : E →ₗ[ℂ] E) (θ M : ℝ)
    (hs : ∀ v w, p.inner v (L w) = p.inner (L v) w)
    (hn : ∀ v, (p.inner v (L v)).re ≤ 0)
    (hb : ∀ (r : ℝ) (v : E), v ≠ 0 → L v = (r : ℂ) • v → |r| ≤ M)
    (he : ∀ (r : ℝ) (v : E), L v = (r : ℂ) • v → U v = (Real.exp (θ * r) : ℂ) • v)
    (x : E) : (p.inner x (U x - x)).re ≤ clockRate M θ * (p.inner x (L x)).re := by
  letI : NormedAddCommGroup E := p.toNormedAddCommGroup
  letI : InnerProductSpace ℂ E := InnerProductSpace.ofCore p.toCore
  have h : L.IsSymmetric := fun v w => (hs v w).symm
  let b := h.eigenvectorBasis rfl
  let D := U - LinearMap.id - (clockRate M θ : ℂ) • L
  suffices hh : (⟪x, D x⟫_ℂ).re ≤ 0 by
    rw [show D x = U x - x - (clockRate M θ : ℂ) • L x from rfl, inner_sub_right,
      inner_smul_right, Complex.sub_re, Complex.re_ofReal_mul] at hh
    exact sub_nonpos.mp hh
  rw [← congrArg (fun y : E => ⟪x, D y⟫_ℂ) (b.sum_repr' x)]
  simp only [map_sum, map_smul, inner_sum, inner_smul_right, Complex.re_sum]
  apply Finset.sum_nonpos
  intro i _
  let r := h.eigenvalues rfl i
  have hv : b i ≠ 0 := (h.hasEigenvector_eigenvectorBasis rfl i).2
  have hl : L (b i) = (r : ℂ) • b i := h.apply_eigenvectorBasis rfl i
  have hr : r ≤ 0 := by
    have hp : 0 < (⟪b i, b i⟫_ℂ).re := (re_inner_self_pos (𝕜 := ℂ)).mpr hv
    have hn' : (⟪b i, L (b i)⟫_ℂ).re ≤ 0 := hn (b i)
    rw [hl, inner_smul_right, Complex.re_ofReal_mul] at hn'
    exact le_of_not_gt fun hr => (not_lt_of_ge hn') (mul_pos hr hp)
  have hd : D (b i) = ((Real.exp (θ * r) - 1 - clockRate M θ * r : ℝ) : ℂ) • b i := by
    change U (b i) - b i - (clockRate M θ : ℂ) • L (b i) = _
    rw [he r (b i) hl, hl, smul_smul, Complex.ofReal_sub, Complex.ofReal_sub,
      Complex.ofReal_mul, Complex.ofReal_one, sub_smul, sub_smul, one_smul]
  rw [hd, inner_smul_right, mul_left_comm, ← inner_conj_symm x (b i), Complex.mul_conj,
    ← Complex.ofReal_mul, Complex.ofReal_re]
  exact mul_nonpos_of_nonpos_of_nonneg (clockRate_chord θ hr (hb r (b i) hv hl))
    (Complex.normSq_nonneg _)

end StationaryStates.Common
