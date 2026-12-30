import StationaryStates.Batch06

/-! A finite-dimensional argument with a local inner product. It will be
applied to the KMS form, after the sign on eigenvectors has been established
using a different quadratic form. -/
noncomputable section
namespace StationaryStates.Common
open scoped InnerProductSpace ComplexConjugate

/-- Diagonalize in the norm induced by the specified inner product. -/
theorem core_re_nonpos_of_eigenvectors {E : Type} [AddCommGroup E] [Module ℂ E]
    [FiniteDimensional ℂ E] (p : InnerProductSpace.Core ℂ E) (T : E →ₗ[ℂ] E)
    (hs : ∀ v w, p.inner v (T w) = p.inner (T v) w)
    (he : ∀ (r : ℝ) (v : E), v ≠ 0 → T v = (r : ℂ) • v → r ≤ 0) (x : E) :
    (p.inner x (T x)).re ≤ 0 := by
  letI : NormedAddCommGroup E := p.toNormedAddCommGroup
  letI : InnerProductSpace ℂ E := InnerProductSpace.ofCore p.toCore
  have h : T.IsSymmetric := fun v w => (hs v w).symm
  let b := h.eigenvectorBasis rfl
  change (⟪x, T x⟫_ℂ).re ≤ 0
  rw [← b.sum_inner_mul_inner, Complex.re_sum]
  apply Finset.sum_nonpos
  intro i _
  let r := h.eigenvalues rfl i
  have hb : T (b i) = (r : ℂ) • b i := h.apply_eigenvectorBasis rfl i
  have hr : r ≤ 0 := he r (b i) (h.hasEigenvector_eigenvectorBasis rfl i).2 hb
  rw [← h (b i) x, hb, inner_smul_left, Complex.conj_ofReal, mul_left_comm,
    ← inner_conj_symm (b i) x, Complex.mul_conj, ← Complex.ofReal_mul, Complex.ofReal_re]
  exact mul_nonpos_of_nonpos_of_nonneg hr (Complex.normSq_nonneg _)

end StationaryStates.Common
