import StationaryStates.Common.UcpSchwarz
import StationaryStates.Common.UcpExponential

/-! A v5 L852–880. Contractivity for all subsums follows from unitality
and complete positivity of individual flows. No commutation is needed. -/
noncomputable section
namespace StationaryStates.Common

open Filter
open scoped Topology

theorem exp_product_tendsto {R : Type} [NormedRing R] [NormedAlgebra ℝ R]
    [NormOneClass R] [CompleteSpace R] (X Y : R) (t : ℝ) :
    Tendsto (fun n : ℕ => (NormedSpace.exp (((n : ℝ)⁻¹ * t) • X) *
      NormedSpace.exp (((n : ℝ)⁻¹ * t) • Y)) ^ n) atTop
      (𝓝 (NormedSpace.exp (t • (X + Y)))) := by
  have hd (Z : R) :
      HasDerivAt (fun u : ℝ => NormedSpace.exp ((u*t) • Z)) (t • Z) 0 := by
    simp_rw [mul_smul]
    simpa only [zero_smul, NormedSpace.exp_zero, one_mul] using
      hasDerivAt_exp_smul_const (t • Z) (0 : ℝ)
  refine gk_tangent_product
    (f := fun u : ℝ => NormedSpace.exp ((u*t) • X) * NormedSpace.exp ((u*t) • Y))
    (by simp) ?_
  simpa only [zero_mul, zero_smul, NormedSpace.exp_zero, mul_one, one_mul, smul_add] using
    (hd X).fun_mul (hd Y)

theorem exp_sum_contract {R : Type} [NormedRing R] [NormedAlgebra ℝ R]
    [NormOneClass R] [CompleteSpace R] {ι : Type} (I : Finset ι) (F : ι → R)
    (hf : ∀ i ∈ I, ∀ u : ℝ, 0 ≤ u → ‖NormedSpace.exp (u • F i)‖ ≤ 1) :
    ∀ t : ℝ, 0 ≤ t → ‖NormedSpace.exp (t • ∑ i ∈ I, F i)‖ ≤ 1 := by
  classical
  induction I using Finset.induction_on with
  | empty => intro t _; simp
  | @insert i S hi ih =>
    intro t ht
    rw [Finset.sum_insert hi]
    apply le_of_tendsto (exp_product_tendsto (F i) (∑ j ∈ S, F j) t).norm
    filter_upwards with n
    have hp : 0 ≤ (n : ℝ)⁻¹ * t := by positivity
    refine (norm_pow_le _ _).trans ?_
    apply pow_le_one₀ (norm_nonneg _)
    refine (norm_mul_le _ _).trans ?_
    exact (mul_le_mul (hf i (Finset.mem_insert_self _ _) _ hp)
      (ih (fun j hj => hf j (Finset.mem_insert_of_mem hj)) _ hp)
      (norm_nonneg _) zero_le_one).trans_eq (one_mul _)

variable {E : Type} [CStarAlgebra E]

def AmbientUCPGenerator (L : E →L[ℂ] E) : Prop :=
  ∀ t : ℝ, 0 ≤ t → ambientExp L t 1 = 1 ∧ IsAmbientCP (ambientExp L t)

theorem AmbientUCPGenerator.one {L : E →L[ℂ] E} (h : AmbientUCPGenerator L) : L 1 = 0 := by
  have he := (ambientExp_deriv L 1 0).hasDerivWithinAt (s := Set.Ici 0)
  rw [ambientExp_zero, ContinuousLinearMap.id_apply] at he
  have h' : HasDerivWithinAt (fun _ : ℝ => (1 : E)) (L 1) (Set.Ici 0) 0 :=
    he.congr (fun t ht => (h t ht).1.symm) (h 0 le_rfl).1.symm
  exact (h'.derivWithin (uniqueDiffWithinAt_Ici 0)).symm.trans
    ((hasDerivAt_const (0 : ℝ) (1 : E)).hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Ici 0))

theorem ambient_subsum_contract {ι : Type} (I : Finset ι) (F : ι → E →L[ℂ] E)
    (hf : ∀ i ∈ I, AmbientUCPGenerator (F i)) {t : ℝ} (ht : 0 ≤ t) (A : E) :
    ‖ambientExp (∑ i ∈ I, F i) t A‖ ≤ ‖A‖ := by
  rcases subsingleton_or_nontrivial E with he | he
  · exact le_of_eq (congrArg norm (Subsingleton.elim _ _))
  have hb : ‖ambientExp (∑ i ∈ I, F i) t‖ ≤ 1 := exp_sum_contract I F
    (fun i hi u hu => ambientCP_opNorm_le _ (hf i hi u hu).2 (hf i hi u hu).1) t ht
  exact ((ambientExp (∑ i ∈ I, F i) t).le_of_opNorm_le hb A).trans_eq (one_mul _)

end StationaryStates.Common
