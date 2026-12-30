import StationaryStates.Common.DirichletDrift

/-! A Lemma 5.1. Expand both commutators under the trace before integrating.
The three matrix-valued integrals are transported by bounded linear maps. -/
noncomputable section
namespace StationaryStates.Common
open Matrix MeasureTheory
open scoped Matrix.Norms.Elementwise ComplexOrder MatrixOrder

variable {ι : Type} [Fintype ι] [DecidableEq ι]

variable (β κ : ℝ) (hκ : 0 < κ) (H : Obs ι) (hH : H.IsHermitian)

omit [DecidableEq ι] in
theorem dirichlet_trace_split (G V A B : Obs ι) (hv : V.IsHermitian) :
    ((V*A - A*V)ᴴ * (G * (V*B - B*V) * G)).trace =
      (Aᴴ * (V*G*V*B*G + G*B*(V*G*V) - V*(G*B)*V*G - G*(V*(B*G)*V))).trace := by
  simp only [Matrix.conjTranspose_sub, Matrix.conjTranspose_mul, hv.eq, sub_mul, mul_sub, mul_add,
    Matrix.trace_sub, Matrix.trace_add, Matrix.mul_assoc]
  rw [Matrix.trace_mul_comm V _, Matrix.trace_mul_comm V _]
  simp only [Matrix.mul_assoc]
  abel

theorem dirichlet_trace_integral (A B G : Obs ι) (f g k : ℝ → Obs ι)
    (hf : Integrable f volume) (hg : Integrable g volume) (hk : Integrable k volume) :
    let t := fun u => (Aᴴ * (f u * B * G + G * B * f u - g u * G - G * k u)).trace
    Integrable t volume ∧ (∫ u, t u) =
      (Aᴴ * ((∫ u, f u) * B * G + G * B * (∫ u, f u) -
        (∫ u, g u) * G - G * (∫ u, k u))).trace := by
  let T := (Matrix.traceLinearMap ι ℂ ℂ).comp (LinearMap.mulLeft ℂ Aᴴ)
  let L := (T.comp (LinearMap.mulLeft ℂ (G * B))).toContinuousLinearMap
  let R := (T.comp ((LinearMap.mulRight ℂ G).comp (LinearMap.mulRight ℂ B))).toContinuousLinearMap
  let U := (T.comp (LinearMap.mulRight ℂ G)).toContinuousLinearMap
  let V := (T.comp (LinearMap.mulLeft ℂ G)).toContinuousLinearMap
  have h (X Y Z : Obs ι) :
      (Aᴴ * (X * B * G + G * B * X - Y * G - G * Z)).trace =
        R X + L X - U Y - V Z := by
    rw [mul_sub, mul_sub, mul_add, Matrix.trace_sub, Matrix.trace_sub, Matrix.trace_add]
    rfl
  dsimp only
  simp_rw [h]
  have hr := R.integrable_comp hf
  have hl := L.integrable_comp hf
  have hu := U.integrable_comp hg
  have hv := V.integrable_comp hk
  have ha : Integrable (fun u => R (f u) + L (f u)) volume := hr.add hl
  have hb : Integrable (fun u => R (f u) + L (f u) - U (g u)) volume := ha.sub hu
  refine ⟨hb.sub hv, ?_⟩
  rw [integral_sub hb hv, integral_sub ha hu, integral_add hr hl,
    R.integral_comp_comm hf, L.integral_comp_comm hf, U.integral_comp_comm hg,
    V.integral_comp_comm hk]

include hκ hH in
theorem dirichlet_trace_average (φ : ℝ → ℂ) (hφ : Integrable φ volume)
    (S : Obs ι) (hs : S.IsHermitian) (γ : Density ι) (A B : Obs ι) :
    let G := CFC.sqrt γ.mat
    let V := fun u => boxJump 0 κ u H S
    let t := fun u => φ u * kmsForm γ (V u * A - A * V u) (V u * B - B * V u)
    Integrable t volume ∧ (∫ u, t u) =
      (Aᴴ * (dirichletAverage φ 0 κ H S G * B * G + G * B * dirichletAverage φ 0 κ H S G -
        dirichletAverage φ 0 κ H S (G*B) * G - G * dirichletAverage φ 0 κ H S (B*G))).trace := by
  intro G V t
  let f := dirichletSlice φ 0 κ H S
  have hi (X : Obs ι) := (dirichlet_average_expansion 0 κ hκ H hH φ hφ S X).1
  have ht : t = fun u => (Aᴴ * (f G u * B * G + G * B * f G u -
      f (G*B) u * G - G * f (B*G) u)).trace := by
    funext u
    unfold t kmsForm
    rw [dirichlet_trace_split G _ _ _ (boxJump_zero_hermitian κ hκ H hH u S hs)]
    simp only [f, dirichletSlice, neg_zero, smul_mul_assoc, mul_smul_comm, ← smul_add, ← smul_sub,
      Matrix.trace_smul, smul_eq_mul]
  rw [ht]
  exact dirichlet_trace_integral A B G _ _ _ (hi G) (hi (G*B)) (hi (B*G))

end StationaryStates.Common
