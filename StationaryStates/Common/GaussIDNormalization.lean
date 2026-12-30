import StationaryStates.Common.GaussIDBasis

/-! B Remark 8.5 and its rate conversion. The literature sampler with
GGW couplings rescaled by 1/q equals q⁻² times the unscaled one. -/
noncomputable section
namespace StationaryStates.Common
open MeasureTheory
open ProbabilityTheory Matrix
open scoped Matrix.Norms.Elementwise

section Scaling
variable {ι α : Type} [Fintype ι] [DecidableEq ι] [Fintype α]

theorem litPreGen_scale {b : ℝ} (hb : 0 < b) (H : Obs ι) (hH : H.IsHermitian)
    (E : ι → ℝ) (U : unitary (Obs ι))
    (hd : basisChange U H = diagonal (fun i => (E i : ℂ)))
    (S : α → Obs ι) (r : ℝ) (ρ : Obs ι) :
    litPreGen b H E U (fun a => (r : ℂ) • S a) ρ =
      ((r : ℂ) ^ 2) • litPreGen b H E U S ρ := by
  classical
  let O : α → α → ℝ := fun a i => if a = i then r else 0
  have hO (i j : α) : ∑ a, O a i * O a j = if i = j then r ^ 2 else 0 := by
    simp only [O, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    split <;> simp [sq]
  have h : litMix O S = fun a => (r : ℂ) • S a := by
    funext a
    simp [litMix, O, ite_smul]
  rw [← h, litPreGen_mix O (r ^ 2) hO hb H hH E U hd, Complex.ofReal_pow]

omit [DecidableEq ι] [Fintype α] in
theorem litGGW_trace [DecidableEq α] (q : ℕ) (hq : 0 < q)
    (S : α → Obs ι) (hS : ∀ i j, (S i * S j).trace = if i = j then (q : ℂ) else 0)
    (i j : α) :
    (((q : ℂ)⁻¹ • S i) * ((q : ℂ)⁻¹ • S j)).trace =
      if i = j then (q : ℂ)⁻¹ else 0 := by
  rw [smul_mul_assoc, mul_smul_comm, Matrix.trace_smul, Matrix.trace_smul,
    smul_eq_mul, smul_eq_mul, hS]
  split
  · rw [inv_mul_cancel₀ (by exact_mod_cast hq.ne'), mul_one]
  · rw [mul_zero, mul_zero]

end Scaling

variable {Ω : Type} [DecidableEq Ω] (Λ : Finset Ω) (q : ℕ)
    {α : ↥Λ → Type} [∀ x, Fintype (α x)]
    (F : (x : ↥Λ) → α x → LocalObs {x.val} q)
    (Φ : (Z : Finset Ω) → LocalObs Z q)
    (hΦ : ∀ Z, (Φ Z).IsHermitian)

def litGGWInputs : Sigma α → LocalObs Λ q :=
  litInputs Λ q (fun x a => (q : ℂ)⁻¹ • F x a)

omit [∀ x, Fintype (α x)] in
theorem litGGWInputs_eq :
    litGGWInputs Λ q F = fun i => (q : ℂ)⁻¹ • litInputs Λ q F i := by
  funext i
  rw [litGGWInputs, litInputs, litInputs, siteInputs, siteInputs, map_smul]

include hΦ in
theorem litGGW_identification (hq : 0 < q) :
    let H := boxHamiltonian Λ q Φ
    let hH := boxHamiltonian_hermitian Λ q Φ hΦ
    ∀ ρ, lindbladPreSum (Finset.Subset.refl Λ) q litBeta litKappa litKappa_pos H hH F ρ =
      ((q : ℂ) ^ 2 / (litRate : ℂ)) •
        litPreGen (Real.sqrt 8) H hH.eigenvalues hH.eigenvectorUnitary (litGGWInputs Λ q F) ρ := by
  intro H hH ρ
  have hb : 0 < Real.sqrt 8 := by positivity
  have hl : (litRate : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr litRate_pos.ne'
  have hq' : (q : ℂ) ≠ 0 := by exact_mod_cast hq.ne'
  rw [litGGWInputs_eq, ← Complex.ofReal_natCast, ← Complex.ofReal_inv,
    litPreGen_scale hb H hH _ _ (box_diagonal H hH), Complex.ofReal_inv,
    Complex.ofReal_natCast]
  unfold litInputs
  rw [litPreGen_sum, lindbladPreSum, LinearMap.sum_apply, Finset.smul_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [litPreGen_sqrt_eight hb H hH _ _ (box_diagonal H hH) _ rfl, smul_smul, smul_smul,
    show (q : ℂ) ^ 2 / litRate * ((q : ℂ)⁻¹) ^ 2 * litRate = 1 by field_simp,
    one_smul]

end StationaryStates.Common
