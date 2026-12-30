import StationaryStates.Common.BalanceBoundary

noncomputable section
namespace StationaryStates.Common
open scoped Matrix.Norms.L2Operator
open Filter Topology UniformSpace

variable {d i l : ℕ} {c cB cA a : ℝ}

theorem balance_root_sum {ι : Type} (s : Finset ι) (f : ι → ℝ)
    (hf : ∀ x ∈ s, 0 ≤ f x) (ha : ∑ x ∈ s, f x ≤ a) :
    ∑ x ∈ s, Real.sqrt (f x) ≤ Real.sqrt ((s.card:ℝ)*a) := by
  apply (Real.le_sqrt (Finset.sum_nonneg fun _ _ => Real.sqrt_nonneg _)
    (mul_nonneg (by positivity) ((Finset.sum_nonneg hf).trans ha))).mpr
  have h := Finset.sum_mul_sq_le_sq_mul_sq s (fun _ => (1:ℝ)) (fun x => Real.sqrt (f x))
  simp only [one_mul,one_pow,Finset.sum_const,nsmul_eq_mul,mul_one] at h
  exact h.trans (mul_le_mul_of_nonneg_left (le_trans (le_of_eq (Finset.sum_congr rfl
    (fun x hx => Real.sq_sqrt (hf x hx)))) ha) (by positivity))

theorem balance_root_weight (f : (Fin d → ℤ) → ℝ)
    (hf : ∀ x ∈ balanceBoundary d i l, 0 ≤ f x)
    (ha : ∑ x ∈ balanceBoundary d i l, f x ≤ a) (hc : 0 ≤ c) (hb : 0 ≤ cB) :
    cB * layerM d l c * (∑ x ∈ balanceBoundary d i l, Real.sqrt (f x)) ≤
      2*c*cB * Real.sqrt (balanceWeight d i l * a) := by
  unfold layerM balanceWeight
  refine (mul_le_mul_of_nonneg_left (balance_root_sum _ f hf ha) (by positivity)).trans_eq ?_
  rw [mul_comm 2 d,pow_mul,
    show ((balanceBoundary d i l).card:ℝ) * ((2 * (l:ℝ) + 1)^d)^2 * a =
      ((2 * (l:ℝ) + 1)^d)^2 * ((balanceBoundary d i l).card * a) by ring,
    Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq (by positivity)]
  ring

theorem balance_cap_weight (d i l : ℕ) (hc : 0 ≤ c) (ha : 0 ≤ cA) :
    cA * layerM d l c * (balanceBoundary d i l).card ≤ 2*c*cA * balanceWeight d i l := by
  unfold layerM balanceWeight
  have h : (2*(l:ℝ)+1)^d ≤ (2*(l:ℝ)+1)^(2*d) :=
    pow_le_pow_right₀ (by linarith [Nat.cast_nonneg (α:=ℝ) l]) (by omega)
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ 2*c)) ha)
    (by positivity)).trans_eq ?_
  ring

end StationaryStates.Common
