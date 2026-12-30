import StationaryStates.Common.UcpFar
import StationaryStates.Common.BalanceRadial

noncomputable section
namespace StationaryStates.Common
open scoped Matrix.Norms.L2Operator
open Filter Topology UniformSpace

variable {d i l N R : ℕ} {e : ℕ → ℝ}

theorem balance_inside_tail (hd : 1 ≤ d) (hi : i ≤ N) (hl : R ≤ l)
    (he : ∀ j, 0 ≤ e j)
    (hs : Summable (fun j : ℕ => if 0 < j then (j:ℝ)^(d-1) * e j else 0))
    (f : (Fin d → ℤ) → ℝ) {a : ℝ} (ha : 0 ≤ a)
    (h : ∀ k ≤ i, ∀ x ∈ latticeBox d k, f x ≤ e (i+l+1-k-R) * a) :
    ∑ x ∈ latticeBox d i, f x ≤ (∑' j, shellTailTerm d N (l-R) e j) * a := by
  let v := fun k : ℕ => i+l+1-k-R
  have ht := shellTailTerm_summable d N (l-R) e he hs
  have hmono : Set.InjOn v ↑(Finset.range (i+1)) := by
    intro k hk j hj heq
    simp only [Finset.mem_coe,Finset.mem_range] at hk hj
    unfold v at heq
    omega
  refine (balance_radial_sum hd f (fun k => e (v k) * a)
      (fun k _ => mul_nonneg (he _) ha) h).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_right
    (ht.sum_le_tsum ((Finset.range (i+1)).image v)
      (fun j _ => shellTailTerm_nonneg d N (l-R) e he j)) ha)
  rw [Finset.sum_image hmono,Finset.sum_mul]
  refine Finset.sum_le_sum fun k hk => ?_
  have hk' := Finset.mem_range.mp hk
  have hv : l-R < v k := by unfold v;omega
  have hw : 2*(k:ℝ)+1 ≤ 2*(N:ℝ)+2*(v k:ℝ)+1 := by
    have hr : (k:ℝ) ≤ N := by exact_mod_cast (by omega : k ≤ N)
    linarith [Nat.cast_nonneg (α:=ℝ) (v k)]
  rw [shellTailTerm,if_pos hv,← mul_assoc _ (e (v k))]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hw _) (by positivity)) (he _)) ha

theorem balance_inside_distance {k : ℕ} (hk : k ≤ i)
    {x : Fin d → ℤ} (hx : x ∈ latticeBox d k) :
    ∀ y ∉ latticeBox d (i+l), ((i+l+1-k : ℕ):ℝ) ≤ dist y x := by
  intro y hy
  apply farBall_outside
  intro h
  apply hy
  apply interior_ball_subset (i+l) (i+l+1-k-1) (by omega) _ h
  rw [show i+l-(i+l+1-k-1) = k by omega]
  exact hx

end StationaryStates.Common
