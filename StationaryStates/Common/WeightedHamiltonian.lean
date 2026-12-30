import StationaryStates.Batch52

noncomputable section
namespace StationaryStates.Common
open scoped Matrix.Norms.L2Operator
open Filter Topology UniformSpace

variable {d q : ℕ} (Φ : (Z : Finset (Fin d → ℤ)) → LocalObs Z q)
    (D : Finset (Fin d → ℤ))

theorem boxHamiltonian_incidence (hq : 1 ≤ q) (h0 : Φ ∅ = 0) {S : ℝ}
    (hS : SiteStrength Φ S) :
    ‖boxHamiltonian D q Φ‖ ≤ (D.card : ℝ) * S := by
  calc
    _ ≤ ∑ Z ∈ D.powerset, ‖Φ Z‖ := by
      rw [boxHamiltonian, Finset.sum_subtype D.powerset
        (fun Z => (Iff.rfl : Z ∈ D.powerset ↔ Z ∈ D.powerset))]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum (fun Z _ => ?_))
      exact (regionEmbed_norm _ hq _).le
    _ ≤ ∑ Z ∈ D.powerset, ∑ x ∈ D, if x ∈ Z then ‖Φ Z‖ else 0 := by
      refine Finset.sum_le_sum (fun Z hZ => ?_)
      rcases Z.eq_empty_or_nonempty with rfl|⟨x,hx⟩
      · simp [h0]
      have hxD := Finset.mem_powerset.mp hZ hx
      exact (if_pos hx : (if x ∈ Z then ‖Φ Z‖ else 0) = _).ge.trans
        (Finset.single_le_sum (f := fun y => if y ∈ Z then ‖Φ Z‖ else 0) (fun y _ => by dsimp only; split <;> simp) hxD)
    _ ≤ ∑ _x ∈ D, S := by
      rw [Finset.sum_comm]
      exact Finset.sum_le_sum fun x _ => hS D x
    _ = _ := by rw [Finset.sum_const,nsmul_eq_mul]

theorem config_exp_bound (hq : 1 ≤ q) :
    (Fintype.card (Config D q) : ℝ)^3 ≤
      Real.exp ((3 * Real.log (q : ℝ)) * (D.card : ℝ)) := by
  have hqp : 0 < (q : ℝ) := by exact_mod_cast (show 0 < q by omega)
  simp only [Config,Fintype.card_fun,Fintype.card_fin,Fintype.card_coe,Nat.cast_pow]
  rw [show 3 * Real.log (q : ℝ) * D.card =
    ((3 : ℕ) : ℝ) * ((D.card : ℝ) * Real.log (q : ℝ)) by push_cast; ring,
    Real.exp_nat_mul,Real.exp_nat_mul,Real.exp_log hqp]

theorem boxKMS_volume (hq : 1 ≤ q) (h0 : Φ ∅ = 0) {S β : ℝ} (hS : SiteStrength Φ S)
    (hβ : 0 ≤ β) :
    (Fintype.card (Config D q) : ℝ)^3 * Real.exp (β * ‖boxHamiltonian D q Φ‖) ≤
      Real.exp ((3 * Real.log (q : ℝ) + β*S) * (D.card : ℝ)) := by
  rw [add_mul,Real.exp_add]
  refine mul_le_mul (config_exp_bound D hq) (Real.exp_le_exp.mpr ?_)
    (Real.exp_pos _).le (Real.exp_pos _).le
  rw [mul_assoc β S, mul_comm S]
  exact mul_le_mul_of_nonneg_left (boxHamiltonian_incidence Φ D hq h0 hS) hβ

end StationaryStates.Common
