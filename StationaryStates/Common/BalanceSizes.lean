import StationaryStates.Common.BalanceScales

noncomputable section
namespace StationaryStates.Common
open scoped Matrix.Norms.L2Operator
open Filter Topology UniformSpace

theorem balanceBoundary_card (d i l : ℕ) :
    (balanceBoundary d i l).card = (2*i+4*l+1)^d - (2*i+1)^d := by
  have h : latticeBox d i ⊆ latticeBox d (i+2*l) := origin_ball_mono (by omega)
  rw [balanceBoundary,Finset.card_sdiff_of_subset h,latticeBox,latticeBox,
    card_latticeBall,card_latticeBall, show 2*(i+2*l) = 2*i+4*l by omega]

theorem balanceBoundary_le (d i l : ℕ) (hd : 1 ≤ d) :
    (balanceBoundary d i l).card ≤ 4*l*d*(2*i+4*l+1)^(d-1) := by
  let a := 2*i+1
  let b := 4*l
  have hstep (n : ℕ) : (a+b)^(n+1) ≤ b*(n+1)*(a+b)^n + a^(n+1) := by
    induction n with
    | zero => simp; omega
    | succ n ih =>
      have hp := Nat.pow_le_pow_left (Nat.le_add_right a b) (n+1)
      calc
        (a+b)^(n+1+1) = (a+b)^(n+1) * (a+b) := pow_succ _ _
        _ ≤ (b*(n+1)*(a+b)^n + a^(n+1))*(a+b) := Nat.mul_le_mul_right _ ih
        _ = b*(n+1)*(a+b)^(n+1) + a^(n+1+1) + b*a^(n+1) := by ring
        _ ≤ b*(n+1)*(a+b)^(n+1) + a^(n+1+1) + b*(a+b)^(n+1) :=
          Nat.add_le_add_left (Nat.mul_le_mul_left b hp) _
        _ = _ := by ring
  have h := hstep (d-1)
  rw [Nat.sub_add_cancel hd] at h
  rw [balanceBoundary_card,show 2*i+4*l+1=a+b by unfold a b;omega]
  exact Nat.sub_le_iff_le_add.mpr h

theorem balanceWeight_pos (d i l : ℕ) (hd : 1 ≤ d) (hl : 1 ≤ l) :
    0 < balanceWeight d i l := by
  have h : 0 < (balanceBoundary d i l).card := by
    rw [balanceBoundary_card]
    exact Nat.sub_pos_of_lt (Nat.pow_lt_pow_left (by omega) (by omega))
  unfold balanceWeight
  positivity

theorem balanceEta_zero (d R : ℕ) (c : ℝ) (e : ℕ → ℝ) (i l N : ℕ)
    (hl : 2*R ≤ l) (he : ∀ j, R < j → e j = 0) :
    balanceEta d R c e i l N = 0 := by
  have hg (j : ℕ) : shellTailTerm d N (l-R) e j = 0 := by
    unfold shellTailTerm
    split
    · rw [he j (by omega),mul_zero]
    · rfl
  simp [balanceEta,hg,he (l+1) (by omega)]

end StationaryStates.Common
