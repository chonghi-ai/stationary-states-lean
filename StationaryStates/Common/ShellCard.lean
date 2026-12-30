import StationaryStates.Common.BoxShell

/-! Exact shell size and the two-faces-per-coordinate upper bound. -/
namespace StationaryStates.Common

theorem card_boxShell (d N j : ℕ) (hj : 1 ≤ j) :
    (boxShell d N j).card = (2*N+2*j+1)^d - (2*N+2*j-1)^d := by
  have hsub : latticeBox d (N+j-1) ⊆ latticeBox d (N+j) :=
    origin_ball_mono (Nat.sub_le _ _)
  rw [boxShell, Finset.card_sdiff_of_subset hsub, latticeBox, latticeBox,
    card_latticeBall, card_latticeBall, Nat.mul_add,
    show 2*(N+j-1)+1 = 2*N+2*j-1 by omega]

theorem card_boxShell_le (d N j : ℕ) (hd : 1 ≤ d) (hj : 1 ≤ j) :
    (boxShell d N j).card ≤ 2*d*(2*N+2*j+1)^(d-1) := by
  let a := 2*N+2*j-1
  have hstep (n : ℕ) : (a+2)^(n+1) ≤ 2*(n+1)*(a+2)^n + a^(n+1) := by
    induction n with
    | zero => simp; omega
    | succ n ih =>
      have hpow := Nat.pow_le_pow_left (Nat.le_add_right a 2) (n+1)
      calc
        (a+2)^(n+1+1) = (a+2)^(n+1) * (a+2) := pow_succ _ _
        _ ≤ (2*(n+1)*(a+2)^n + a^(n+1)) * (a+2) := Nat.mul_le_mul_right _ ih
        _ = 2*(n+1)*(a+2)^(n+1) + a^(n+1+1) + 2*a^(n+1) := by ring
        _ ≤ 2*(n+1)*(a+2)^(n+1) + a^(n+1+1) + 2*(a+2)^(n+1) :=
          Nat.add_le_add_left (Nat.mul_le_mul_left 2 hpow) _
        _ = _ := by ring
  rw [card_boxShell d N j hj, show 2*N+2*j+1 = a+2 by omega, Nat.sub_le_iff_le_add]
  simpa only [Nat.sub_add_cancel hd] using hstep (d-1)

end StationaryStates.Common
