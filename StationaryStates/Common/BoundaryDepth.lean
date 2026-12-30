import StationaryStates.Common.BoundaryBalls

/-! Radius arithmetic, including the non-divisible case in B. -/
namespace StationaryStates.Common

def latticeBox (d N : ℕ) : Finset (Fin d → ℤ) := latticeBall N 0

theorem boundary_radii (N m r k : ℕ) (hk : 1 ≤ k) (hsize : r + 2*m*k ≤ N) :
    m ≤ N ∧ r ≤ N := by
  have hm := Nat.mul_le_mul_left (2*m) hk
  omega

theorem full_depth_size (n m k : ℕ) (hn : 2*m*k ≤ n) :
    n - 2*m*k + 2*m*k = n :=
  Nat.sub_add_cancel hn

/-- Both inequalities that characterize the floor are retained. -/
theorem cut_depth_bounds (N m r : ℕ) (hm : 1 ≤ m) (hN : r + 2*m ≤ N) :
    let k := (N-r)/(2*m)
    1 ≤ k ∧ r + 2*m*k ≤ N ∧ N < r + 2*m*(k+1) := by
  intro k
  have hp : 0 < 2*m := by omega
  have hlt : N-r < 2*m*(k+1) := Nat.lt_mul_div_succ (N-r) hp
  have hle : 2*m*k ≤ N-r := Nat.mul_div_le (N-r) (2*m)
  exact ⟨Nat.div_pos (by omega) hp, by omega, by omega⟩

variable {d : ℕ} {Y : Finset (Fin d → ℤ)}

theorem boundary_inner (N m : ℕ) (hm : m ≤ N) (hY : latticeBox d N ⊆ Y)
    (x : ↥(latticeBox d (N-m))) :
    ballSupport (latticeBox d (N-m)) m x ⊆ Y :=
  Finset.Subset.trans (interior_ball_subset N m hm (x := x.val) x.property) hY

theorem boundary_input (N r : ℕ) (hr : r ≤ N) (hY : latticeBox d N ⊆ Y) :
    latticeBox d r ⊆ Y :=
  Finset.Subset.trans (origin_ball_mono hr) hY

end StationaryStates.Common
