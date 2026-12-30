import StationaryStates.Batch37

/-! A L944–948. Unconditional summation on the lattice before using stationarity. -/
noncomputable section
namespace StationaryStates.Common

def outerScalar (d n m : ℕ) (z : (Fin d → ℤ) → ℂ) (y : Fin d → ℤ) : ℂ :=
  if y ∈ latticeBox d (n+m) then 0 else z y

theorem outerScalar_norm (d n m : ℕ) (z : (Fin d → ℤ) → ℂ) (y : Fin d → ℤ) :
    ‖outerScalar d n m z y‖ = outerError d n m (fun x => ‖z x‖) y := by
  unfold outerScalar outerError
  split <;> simp

theorem scalar_exterior_split (d n : ℕ) (z : (Fin d → ℤ) → ℂ)
    (hs : Summable (outerError d n (logCutoff n) (fun y => ‖z y‖))) :
    Summable (fun y => ‖outerScalar d n (logCutoff n) z y‖) ∧
    Summable (fun y => ‖z y‖) ∧
    (∑' y, z y) = (∑ x : ↥(bulkInterior d n), z x.val) +
      (∑ y ∈ bulkBoundary d n, z y) + ∑' y, outerScalar d n (logCutoff n) z y := by
  let m := logCutoff n
  let W := latticeBox d (n+m)
  let b := fun y => if y ∈ W then z y else 0
  have hw : Summable (fun y => ‖outerScalar d n m z y‖) :=
    hs.congr fun y => (outerScalar_norm d n m z y).symm
  have hb : Summable (fun y => ‖b y‖) :=
    summable_of_ne_finset_zero (s := W) fun y hy => by simp [b, hy]
  have hz : Summable (fun y => ‖z y‖) := by
    refine (hb.add hw).congr fun y => ?_
    by_cases h : y ∈ latticeBox d (n+m) <;> simp [b, W, outerScalar, h]
  refine ⟨hw, hz, ?_⟩
  have hsub : bulkInterior d n ⊆ W :=
    origin_ball_mono ((Nat.sub_le n m).trans (Nat.le_add_right n m))
  have hsum : (∑' y, b y) = ∑ y ∈ W, z y := by
    rw [tsum_eq_sum (s := W) (f := b) (fun y hy => if_neg hy)]
    exact Finset.sum_congr rfl fun y hy => if_pos hy
  calc
    (∑' y, z y) = ∑' y, (b y + outerScalar d n m z y) := by
      refine tsum_congr fun y => ?_
      by_cases h : y ∈ latticeBox d (n+m) <;> simp [b, W, outerScalar, h]
    _ = (∑ y ∈ W, z y) + ∑' y, outerScalar d n m z y := by
      rw [hb.of_norm.tsum_add hw.of_norm, hsum]
    _ = _ := by
      rw [Finset.sum_coe_sort (bulkInterior d n) z, bulkBoundary,
        add_comm (∑ y ∈ bulkInterior d n, z y), Finset.sum_sdiff hsub]

end StationaryStates.Common
