import StationaryStates.Common.QuasiBoundary

noncomputable section
namespace StationaryStates.Common
open scoped Matrix.Norms.L2Operator

theorem lattice_infDist_compl {d : ℕ} (hd : 1 ≤ d) {D : Finset (Fin d → ℤ)}
    {x : Fin d → ℤ} (hx : x ∈ D) :
    ∃ i : ℕ, 1 ≤ i ∧ Metric.infDist x (D : Set (Fin d → ℤ))ᶜ = (i : ℝ) ∧
      ∀ z ∉ D, (i : ℝ) ≤ dist z x := by
  classical
  letI : Nonempty (Fin d) := ⟨⟨0,hd⟩⟩
  obtain ⟨y,hy⟩ := D.exists_notMem
  have hp : ∃ n : ℕ, ∃ z ∉ D, dist z x ≤ (n : ℝ) := by
    obtain ⟨n,hn⟩ := exists_nat_ge (dist y x)
    exact ⟨n,y,hy,hn⟩
  let i := Nat.find hp
  obtain ⟨z,hz,hzx⟩ := Nat.find_spec hp
  have hpos : 1 ≤ i := by
    by_contra! h
    have hzero : i = 0 := by omega
    change dist z x ≤ (i : ℝ) at hzx
    rw [hzero,Nat.cast_zero,dist_le_zero] at hzx
    exact hz (hzx.symm ▸ hx)
  have hbound : ∀ w ∉ D, (i : ℝ) ≤ dist w x := by
    intro w hw
    by_contra! h
    apply Nat.find_min hp (show i - 1 < i by omega)
    refine ⟨w,hw,(mem_latticeBall (i-1) x w).mp ((mem_latticeBall_iff_coord _ _ _).mpr ?_)⟩
    intro a
    have ha := (dist_le_pi_dist w x a).trans_lt h
    rw [Int.dist_eq', ← Int.cast_natCast (R := ℝ) i, Int.cast_lt, abs_lt] at ha
    omega
  refine ⟨i,hpos,le_antisymm ?_ ?_,hbound⟩
  · have hl := Metric.infDist_le_dist_of_mem (x := x) (show z ∈ (D : Set (Fin d → ℤ))ᶜ from hz)
    rw [dist_comm] at hl
    exact hl.trans hzx
  · apply (Metric.le_infDist (show ((D : Set (Fin d → ℤ))ᶜ).Nonempty from ⟨z,hz⟩)).mpr
    intro w hw
    rw [dist_comm]
    exact hbound w hw

end StationaryStates.Common
end
