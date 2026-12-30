import StationaryStates.Common.LatticeGeometry

/-! At distance 2m the midpoint belongs to both closed balls.
The same midpoint as the sole interaction center defeats the weak threshold at k = 2. -/
namespace StationaryStates.Common

theorem lattice_tangent (m : ℕ) :
    let o : Fin 1 → ℤ := 0
    let c : Fin 1 → ℤ := fun _ => (m : ℤ)
    let z : Fin 1 → ℤ := fun _ => 2 * (m : ℤ)
    dist o z = 2 * (m : ℝ) ∧ c ∈ latticeBall m o ∧ c ∈ latticeBall m z := by
  intro o c z
  have hc (a : Fin 1) : dist (o a) (z a) = 2 * (m : ℝ) := by
    simp only [o, z, Pi.zero_apply, Int.dist_eq, Int.cast_zero, Int.cast_mul,
      Int.cast_ofNat, Int.cast_natCast, zero_sub, abs_neg]
    exact abs_of_nonneg (by positivity)
  refine ⟨le_antisymm ((dist_pi_le_iff (by positivity)).mpr fun a => (hc a).le)
    ((hc 0).ge.trans (dist_le_pi_dist o z 0)), ?_, ?_⟩
  · rw [mem_latticeBall_iff_coord]
    intro a
    simp only [c, o, Pi.zero_apply]
    omega
  · rw [mem_latticeBall_iff_coord]
    intro a
    simp only [c, z]
    omega

theorem lattice_threshold_not_safe (m : ℕ) :
    let o : Fin 1 → ℤ := 0
    let c : Fin 1 → ℤ := fun _ => (m : ℤ)
    let z : Fin 1 → ℤ := fun _ => 2 * (m : ℤ)
    dist o z = 2 * (m : ℝ) ∧
      ¬ Safe Finset.univ (ballSupport {c} m) {z} 2 {o} := by
  intro o c z
  obtain ⟨he, hco, hcz⟩ := lattice_tangent m
  have flip (x y : Fin 1 → ℤ) (hx : x ∈ latticeBall m y) : y ∈ latticeBall m x := by
    rw [mem_latticeBall, dist_comm]
    exact (mem_latticeBall m y x).mp hx
  let i : ↥({c} : Finset (Fin 1 → ℤ)) := ⟨c, Finset.mem_singleton_self _⟩
  have hi : i ∈ nearIndices Finset.univ (ballSupport {c} m) {o} :=
    (mem_nearIndices _ _ _ _).mpr ⟨Finset.mem_univ _, Finset.not_disjoint_iff.mpr
      ⟨o, Finset.mem_singleton_self _, flip c o hco⟩⟩
  refine ⟨he, fun hsafe => ?_⟩
  have hd := ((safe_two_iff _ _ _ _).mp hsafe).2 i hi
  exact Finset.disjoint_left.mp hd (show z ∈ ballSupport {c} m i from flip c z hcz)
    (Finset.mem_singleton_self _)

end StationaryStates.Common
