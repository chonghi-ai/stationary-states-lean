import StationaryStates.Common.ScalarExterior
import StationaryStates.Common.ThreeRegionNorm

/-! A L944–948. The signed identity and the norm estimate at one time. -/
noncomputable section
namespace StationaryStates.Common

open scoped Matrix.Norms.L2Operator

/-- Absolute summability precedes the scalar stationarity implication. -/
theorem bulk_stationary_point {ι : Type} [Fintype ι] [DecidableEq ι] (d n : ℕ)
    (L : ↥(bulkInterior d n) → Obs ι →ₗ[ℂ] Obs ι)
    (G : (Fin d → ℤ) → Obs ι →ₗ[ℂ] Obs ι) (P : Obs ι)
    (ν : Obs ι →L[ℂ] ℂ) (hν : ‖ν‖ ≤ 1) (z : (Fin d → ℤ) → ℂ)
    (hz : ∀ y ∈ bulkInterior d n ∪ bulkBoundary d n, z y = ν (G y P))
    (hs : Summable (outerError d n (logCutoff n) (fun y => ‖z y‖))) :
    let I := bulkInterior d n
    let J := bulkBoundary d n
    let w := outerScalar d n (logCutoff n) z
    Summable (fun y => ‖w y‖) ∧ Summable (fun y => ‖z y‖) ∧
    ((∑' y, z y) = 0 →
      ν ((∑ x, L x) P) =
        (∑ x : ↥I, ν ((L x - G x.val) P)) - (∑ y ∈ J, ν (G y P)) - (∑' y, w y) ∧
      ‖ν ((∑ x, L x) P)‖ ≤
        (∑ x : ↥I, ‖(L x - G x.val) P‖) + (∑ y ∈ J, ‖G y P‖) +
        (∑' y, outerError d n (logCutoff n) (fun a => ‖z a‖) y)) := by
  intro I J w
  obtain ⟨hw, hall, hsplit⟩ := scalar_exterior_split d n z hs
  refine ⟨hw, hall, ?_⟩
  have hi : (∑ x : ↥I, z x.val) = ∑ x : ↥I, ν (G x.val P) :=
    Finset.sum_congr rfl fun x _ => hz x.val (Finset.mem_union_left _ x.property)
  have hj : (∑ y ∈ J, z y) = ∑ y ∈ J, ν (G y P) :=
    Finset.sum_congr rfl fun y hy => hz y (Finset.mem_union_right _ hy)
  rw [hi, hj] at hsplit
  intro hstat
  have heq : ν ((∑ x, L x) P) =
      (∑ x : ↥I, ν ((L x - G x.val) P)) - (∑ y ∈ J, ν (G y P)) - (∑' y, w y) := by
    simp only [LinearMap.sum_apply, map_sum, LinearMap.sub_apply, map_sub,
      Finset.sum_sub_distrib]
    rw [← sub_add_eq_sub_sub, ← sub_add_eq_sub_sub, ← add_assoc, ← hsplit, hstat, sub_zero]
  refine ⟨heq, ?_⟩
  rw [heq]
  have hb := three_region_norm ν hν (fun x : ↥I => (L x - G x.val) P) J (fun y => G y P) w hw
  simpa only [w, outerScalar_norm] using hb

end StationaryStates.Common
