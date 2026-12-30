import StationaryStates.Common.LatticeBall
import StationaryStates.Common.DistanceSafe

/-! Each support is a full ball, indexed by a unique center in I. -/
namespace StationaryStates.Common

variable {d : ℕ}

theorem latticeBall_diameter (m : ℕ) (z x y : Fin d → ℤ)
    (hx : x ∈ latticeBall m z) (hy : y ∈ latticeBall m z) :
    dist x y ≤ 2 * (m : ℝ) := by
  rw [two_mul]
  refine (dist_triangle x z y).trans (add_le_add ((mem_latticeBall m z x).mp hx) ?_)
  rw [dist_comm]
  exact (mem_latticeBall m z y).mp hy

theorem card_latticeBall_double (m : ℕ) (y : Fin d → ℤ) :
    (latticeBall (2*m) y).card = (4*m+1)^d := by
  rw [card_latticeBall, show 2*(2*m)+1 = 4*m+1 by omega]

variable (I : Finset (Fin d → ℤ)) (m : ℕ)

def ballSupport (x : ↥I) : Finset (Fin d → ℤ) := latticeBall m x.val

theorem lattice_safe (R X : Finset (Fin d → ℤ)) (k : ℕ) (hk : 1 ≤ k)
    (hsep : ∀ x ∈ X, ∀ y ∈ R, 2 * (m : ℝ) * ((k-1 : ℕ) : ℝ) < dist x y) :
    Safe Finset.univ (ballSupport I m) R k X :=
  safe_of_diameter Finset.univ (ballSupport I m) (2 * (m : ℝ)) (by positivity)
    (fun i _ x hx y hy => latticeBall_diameter m i.val x y hx hy) R X k hk hsep

variable {X : Finset (Fin d → ℤ)} {y : Fin d → ℤ}

/-- Map each overlapping index to its actual center in the doubled ball. -/
theorem near_center_mem_double (hX : X ⊆ latticeBall m y)
    (x : ↥I) (hx : x ∈ nearIndices Finset.univ (ballSupport I m) X) :
    x.val ∈ latticeBall (2*m) y := by
  obtain ⟨z, hz, hzx⟩ := Finset.not_disjoint_iff.mp
    ((mem_nearIndices Finset.univ (ballSupport I m) X x).mp hx).2
  rw [mem_latticeBall, Nat.cast_mul, Nat.cast_ofNat, two_mul]
  refine (dist_triangle x.val z y).trans (add_le_add ?_ ((mem_latticeBall m y z).mp (hX hz)))
  rw [dist_comm]
  exact (mem_latticeBall m x.val z).mp hzx

theorem near_card_le_double (hX : X ⊆ latticeBall m y) :
    (nearIndices Finset.univ (ballSupport I m) X).card ≤ (4*m+1)^d := by
  rw [← card_latticeBall_double m y]
  exact Finset.card_le_card_of_injOn (fun x : ↥I => x.val)
    (fun x hx => near_center_mem_double I m hX x hx) Subtype.val_injective.injOn

theorem near_card_support (x : ↥I) :
    (nearIndices Finset.univ (ballSupport I m) (ballSupport I m x)).card ≤ (4*m+1)^d :=
  near_card_le_double I m (y := x.val) (Finset.Subset.refl _)

end StationaryStates.Common
