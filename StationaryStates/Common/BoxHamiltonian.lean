import StationaryStates.Batch15

/-! Finite-volume Hamiltonian and one-site observables in the box algebra. -/
noncomputable section
namespace StationaryStates.Common

open Matrix

variable {Ω α : Type} [DecidableEq Ω]

/-- Embed each interaction indexed by a subset of the box, including the empty set. -/
def boxHamiltonian (Λ : Finset Ω) (q : ℕ) (Φ : (Y : Finset Ω) → LocalObs Y q) :
    LocalObs Λ q :=
  ∑ Y : ↥Λ.powerset, regionEmbed (Finset.mem_powerset.mp Y.property) q (Φ Y.val)

theorem boxHamiltonian_hermitian (Λ : Finset Ω) (q : ℕ)
    (Φ : (Y : Finset Ω) → LocalObs Y q) (hΦ : ∀ Y, (Φ Y).IsHermitian) :
    (boxHamiltonian Λ q Φ).IsHermitian := by
  unfold boxHamiltonian Matrix.IsHermitian
  rw [Matrix.conjTranspose_sum]
  refine Finset.sum_congr rfl fun Y _ => ?_
  rw [← Matrix.star_eq_conjTranspose, ← map_star, Matrix.star_eq_conjTranspose, (hΦ Y.val).eq]

theorem boxSite_hermitian {Λ : Finset Ω} {x : Ω} (hx : x ∈ Λ) (q : ℕ)
    (S : α → LocalObs {x} q) (hS : ∀ a, (S a).IsHermitian) (a : α) :
    (regionEmbed (Finset.singleton_subset_iff.mpr hx) q (S a)).IsHermitian := by
  unfold Matrix.IsHermitian
  rw [← Matrix.star_eq_conjTranspose, ← map_star, Matrix.star_eq_conjTranspose, (hS a).eq]

end StationaryStates.Common
