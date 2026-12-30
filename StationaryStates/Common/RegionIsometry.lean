import StationaryStates.Batch39

/-! Isometry of finite-region inclusions for the matrix operator norm. -/
noncomputable section
namespace StationaryStates.Common

open scoped Matrix.Norms.L2Operator

variable {Ω : Type} [DecidableEq Ω] {X Y : Finset Ω} {q : ℕ}

theorem regionEmbed_norm (h : X ⊆ Y) (hq : 1 ≤ q) (A : LocalObs X q) :
    ‖regionEmbed h q A‖ = ‖A‖ := by
  letI : NeZero q := ⟨by omega⟩
  letI : CStarAlgebra (LocalObs X q) := {}
  letI : CStarAlgebra (LocalObs Y q) := {}
  let φ := regionEmbed h q
  letI : IsClosed (φ.range : Set (LocalObs Y q)) :=
    φ.toAlgHom.toLinearMap.range.closed_of_finiteDimensional
  exact StarAlgEquiv.norm_map (StarAlgEquiv.ofInjective φ (regionEmbed_injective h q)) A

theorem regionEmbed_dist (h : X ⊆ Y) (hq : 1 ≤ q) (A B : LocalObs X q) :
    dist (regionEmbed h q A) (regionEmbed h q B) = dist A B := by
  rw [dist_eq_norm, dist_eq_norm, ← map_sub, regionEmbed_norm h hq]

end StationaryStates.Common
