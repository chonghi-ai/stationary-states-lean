import StationaryStates.Common.UcpDense

/-! Complete positivity can be checked on local positive block matrices.
The proof approximates square factors before passing to the closed positive cone. -/
noncomputable section
namespace StationaryStates.Common

open Filter
open scoped Topology Matrix.Norms.L2Operator ComplexOrder MatrixOrder

variable {d q : ℕ} {E : Type} [CStarAlgebra E]

/-- Complete positivity in the canonical spectral order, for all finite index types. -/
def IsAmbientCP (F : E →L[ℂ] E) : Prop :=
  letI : PartialOrder E := CStarAlgebra.spectralOrder E
  letI : StarOrderedRing E := CStarAlgebra.spectralOrderedRing E
  ∀ (r : Type) [Fintype r] (M : CStarMatrix r r E), 0 ≤ M → 0 ≤ M.map F

/-- Bundle the assertion into mathlib's standard completely positive linear map. -/
def ambientCPMap (F : E →L[ℂ] E) (hF : IsAmbientCP F) :
    letI : PartialOrder E := CStarAlgebra.spectralOrder E
    letI : StarOrderedRing E := CStarAlgebra.spectralOrderedRing E
    CompletelyPositiveMap E E :=
  letI : PartialOrder E := CStarAlgebra.spectralOrder E
  letI : StarOrderedRing E := CStarAlgebra.spectralOrderedRing E
  { F.toLinearMap with
    map_cstarMatrix_nonneg' := fun k M hM => hF (Fin k) M hM }

theorem ambientCPMap_apply (F : E →L[ℂ] E) (hF : IsAmbientCP F) (A : E) :
    letI : PartialOrder E := CStarAlgebra.spectralOrder E
    letI : StarOrderedRing E := CStarAlgebra.spectralOrderedRing E
    ambientCPMap F hF A = F A := by
  rfl

variable (ι : ∀ n : ℕ, LocalObs (latticeBox d n) q →⋆ₐ[ℂ] E)
    (hcomp : ∀ {m n : ℕ} (h : m ≤ n) (A : LocalObs (latticeBox d m) q),
      ι n (regionEmbed (latticeBox_mono h) q A) = ι m A)
    (hdense : Dense (⋃ n, Set.range (ι n)))

theorem common_box_gram {r : Type} [Fintype r] (m : ℕ)
    (A : r → r → LocalObs (latticeBox d m) q) :
    let B := CStarMatrix.ofMatrix (Matrix.of fun i j => ι m (A i j))
    star B * B = CStarMatrix.ofMatrix (Matrix.of fun i j =>
      ι m (∑ k, star (A k i) * A k j)) := by
  intro B
  apply CStarMatrix.ext
  intro i j
  simp only [B, CStarMatrix.mul_apply, CStarMatrix.star_apply, CStarMatrix.ofMatrix_apply,
    Matrix.of_apply, map_sum, map_mul, map_star]

include hcomp hdense in
theorem ambient_cp_of_local [PartialOrder E] [StarOrderedRing E] (F : E →L[ℂ] E)
    {r : Type} [Fintype r]
    (h : ∀ (m : ℕ) (A : r → r → LocalObs (latticeBox d m) q), (cpBlock A).PosSemidef →
      0 ≤ CStarMatrix.ofMatrix (Matrix.of fun i j => F (ι m (A i j))))
    (M : CStarMatrix r r E) (hM : 0 ≤ M) : 0 ≤ M.map F := by
  obtain ⟨B,rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hM
  obtain ⟨m,A,hA⟩ := common_box_matrix_approx ι hcomp hdense B
  refine ge_of_tendsto' (cstar_map_tendsto (hA.star.mul hA) F) ?_
  intro n
  rw [common_box_gram ι (m n) (A n)]
  exact h (m n) (fun i j => ∑ k, star (A n k i) * A n k j)
    ((cpBlock_gram_iff _).mpr ⟨A n, fun i j => rfl⟩)

end StationaryStates.Common
