import StationaryStates.Common.UcpLimit
import StationaryStates.Common.OrbitExtension

/-! Complete positivity and preservation of the unit for the actual infinite flow. -/
noncomputable section
namespace StationaryStates.Common

open scoped Matrix.Norms.L2Operator

variable {d q : ℕ} {E : Type} [CStarAlgebra E]
    (ι : ∀ n : ℕ, LocalObs (latticeBox d n) q →⋆ₐ[ℂ] E)
    (hiso : ∀ n A, ‖ι n A‖ = ‖A‖)
    (hcomp : ∀ {m n : ℕ} (h : m ≤ n) (A : LocalObs (latticeBox d m) q),
      ι n (regionEmbed (latticeBox_mono h) q A) = ι m A)
    {T : FiniteSystem d q} (hc : OrbitCauchy T)
    (hg : ∀ Y D x, GKForm (T Y D x)) (hq : 1 ≤ q)
    (hdense : Dense (⋃ n, Set.range (ι n)))

include hdense

theorem infiniteFlow_cp {t : ℝ} (ht : 0 ≤ t) :
    IsAmbientCP (infiniteFlow ι hiso hcomp hc hg hq t) :=
  interior_limit_cp ι hcomp hdense hg ht _
    (fun _ A => infiniteFlow_tendsto ι hiso hcomp hc hg hq hdense A ht)

theorem infiniteFlow_ucp {t : ℝ} (ht : 0 ≤ t) :
    let P := infiniteFlow ι hiso hcomp hc hg hq t
    P 1 = 1 ∧ IsAmbientCP P ∧ ‖P‖ ≤ 1 :=
  ⟨infiniteFlow_one ι hiso hcomp hc hg hq hdense ht,
    infiniteFlow_cp ι hiso hcomp hc hg hq hdense ht,
    infiniteFlow_opNorm ι hiso hcomp hc hg hq hdense t⟩

theorem infiniteFlow_bundled {t : ℝ} (ht : 0 ≤ t) :
    letI : PartialOrder E := CStarAlgebra.spectralOrder E
    letI : StarOrderedRing E := CStarAlgebra.spectralOrderedRing E
    ∃ P : CompletelyPositiveMap E E, P 1 = 1 ∧
      ∀ A, P A = infiniteFlow ι hiso hcomp hc hg hq t A := by
  letI : PartialOrder E := CStarAlgebra.spectralOrder E
  letI : StarOrderedRing E := CStarAlgebra.spectralOrderedRing E
  exact ⟨ambientCPMap _ (infiniteFlow_cp ι hiso hcomp hc hg hq hdense ht),
    infiniteFlow_one ι hiso hcomp hc hg hq hdense ht, fun _ => rfl⟩

end StationaryStates.Common
