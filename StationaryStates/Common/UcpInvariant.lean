import StationaryStates.Common.UcpExtension
import StationaryStates.Common.SiteLimitFinite

/-! If a map acts as a UCP map on every sufficiently large box, it is a
unital completely positive contraction on the entire quasi-local algebra. -/
noncomputable section
namespace StationaryStates.Common

open scoped Matrix.Norms.L2Operator

variable {d q : ℕ} {E : Type} [CStarAlgebra E]
    (ι : ∀ n : ℕ, LocalObs (latticeBox d n) q →⋆ₐ[ℂ] E)
    (hiso : ∀ n A, ‖ι n A‖ = ‖A‖)
    (hcomp : ∀ {m n : ℕ} (h : m ≤ n) (A : LocalObs (latticeBox d m) q),
      ι n (regionEmbed (latticeBox_mono h) q A) = ι m A)
    (hdense : Dense (⋃ n, Set.range (ι n)))
    (D : Finset (Fin d → ℤ)) (P : E →L[ℂ] E)
    (L : ∀ n : ℕ, LocalObs (latticeBox d n) q →ₗ[ℂ] LocalObs (latticeBox d n) q)
    (hap : ∀ (n : ℕ), D ⊆ latticeBox d n → ∀ A, P (ι n A) = ι n (L n A))
    (hL : ∀ (n : ℕ), D ⊆ latticeBox d n → IsCP (L n))
    (h1 : ∀ (n : ℕ), D ⊆ latticeBox d n → L n 1 = 1)

include hcomp hdense hap hL in
theorem boxAction_cp : IsAmbientCP P := by
  letI : PartialOrder E := CStarAlgebra.spectralOrder E
  letI : StarOrderedRing E := CStarAlgebra.spectralOrderedRing E
  intro r hr M hM
  refine ambient_cp_of_local ι hcomp hdense P (r := r) ?_ M hM
  intro m A hA
  obtain ⟨n,h,hD⟩ := siteCover_exists D m
  let j := regionEmbed (latticeBox_mono (d := d) h) q
  have he (i k : r) : P (ι m (A i k)) = ι n (L n (j (A i k))) := by
    rw [← hcomp h, hap n hD]
  simp only [he]
  exact cpBlock_positive_ambient (ι n) _ (hL n hD r _ (cpBlock_hom j A hA))

include hiso hcomp hdense hap hL h1 in
theorem boxAction_ucp : P 1 = 1 ∧ IsAmbientCP P ∧ ‖P‖ ≤ 1 := by
  refine ⟨?_, boxAction_cp ι hcomp hdense D P L hap hL, ?_⟩
  · obtain ⟨n,_,hD⟩ := siteCover_exists D 0
    rw [← map_one (ι n), hap n hD, h1 n hD]
  · refine denseBoxes_opNorm_above ι hiso hcomp hdense D P 1 zero_le_one ?_
    intro n hD A
    rw [hap n hD, hiso, one_mul]
    exact (hL n hD).norm_le (h1 n hD) A

end StationaryStates.Common
