import StationaryStates.Common.UcpRestriction

/-! A v5 L849–851. Disjoint supports imply commutation on the full completion. -/
noncomputable section
namespace StationaryStates.Common

open scoped Matrix.Norms.L2Operator

variable {d q : ℕ} {E : Type} [CStarAlgebra E]
    (ι : ∀ n : ℕ, LocalObs (latticeBox d n) q →⋆ₐ[ℂ] E)
    (hiso : ∀ n A, ‖ι n A‖ = ‖A‖)
    (hcomp : ∀ {m n : ℕ} (h : m ≤ n) (A : LocalObs (latticeBox d m) q),
      ι n (regionEmbed (latticeBox_mono h) q A) = ι m A)
    (hdense : Dense (⋃ n, Set.range (ι n))) (hq : 1 ≤ q)
    {X Y : Finset (Fin d → ℤ)} {Q P : E →L[ℂ] E}

include hiso hcomp hdense hq in
theorem ambientSupported_commute (hq' : AmbientSupported ι X Q) (hp : AmbientSupported ι Y P)
    (h : Disjoint X Y) : Commute Q P := by
  show Q * P = P * Q
  apply denseBoxes_ext_above ι hcomp hdense (X ∪ Y)
  intro n hn A
  obtain ⟨hX,hY⟩ := Finset.union_subset_iff.mp hn
  obtain ⟨K,hK,eK⟩ := ambientSupported_restrict ι hiso hcomp hq hX hq'
  obtain ⟨J,hJ,eJ⟩ := ambientSupported_restrict ι hiso hcomp hq hY hp
  rw [ContinuousLinearMap.mul_apply, ContinuousLinearMap.mul_apply,
    ← regionToAmbient_box ι hcomp, eJ, eK, eK, eJ, supported_commute_apply hK hJ h]

end StationaryStates.Common
