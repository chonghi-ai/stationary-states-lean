import StationaryStates.Common.UcpTwirlRegion
import StationaryStates.Common.RegionToAmbient

/-! Lemma A.1 in any compatible isometric realization of the local net,
including its completion. -/
noncomputable section
namespace StationaryStates.Common

open scoped Matrix.Norms.L2Operator

variable {d q : ℕ} {E : Type} [CStarAlgebra E]
    (ι : ∀ n : ℕ, LocalObs (latticeBox d n) q →⋆ₐ[ℂ] E)
    (hiso : ∀ n A, ‖ι n A‖ = ‖A‖)
    (hcomp : ∀ {m n : ℕ} (h : m ≤ n) (A : LocalObs (latticeBox d m) q),
      ι n (regionEmbed (latticeBox_mono h) q A) = ι m A)
    (hq : 1 ≤ q) {Λ Z₁ Z₂ : Finset (Fin d → ℤ)}

include hiso hcomp hq in
theorem ambient_twirl_bound (h₁ : Z₁ ⊆ Λ) (hd : Disjoint Z₂ Λ)
    {T : E} (hT : T ∈ Set.range (regionToAmbient ι Λ)) {δ : ℝ}
    (hc : ∀ A ∈ Set.range (regionToAmbient ι Z₁), ‖T*A - A*T‖ ≤ δ * ‖A‖)
    {B : E} (hB : B ∈ Set.range (regionToAmbient ι (Z₁ ∪ Z₂))) :
    ‖T*B-B*T‖ ≤ 2*δ*‖B‖ := by
  obtain ⟨S,rfl⟩ := hT
  obtain ⟨P,rfl⟩ := hB
  let Y := Λ ∪ (Z₁ ∪ Z₂)
  have h : Λ ⊆ Y := Finset.subset_union_left
  have g : Z₁ ∪ Z₂ ⊆ Y := Finset.subset_union_right
  have ha (A : LocalObs Z₁ q) : ‖S * regionEmbed h₁ q A - regionEmbed h₁ q A * S‖ ≤ δ*‖A‖ := by
    rw [← regionToAmbient_norm ι hiso hq Λ, map_sub, map_mul, map_mul, regionToAmbient_comp ι hcomp,
      ← regionToAmbient_norm ι hiso hq Z₁]
    exact hc _ ⟨A,rfl⟩
  have he := lemmaA1 hq h g h₁ hd S ha P
  rw [← regionToAmbient_norm ι hiso hq Y, map_sub, map_mul, map_mul,
    regionToAmbient_comp ι hcomp h, regionToAmbient_comp ι hcomp g] at he
  rw [regionToAmbient_norm ι hiso hq (Z₁ ∪ Z₂)]
  exact he

end StationaryStates.Common
