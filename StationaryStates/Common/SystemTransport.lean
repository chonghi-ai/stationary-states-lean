import StationaryStates.Common.FiniteSystem

/-! Finite sums, their exponentials and preservation of the embedded subalgebra. -/
noncomputable section
namespace StationaryStates.Common

variable {d q : ℕ} {ι : Type} {W Y : Finset (Fin d → ℤ)}
variable (T : FiniteSystem d q) (hc : SystemCompatible T)
    (h : W ⊆ Y) (s : Finset ι) (D : ι → Finset (Fin d → ℤ)) (x : ι → Fin d → ℤ)
    (hd : ∀ i ∈ s, D i ⊆ W) (hx : ∀ i ∈ s, x i ∈ D i)

include hc hd hx

theorem system_sum_embed (A : LocalObs W q) :
    (∑ i ∈ s, T Y (D i) (x i)) (regionEmbed h q A) =
      regionEmbed h q ((∑ i ∈ s, T W (D i) (x i)) A) := by
  rw [LinearMap.sum_apply, LinearMap.sum_apply, map_sum]
  exact Finset.sum_congr rfl fun i hi => hc Y W (D i) h (hd i hi) (x i) (hx i hi) A

theorem system_flow_embed (t : ℝ) (A : LocalObs W q) :
    opExp t (∑ i ∈ s, T Y (D i) (x i)) (regionEmbed h q A) =
      regionEmbed h q (opExp t (∑ i ∈ s, T W (D i) (x i)) A) :=
  opExp_intertwine t _ _ (regionEmbed h q).toAlgHom.toLinearMap
    (system_sum_embed T hc h s D x hd hx) A

theorem system_flow_range (t : ℝ) (A : LocalObs Y q)
    (ha : ∃ B, A = regionEmbed h q B) :
    ∃ C, opExp t (∑ i ∈ s, T Y (D i) (x i)) A = regionEmbed h q C := by
  obtain ⟨B, rfl⟩ := ha
  exact ⟨_, system_flow_embed T hc h s D x hd hx t B⟩

end StationaryStates.Common
