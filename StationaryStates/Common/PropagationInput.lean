import StationaryStates.Batch22

/-! Keep the same input in the outer box when the testing support changes. -/
noncomputable section
namespace StationaryStates.Common

open MeasureTheory
open scoped Matrix.Norms.L2Operator

variable {Ω ι : Type} [DecidableEq Ω] {X Y R : Finset Ω} {h : X ⊆ Y} {q : ℕ}

/-- A disjoint input factors through the complement without changing its value in Y. -/
theorem propagation_complement (hR : R ⊆ Y) (hd : Disjoint X R) (B : LocalObs R q) :
    ∃ g : R ⊆ Y \ X, regionEmbed (show Y \ X ⊆ Y from Finset.sdiff_subset) q
      (regionEmbed g q B) = regionEmbed hR q B := by
  have g : R ⊆ Y \ X := fun _ hi =>
    Finset.mem_sdiff.mpr ⟨hR hi, fun hx => Finset.disjoint_left.mp hd hx hi⟩
  exact ⟨g, regionEmbed_trans g Finset.sdiff_subset B⟩

variable (I : Finset ι) (D : ι → Finset Ω) (hD : ∀ i, D i ⊆ Y)
variable (T : ι → LocalObs Y q →ₗ[ℂ] LocalObs Y q)
variable {Q : LocalObs Y q →ₗ[ℂ] LocalObs Y q}
variable (hT : ∀ i ∈ I, BoxSupported (hD i) (T i)) (hQ : BoxSupported h Q) (h1 : Q 1 = 0)
include hD hT hQ h1

/-- Apply the Batch 22 inequality to the original embedded input. -/
theorem propagation_step (hR : R ⊆ Y) (hd : Disjoint X R) (s : ℝ) (hs : 0 ≤ s)
    (B : LocalObs R q) (hV : ∀ t ∈ Set.Icc 0 s, ∀ P, ‖opExp t (farSum I D T X) P‖ ≤ ‖P‖) :
    let A := regionEmbed hR q B
    let U := ∑ i ∈ I, T i
    ‖Q (opExp s U A)‖ ≤ ‖Q.toContinuousLinearMap‖ *
      ∑ i ∈ I with ¬ Disjoint X (D i), ∫ u in (0 : ℝ)..s, ‖T i (opExp u U A)‖ := by
  obtain ⟨g, he⟩ := propagation_complement hR hd B
  have he' := near_step_bound I D hD T hT hQ h1 s hs (regionEmbed g q B) hV
  dsimp only at he'
  rw [he] at he'
  exact he'

end StationaryStates.Common
