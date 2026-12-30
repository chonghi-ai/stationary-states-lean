import StationaryStates.Common.SamplerBudget

/-! The single-site square sum is unchanged as the two inclusions are made.
Only observables, never maps, are transported by the isometry. -/
noncomputable section
namespace StationaryStates.Common

open scoped Matrix.Norms.L2Operator

theorem embedded_site_square {Ω α : Type} [DecidableEq Ω] [Fintype α]
    {D Y : Finset Ω} {x : Ω} (h : D ⊆ Y) (hx : x ∈ D)
    {q : ℕ} (hq : 1 ≤ q) (F : α → LocalObs {x} q) :
    ∑ a, ‖regionEmbed h q (regionEmbed (Finset.singleton_subset_iff.mpr hx) q (F a))‖ ^ 2 =
      ∑ a, ‖F a‖ ^ 2 := by
  apply Finset.sum_congr rfl
  intro a _
  rw [regionEmbed_norm h hq, regionEmbed_norm _ hq]

end StationaryStates.Common
