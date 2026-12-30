import StationaryStates.Common.FiniteSystem

/-! The six finite-volume contraction hypotheses used in finite_outer_comparison. -/
noncomputable section
namespace StationaryStates.Common

open scoped Matrix.Norms.L2Operator

def ComparisonContracts {d q : ℕ} (T : FiniteSystem d q) (N m : ℕ)
    (Y S : Finset (Fin d → ℤ)) (t : ℝ) : Prop :=
  let I := latticeBox d (N-m)
  let W := latticeBox d N
  let Z := latticeBox d (N+m)
  let M := fun x : ↥I => T Y (latticeBall m x.val) x.val
  let U := ∑ x, M x
  let V_S := ∑ y ∈ S, T Y Y y
  let V_N := ∑ y ∈ W, T Y W y
  (∀ v ∈ Set.Icc 0 t, ∀ P, ‖opExp v V_S P‖ ≤ ‖P‖) ∧
  (∀ v ∈ Set.Icc 0 t, ∀ P, ‖opExp v V_N P‖ ≤ ‖P‖) ∧
  (∀ v ∈ Set.Icc 0 t, ∀ P, ‖opExp v U P‖ ≤ ‖P‖) ∧
  (∀ x, ∀ v ∈ Set.Icc 0 t, ∀ P,
    ‖opExp v (farSum Finset.univ (ballSupport I m) M (ballSupport I m x)) P‖ ≤ ‖P‖) ∧
  (∀ y ∈ Z \ I, ∀ v ∈ Set.Icc 0 t, ∀ P,
    ‖opExp v (farSum Finset.univ (ballSupport I m) M (latticeBall m y)) P‖ ≤ ‖P‖) ∧
  (∀ y ∈ W \ I, ∀ v ∈ Set.Icc 0 t, ∀ P,
    ‖opExp v (farSum Finset.univ (ballSupport I m) M (latticeBall m y ∩ W)) P‖ ≤ ‖P‖)

theorem comparisonContracts_mono {d q : ℕ} {T : FiniteSystem d q} {N m : ℕ}
    {Y S : Finset (Fin d → ℤ)} {s t : ℝ} (hs : s ≤ t)
    (h : ComparisonContracts T N m Y S t) : ComparisonContracts T N m Y S s := by
  have sub : Set.Icc 0 s ⊆ Set.Icc 0 t := fun _ hv => ⟨hv.1, hv.2.trans hs⟩
  obtain ⟨hG, hL, hU, hF, hFQ, hFR⟩ := h
  exact ⟨fun v hv => hG v (sub hv), fun v hv => hL v (sub hv),
    fun v hv => hU v (sub hv), fun x v hv => hF x v (sub hv),
    fun y hy v hv => hFQ y hy v (sub hv), fun y hy v hv => hFR y hy v (sub hv)⟩

end StationaryStates.Common
