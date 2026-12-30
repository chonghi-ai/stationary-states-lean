import StationaryStates.Common.BalanceRoots
import StationaryStates.Common.OrbitSmallResponse
import StationaryStates.Common.BalanceFlux

noncomputable section
namespace StationaryStates.Common
open scoped Matrix.Norms.L2Operator
open Filter Topology UniformSpace

open Matrix
open scoped ComplexOrder MatrixOrder
variable {d q : ℕ} [NeZero q]
    (T : FiniteSystem d q) (β : ℝ)
    (Φ : (Z : Finset (Fin d → ℤ)) → LocalObs Z q)
    {D Y : Finset (Fin d → ℤ)} {x : Fin d → ℤ} {R j : ℕ}
    {μ : QuasiLocal d q →L[ℂ] ℂ} (hμ : QuasiState μ)
    (e : ℕ → ℝ) (c : ℝ)
    {i l n N : ℕ} {b cB cA : ℝ} (hc : 0 ≤ c) (hB : 0 ≤ cB) (hA : 0 ≤ cA)
    (hsize : EntropySize β Φ hμ c) (hsmall : FiniteRateBound T β Φ b)
    (hbal : BoxBalance T β Φ hμ e c R cB cA)

include hsize hsmall in
theorem boxEP_nonneg (hx : x ∈ latticeBox d n) : 0 ≤ boxEP T β Φ hμ n x :=
  (hsmall.2 _ x hx _ (hsize _ ⟨x,hx⟩).1).1

include hsize hsmall in
theorem boxJ_nonneg (hi : i ≤ n) : 0 ≤ boxJ T β Φ hμ i n :=
  Finset.sum_nonneg (fun _ hx => boxEP_nonneg T β Φ hμ c hsize hsmall (latticeBox_mono hi hx))

theorem boxJ_step (i l N : ℕ) :
    (∑ x ∈ balanceBoundary d i l, boxEP T β Φ hμ N x) =
      boxJ T β Φ hμ (i+2*l) N - boxJ T β Φ hμ i N :=
  Finset.sum_sdiff_eq_sub (latticeBox_mono (by omega : i ≤ i+2*l))

include hc hB hA hsize hsmall hbal in
theorem boxJ_recurrence (hN : i+3*l ≤ N) (hr : R ≤ l) :
    let η := balanceEta d R c e i l N
    let J := boxJ T β Φ hμ i (i+l)
    let a := boxJ T β Φ hμ (i+2*l) N - J + η
    let w := balanceWeight d i l
    0 ≤ a ∧ J ≤ 2*c*cB * Real.sqrt (w*a) + η ∧ J ≤ 2*c*cA*w + η := by
  intro η J a w
  obtain ⟨hf,hcap,hmono⟩ := hbal i l N hN hr
  have hpos : ∀ x ∈ balanceBoundary d i l, 0 ≤ boxEP T β Φ hμ N x := fun _ hx =>
    boxEP_nonneg T β Φ hμ c hsize hsmall (latticeBox_mono
      (by omega : i+2*l ≤ N) (Finset.mem_sdiff.mp hx).1)
  have hsum : ∑ x ∈ balanceBoundary d i l, boxEP T β Φ hμ N x ≤ a := by
    rw [boxJ_step]
    unfold a J η
    linarith
  exact ⟨(Finset.sum_nonneg hpos).trans hsum,
    hf.trans (add_le_add (balance_root_weight _ hpos hsum hc hB) le_rfl),
    hcap.trans (add_le_add (balance_cap_weight d i l hc hA) le_rfl)⟩

end StationaryStates.Common
