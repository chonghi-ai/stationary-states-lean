import StationaryStates.Common.GKFlow

/-! Finite sums, including empty or filtered sums, use no geometric assumptions.
Here every single term has GK form, including the zero extension off its domain. -/
noncomputable section
namespace StationaryStates.Common

open scoped Matrix.Norms.L2Operator

variable {d q : ℕ} {T : FiniteSystem d q}

theorem system_subsum_ucp (hg : ∀ Y D x, GKForm (T Y D x))
    {ι : Type} (s : Finset ι) (Y : Finset (Fin d → ℤ))
    (D : ι → Finset (Fin d → ℤ)) (x : ι → Fin d → ℤ) {v : ℝ} (hv : 0 ≤ v) :
    let P := opExp v (∑ i ∈ s, T Y (D i) (x i))
    IsCP P ∧ P 1 = 1 ∧ ∀ A, ‖P A‖ ≤ ‖A‖ := by
  have h := gkForm_sum s (fun i => T Y (D i) (x i)) (fun i _ => hg Y (D i) (x i))
  exact ⟨gkForm_cp h hv, opExp_fixed v _ 1 h.1, gkForm_contract h hv⟩

theorem system_gk_contracts (hg : ∀ Y D x, GKForm (T Y D x)) (N m : ℕ)
    (Y S : Finset (Fin d → ℤ)) (t : ℝ) : ComparisonContracts T N m Y S t := by
  let I := latticeBox d (N-m)
  let W := latticeBox d N
  let M := fun x : ↥I => T Y (latticeBall m x.val) x.val
  have hf (X : Finset (Fin d → ℤ)) (v : ℝ) (hv : v ∈ Set.Icc 0 t) (P : LocalObs Y q) :
      ‖opExp v (farSum Finset.univ (ballSupport I m) M X) P‖ ≤ ‖P‖ :=
    (system_subsum_ucp hg (Finset.univ.filter fun i : ↥I => Disjoint X (ballSupport I m i))
      Y (fun i => latticeBall m i.val) Subtype.val hv.1).2.2 P
  refine ⟨fun v hv => ?_, fun v hv => ?_, fun v hv => ?_,
    fun x => hf (ballSupport I m x), fun y _ => hf (latticeBall m y),
    fun y _ => hf (latticeBall m y ∩ W)⟩
  · exact (system_subsum_ucp hg S Y (fun _ => Y) id hv.1).2.2
  · exact (system_subsum_ucp hg W Y (fun _ => W) id hv.1).2.2
  · exact (system_subsum_ucp hg (Finset.univ : Finset ↥I) Y
      (fun i => latticeBall m i.val) Subtype.val hv.1).2.2

end StationaryStates.Common
