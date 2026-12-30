import StationaryStates.Common.UcpLayerStatement

/-! The Hamiltonian touching the layer is precisely the difference of
the two regional Hamiltonians. Count each of its terms at a removed site. -/
noncomputable section
namespace StationaryStates.Common
open Matrix
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder
variable {d q : ℕ} [NeZero q] (Φ : (Z : Finset (Fin d → ℤ)) → LocalObs Z q)
    {D Λ : Finset (Fin d → ℤ)} (h : D ⊆ Λ) {S : ℝ}

theorem layerEnergy_norm (hS : SiteStrength Φ S) :
    ‖nestedEnergy Φ h‖ ≤ ((Λ \ D).card : ℝ) * S := by
  let F := Λ.powerset \ D.powerset
  let f := fun (x : Fin d → ℤ) (Z : Finset (Fin d → ℤ)) => if x ∈ Z then ‖Φ Z‖ else 0
  have hn (x Z) : 0 ≤ f x Z := by unfold f; split <;> simp
  rw [nestedEnergy_sum]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ Z ∈ F, ∑ x ∈ Λ \ D, f x Z := by
      refine Finset.sum_le_sum fun Z hz => ?_
      obtain ⟨hzΛ,hzD⟩ := Finset.mem_sdiff.mp hz
      have hsub := Finset.mem_powerset.mp hzΛ
      obtain ⟨x,hx,hd⟩ := Finset.not_subset.mp (fun hh => hzD (Finset.mem_powerset.mpr hh))
      rw [ambientInteraction,dif_pos hsub,regionEmbed_norm _ (NeZero.pos q)]
      have he : f x Z = ‖Φ Z‖ := if_pos hx
      exact he.ge.trans (Finset.single_le_sum (f := fun x => f x Z)
        (fun x _ => hn x Z) (Finset.mem_sdiff.mpr ⟨hsub hx,hd⟩))
    _ ≤ ∑ _x ∈ Λ \ D, S := by
      rw [Finset.sum_comm]
      refine Finset.sum_le_sum fun x _ => ?_
      exact (Finset.sum_le_sum_of_subset_of_nonneg (s := F) (t := Λ.powerset) (f := f x)
        Finset.sdiff_subset (fun Z _ _ => hn x Z)).trans (hS Λ x)
    _ = _ := by rw [Finset.sum_const,nsmul_eq_mul]

theorem layerEnergy_shift (hΦ : ∀ Z, (Φ Z).IsHermitian)
    {b : ℝ} (hb : ‖nestedEnergy Φ h‖ ≤ b) :
    (b • (1 : LocalObs Λ q) - nestedEnergy Φ h).PosSemidef ∧
      ‖b • (1 : LocalObs Λ q) - nestedEnergy Φ h‖ ≤ 2*b := by
  letI : CStarAlgebra (LocalObs Λ q) := {}
  have hh : (nestedEnergy Φ h).IsHermitian :=
    (boxHamiltonian_hermitian Λ q Φ hΦ).sub
      (regionEmbed_hermitian h q _ (boxHamiltonian_hermitian D q Φ hΦ))
  have hm : nestedEnergy Φ h ≤ ‖nestedEnergy Φ h‖ • (1 : LocalObs Λ q) := by
    simpa only [Algebra.algebraMap_eq_smul_one] using
      (IsSelfAdjoint.le_algebraMap_norm_self (a := nestedEnergy Φ h) hh)
  refine ⟨Matrix.le_iff.mp (hm.trans (smul_le_smul_of_nonneg_right hb zero_le_one)),?_⟩
  refine (norm_sub_le _ _).trans ?_
  rw [norm_smul,norm_one,mul_one,Real.norm_eq_abs,abs_of_nonneg ((norm_nonneg _).trans hb)]
  linarith

end StationaryStates.Common
