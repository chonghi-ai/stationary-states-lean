import StationaryStates.Common.NestedCut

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
variable {e : ℕ → ℝ}

omit [NeZero q] in
theorem nestedEnergy_bound (hs : SystemSupport T) (h1 : SystemKillsOne T)
    (hl : SystemLocality T e) (hr : InteractionRange Φ R)
    (h : D ⊆ Y) (hx : x ∈ D) (hj : R+1 ≤ j)
    (hd : ∀ y ∈ Y \ D, (j : ℝ) ≤ dist y x) :
    ‖T Y D x (nestedEnergy Φ h)‖ ≤ e (j-R) * ‖nestedEnergy Φ h‖ := by
  let W := latticeBall (j-R-1) x ∩ D
  have hw : W ⊆ D := Finset.inter_subset_right
  have hxW : x ∈ W := Finset.mem_inter.mpr
    ⟨(mem_latticeBall _ _ _).mpr (by simp),hx⟩
  let L := (T Y D x - T Y W x).toContinuousLinearMap
  have he : ‖L‖ ≤ e (j-R) := by
    refine hl Y W D hw h x hxW _ (by omega) (fun z hz => farBall_outside ?_)
    obtain ⟨hzD,hzW⟩ := Finset.mem_sdiff.mp hz
    exact fun hball => hzW (Finset.mem_inter.mpr ⟨hball,hzD⟩)
  have hg := (L.le_opNorm (nestedEnergy Φ h)).trans
    (mul_le_mul_of_nonneg_right he (norm_nonneg _))
  change ‖T Y D x _ - T Y W x _‖ ≤ _ at hg
  rw [show T Y W x (nestedEnergy Φ h) = 0 from nestedEnergy_kill T Φ hs h1 hr h hx hj hd,
    sub_zero] at hg
  exact hg

omit [NeZero q] in
theorem nestedObservable_bound (h1 : SystemKillsOne T) (hl : SystemLocality T e)
    (h : D ⊆ Y) (hx : x ∈ D) (hj : 1 ≤ j)
    (hd : ∀ y ∈ Y \ D, (j : ℝ) ≤ dist y x) (X : LocalObs Y q) :
    letI : CStarAlgebra (LocalObs Y q) := {}
    ‖T Y Y x X - T Y D x X‖ ≤ e j * realOscillation X := by
  letI : CStarAlgebra (LocalObs Y q) := {}
  let L := (T Y Y x - T Y D x).toContinuousLinearMap
  have he : ‖L‖ ≤ e j := hl Y D Y h Finset.Subset.rfl x hx j hj hd
  have hk : L 1 = 0 := by
    change T Y Y x 1 - T Y D x 1 = 0
    rw [h1 Y Y Finset.Subset.rfl x (h hx),h1 Y D h x hx,sub_zero]
  exact (realOscillation_bound L hk X).trans
    (mul_le_mul_of_nonneg_right he (realOscillation_nonneg X))

end StationaryStates.Common
