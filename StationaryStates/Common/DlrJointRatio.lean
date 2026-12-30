import StationaryStates.Common.DlrJoint

/-! The local Gibbs ratio survives every exterior cylinder test. -/
noncomputable section
namespace StationaryStates.Common
open MeasureTheory Filter Topology
open scoped Matrix.Norms.L2Operator

variable {β J : ℝ} {μ : SpinMeasure} {X Y W : Finset (Fin 2 → ℤ)}

/-- Fixing the additional spins preserves the ratio before summation. -/
theorem dlrJoint_extension (hp : IsingDLR β J (measureLaw μ)) (h : DlrCover 1 X Y)
    {σ τ : Config Y 2} (hs : AgreeOff X σ τ) (g : Y ⊆ W) (v : Config (W \ Y) 2) :
    measureLaw μ W ((splitCfg g 2).symm (σ,v)) =
      Real.exp (-β * (isingEnergy J Y σ - isingEnergy J Y τ)) *
      measureLaw μ W ((splitCfg g 2).symm (τ,v)) := by
  have hv := dlrJoin_agree h.subset g hs v
  have hg := hp X W (fun x hx => (h x hx).trans g) _ _ hv
  have hr (a : Config Y 2) : restrictCfg g ((splitCfg g 2).symm (a,v)) = a :=
    congrArg Prod.fst ((splitCfg g 2).apply_symm_apply (a,v))
  rwa [dlrRemote_diff J h g hv,hr,hr] at hg

theorem dlrJoint_cylinder (hp : IsingDLR β J (measureLaw μ))
    {X Y : Finset (Fin 2 → ℤ)} (h : DlrCover 1 X Y)
    {σ τ : Config Y 2} (hs : AgreeOff X σ τ) (Z : Finset (Fin 2 → ℤ)) (a : Config Z 2) :
    dlrJoint μ X σ (spinCylinderSet Z a) =
      Real.exp (-β * (isingEnergy J Y σ - isingEnergy J Y τ)) *
      dlrJoint μ X τ (spinCylinderSet Z a) := by
  have g : Y ⊆ Y ∪ Z := Finset.subset_union_left
  have i : Z ⊆ Y ∪ Z := Finset.subset_union_right
  rw [dlrJoint_expand μ X g i σ a,dlrJoint_expand μ X g i τ a,Finset.mul_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [dlrMaskCfg_agree i (dlrJoin_agree h.subset g hs v),
    dlrJoint_extension hp h hs g v,mul_ite,mul_zero]

end StationaryStates.Common
