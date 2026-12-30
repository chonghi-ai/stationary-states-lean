import StationaryStates.Common.DlrBorelRatio

noncomputable section
namespace StationaryStates.Common
open MeasureTheory Filter Topology
open scoped Matrix.Norms.L2Operator

variable {X Y W Z : Finset (Fin 2 → ℤ)} {β J : ℝ} {μ : SpinMeasure}

def dlrJoin (h : X ⊆ Y) (a : Config X 2) (b : Config (Y \ X) 2) : Config Y 2 :=
  (splitCfg h 2).symm (a,b)

theorem dlrJoin_out (h : X ⊆ Y) (a : Config X 2) (b : Config (Y \ X) 2) :
    restrictCfg Finset.sdiff_subset (dlrJoin h a b) = b :=
  congrArg Prod.snd ((splitCfg h 2).apply_symm_apply (a,b))

theorem dlrJoin_eq (h : X ⊆ Y) (σ : Config Y 2) :
    dlrJoin h (restrictCfg h σ) (restrictCfg Finset.sdiff_subset σ) = σ :=
  (splitCfg h 2).symm_apply_apply σ

theorem dlrJoin_off (h : X ⊆ Y) (a c : Config X 2) (b : Config (Y \ X) 2) :
    AgreeOff X (dlrJoin h a b) (dlrJoin h c b) := by
  intro i hi
  simp only [dlrJoin,splitCfg,Equiv.coe_fn_symm_mk,dif_neg hi]

theorem dlrJoint_sum (μ : SpinMeasure) (h : X ⊆ Y) (b : Config (Y \ X) 2)
    {E : Set IsingOmega} (he : MeasurableSet E) :
    ∑ a, dlrJoint μ X (dlrJoin h a b) E = dlrJoint μ X b E := by
  let F := fun a => dlrMask X ⁻¹' E ∩ spinCylinderSet Y (dlrJoin h a b)
  have hm (a) : MeasurableSet (F a) :=
    ((dlrMask_measurable X) he).inter (spinCylinder_measurable _ _)
  have hd : Pairwise (Function.onFun Disjoint F) := by
    intro a c hn
    apply Set.disjoint_left.mpr
    rintro η ⟨_,ha⟩ ⟨_,hc⟩
    change isingAssign Y η = dlrJoin h a b at ha
    change isingAssign Y η = dlrJoin h c b at hc
    exact hn (congrArg Prod.fst ((splitCfg h 2).symm.injective (ha.symm.trans hc)))
  have hU : (⋃ a, F a) = dlrMask X ⁻¹' E ∩ spinCylinderSet (Y \ X) b := by
    ext η
    simp only [F,Set.mem_iUnion,Set.mem_inter_iff,spinCylinderSet,Set.mem_setOf_eq]
    constructor
    · rintro ⟨a,hη,ha⟩
      refine ⟨hη,?_⟩
      change restrictCfg Finset.sdiff_subset (isingAssign Y η) = b
      rw [ha,dlrJoin_out]
    · rintro ⟨hη,ha⟩
      exact ⟨restrictCfg h (isingAssign Y η),hη,by rw [← ha]; exact (dlrJoin_eq h _).symm⟩
  have hm' := measureReal_iUnion_fintype (μ := (μ : Measure IsingOmega)) hd hm
  rw [hU] at hm'
  exact hm'.symm

def dlrWeight (β J : ℝ) (σ : Config Y 2) := Real.exp (-β * isingEnergy J Y σ)

theorem dlrWeight_pos (β J : ℝ) (σ : Config Y 2) : 0 < dlrWeight β J σ := Real.exp_pos _

theorem dlrWeight_change (β J : ℝ) (σ τ : Config Y 2) :
    dlrWeight β J σ = Real.exp (-β * (isingEnergy J Y σ - isingEnergy J Y τ)) * dlrWeight β J τ := by
  rw [dlrWeight,dlrWeight,← Real.exp_add]
  ring_nf

def dlrZ (β J : ℝ) (h : X ⊆ Y) (b : Config (Y \ X) 2) :=
  ∑ a, dlrWeight β J (dlrJoin h a b)

theorem dlrZ_pos (β J : ℝ) (h : X ⊆ Y) (b : Config (Y \ X) 2) :
    0 < dlrZ β J h b := by
  exact Finset.sum_pos (fun _ _ => dlrWeight_pos ..) Finset.univ_nonempty

/-- Conditional Gibbs law after fixing an exterior collar, tested against
    every Borel event of the entire exterior. No division by event mass. -/
def BorelGibbs (β J : ℝ) (μ : SpinMeasure) : Prop :=
  ∀ X Y (h : DlrCover 1 X Y) (a : Config X 2) (b : Config (Y \ X) 2)
    (E : Set IsingOmega), MeasurableSet E →
    dlrJoint μ X (dlrJoin h.subset a b) E =
      dlrWeight β J (dlrJoin h.subset a b) / dlrZ β J h.subset b * dlrJoint μ X b E

end StationaryStates.Common
