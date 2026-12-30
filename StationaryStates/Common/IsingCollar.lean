import StationaryStates.Common.DlrBorelTransfer

/-! A 9.4 / B 2.3. Separate the four-neighbour collar from the full radius-one square. -/
noncomputable section
namespace StationaryStates.Common
open MeasureTheory Filter Topology
open scoped Matrix.Norms.L2Operator
variable {X Y W Z : Finset (Fin 2 → ℤ)} {β J : ℝ} {μ : SpinMeasure}

def IsingCover (X Y : Finset (Fin 2 → ℤ)) : Prop :=
  X ⊆ Y ∧ ∀ x ∈ X, isingNeighbors x ⊆ Y

theorem DlrCover.ising (h : DlrCover 1 X Y) : IsingCover X Y :=
  ⟨h.subset,fun x hx _ hy => h x hx (isingNeighbors_mem.mp hy).ball⟩

theorem isingCover_minimal (X : Finset (Fin 2 → ℤ)) : IsingCover X (X ∪ X.biUnion isingNeighbors) :=
  ⟨Finset.subset_union_left,fun x hx _ hy =>
    Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨x,hx,hy⟩)⟩

theorem IsingCover.disjoint (h : IsingCover X Y) {U : Finset (Fin 2 → ℤ)}
    (hb : isingBond U) (hn : ¬ U ⊆ Y) : Disjoint U X := by
  refine Finset.disjoint_left.mpr (fun z hz hx => hn ?_)
  obtain ⟨y,hy,rfl⟩ := isingBond_incident hb hz
  exact Finset.insert_subset_iff.mpr ⟨h.1 hx,Finset.singleton_subset_iff.mpr
    (h.2 z hx (isingNeighbors_mem.mpr hy))⟩

theorem IsingCover.energy_diff (J : ℝ) (h : IsingCover X Y) (g : Y ⊆ W)
    {σ τ : Config W 2} (hs : AgreeOff X σ τ) :
    isingEnergy J W σ - isingEnergy J W τ =
      isingEnergy J Y (restrictCfg g σ) - isingEnergy J Y (restrictCfg g τ) := by
  unfold isingEnergy
  rw [← Finset.sum_sub_distrib,← Finset.sum_sub_distrib]
  have he (ρ : Config W 2) (U : Finset (Fin 2 → ℤ)) (hu : U ⊆ Y) :
      isingBondEnergy J U (isingRead (restrictCfg g ρ)) = isingBondEnergy J U (isingRead ρ) := by
    unfold isingBondEnergy
    split
    · congr 1
      refine Finset.prod_congr rfl (fun x hx => ?_)
      rw [isingRead,dif_pos (hu hx),isingRead,dif_pos (g (hu hx))]
      rfl
    · rfl
  refine Eq.symm (Eq.trans (Finset.sum_congr rfl (fun U hu =>
    congrArg₂ (· - ·) (he σ U (Finset.mem_powerset.mp hu))
      (he τ U (Finset.mem_powerset.mp hu)))) ?_)
  refine Finset.sum_subset (Finset.powerset_mono.mpr g) (fun U hu hn => ?_)
  apply sub_eq_zero.mpr
  unfold isingBondEnergy
  split
  next hb =>
    have ho := h.disjoint hb (fun h' => hn (Finset.mem_powerset.mpr h'))
    congr 1
    refine Finset.prod_congr rfl (fun x hx => ?_)
    have hw := Finset.mem_powerset.mp hu hx
    rw [isingRead,dif_pos hw,isingRead,dif_pos hw,hs _ (Finset.disjoint_left.mp ho hx)]
  next => rfl

/-- Sum over the added spins without conditioning on any event of positive mass. -/
theorem dlrJoint_refine (μ : SpinMeasure) (X : Finset (Fin 2 → ℤ)) (g : Y ⊆ W)
    (σ : Config Y 2) {E : Set IsingOmega} (he : MeasurableSet E) :
    dlrJoint μ X σ E =
      ∑ v : Config (W \ Y) 2, dlrJoint μ X (dlrJoin g σ v) E := by
  let F := fun v => dlrMask X ⁻¹' E ∩ spinCylinderSet W (dlrJoin g σ v)
  have hm (v) : MeasurableSet (F v) :=
    ((dlrMask_measurable X) he).inter (spinCylinder_measurable _ _)
  have hd : Pairwise (Function.onFun Disjoint F) := by
    intro v w hn
    apply Set.disjoint_left.mpr
    rintro η ⟨_,hv⟩ ⟨_,hw⟩
    change isingAssign W η = dlrJoin g σ v at hv
    change isingAssign W η = dlrJoin g σ w at hw
    exact hn (congrArg Prod.snd ((splitCfg g 2).symm.injective (hv.symm.trans hw)))
  have hU : (⋃ v, F v) = dlrMask X ⁻¹' E ∩ spinCylinderSet Y σ := by
    ext η
    simp only [F,Set.mem_iUnion,Set.mem_inter_iff,spinCylinderSet,Set.mem_setOf_eq]
    constructor
    · rintro ⟨v,hη,hv⟩
      refine ⟨hη,?_⟩
      change restrictCfg g (isingAssign W η) = σ
      rw [hv]
      exact congrArg Prod.fst ((splitCfg g 2).apply_symm_apply (σ,v))
    · rintro ⟨hη,hσ⟩
      exact ⟨restrictCfg Finset.sdiff_subset (isingAssign W η),hη,by
        rw [← hσ]; exact (dlrJoin_eq g _).symm⟩
  have hm' := measureReal_iUnion_fintype (μ := (μ : Measure IsingOmega)) hd hm
  rw [hU] at hm'
  exact hm'

theorem dlrJoint_nearest (hp : IsingDLR β J (measureLaw μ)) (h : IsingCover X Y)
    {σ τ : Config Y 2} (hs : AgreeOff X σ τ) {E : Set IsingOmega} (he : MeasurableSet E) :
    dlrJoint μ X σ E =
      Real.exp (-β*(isingEnergy J Y σ - isingEnergy J Y τ)) * dlrJoint μ X τ E := by
  obtain ⟨W,hw,g⟩ := dlr_cover_exists 1 X Y
  rw [dlrJoint_refine μ X g σ he,dlrJoint_refine μ X g τ he,Finset.mul_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  have hv : AgreeOff X (dlrJoin g σ v) (dlrJoin g τ v) := dlrJoin_agree h.1 g hs v
  have hr (a : Config Y 2) : restrictCfg g (dlrJoin g a v) = a :=
    congrArg Prod.fst ((splitCfg g 2).apply_symm_apply (a,v))
  rw [dlrJoint_borel hp hw hv he,IsingCover.energy_diff J h g hv,hr,hr]

end StationaryStates.Common
