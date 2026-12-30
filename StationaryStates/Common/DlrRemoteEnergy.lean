import StationaryStates.Batch384

noncomputable section
namespace StationaryStates.Common
open MeasureTheory Filter Topology
open scoped Matrix.Norms.L2Operator

variable {X Y W Z : Finset (Fin 2 → ℤ)} {β J : ℝ} {μ : SpinMeasure}

theorem dlrBond_outside (h : DlrCover 1 X Y) {U : Finset (Fin 2 → ℤ)}
    (hb : isingBond U) (hn : ¬ U ⊆ Y) : Disjoint U X := by
  obtain ⟨x,y,hxy,rfl⟩ := hb
  refine Finset.disjoint_left.mpr (fun z hz hx => hn ?_)
  rw [Finset.insert_subset_iff,Finset.singleton_subset_iff]
  rcases Finset.mem_insert.mp hz with rfl|h'
  · exact ⟨h.subset hx,h _ hx hxy.ball⟩
  · obtain rfl := Finset.mem_singleton.mp h'
    exact ⟨h _ hx hxy.symm.ball,h.subset hx⟩

theorem dlrRemote_diff (J : ℝ) (h : DlrCover 1 X Y) (g : Y ⊆ W)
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
    have ho := dlrBond_outside h hb (fun h' => hn (Finset.mem_powerset.mpr h'))
    congr 1
    refine Finset.prod_congr rfl (fun x hx => ?_)
    have hw := Finset.mem_powerset.mp hu hx
    rw [isingRead,dif_pos hw,isingRead,dif_pos hw,hs _ (Finset.disjoint_left.mp ho hx)]
  next => rfl

theorem dlrJoin_agree (h : X ⊆ Y) (g : Y ⊆ W) {σ τ : Config Y 2}
    (hs : AgreeOff X σ τ) (v : Config (W \ Y) 2) :
    AgreeOff X ((splitCfg g 2).symm (σ,v)) ((splitCfg g 2).symm (τ,v)) := by
  rw [agreeOff_trans_iff h g]
  constructor
  · intro i hi
    simp only [splitCfg,Equiv.coe_fn_symm_mk,dif_neg hi]
  · have hr (a : Config Y 2) : restrictCfg g ((splitCfg g 2).symm (a,v)) = a :=
      congrArg Prod.fst ((splitCfg g 2).apply_symm_apply (a,v))
    rwa [hr,hr]

end StationaryStates.Common
