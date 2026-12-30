import StationaryStates.Common.DlrMask

/-! Resolve a joint cylinder on any larger region containing both supports. -/
noncomputable section
namespace StationaryStates.Common
open MeasureTheory Filter Topology
open scoped Matrix.Norms.L2Operator

variable {X Y W Z : Finset (Fin 2 → ℤ)}

def dlrMaskCfg (X : Finset (Fin 2 → ℤ)) (i : Z ⊆ W) (σ : Config W 2) : Config Z 2 :=
  fun x => if x.val ∈ X then 0 else restrictCfg i σ x

theorem dlrMaskCfg_agree (i : Z ⊆ W) {σ τ : Config W 2} (hs : AgreeOff X σ τ) :
    dlrMaskCfg X i σ = dlrMaskCfg X i τ := by
  funext x
  by_cases hx : x.val ∈ X
  · rw [dlrMaskCfg,if_pos hx,dlrMaskCfg,if_pos hx]
  · rw [dlrMaskCfg,if_neg hx,dlrMaskCfg,if_neg hx]
    exact hs ⟨x.val,i x.property⟩ hx

theorem dlrJoint_expand (μ : SpinMeasure) (X : Finset (Fin 2 → ℤ)) (g : Y ⊆ W) (i : Z ⊆ W)
    (σ : Config Y 2) (a : Config Z 2) :
    dlrJoint μ X σ (spinCylinderSet Z a) =
      ∑ v : Config (W \ Y) 2, if dlrMaskCfg X i ((splitCfg g 2).symm (σ,v)) = a then
        measureLaw μ W ((splitCfg g 2).symm (σ,v)) else 0 := by
  let f (u : Config W 2) :=
    if restrictCfg g u = σ then if dlrMaskCfg X i u = a then (1:ℝ) else 0 else 0
  have hm := ((spinCylinder_measurable Z a).preimage (dlrMask_measurable X)).inter
    (spinCylinder_measurable Y σ)
  have hf : (dlrMask X ⁻¹' spinCylinderSet Z a ∩ spinCylinderSet Y σ).indicator
      (1 : IsingOmega → ℝ) = fun η => f (isingAssign W η) := by
    funext η
    have hy : restrictCfg g (isingAssign W η) = isingAssign Y η := rfl
    have hz : dlrMaskCfg X i (isingAssign W η) = isingAssign Z (dlrMask X η) := rfl
    by_cases hs : isingAssign Y η = σ <;> simp [Set.indicator,spinCylinderSet,f,hy,hz,hs]
  have he (u : Config Y 2 × Config (W \ Y) 2) : restrictCfg g ((splitCfg g 2).symm u) = u.1 :=
    congrArg Prod.fst ((splitCfg g 2).apply_symm_apply u)
  rw [dlrJoint,← integral_indicator_one hm,hf,measureLaw_integral μ W f,
    ← Equiv.sum_comp (splitCfg g 2).symm,Fintype.sum_prod_type,Finset.sum_eq_single σ]
  · refine Finset.sum_congr rfl fun v _ => ?_
    simp [f,he,smul_eq_mul,mul_ite]
  · intro τ _ hne
    simp [f,he,hne]
  · simp

end StationaryStates.Common
