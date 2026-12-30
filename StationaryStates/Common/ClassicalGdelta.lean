import StationaryStates.Common.ClassicalLift

noncomputable section
namespace StationaryStates.Common
open scoped Matrix.Norms.L2Operator
open Filter Topology UniformSpace

open TopologicalSpace

theorem cluster_open_times {X : Type} [TopologicalSpace X] (f : X → ℝ → DlrLaw)
    (hf : ∀ t, Continuous (fun x => f x t)) (V : Set DlrLaw) (hv : IsOpen V) (n : ℕ) :
    IsOpen {x | ∃ t : ℝ, (n:ℝ) ≤ t ∧ f x t ∈ V} := by
  rw [isOpen_iff_forall_mem_open]
  rintro x ⟨t,ht,hx⟩
  exact ⟨(fun y => f y t) ⁻¹' V, fun _ h => ⟨t,ht,h⟩,hv.preimage (hf t),hx⟩

theorem phase_cluster_gdelta {X : Type} [TopologicalSpace X] (f : X → ℝ → DlrLaw)
    (hf : ∀ t, Continuous (fun x => f x t)) (p : DlrLaw) :
    IsGδ {x | MapClusterPt p atTop (f x)} := by
  let U := {V ∈ countableBasis DlrLaw | p ∈ V}
  have hB := isBasis_countableBasis DlrLaw
  haveI : Countable U := ((countable_countableBasis DlrLaw).mono
    (show U ⊆ countableBasis DlrLaw from fun _ h => h.1)).to_subtype
  have he : {x | MapClusterPt p atTop (f x)} =
      ⋂ V : U, ⋂ n : ℕ, {x | ∃ t : ℝ, (n:ℝ) ≤ t ∧ f x t ∈ V.val} := by
    ext x
    simp only [Set.mem_setOf_eq,mapClusterPt_iff_frequently,frequently_atTop,Set.mem_iInter]
    constructor
    · exact fun h V n => h V.val ((hB.isOpen V.property.1).mem_nhds V.property.2) n
    · intro h s hs a
      obtain ⟨V,hV,hp,hsub⟩ := hB.mem_nhds_iff.mp hs
      obtain ⟨n,hn⟩ := exists_nat_ge a
      obtain ⟨t,ht,hm⟩ := h ⟨V,hV,hp⟩ n
      exact ⟨t,hn.trans ht,hsub hm⟩
  rw [he]
  exact IsGδ.iInter fun V => IsGδ.iInter fun n =>
    (cluster_open_times f hf V.val (hB.isOpen V.property.1) n).isGδ

end StationaryStates.Common
