import StationaryStates.Common.TpExterior

noncomputable section
namespace StationaryStates.Common
open MeasureTheory Filter Topology
open scoped Matrix.Norms.L2Operator

variable {D : Finset ToricSite} {ω ν : TpMean} {β : ℝ} {i j : TpIndex} {K : Finset TpIndex}
    {A B U : TpAlg}

theorem tpCover_exists (D : Finset ToricSite) : ∃ K, TpCover D K := by
  refine ⟨Finset.univ ×ˢ D.biUnion (latticeBall 1),fun i hi => ?_⟩
  obtain ⟨x,hx,hy⟩ := Finset.not_disjoint_iff.mp hi
  exact Finset.mem_product.mpr ⟨Finset.mem_univ _,Finset.mem_biUnion.mpr
    ⟨x,hx,(mem_latticeBall 1 x i.2).mpr (toricSupport_dist hy (toricSupport_center i.1 i.2))⟩⟩

theorem tpLocal_bias (β : ℝ) (h : tpSupp i ⊆ D) :
    tpLocal D (1 + (tpT β : ℂ) • tpS i) := by
  rw [tpS_in h]
  exact ⟨1 + (tpT β:ℂ) • toricWord D i.1 i.2,by rw [map_add,map_one,map_smul]⟩

theorem tpBias_cancel (β : ℝ) (i : TpIndex) :
    (1 + (tpT β : ℂ) • tpS i) * tpW β i = tpScalar β • (1:TpAlg) := by
  rw [tpW,add_mul,one_mul,smul_mul_assoc,mul_sub,mul_one,mul_smul_comm,tpS_square,
    smul_sub,smul_smul,tpScalar,sub_smul,one_smul,pow_two]
  abel

/-- A left inverse, up to a nonzero scalar, stays entirely in the tested region. -/
theorem tpWeight_inverse (β : ℝ) (hk : ∀ i ∈ K, tpSupp i ⊆ D) :
    ∃ B : TpAlg, tpLocal D B ∧ B * tpWeight β K = tpScalar β ^ K.card • (1:TpAlg) := by
  induction K using Finset.induction_on with
  | empty => exact ⟨1,tpLocal_one D,by simp [tpWeight_empty]⟩
  | @insert i K hi ih =>
    obtain ⟨B,hB,he⟩ := ih (fun j hj => hk j (Finset.mem_insert_of_mem hj))
    refine ⟨_,tpLocal_mul hB (tpLocal_bias β (hk i (Finset.mem_insert_self ..))),?_⟩
    rw [tpWeight_insert β hi,← mul_assoc _ (tpW β i),mul_assoc B _ (tpW β i),
      tpBias_cancel,mul_smul_comm,mul_one,smul_mul_assoc,he,smul_smul,
      Finset.card_insert_of_notMem hi,pow_succ']

theorem tpTilt_test (β : ℝ) (ho : TpExterior D) (K : Finset TpIndex) (hA : tpLocal D A) :
    ∃ B : TpAlg, tpLocal D B ∧
      ∀ ω : TpMean, 0 < β → TpExchange β ω → tpTilt ω β K B = tpScalar β ^ K.card * ω A := by
  let I := K.filter (fun i => tpSupp i ⊆ D)
  let O := K \ I
  have hsub : I ⊆ K := Finset.filter_subset _ _
  have hd : Disjoint I O := Finset.disjoint_sdiff
  have heq : I ∪ O = K := Finset.union_sdiff_of_subset hsub
  have hcard : K.card = I.card + O.card := heq ▸ Finset.card_union_of_disjoint hd
  have hout (i : TpIndex) (hi : i ∈ O) : ¬tpSupp i ⊆ D :=
    fun h => (Finset.mem_sdiff.mp hi).2
      (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hi).1,h⟩)
  obtain ⟨C,hC,h⟩ := tpWeight_inverse (D := D) (K := I) β
    (fun _ hi => (Finset.mem_filter.mp hi).2)
  have hw : tpWeight β K = tpWeight β I * tpWeight β O := by
    exact (congrArg (tpWeight β) heq).symm.trans (tpWeight_union β hd)
  refine ⟨_,tpLocal_mul hA hC,fun ω hb hx => ?_⟩
  rw [tpTilt_apply,hw,← mul_assoc _ (tpWeight β I),mul_assoc A C,h,mul_smul_comm,mul_one,
    smul_mul_assoc,map_smul,smul_eq_mul,tpPeel hb hx ho hA hout,hcard,pow_add,mul_assoc]

end StationaryStates.Common
