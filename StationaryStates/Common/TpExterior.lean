import StationaryStates.Common.TpRecursion

noncomputable section
namespace StationaryStates.Common
open MeasureTheory Filter Topology
open scoped Matrix.Norms.L2Operator

variable {D : Finset ToricSite} {ω ν : TpMean} {β : ℝ} {i j : TpIndex} {K : Finset TpIndex}
    {A B U : TpAlg}

theorem tpDefect_bound (hb : 0 < β) (hx : TpExchange β ω) (i : TpIndex) (n : ℕ)
    (h : TpFreeEnd i A) :
    ‖ω (A * (tpS i * tpW β i))‖ ≤
      tpT β ^ n * (‖ω‖ * (‖A‖ * ‖tpS i * tpW β i‖)) := by
  have ht := (tpT_range hb).1
  induction n generalizing A with
  | zero =>
    rw [pow_zero,one_mul]
    exact (ω.le_opNorm _).trans (mul_le_mul_of_nonneg_left (norm_mul_le _ _) (norm_nonneg _))
  | succ n ih =>
    obtain ⟨j,U,hu,hc,hj⟩ := tpFree_step h
    have hj' : ‖A * tpS j‖ ≤ ‖A‖ :=
      (norm_mul_le _ _).trans (mul_le_of_le_one_right (norm_nonneg _) (tpS_norm j))
    rw [tpDefect_step hx hu hc,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos ht,
      pow_succ',mul_assoc (tpT β)]
    apply mul_le_mul_of_nonneg_left _ ht.le
    exact (ih hj).trans (by gcongr)

theorem tpDefect_zero (hb : 0 < β) (hx : TpExchange β ω) (h : TpFreeEnd i A) :
    ω (A * tpS i) = (tpT β:ℂ) * ω A := by
  obtain ⟨ht,hl⟩ := tpT_range hb
  have hlim := (tendsto_pow_atTop_nhds_zero_of_lt_one ht.le hl).mul_const
    (‖ω‖ * (‖A‖ * ‖tpS i * tpW β i‖))
  rw [zero_mul] at hlim
  have he := norm_le_zero_iff.mp (ge_of_tendsto hlim
    (Eventually.of_forall (fun n => tpDefect_bound hb hx i n h)))
  rwa [tpW,mul_sub,mul_one,mul_smul_comm,tpS_square,mul_sub,mul_smul_comm,mul_one,
    map_sub,map_smul,smul_eq_mul,sub_eq_zero] at he

theorem tpFree_outside (ho : TpExterior D) (hi : ¬tpSupp i ⊆ D)
    (hA : tpLocal D A) (hk : i ∉ K) : TpFreeEnd i (A * tpWeight β K) := by
  refine ⟨K,fun L => ?_⟩
  obtain ⟨j,hj,U,hp,hc⟩ := ho hi (K ∪ L)
  refine ⟨j,hj,U,hp,(hc A hA).mul_right (tpWeight_commute β (fun l hl =>
    hp.2.2.2.2.2 l (fun h => hk (h ▸ hl)) (fun h =>
      hj (Finset.mem_union_left _ (h ▸ hl)))))⟩

def tpScalar (β : ℝ) : ℂ := 1 - (tpT β : ℂ)^2

theorem tpScalar_ne (hb : 0 < β) : tpScalar β ≠ 0 := by
  obtain ⟨ht,hl⟩ := tpT_range hb
  have hh : (1:ℝ) - tpT β ^ 2 ≠ 0 := by nlinarith
  unfold tpScalar
  exact_mod_cast hh

theorem tpPeel (hb : 0 < β) (hx : TpExchange β ω) (ho : TpExterior D)
    (hA : tpLocal D A) (hout : ∀ i ∈ K, ¬tpSupp i ⊆ D) :
    ω (A * tpWeight β K) = tpScalar β ^ K.card * ω A := by
  induction K using Finset.induction_on with
  | empty => simp [tpWeight_empty]
  | @insert i K hi ih =>
    have he := tpDefect_zero hb hx
      (tpFree_outside (β := β) ho (hout i (Finset.mem_insert_self ..)) hA hi)
    have hw := tpWeight_erase β (Finset.mem_insert_self i K)
    rw [Finset.erase_insert hi] at hw
    rw [hw,← mul_assoc,tpW,mul_sub,mul_one,mul_smul_comm,map_sub,map_smul,
      smul_eq_mul,he,ih (fun j hj => hout j (Finset.mem_insert_of_mem hj)),
      Finset.card_insert_of_notMem hi,pow_succ,tpScalar]
    ring

end StationaryStates.Common
