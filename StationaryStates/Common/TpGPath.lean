import StationaryStates.Common.TpGStep
import StationaryStates.Common.TpOps

noncomputable section
namespace StationaryStates.Common
open scoped Matrix.Norms.L2Operator

/-- At the internal vertex the two anticommutation signs cancel. -/
theorem tpG_link {i j k : TpIndex} {U V : TpAlg} (hu : TpPair i j U)
    (hv : TpPair j k V) (hd : i ≠ k) (hc : Commute U V) : TpPair i k (U*V) := by
  obtain ⟨hij,⟨D,hu⟩,hsu,hui,huj,hul⟩ := hu
  obtain ⟨hjk,⟨W,hv⟩,hsv,hvj,hvk,hvl⟩ := hv
  refine ⟨hd,⟨D ∪ W,tpLocal_mul (tpLocal_mono Finset.subset_union_left hu)
    (tpLocal_mono Finset.subset_union_right hv)⟩,?_,?_,?_,?_⟩
  · rw [mul_assoc,← mul_assoc V U V,hc.symm.eq,mul_assoc U V V,hsv,mul_one,hsu]
  · rw [mul_assoc,(hvl i hij hd).eq,← mul_assoc,hui,neg_mul,mul_assoc]
  · rw [mul_assoc,hvk,mul_neg,← mul_assoc,(hul k hd.symm hjk.symm).eq,mul_assoc]
  · intro l hli hlk
    by_cases he : l = j
    · subst l
      show U*V*tpS j = tpS j*(U*V)
      rw [mul_assoc,hvj,mul_neg,← mul_assoc,huj,neg_mul,neg_neg,mul_assoc]
    · exact (hul l hli he).mul_left (hvl l he hlk)

/-- Grow the path using only exterior edges of one Pauli type. -/
theorem tpG_path {N : ℕ} {t : Bool} {x : ToricSite}
    (ho : ¬toricSupport t x ⊆ latticeBox 2 N) (n : ℕ) :
    ∃ (y : ToricSite) (U : TpAlg), tpGSize x + n < tpGSize y ∧ y ∉ latticeBox 2 N ∧
      TpPair (t,x) (t,y) U ∧ (∀ A, tpLocal (latticeBox 2 N) A → Commute U A) ∧
      ∀ w j, Commute U (tpEdge w j (!t)) := by
  induction n with
  | zero =>
    obtain ⟨y,z,j,hs,hy,hz,hp⟩ := tpG_next ho
    exact ⟨y,_,by simpa using hs,hy,hp,fun _ ha => tpG_edge_off hz j _ ha,
      fun _ _ => tpG_edge_same ..⟩
  | succ n ih =>
    obtain ⟨y,U,hs,hy,hp,hoff,hc⟩ := ih
    have hout : ¬toricSupport t y ⊆ latticeBox 2 N := fun g => hy (g (toricSupport_center _ _))
    obtain ⟨w,z,j,hw,hwout,hz,hq⟩ := tpG_next hout
    have hd : (t,x) ≠ (t,w) := by
      intro he
      have h : x = w := congrArg Prod.snd he
      rw [h] at hs
      omega
    refine ⟨w,_,by omega,hwout,tpG_link hp hq hd (hc z j),?_,?_⟩
    · exact fun A ha => (hoff A ha).mul_left (tpG_edge_off hz j _ ha)
    · exact fun v k => (hc v k).mul_left (tpG_edge_same ..)

/-- Choose the endpoint beyond the maximum size of the forbidden set. -/
theorem tpOutside_pair {N : ℕ} {i : TpIndex} (ho : ¬tpSupp i ⊆ latticeBox 2 N)
    (K : Finset TpIndex) :
    ∃ j, j ∉ K ∧ ∃ U : TpAlg, TpPair i j U ∧
      ∀ A, tpLocal (latticeBox 2 N) A → Commute U A := by
  obtain ⟨t,x⟩ := i
  let m (a : TpIndex) := tpGSize a.2
  obtain ⟨y,U,hs,_,hp,hoff,_⟩ := tpG_path (t := t) (x := x) ho (K.sup m)
  refine ⟨(t,y),?_,U,hp,hoff⟩
  intro hy
  have he : tpGSize y ≤ K.sup m := Finset.le_sup (f := m) hy
  omega

end StationaryStates.Common

