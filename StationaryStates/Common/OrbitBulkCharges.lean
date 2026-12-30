import StationaryStates.Common.OrbitStability

/-! The exterior charge in A (opbulk) is a sum over the complement of the
whole interior. It separates into a finite boundary sum and the shell tail. -/
open Filter Topology
noncomputable section
namespace StationaryStates.Common
open scoped Matrix.Norms.L2Operator

variable {d q : ℕ} {E : Type} [CStarAlgebra E]
    (ι : ∀ n : ℕ, LocalObs (latticeBox d n) q →⋆ₐ[ℂ] E)
    (hiso : ∀ n A, ‖ι n A‖ = ‖A‖)
    (hcomp : ∀ {m n : ℕ} (h : m ≤ n) (A : LocalObs (latticeBox d m) q),
      ι n (regionEmbed (latticeBox_mono h) q A) = ι m A)
    (hdense : Dense (⋃ n : ℕ, Set.range (ι n)))
    (T : FiniteSystem d q) (hc : SystemCompatible T)
    {M : ℝ} (hb : SystemBound T M)
    {e : ℕ → ℝ} (hl : SystemLocality T e)
    (he : Tendsto e atTop (𝓝 0))
    (hs : SystemSupport T) (h1 : SystemKillsOne T) (he0 : ∀ j, 0 ≤ e j)
    (hg : ∀ Y D x, GKForm (T Y D x))
    {r n : ℕ}

theorem orbit_exterior_charge (d n : ℕ) (f : (Fin d → ℤ) → ℝ)
    (hsum : Summable (outerError d n (logCutoff n) f)) :
    (∑' y : {x // x ∉ bulkInterior d n}, f y.val) =
      (∑ y ∈ bulkBoundary d n, f y) + ∑' y, outerError d n (logCutoff n) f y := by
  let I := bulkInterior d n
  let J := bulkBoundary d n
  let W := latticeBox d (n + logCutoff n)
  let b := fun y => if y ∈ J then f y else 0
  have hI : I ⊆ W := latticeBox_mono ((Nat.sub_le n _).trans (Nat.le_add_right _ _))
  have hfin : Summable b := summable_of_ne_finset_zero (s := J) fun _ hy => if_neg hy
  have hJ : (∑' y, b y) = ∑ y ∈ J, f y := by
    rw [tsum_eq_sum (s := J) (f := b) (fun y hy => if_neg hy)]
    exact Finset.sum_congr rfl fun _ hy => if_pos hy
  refine (tsum_subtype {x | x ∉ I} f).trans ?_
  rw [← hJ, ← hfin.tsum_add hsum]
  apply tsum_congr
  intro y
  by_cases hi : y ∈ I
  · have hw := hI hi
    have hj : y ∉ J := fun h => (Finset.mem_sdiff.mp h).2 hi
    rw [Set.indicator_of_notMem (by exact fun h => h hi)]
    unfold W at hw; simp only [b, if_neg hj, outerError, if_pos hw, add_zero]
  · rw [Set.indicator_of_mem (show y ∈ {x | x ∉ I} from hi)]
    by_cases hw : y ∈ W
    · have hj : y ∈ J := Finset.mem_sdiff.mpr ⟨hw,hi⟩
      unfold W at hw; simp only [b, if_pos hj, outerError, if_pos hw, add_zero]
    · have hj : y ∉ J := fun h => hw (Finset.mem_sdiff.mp h).1
      unfold W at hw; simp only [b, if_neg hj, outerError, if_neg hw, zero_add]

include hiso hcomp hdense hc hb hl he

theorem orbit_interior_charge (hm : 1 ≤ logCutoff n) (hmn : logCutoff n ≤ n)
    (B : E) (a : ℝ) (hB : ‖B‖ ≤ a) :
    (∑ x ∈ bulkInterior d n, ‖(quasiSite ι T (latticeBox d n) x - siteLimit ι T x) B‖) ≤
      ((bulkInterior d n).card : ℝ) * e (logCutoff n) * a := by
  rw [mul_assoc, ← nsmul_eq_mul, ← Finset.sum_const]
  refine Finset.sum_le_sum fun x hx => ?_
  let L := quasiSite ι T (latticeBox d n) x - siteLimit ι T x
  have hl' : ‖L‖ ≤ e (logCutoff n) := by
    unfold L
    rw [norm_sub_rev]
    exact siteLimit_ball_bound ι hiso hcomp hdense T hc hb hl he x hm
      (interior_ball_subset n (logCutoff n) hmn hx)
  exact (L.le_opNorm _).trans
    (mul_le_mul hl' hB (norm_nonneg _) ((norm_nonneg L).trans hl'))

include hs h1 he0

theorem orbit_all_charges
    (hsumm : Summable (fun j : ℕ => if 0 < j then (j : ℝ)^(d-1) * e j else 0))
    (hd : 1 ≤ d) (hm : 1 ≤ logCutoff n) (hmn : logCutoff n ≤ n)
    (B : LocalObs (latticeBox d n) q) (a C : ℝ) (hB : ‖B‖ ≤ a)
    (hJ : ∀ y ∈ bulkBoundary d n, ‖siteLimit ι T y (ι n B)‖ ≤ C * a) :
    let m := logCutoff n
    let G := fun x => siteLimit ι T x (ι n B)
    Summable (fun y : {x // x ∉ bulkInterior d n} => ‖G y.val‖) ∧
    (∑ x ∈ bulkInterior d n, ‖(quasiSite ι T (latticeBox d n) x - siteLimit ι T x) (ι n B)‖) +
    (∑' y : {x // x ∉ bulkInterior d n}, ‖G y.val‖) ≤
      (((bulkInterior d n).card : ℝ) * e m + shellD2 d n m e +
        ((bulkBoundary d n).card : ℝ) * C) * a := by
  intro m G
  have hall := latticeGenerator_abs ι hiso hcomp hdense T hc hb hl he hs h1 he0 hsumm hd n B
  refine ⟨hall.subtype {x | x ∉ bulkInterior d n}, ?_⟩
  obtain ⟨hout, htail⟩ :=
    siteLimit_tail ι hiso hcomp hdense T hc hb hl he hs h1 he0 hsumm hd n B m
  rw [orbit_exterior_charge d n (fun y => ‖G y‖) hout]
  have hi := orbit_interior_charge ι hiso hcomp hdense T hc hb hl he hm hmn (ι n B) a
    ((hiso n B).trans_le hB)
  have hj : (∑ y ∈ bulkBoundary d n, ‖G y‖) ≤ ((bulkBoundary d n).card : ℝ) * C * a := by
    rw [mul_assoc, ← nsmul_eq_mul, ← Finset.sum_const]
    exact Finset.sum_le_sum hJ
  have ht : 0 ≤ shellD2 d n m e := tsum_nonneg (shellTailTerm_nonneg d n m e he0)
  exact (add_le_add hi (add_le_add hj
    (htail.trans (mul_le_mul_of_nonneg_left hB ht)))).trans_eq (by ring)

end StationaryStates.Common
