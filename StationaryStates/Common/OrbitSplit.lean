import StationaryStates.Common.SiteLimitInterior

/-! Vector-valued exterior tail and the exact three charges for the generator
difference. Absolute convergence is established before taking the norm. -/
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

theorem orbit_split_bound (d n : ℕ) (z : (Fin d → ℤ) → E) (V : E)
    (hout : Summable (outerError d n (logCutoff n) (fun y => ‖z y‖))) :
    ‖(∑' y, z y) - V‖ ≤ ‖(∑ y ∈ bulkInterior d n, z y) - V‖ +
      (∑ y ∈ bulkBoundary d n, ‖z y‖) + (∑' y, outerError d n (logCutoff n) (fun x => ‖z x‖) y) := by
  let W := latticeBox d (n + logCutoff n)
  let b := fun y => if y ∈ W then z y else 0
  let w := fun y => if y ∈ W then 0 else z y
  have hb' : Summable b := summable_of_ne_finset_zero (s := W) fun y hy => if_neg hy
  have hw (y) : ‖w y‖ = outerError d n (logCutoff n) (fun x => ‖z x‖) y := by
    unfold w W outerError
    split <;> simp
  have hw' : Summable (fun y => ‖w y‖) := hout.congr fun y => (hw y).symm
  have hwN := norm_tsum_le_tsum_norm hw'
  have hsum : (∑' y, b y) = ∑ y ∈ W, z y := by
    rw [tsum_eq_sum (s := W) (f := b) (fun y hy => if_neg hy)]
    exact Finset.sum_congr rfl fun _ hy => if_pos hy
  have hI : bulkInterior d n ⊆ W :=
    latticeBox_mono ((Nat.sub_le n _).trans (Nat.le_add_right _ _))
  have hid : (∑' y, z y) - V = ((∑ y ∈ bulkInterior d n, z y) - V +
      ∑ y ∈ bulkBoundary d n, z y) + ∑' y, w y := by
    have heq : (∑' y, z y) = ∑' y, (b y + w y) := by
      refine tsum_congr fun y => ?_
      by_cases h : y ∈ W <;> simp [b, w, h]
    rw [heq, hb'.tsum_add hw'.of_norm, hsum, ← Finset.sum_sdiff hI]
    change (∑ y ∈ bulkBoundary d n, z y) + (∑ y ∈ bulkInterior d n, z y) + _ - _ = _
    abel
  rw [hid, ← funext hw]
  exact (norm_add_le _ _).trans (add_le_add
    ((norm_add_le _ _).trans (add_le_add le_rfl (norm_sum_le _ _))) hwN)

include hiso hcomp hdense hc hb hl he hs h1 he0

theorem orbit_three_charges
    (hsumm : Summable (fun j : ℕ => if 0 < j then (j : ℝ)^(d-1) * e j else 0))
    (hd : 1 ≤ d) (hm : 1 ≤ logCutoff n) (hmn : logCutoff n ≤ n)
    (B : LocalObs (latticeBox d n) q) (a C : ℝ) (hB : ‖B‖ ≤ a)
    (hJ : ∀ y ∈ bulkBoundary d n, ‖siteLimit ι T y (ι n B)‖ ≤ C * a) :
    let m := logCutoff n
    ‖latticeGenerator ι T (ι n B) - ambientGenerator ι T n (ι n B)‖ ≤
      (((bulkInterior d n).card : ℝ) * e m + shellD2 d n m e +
        ((bulkBoundary d n).card : ℝ) * C) * a := by
  intro m
  obtain ⟨hout, htail⟩ :=
    siteLimit_tail ι hiso hcomp hdense T hc hb hl he hs h1 he0 hsumm hd n B m
  let I := bulkInterior d n
  let J := bulkBoundary d n
  let G := fun y => siteLimit ι T y (ι n B)
  let V := ambientGenerator ι T n
  have hi : ‖(∑ x ∈ I, G x) - V (ι n B)‖ ≤ (I.card : ℝ) * e m * a := by
    let L := (∑ x ∈ I, siteLimit ι T x) - V
    have hL : ‖L‖ ≤ (I.card : ℝ) * e m :=
      siteInterior_sum_bound ι hiso hcomp hdense T hc hb hl he n hm hmn
    have h := L.le_of_opNorm_le hL (ι n B)
    rw [hiso] at h
    simp only [L, ContinuousLinearMap.sub_apply, ContinuousLinearMap.sum_apply] at h
    exact h.trans (mul_le_mul_of_nonneg_left hB (mul_nonneg (by positivity) (he0 m)))
  have hj : (∑ y ∈ J, ‖G y‖) ≤ (J.card : ℝ) * C * a := by
    rw [mul_assoc, ← nsmul_eq_mul, ← Finset.sum_const]
    exact Finset.sum_le_sum hJ
  have ht : 0 ≤ shellD2 d n m e :=
    tsum_nonneg (shellTailTerm_nonneg d n m e he0)
  refine (orbit_split_bound d n G (V (ι n B)) hout).trans ?_
  exact (add_le_add (add_le_add hi hj)
    (htail.trans (mul_le_mul_of_nonneg_left hB ht))).trans_eq
      (by unfold I J; ring)

end StationaryStates.Common
