import StationaryStates.Common.UcpInvariant
import StationaryStates.Common.UcpAmbient

/-! Unital complete positivity and contractivity on the whole algebra for
every finite update region, including its singleton and interior subsums. -/
noncomputable section
namespace StationaryStates.Common

open scoped Matrix.Norms.L2Operator

variable {d q : ℕ} {E : Type} [CStarAlgebra E]
    (ι : ∀ n : ℕ, LocalObs (latticeBox d n) q →⋆ₐ[ℂ] E)
    (hiso : ∀ n A, ‖ι n A‖ = ‖A‖)
    (hcomp : ∀ {m n : ℕ} (h : m ≤ n) (A : LocalObs (latticeBox d m) q),
      ι n (regionEmbed (latticeBox_mono h) q A) = ι m A)
    (hdense : Dense (⋃ n, Set.range (ι n)))
    (T : FiniteSystem d q) (hc : SystemCompatible T)
    {M : ℝ} (hb : SystemBound T M) (hg : ∀ Y D x, GKForm (T Y D x))

include hiso hcomp hdense hc hb hg

theorem regionFlow_ucp {D S : Finset (Fin d → ℤ)} (hs : S ⊆ D) {t : ℝ} (ht : 0 ≤ t) :
    let P := ambientExp (∑ x ∈ S, quasiSite ι T D x) t
    P 1 = 1 ∧ IsAmbientCP P ∧ ‖P‖ ≤ 1 := by
  intro P
  let L := fun n => ∑ x ∈ S, T (latticeBox d n) D x
  have hL (n : ℕ) : GKForm (L n) := gkForm_sum S _ (fun x _ => hg _ _ x)
  refine boxAction_ucp ι hiso hcomp hdense D P (fun n => opExp t (L n)) ?_
    (fun n _ => gkForm_cp (hL n) ht) (fun n _ => gkForm_unital (hL n) t)
  intro n hn A
  refine ambientExp_intertwine _ (ι n) (L n) ?_ A t
  intro B
  rw [ContinuousLinearMap.sum_apply, show L n = ∑ x ∈ S, T (latticeBox d n) D x from rfl,
    LinearMap.sum_apply, map_sum]
  exact Finset.sum_congr rfl fun x hx =>
    quasiSite_apply ι hiso hcomp hdense T hc hb (hs hx) hn B

theorem quasiSite_flow_ucp {D : Finset (Fin d → ℤ)} {x : Fin d → ℤ} (hx : x ∈ D)
    {t : ℝ} (ht : 0 ≤ t) :
    let P := ambientExp (quasiSite ι T D x) t
    P 1 = 1 ∧ IsAmbientCP P ∧ ‖P‖ ≤ 1 := by
  simpa only [Finset.sum_singleton] using
    regionFlow_ucp ι hiso hcomp hdense T hc hb hg (Finset.singleton_subset_iff.mpr hx) ht

theorem ambientFlow_ucp (H : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    let P := ambientFlow ι T H t
    P 1 = 1 ∧ IsAmbientCP P ∧ ‖P‖ ≤ 1 :=
  regionFlow_ucp ι hiso hcomp hdense T hc hb hg (ambientInterior_sub d H) ht

end StationaryStates.Common
