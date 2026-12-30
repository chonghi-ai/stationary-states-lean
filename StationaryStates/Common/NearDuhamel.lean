import StationaryStates.Common.Duhamel
import StationaryStates.Common.NearSum

/-! The finite-volume identity before taking any norm in A L872–876. -/
noncomputable section
namespace StationaryStates.Common

open MeasureTheory
open scoped Matrix.Norms.Elementwise

variable {Ω ι : Type} [DecidableEq Ω] {X Y : Finset Ω} {h : X ⊆ Y} {q : ℕ}
variable (I : Finset ι) (D : ι → Finset Ω) (hD : ∀ i, D i ⊆ Y)
variable (T : ι → LocalObs Y q →ₗ[ℂ] LocalObs Y q)
variable {Q : LocalObs Y q →ₗ[ℂ] LocalObs Y q}

/-- The near sum is total minus far. No support conditions are needed here. -/
theorem duhamel_far_near (X : Finset Ω) (s : ℝ) (A : LocalObs Y q) :
    let U := ∑ i ∈ I, T i
    let V := farSum I D T X
    opExp s U A = opExp s V A +
      ∫ u in (0 : ℝ)..s, opExp (s - u) V (nearSum I D T X (opExp u U A)) := by
  intro U V
  have hn : U - V = nearSum I D T X := by
    unfold U V
    rw [sum_far_near I D T X, add_sub_cancel_left]
  have e := duhamel_right_sub_left V U A s
  rw [hn] at e
  exact sub_eq_iff_eq_add'.mp e

theorem nearTerm_integrable (X : Finset Ω) (Q : LocalObs Y q →ₗ[ℂ] LocalObs Y q)
    (s : ℝ) (A : LocalObs Y q) (i : ι) :
    IntervalIntegrable (fun u => opExp (s - u) (farSum I D T X)
      (Q (T i (opExp u (∑ j ∈ I, T j) A)))) volume 0 s :=
  duhamel_integrable _ _ A (Q.comp (T i)) s

theorem duhamel_near (hT : ∀ i ∈ I, BoxSupported (hD i) (T i))
    (hQ : BoxSupported h Q) (h1 : Q 1 = 0) (s : ℝ) (B : LocalObs (Y \ X) q) :
    let A := regionEmbed (show Y \ X ⊆ Y from Finset.sdiff_subset) q B
    let U := ∑ i ∈ I, T i
    let V := farSum I D T X
    Q (opExp s U A) = ∑ i ∈ I with ¬ Disjoint X (D i),
      ∫ u in (0 : ℝ)..s, opExp (s - u) V (Q (T i (opExp u U A))) := by
  intro A U V
  have hfree : Q (opExp s V A) = 0 := farSum_exp_kill I D hD T hT hQ h1 s B
  have hc (t : ℝ) (R : LocalObs Y q) : Q (opExp t V R) = opExp t V (Q R) :=
    DFunLike.congr_fun (farSum_exp_commute I D hD T hT hQ t) R
  have hint := duhamel_integrable V U A (nearSum I D T X) s
  have hi : Q (∫ u in (0 : ℝ)..s, opExp (s - u) V (nearSum I D T X (opExp u U A))) =
      ∫ u in (0 : ℝ)..s, Q (opExp (s - u) V (nearSum I D T X (opExp u U A))) :=
    (Q.toContinuousLinearMap.intervalIntegral_comp_comm hint).symm
  let f := fun i u => opExp (s - u) V (Q (T i (opExp u U A)))
  have hs := intervalIntegral.integral_finset_sum
    (s := I.filter (fun i => ¬ Disjoint X (D i))) (f := f)
    (fun i _ => nearTerm_integrable I D T X Q s A i)
  rw [show opExp s U A = opExp s V A + _ from duhamel_far_near I D T X s A,
    map_add, hfree, zero_add, hi]
  refine Eq.trans ?_ hs
  apply intervalIntegral.integral_congr
  intro u _
  simp only [hc, nearSum_apply, map_sum, f]

end StationaryStates.Common
