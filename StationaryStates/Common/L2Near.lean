import StationaryStates.Common.L2Duhamel

/-! One step with the contraction hypothesis restricted to the far flow. -/
noncomputable section
namespace StationaryStates.Common

open MeasureTheory
open scoped Matrix.Norms.L2Operator

theorem near_integral_bound {ι : Type} [Fintype ι] [DecidableEq ι]
    (V U Q N : Obs ι →ₗ[ℂ] Obs ι) (A : Obs ι) (s : ℝ) (hs : 0 ≤ s)
    (hV : ∀ t ∈ Set.Icc 0 s, ∀ R, ‖opExp t V R‖ ≤ ‖R‖) :
    ‖∫ u in (0 : ℝ)..s, opExp (s - u) V (Q (N (opExp u U A)))‖ ≤
      ‖Q.toContinuousLinearMap‖ * (∫ u in (0 : ℝ)..s, ‖N (opExp u U A)‖) := by
  refine (left_integral_bound V U A (Q.comp N) s hs hV).trans ?_
  rw [← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_mono_on hs (l2_flow_integrable U A (Q.comp N) s).norm
    ((l2_flow_integrable U A N s).norm.const_mul _) ?_
  exact fun u _ => Q.toContinuousLinearMap.le_opNorm (N (opExp u U A))

variable {Ω ι : Type} [DecidableEq Ω] {X Y : Finset Ω} {h : X ⊆ Y} {q : ℕ}
variable (I : Finset ι) (D : ι → Finset Ω) (hD : ∀ i, D i ⊆ Y)
variable (T : ι → LocalObs Y q →ₗ[ℂ] LocalObs Y q)
variable {Q : LocalObs Y q →ₗ[ℂ] LocalObs Y q}
variable (hT : ∀ i ∈ I, BoxSupported (hD i) (T i)) (hQ : BoxSupported h Q) (h1 : Q 1 = 0)
include hD hT hQ h1

theorem duhamel_near_l2 (s : ℝ) (B : LocalObs (Y \ X) q) :
    let A := regionEmbed (show Y \ X ⊆ Y from Finset.sdiff_subset) q B
    let U := ∑ i ∈ I, T i
    let V := farSum I D T X
    Q (opExp s U A) = ∑ i ∈ I with ¬ Disjoint X (D i),
      ∫ u in (0 : ℝ)..s, opExp (s - u) V (Q (T i (opExp u U A))) := by
  intro A U V
  refine Eq.trans (duhamel_near I D hD T hT hQ h1 s B) ?_
  apply Finset.sum_congr rfl
  intro i _
  exact (entry_interval_transfer (E := LocalObs Y q) (ContinuousLinearMap.id ℂ (LocalObs Y q))
    (nearTerm_integrable I D T X Q s A i)).2.symm

/-- A L876. The index filter is N(X). There is no bound assumed on U. -/
theorem near_step_bound (s : ℝ) (hs : 0 ≤ s) (B : LocalObs (Y \ X) q)
    (hV : ∀ t ∈ Set.Icc 0 s, ∀ R, ‖opExp t (farSum I D T X) R‖ ≤ ‖R‖) :
    let A := regionEmbed (show Y \ X ⊆ Y from Finset.sdiff_subset) q B
    let U := ∑ i ∈ I, T i
    ‖Q (opExp s U A)‖ ≤ ‖Q.toContinuousLinearMap‖ *
      ∑ i ∈ I with ¬ Disjoint X (D i), ∫ u in (0 : ℝ)..s, ‖T i (opExp u U A)‖ := by
  intro A U
  refine (le_of_eq (congrArg norm (duhamel_near_l2 I D hD T hT hQ h1 s B))).trans ?_
  refine (norm_sum_le _ _).trans ?_
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ =>
    near_integral_bound (farSum I D T X) U Q (T i) A s hs hV

end StationaryStates.Common
