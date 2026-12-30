import StationaryStates.Common.PropagationInput
import StationaryStates.Common.PropagationSets
import StationaryStates.Common.PropagationTime

/-! Integrate one term, then count only the indices meeting the current support. -/
noncomputable section
namespace StationaryStates.Common

open MeasureTheory
open scoped Matrix.Norms.L2Operator

variable {Ω ι : Type} [DecidableEq Ω] {X R Y : Finset Ω} {h : X ⊆ Y} {q : ℕ}
variable (I : Finset ι) (D : ι → Finset Ω) (hD : ∀ i, D i ⊆ Y)
variable (T : ι → LocalObs Y q →ₗ[ℂ] LocalObs Y q)
variable {Q : LocalObs Y q →ₗ[ℂ] LocalObs Y q}

theorem propagation_integral_le (m a s : ℝ) (b n : ℕ) (hs : 0 ≤ s) (f : ℝ → ℝ)
    (hf : IntervalIntegrable f volume 0 s)
    (hbound : ∀ u ∈ Set.Icc 0 s, f u ≤ m * a * (b : ℝ)^n * propagationWeight m u n) :
    (∫ u in (0 : ℝ)..s, f u) ≤ a * (b : ℝ)^n * propagationWeight m s (n+1) := by
  refine (intervalIntegral.integral_mono_on hs hf
    ((propagationWeight_integrable m s n).const_mul _) hbound).trans_eq ?_
  rw [intervalIntegral.integral_const_mul, ← propagationWeight_integral]
  ring

variable (hT : ∀ i ∈ I, BoxSupported (hD i) (T i)) (hQ : BoxSupported h Q) (h1 : Q 1 = 0)
include hD hT hQ h1

theorem propagation_advance (hR : R ⊆ Y) (hd : Disjoint X R) (s : ℝ) (hs : 0 ≤ s)
    (B : LocalObs R q) (hV : ∀ t ∈ Set.Icc 0 s, ∀ P, ‖opExp t (farSum I D T X) P‖ ≤ ‖P‖)
    (m : ℝ) (b n : ℕ)
    (hchild : ∀ i ∈ nearIndices I D X, ∀ u ∈ Set.Icc 0 s,
      ‖T i (opExp u (∑ j ∈ I, T j) (regionEmbed hR q B))‖ ≤
        m * ‖regionEmbed hR q B‖ * (b : ℝ)^n * propagationWeight m u n) :
    let A := regionEmbed hR q B
    let U := ∑ i ∈ I, T i
    ‖Q (opExp s U A)‖ ≤ ‖Q.toContinuousLinearMap‖ * ‖A‖ * (nearIndices I D X).card *
      (b : ℝ)^n * propagationWeight m s (n+1) := by
  intro A U
  refine (propagation_step I D hD T hT hQ h1 hR hd s hs B hV).trans ?_
  have hb : (∑ i ∈ nearIndices I D X, ∫ u in (0 : ℝ)..s, ‖T i (opExp u U A)‖) ≤
      ∑ _i ∈ nearIndices I D X, ‖A‖ * (b : ℝ)^n * propagationWeight m s (n+1) :=
    Finset.sum_le_sum fun i hi => propagation_integral_le m ‖A‖ s b n hs _
      (l2_flow_integrable U A (T i) s).norm (hchild i hi)
  refine (mul_le_mul_of_nonneg_left hb (norm_nonneg Q.toContinuousLinearMap)).trans_eq ?_
  rw [Finset.sum_const, nsmul_eq_mul]
  ring

end StationaryStates.Common
