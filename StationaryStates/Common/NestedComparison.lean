import StationaryStates.Common.NestedSplit
import StationaryStates.Common.TraceSpectrum
import StationaryStates.Common.NestedBounds

noncomputable section
namespace StationaryStates.Common
open scoped Matrix.Norms.L2Operator
open Filter Topology UniformSpace

open Matrix
open scoped ComplexOrder MatrixOrder
variable {d q : ℕ} [NeZero q]
    (T : FiniteSystem d q) (β : ℝ)
    (Φ : (Z : Finset (Fin d → ℤ)) → LocalObs Z q)
    {D Y : Finset (Fin d → ℤ)} {x : Fin d → ℤ} {R j : ℕ}
variable {e : ℕ → ℝ}

omit [NeZero q] in
theorem nestedEntropy_comparison (hβ : 0 ≤ β)
    (hS : SystemSupport T) (h1 : SystemKillsOne T) (hc : SystemCompatible T)
    (hl : SystemLocality T e) (he : ∀ n, 0 ≤ e n) (hm : Antitone e) (hr : InteractionRange Φ R)
    (h : D ⊆ Y) (hx : x ∈ D) (hj : R+1 ≤ j)
    (hd : ∀ y ∈ Y \ D, (j : ℝ) ≤ dist y x)
    (ρ : Density (Config D q)) (σ : Density (Config Y q))
    (hρ : ∀ A, (σ.mat * regionEmbed h q A).trace = (ρ.mat * A).trace)
    (hlog : 0 ≤ nestedLogTerm T h ρ σ x)
    {b : ℝ} (hb : 0 ≤ b)
    (hX : letI : CStarAlgebra (LocalObs Y q) := {}
          realOscillation (cfc Real.log σ.mat + β • boxHamiltonian Y q Φ) ≤ b)
    (hH : β * ‖nestedEnergy Φ h‖ ≤ b/2) :
    nestedEntropy T β Φ D ρ x - 2*b*e (j-R) ≤ nestedEntropy T β Φ Y σ x := by
  letI : CStarAlgebra (LocalObs Y q) := {}
  let X := cfc Real.log σ.mat + β • boxHamiltonian Y q Φ
  have hA := nestedObservable_bound T h1 hl h hx (by omega : 1 ≤ j) hd X
  have ha : (σ.mat * (T Y Y x X - T Y D x X)).trace.re ≤ e (j-R) * b :=
    (Complex.re_le_norm _).trans ((density_trace_bound σ _).trans
      (hA.trans (mul_le_mul (hm (Nat.sub_le _ _)) hX (realOscillation_nonneg _) (he _))))
  have hg : β * (σ.mat * T Y D x (nestedEnergy Φ h)).trace.re ≤ e (j-R)*(b/2) := by
    have ht := (Complex.re_le_norm _).trans ((density_trace_bound σ _).trans
      (nestedEnergy_bound T Φ hS h1 hl hr h hx hj hd))
    refine (mul_le_mul_of_nonneg_left ht hβ).trans ?_
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left hH (he _)
  have hsplit := nestedEntropy_split T β Φ hc h hx ρ σ hρ
  dsimp only at hsplit
  unfold X at ha
  linarith only [hsplit,ha,hg,hlog,mul_nonneg hb (he (j-R))]

end StationaryStates.Common
