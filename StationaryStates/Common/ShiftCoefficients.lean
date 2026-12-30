import StationaryStates.Common.ShiftEmbed

/-! The spin permutation commutes with real-time evolution, the Bochner integral and both drift terms. -/

noncomputable section
namespace StationaryStates.Common

open Filter
open scoped Matrix.Norms.Elementwise Topology

variable {d q : ℕ} {D W Z : Finset (Fin d → ℤ)} {v w x : Fin d → ℤ}

open Matrix MeasureTheory

variable {α : Type} [Fintype α] (v : Fin d → ℤ) (β κ : ℝ) (hκ : 0 < κ)
    (H : LocalObs D q) (hH : H.IsHermitian) (S : α → LocalObs D q)

theorem shiftEvolution (t : ℝ) (A : LocalObs D q) :
    interactionTransport D (-v) q (boxEvolution H t A) =
      boxEvolution (interactionTransport D (-v) q H) t (interactionTransport D (-v) q A) := by
  rw [relativePhase_evolution, relativePhase_evolution, map_mul, map_mul, shiftPhase, shiftPhase]

theorem shiftIntegral (f : ℝ → LocalObs D q) (hf : Integrable f volume) :
    interactionTransport D (-v) q (∫ s, f s) = ∫ s, interactionTransport D (-v) q (f s) := by
  let f₀ := (interactionTransport D (-v) q).toAlgEquiv.toLinearEquiv.toLinearMap
  let f₁ := (f₀.restrictScalars ℝ).toContinuousLinearMap
  exact (f₁.integral_comp_comm hf).symm

include hH

theorem shiftAverage (φ : ℝ → ℂ) (hφ : Integrable φ volume) (A : LocalObs D q) :
    interactionTransport D (-v) q (boxAverage H φ A) =
      boxAverage (interactionTransport D (-v) q H) φ (interactionTransport D (-v) q A) := by
  rw [boxAverage, shiftIntegral v _ (boxEvolution_weighted_integrable H hH φ hφ A)]
  simp only [map_smul, shiftEvolution, boxAverage]

include hκ

theorem shiftJump (s : ℝ) (A : LocalObs D q) :
    interactionTransport D (-v) q (boxJump β κ s H A) =
      boxJump β κ s (interactionTransport D (-v) q H) (interactionTransport D (-v) q A) := by
  rw [boxJump, boxJump, shiftEvolution,
    shiftAverage v H hH _ (fKernel_integrable β κ hκ)]

theorem shiftBoxX :
    interactionTransport D (-v) q (boxX β κ H S) =
      boxX β κ (interactionTransport D (-v) q H) (fun a => interactionTransport D (-v) q (S a)) := by
  simp only [boxX, map_sum, map_mul, ← Matrix.star_eq_conjTranspose, map_star,
    shiftJump v β κ hκ H hH]

theorem shiftBoxK :
    interactionTransport D (-v) q (boxK β κ H S) =
      boxK β κ (interactionTransport D (-v) q H) (fun a => interactionTransport D (-v) q (S a)) := by
  rw [boxK, boxK, shiftAverage v H hH _ (kKernel_integrable β), shiftBoxX v β κ hκ H hH]

theorem shiftTimeGen (H' : LocalObs (shiftRegion v D) q) (hH' : H'.IsHermitian)
    (S' : α → LocalObs (shiftRegion v D) q)
    (hmap : interactionTransport D (-v) q H = H')
    (hs : ∀ a, interactionTransport D (-v) q (S a) = S' a) (A : LocalObs D q) :
    interactionTransport D (-v) q (timeGen β κ hκ H hH S A) =
      timeGen β κ hκ H' hH' S' (interactionTransport D (-v) q A) := by
  have hj (a : α) := shiftIntegral v _ (boxJump_obs_integrable β κ hκ H hH (S a) A)
  simp only [timeGen_apply, map_sub, map_sum, hj]
  simp only [map_smul, map_mul, ← Matrix.star_eq_conjTranspose, map_star, shiftBoxK v β κ hκ H hH,
    shiftJump v β κ hκ H hH, hmap, hs]

end StationaryStates.Common
