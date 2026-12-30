import StationaryStates.Common.FluxSplit

/-! B Lemma 4.2(b) in the original frame, including singular states,
arbitrary real β, and empty finite coupling families. -/

noncomputable section
namespace StationaryStates.Common
open Matrix MeasureTheory
open scoped Matrix.Norms.Elementwise ComplexOrder MatrixOrder

variable {ι : Type} [Fintype ι] [DecidableEq ι]


variable (β κ : ℝ) (hκ : 0 < κ) (H : Obs ι) (hH : H.IsHermitian)

include hκ hH in
theorem flux_integral (A : Obs ι) (hA : A.IsHermitian) (ρ : Density ι) :
    let L := fun u => boxJump β κ u H A
    let f := fun u => kKernel β u • ((L u)ᴴ * halfDifference ρ (L u)) +
      star (kKernel β u) • (halfDifference ρ (L u) * L u)
    Integrable f volume ∧
      (∫ u, f u) = halfDifferenceCLM ρ (∫ u, fluxSquare β κ H A u) := by
  intro L f
  let Q := CFC.sqrt ρ.mat
  let X := fluxSlice (fun v => star (kKernel β v)) β κ H A Q
  let Y := fluxSlice (kKernel β) (-β) κ H A Q
  let D := halfDifferenceCLM ρ
  have hX : Integrable X volume :=
    (fluxSlice_integral β κ hκ H hH _ (kKernel_star_integrable β) A Q).1
  have hY : Integrable Y volume :=
    (fluxSlice_integral (-β) κ hκ H hH _ (kKernel_integrable β) A Q).1
  have he : f = fun u => D (fluxSquare β κ H A u) + X u - Y u := by
    funext u
    dsimp only [f, L, D, X, Y, fluxSquare, fluxSlice, Q]
    rw [flux_split, boxJump_adjoint β κ hκ H hH u A hA]
  have hi := fluxSquare_integrable β κ H hH A
  have hd := D.integrable_comp hi
  rw [he]
  refine ⟨(hd.add hX).sub hY, ?_⟩
  have hc : (∫ u, X u) = ∫ u, Y u := fluxSlice_cancel β κ hκ H hH A Q
  have hx : Integrable (fun u => D (fluxSquare β κ H A u) + X u) volume := hd.add hX
  dsimp only
  rw [integral_sub hx hY, integral_add hd hX, hc, add_sub_cancel_right,
    D.integral_comp_comm hi]

include hκ hH in
theorem lemma42b_integrable (A : Obs ι) (hA : A.IsHermitian) (ρ : Density ι) :
    let L := fun u => boxJump β κ u H A
    Integrable (fun u => kKernel β u • ((L u)ᴴ * halfDifference ρ (L u)) +
      star (kKernel β u) • (halfDifference ρ (L u) * L u)) volume :=
  (flux_integral β κ hκ H hH A hA ρ).1

include hκ hH in
theorem lemma42b {α : Type} [Fintype α] (S : α → Obs ι) (hS : ∀ a, (S a).IsHermitian)
    (ρ : Density ι) :
    let L := fun a u => boxJump β κ u H (S a)
    halfDifference ρ (boxK β κ H S) =
      ∑ a, ∫ u, kKernel β u • ((L a u)ᴴ * halfDifference ρ (L a u)) +
        star (kKernel β u) • (halfDifference ρ (L a u) * L a u) := by
  change halfDifferenceCLM ρ (boxK β κ H S) = _
  rw [boxK_fluxSquare β κ H hH S, map_sum]
  exact Finset.sum_congr rfl fun a _ => (flux_integral β κ hκ H hH (S a) (hS a) ρ).2.symm

end StationaryStates.Common
