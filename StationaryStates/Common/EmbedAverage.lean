import StationaryStates.Batch18

/-! A fixed smaller Hamiltonian, embedded by tensoring with the identity. -/
noncomputable section
namespace StationaryStates.Common

open Matrix MeasureTheory

variable {Ω : Type} [DecidableEq Ω] {X Y : Finset Ω} (h : X ⊆ Y) (q : ℕ)

section Evolution
open scoped Matrix.Norms.Operator

theorem regionEmbed_exp (A : LocalObs X q) :
    regionEmbed h q (NormedSpace.exp A) = NormedSpace.exp (regionEmbed h q A) :=
  NormedSpace.map_exp (regionEmbed h q)
    (regionEmbed h q).toAlgHom.toLinearMap.continuous_of_finiteDimensional A

theorem regionEmbed_evolution (H : LocalObs X q) (t : ℝ) (A : LocalObs X q) :
    regionEmbed h q (boxEvolution H t A) =
      boxEvolution (regionEmbed h q H) t (regionEmbed h q A) := by
  simp only [boxEvolution, map_mul, regionEmbed_exp, map_smul]

end Evolution

open scoped Matrix.Norms.Elementwise

theorem regionEmbed_integral (f : ℝ → LocalObs X q) (hf : Integrable f volume) :
    regionEmbed h q (∫ s, f s) = ∫ s, regionEmbed h q (f s) := by
  let e := ((regionEmbed h q).toAlgHom.toLinearMap.restrictScalars ℝ).toContinuousLinearMap
  exact (e.integral_comp_comm hf).symm

theorem regionEmbed_average (H : LocalObs X q) (hH : H.IsHermitian) (φ : ℝ → ℂ)
    (hφ : Integrable φ volume) (A : LocalObs X q) :
    regionEmbed h q (boxAverage H φ A) =
      boxAverage (regionEmbed h q H) φ (regionEmbed h q A) := by
  rw [boxAverage, regionEmbed_integral h q _ (boxEvolution_weighted_integrable H hH φ hφ A)]
  simp only [map_smul, regionEmbed_evolution, boxAverage]

end StationaryStates.Common
