import StationaryStates.Common.UcpDlrCover
import StationaryStates.Common.IsingHamiltonian

/-! Entire continuation by individual matrix entries in the configuration
basis. No choice of eigenvectors in degenerate subspaces is needed. -/
noncomputable section
namespace StationaryStates.Common
open Matrix
open scoped Matrix.Norms.L2Operator
variable {ι : Type} [Fintype ι] [DecidableEq ι] (E : ι → ℝ) (A : Obs ι)

def dlrOrbit (E : ι → ℝ) (A : Obs ι) (z : ℂ) : Obs ι :=
  Matrix.of fun i j => Complex.exp (Complex.I * z * ((E i - E j : ℝ) : ℂ)) * A i j

omit [Fintype ι] [DecidableEq ι] in
theorem dlrOrbit_zero : dlrOrbit E A 0 = A := by
  ext i j : 2
  simp [dlrOrbit]

omit [Fintype ι] [DecidableEq ι] in
theorem dlrOrbit_imaginary (β : ℝ) (i j : ι) :
    dlrOrbit E A ((β:ℂ)*Complex.I) i j = (Real.exp (-β*(E i - E j)) : ℂ) * A i j := by
  have hi : Complex.I * ((β:ℂ)*Complex.I) = -(β:ℂ) := by
    rw [mul_left_comm,Complex.I_mul_I,mul_neg_one]
  rw [dlrOrbit,Matrix.of_apply,hi,Complex.ofReal_exp,Complex.ofReal_mul,Complex.ofReal_neg]

omit [Fintype ι] in
theorem dlrOrbit_diagonal (f : ι → ℂ) (z : ℂ) :
    dlrOrbit E (diagonal f) z = diagonal f := by
  ext i j : 2
  by_cases h : i = j
  · subst j; simp [dlrOrbit]
  · simp [dlrOrbit,diagonal_apply_ne _ h]

theorem dlrOrbit_differentiable : Differentiable ℂ (dlrOrbit E A) := by
  have he : dlrOrbit E A = fun z => ∑ i, ∑ j,
      (Complex.exp (Complex.I * z * ((E i - E j : ℝ) : ℂ)) * A i j) •
        (Matrix.single i j 1 : Obs ι) := by
    funext z
    simp only [Matrix.smul_single,smul_eq_mul,mul_one]
    exact Matrix.matrix_eq_sum_single (dlrOrbit E A z)
  rw [he]
  fun_prop

theorem dlrOrbit_real (H : Obs ι) (hH : H = diagonal (fun i => (E i : ℂ))) (t : ℝ) :
    boxEvolution H t A = dlrOrbit E A t := by
  have hu (B : Obs ι) : basisChange 1 B = B := by rw [basisChange_apply]; simp
  ext i j : 2
  have ht := boxEvolution_entry H E 1 ((hu H).trans hH) t A i j
  simpa only [hu] using ht

variable (J : ℝ) {X Y : Finset (Fin 2 → ℤ)} (h : DlrCover 1 X Y) (B : LocalObs X 2)

def dlrPath (J : ℝ) (h : DlrCover 1 X Y) (B : LocalObs X 2) (z : ℂ) : QuasiLocal 2 2 :=
  regionToAmbient (quasiInclusion 2 2) Y (dlrOrbit (isingEnergy J Y) (regionEmbed h.subset 2 B) z)

theorem dlrPath_zero :
    dlrPath J h B 0 = regionToAmbient (quasiInclusion 2 2) X B := by
  rw [dlrPath,dlrOrbit_zero,regionToAmbient_comp _ quasiInclusion_comp]

theorem dlrPath_real (t : ℝ) :
    let I := quasiInclusion 2 2
    thermalLimit I (isingInteraction J) (regionToAmbient I X B) t = dlrPath J h B t := by
  intro I
  rw [dlr_thermal _ (isingInteraction_range J) (isingInteraction_commutes J) h,
    dlrOrbit_real _ _ _ (isingHamiltonian_diagonal J Y)]
  rfl

theorem dlrPath_differentiable : Differentiable ℂ (dlrPath J h B) := by
  let L := (regionToAmbient (quasiInclusion 2 2) Y).toAlgHom.toLinearMap.toContinuousLinearMap
  exact L.differentiable.comp (dlrOrbit_differentiable (isingEnergy J Y) (regionEmbed h.subset 2 B))

end StationaryStates.Common
