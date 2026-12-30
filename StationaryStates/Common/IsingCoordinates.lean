import StationaryStates.Common.IsingNorm

/-! The single-spin Z generators and their joint spectral projections
inside the cylinder algebra. -/
noncomputable section
namespace StationaryStates.Common
open Matrix
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder

def isingGlobalZ (x : Fin 2 → ℤ) : QuasiLocal 2 2 :=
  regionToAmbient (quasiInclusion 2 2) {x} (isingCouplings x true)

def isingCylinderAlg (Y : Finset (Fin 2 → ℤ)) :
    (Config Y 2 → ℂ) →ₐ[ℂ] QuasiLocal 2 2 :=
  (regionToAmbient (quasiInclusion 2 2) Y).toAlgHom.comp (diagonalAlgHom ℂ)

theorem isingCylinderAlg_apply (Y : Finset (Fin 2 → ℤ)) (f : Config Y 2 → ℂ) :
    isingCylinderAlg Y f = isingCylinder Y f := rfl

variable {Y : Finset (Fin 2 → ℤ)}

def isingCoordinate (i : ↥Y) (σ : Config Y 2) : ℂ := isingSign (σ i)

theorem isingCoordinate_eq (i : ↥Y) :
    isingCylinder Y (isingCoordinate i) = isingGlobalZ i.val := by
  let h := Finset.singleton_subset_iff.mpr i.property
  rw [isingGlobalZ, ← regionToAmbient_comp _ quasiInclusion_comp h,
    isingCouplings_Z i.property, isingCylinder]
  congr 1
  ext σ τ : 2
  by_cases he : σ = τ
  · subst τ
    simp [isingPerm,isingCoordinate]
  · simp [isingPerm, he]

theorem isingCoordinate_indicator (D : Subalgebra ℂ (Config Y 2 → ℂ))
    (h : ∀ i, isingCoordinate i ∈ D) (i : ↥Y) (v : Fin 2) :
    (fun σ : Config Y 2 => if σ i = v then (1:ℂ) else 0) ∈ D := by
  have he : (fun σ : Config Y 2 => if σ i = v then (1:ℂ) else 0) =
      (2:ℂ)⁻¹ • (1 + (isingSign v : ℂ) • isingCoordinate i) := by
    funext σ
    simp only [Pi.smul_apply, Pi.add_apply, Pi.one_apply, isingCoordinate, smul_eq_mul]
    generalize σ i = b
    fin_cases b <;> fin_cases v <;> norm_num [isingSign]
  rw [he]
  exact D.smul_mem (D.add_mem D.one_mem (D.smul_mem (h i) _)) _

theorem isingCoordinate_projector (D : Subalgebra ℂ (Config Y 2 → ℂ))
    (h : ∀ i, isingCoordinate i ∈ D) (σ : Config Y 2) :
    (fun τ : Config Y 2 => if τ = σ then (1:ℂ) else 0) ∈ D := by
  have he : (fun τ : Config Y 2 => if τ = σ then (1:ℂ) else 0) =
      ∏ i : ↥Y, fun τ : Config Y 2 => if τ i = σ i then (1:ℂ) else 0 := by
    funext τ
    rw [Finset.prod_apply, Finset.prod_ite_zero]
    simp only [Finset.mem_univ, forall_const, Finset.prod_const_one, funext_iff]
  rw [he]
  exact D.prod_mem (fun i _ => isingCoordinate_indicator D h i (σ i))

theorem isingCoordinate_span (D : Subalgebra ℂ (Config Y 2 → ℂ))
    (h : ∀ i, isingCoordinate i ∈ D) (f : Config Y 2 → ℂ) : f ∈ D := by
  have he : f = ∑ σ : Config Y 2, f σ •
      (fun τ : Config Y 2 => if τ = σ then (1:ℂ) else 0) := by
    funext τ
    simp [Finset.sum_apply, smul_eq_mul, mul_ite]
  rw [he]
  exact D.sum_mem (fun σ _ => D.smul_mem (isingCoordinate_projector D h σ) _)

end StationaryStates.Common
