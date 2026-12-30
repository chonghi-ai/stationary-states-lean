import StationaryStates.Common.IsingGenerator
import StationaryStates.Common.IsingExponential

/-! The contraction semigroup leaves the norm closure of the cylinders
invariant. Its restriction realizes the stated spin system. -/
noncomputable section
namespace StationaryStates.Common
open Matrix
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder

variable (β κ J : ℝ) (hκ : 0 < κ)
    {Y : Finset (Fin 2 → ℤ)} {x : Fin 2 → ℤ} (hx : x ∈ Y)

variable {P : ℝ → QuasiLocal 2 2 →L[ℂ] QuasiLocal 2 2}
    (hp : QuasiDynamics (isingSystem β κ J hκ) P)
include hp

theorem isingDynamics_cylinder (Y : Finset (Fin 2 → ℤ)) (f : Config Y 2 → ℂ)
    {t : ℝ} (ht : 0 ≤ t) : P t (isingCylinder Y f) ∈ isingDiagonal := by
  have hclosed : IsClosed isingDiagonal := isClosed_closure
  rw [← hclosed.closure_eq, Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨H,hY,he⟩ := (hp.2.1 Y (diagonal f) t ht ε hε).exists
  refine ⟨_,isingExp_bulk β κ J hκ H hY t f,?_⟩
  rw [dist_comm, dist_eq_norm]
  exact he t ⟨ht,le_rfl⟩

theorem isingDynamics_diagonal {t : ℝ} (ht : 0 ≤ t) :
    Set.MapsTo (P t) isingDiagonal isingDiagonal := by
  have hclosed : IsClosed isingDiagonal := isClosed_closure
  refine closure_minimal ?_ (hclosed.preimage (P t).continuous)
  rintro _ ⟨Z,g,rfl⟩
  exact isingDynamics_cylinder β κ J hκ hp Z g ht

theorem isingSpinFlipFlow : SpinFlipFlow P J (isingRate β κ) :=
  spinFlipFlow_of_generator β κ J hκ P hp (fun _ ht => isingDynamics_diagonal β κ J hκ hp ht)
    (isingGenerator_eval β κ J hκ)

end StationaryStates.Common
