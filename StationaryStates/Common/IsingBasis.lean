import StationaryStates.Common.IsingEnergy

/-! The original time-domain finite generator on diagonal observables. -/
noncomputable section
namespace StationaryStates.Common
open Matrix
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder

variable {ι : Type} [Fintype ι] [DecidableEq ι]

variable (β κ : ℝ) (E : ι → ℝ) (p : ι → ι) (hp : Function.Injective p)
    (v : ι → ℂ) (hv : ∀ i, star (v i) * v i = 1) (S : Bool → Obs ι)
    (hX : S false = isingPerm p (fun _ => 1)) (hZ : S true = isingPerm id v)

include hp hv hX hZ in
theorem timeGen_ising (hκ : 0 < κ) (H : Obs ι) (hH : H.IsHermitian)
    (he : H = diagonal (fun i => (E i : ℂ))) (f : ι → ℂ) :
    timeGen β κ hκ H hH S (diagonal f) =
      diagonal (fun i => (isingRate β κ (E (p i)-E i) : ℂ) * (f (p i)-f i)) := by
  have hu (A : Obs ι) : basisChange 1 A = A := by
    rw [basisChange_apply]
    simp
  have h := timeGen_basis β κ hκ H hH E 1 ((hu H).trans he) S (diagonal f)
  simp only [hu] at h
  exact h.trans (energyGen_ising β κ E p hp v hv S hX hZ f)

end StationaryStates.Common
