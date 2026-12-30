import StationaryStates.Common.IsingBasis
import StationaryStates.Common.IsingGenerate

/-! The actual finite Ising generator. At a boundary site the rate
uses the finite Hamiltonian difference, without any exterior bonds. -/
noncomputable section
namespace StationaryStates.Common
open Matrix
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder

variable (β κ J : ℝ) (hκ : 0 < κ)
    {Y : Finset (Fin 2 → ℤ)} {x : Fin 2 → ℤ} (hx : x ∈ Y)

def isingSystem : FiniteSystem 2 2 :=
  lindbladSystem 2 β κ hκ (isingInteraction J) (isingInteraction_hermitian J) isingCouplings

def isingEnergyChange (σ : Config Y 2) :=
  isingEnergy J Y (isingFlip (⟨x,hx⟩ : ↥Y) σ) - isingEnergy J Y σ

theorem isingSystem_diagonal (f : Config Y 2 → ℂ) :
    isingSystem β κ J hκ Y Y x (diagonal f) =
      diagonal (fun σ => (isingRate β κ (isingEnergyChange J hx σ) : ℂ) *
        (f (isingFlip (⟨x,hx⟩ : ↥Y) σ)-f σ)) := by
  rw [isingSystem, lindbladSystem_valid _ _ _ _ _ _ _ (Finset.Subset.refl Y) hx]
  let H := boxHamiltonian Y 2 (isingInteraction J)
  have hH : H.IsHermitian := boxHamiltonian_hermitian Y 2 _ (isingInteraction_hermitian J)
  let S := fun a => regionEmbed (Finset.singleton_subset_iff.mpr hx) 2 (isingCouplings x a)
  let W := fun a => regionEmbed (Finset.Subset.refl Y) 2 (S a)
  let H' := regionEmbed (Finset.Subset.refl Y) 2 H
  have hH' : H'.IsHermitian := regionEmbed_hermitian _ _ H hH
  have he : H' = diagonal (fun σ => (isingEnergy J Y σ : ℂ)) :=
    (regionEmbed_self Y H).trans (isingHamiltonian_diagonal J Y)
  let v := fun σ : Config Y 2 => (isingSign (σ ⟨x,hx⟩) : ℂ)
  have hv (σ : Config Y 2) : star (v σ) * v σ = 1 := by
    rw [Complex.star_def]
    unfold v
    rw [Complex.conj_ofReal, ← Complex.ofReal_mul, isingSign_square, Complex.ofReal_one]
  exact timeGen_ising β κ (isingEnergy J Y) _ (isingFlip_self (⟨x,hx⟩ : ↥Y)).injective
    v hv W ((regionEmbed_self Y (S false)).trans (isingCouplings_X hx))
    ((regionEmbed_self Y (S true)).trans (isingCouplings_Z hx)) hκ H' hH' he f

end StationaryStates.Common
