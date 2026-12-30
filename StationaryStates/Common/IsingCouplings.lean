import StationaryStates.Common.IsingHamiltonian

/-! The Pauli X,Z pair as actual singleton observables, transported
without changing the spin labels. -/
noncomputable section
namespace StationaryStates.Common
open Matrix
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder

def isingCouplings (x : Fin 2 → ℤ) (a : Bool) : LocalObs {x} 2 :=
  singleAlgebra x 2 (if a then probeZ else spinFlip)

theorem isingCouplings_hermitian (x : Fin 2 → ℤ) (a : Bool) :
    (isingCouplings x a).IsHermitian := by
  have h : (if a then probeZ else spinFlip).IsHermitian := by
    split
    · exact probeZ_hermitian
    · ext i j : 2
      simp [spinFlip, eq_comm]
  rw [Matrix.IsHermitian, isingCouplings, ← Matrix.star_eq_conjTranspose,
    ← map_star, Matrix.star_eq_conjTranspose, h.eq]

theorem isingCouplings_translates : SiteTranslates isingCouplings := by
  intro x a
  ext σ τ : 2
  rfl

theorem isingCouplings_X {Y : Finset (Fin 2 → ℤ)} {x : Fin 2 → ℤ} (hx : x ∈ Y) :
    regionEmbed (Finset.singleton_subset_iff.mpr hx) 2 (isingCouplings x false) =
      isingPerm (isingFlip (⟨x,hx⟩ : ↥Y)) (fun _ => 1) := by
  classical
  ext σ τ : 2
  rw [regionEmbed_apply, isingPerm, Matrix.of_apply]
  simp only [isingFlip_iff]
  change (if AgreeOff {x} σ τ then spinFlip (σ ⟨x,hx⟩) (τ ⟨x,hx⟩) else 0) = _
  by_cases h : AgreeOff {x} σ τ
  · simp [h, spinFlip]
  · simp [h]

theorem isingCouplings_Z {Y : Finset (Fin 2 → ℤ)} {x : Fin 2 → ℤ} (hx : x ∈ Y) :
    regionEmbed (Finset.singleton_subset_iff.mpr hx) 2 (isingCouplings x true) =
      isingPerm id (fun σ : Config Y 2 => (isingSign (σ ⟨x,hx⟩) : ℂ)) := by
  classical
  ext σ τ : 2
  rw [regionEmbed_apply, isingPerm, Matrix.of_apply]
  change (if AgreeOff {x} σ τ then probeZ (σ ⟨x,hx⟩) (τ ⟨x,hx⟩) else 0) =
    if σ = τ then (isingSign (τ ⟨x,hx⟩) : ℂ) else 0
  by_cases h : AgreeOff {x} σ τ
  · simp only [if_pos h, isingAgree_eq_iff ⟨x,hx⟩ h]
    generalize σ ⟨x,hx⟩ = i
    generalize τ ⟨x,hx⟩ = j
    fin_cases i <;> fin_cases j <;> norm_num [probeZ, isingSign]
  · have he : σ ≠ τ := by rintro rfl; exact h (fun _ _ => rfl)
    rw [if_neg h, if_neg he]

end StationaryStates.Common
