import StationaryStates.Common.OrbitToricInteraction
import StationaryStates.Common.IsingGenerate

/-! The four Pauli generators of the two qubits at a lattice site.
The two one-qubit expansions produce every tensor matrix unit. -/
noncomputable section
namespace StationaryStates.Common
open scoped Matrix.Norms.L2Operator
open Matrix
open scoped Kronecker

def toricCouplings (x : ToricSite) (a : Bool × Bool) : LocalObs {x} 4 :=
  singleAlgebra x 4 (toricQubit a.1 (toricPauli a.2))

theorem toricCouplings_translates : SiteTranslates toricCouplings := by
  intro x a
  ext σ τ : 2
  rfl

theorem toricCouplings_hermitian (x : ToricSite) (a : Bool × Bool) :
    (toricCouplings x a).IsHermitian := by
  change star (toricCouplings x a) = toricCouplings x a
  rw [toricCouplings,← map_star,← map_star,toricPauli_star]

theorem toricPauli_generate (D : Subalgebra ℂ (Obs (Fin 2)))
    (h : ∀ b, toricPauli b ∈ D) (A : Obs (Fin 2)) : A ∈ D := by
  have hx : spinFlip ∈ D := h true
  have he : toricPauli false = probeZ := by
    ext i j : 2
    fin_cases i <;> fin_cases j <;> norm_num [toricPauli,probeZ]
  have hz : probeZ ∈ D := he ▸ h false
  rw [ising_pauli_expansion A]
  exact D.add_mem (D.add_mem (D.add_mem (D.smul_mem D.one_mem _) (D.smul_mem hz _))
    (D.smul_mem hx _)) (D.smul_mem (D.mul_mem hz hx) _)

theorem toricQubit_generate (D : Subalgebra ℂ (Obs (Fin 2 × Fin 2)))
    (h₁ : ∀ A, leftEmbed (Fin 2) (Fin 2) A ∈ D)
    (h₂ : ∀ B, rightEmbed (Fin 2) (Fin 2) B ∈ D) (C : Obs (Fin 2 × Fin 2)) : C ∈ D := by
  rw [Matrix.matrix_eq_sum_single C]
  refine D.sum_mem fun i _ => D.sum_mem fun j _ => ?_
  obtain ⟨i,k⟩ := i
  obtain ⟨j,l⟩ := j
  let A := Matrix.single i j (C (i,k) (j,l))
  let B := Matrix.single k l (1 : ℂ)
  have h := D.mul_mem (h₁ A) (h₂ B)
  change A ⊗ₖ (1 : Obs (Fin 2)) * (1 : Obs (Fin 2)) ⊗ₖ B ∈ D at h
  rw [← mul_kronecker_mul,Matrix.mul_one,Matrix.one_mul] at h
  unfold A B at h
  rwa [single_kronecker_single,mul_one] at h

theorem toricCouplings_generate (x : ToricSite) :
    Algebra.adjoin ℂ (Set.range (toricCouplings x)) = ⊤ := by
  let S := Algebra.adjoin ℂ (Set.range (toricCouplings x))
  have hs (i b : Bool) : toricCouplings x (i,b) ∈ S :=
    Algebra.subset_adjoin (show toricCouplings x (i,b) ∈ Set.range (toricCouplings x)
      from ⟨(i,b),rfl⟩)
  let D := S.comap (singleAlgebra x 4).toAlgEquiv.toAlgHom
  let E := D.comap (fromCoords toricCoords).toAlgEquiv.toAlgHom
  have hd (i : Bool) (A : Obs (Fin 2)) : toricQubit i A ∈ D :=
    toricPauli_generate (D.comap (toricQubit i).toAlgHom) (hs i) A
  apply top_unique
  intro M _
  obtain ⟨N,rfl⟩ := (singleAlgebra x 4).surjective M
  obtain ⟨A,rfl⟩ := (fromCoords toricCoords).surjective N
  exact toricQubit_generate E (hd false) (hd true) A

end StationaryStates.Common
