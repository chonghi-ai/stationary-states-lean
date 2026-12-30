import StationaryStates.Common.IsingCouplings

/-! The two couplings generate the entire one-site algebra. Four
terms suffice, one of them the product ZX. -/
noncomputable section
namespace StationaryStates.Common
open Matrix
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder

theorem ising_pauli_expansion (A : Obs (Fin 2)) :
    A = ((A 0 0+A 1 1)/2) • (1 : Obs (Fin 2)) + ((A 0 0-A 1 1)/2) • probeZ +
      ((A 0 1+A 1 0)/2) • spinFlip + ((A 0 1-A 1 0)/2) • (probeZ * spinFlip) := by
  ext i j : 2
  fin_cases i <;> fin_cases j <;>
    norm_num [probeZ, spinFlip, Matrix.vecHead, Matrix.vecTail, Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply] <;> ring

theorem isingCouplings_generate (x : Fin 2 → ℤ) :
    Algebra.adjoin ℂ (Set.range (isingCouplings x)) = ⊤ := by
  let D := Algebra.adjoin ℂ (Set.range (isingCouplings x))
  have hx : singleAlgebra x 2 spinFlip ∈ D :=
    Algebra.subset_adjoin (show singleAlgebra x 2 spinFlip ∈ Set.range (isingCouplings x)
      from ⟨false,rfl⟩)
  have hz : singleAlgebra x 2 probeZ ∈ D :=
    Algebra.subset_adjoin (show singleAlgebra x 2 probeZ ∈ Set.range (isingCouplings x)
      from ⟨true,rfl⟩)
  apply top_unique
  intro M _
  obtain ⟨A,rfl⟩ := (singleAlgebra x 2).surjective M
  let B := D.comap (singleAlgebra x 2).toAlgEquiv.toAlgHom
  have hX : spinFlip ∈ B := hx
  have hZ : probeZ ∈ B := hz
  change A ∈ B
  rw [ising_pauli_expansion A]
  exact B.add_mem (B.add_mem (B.add_mem (B.smul_mem B.one_mem _) (B.smul_mem hZ _))
    (B.smul_mem hX _)) (B.smul_mem (B.mul_mem hZ hX) _)

end StationaryStates.Common
