import StationaryStates.Common.NestedEnergy

noncomputable section
namespace StationaryStates.Common
open scoped Matrix.Norms.L2Operator
open Filter Topology UniformSpace

open Matrix
open scoped ComplexOrder MatrixOrder
variable {d q : ℕ} [NeZero q]
    (T : FiniteSystem d q) (β : ℝ)
    (Φ : (Z : Finset (Fin d → ℤ)) → LocalObs Z q)
    {D Y : Finset (Fin d → ℤ)} {x : Fin d → ℤ} {R j : ℕ}
omit [NeZero q] in
theorem nestedEntropy_split (hc : SystemCompatible T) (h : D ⊆ Y) (hx : x ∈ D)
    (ρ : Density (Config D q)) (σ : Density (Config Y q))
    (hm : ∀ A, (σ.mat * regionEmbed h q A).trace = (ρ.mat * A).trace) :
    let X := cfc Real.log σ.mat + β • boxHamiltonian Y q Φ
    nestedEntropy T β Φ Y σ x - nestedEntropy T β Φ D ρ x =
      -(σ.mat * (T Y Y x X - T Y D x X)).trace.re +
      nestedLogTerm T h ρ σ x -
      β * (σ.mat * T Y D x (nestedEnergy Φ h)).trace.re := by
  intro X
  have he (A : LocalObs D q) :
      (ρ.mat * T D D x A).trace = (σ.mat * T Y D x (regionEmbed h q A)).trace := by
    rw [hc Y D D h Finset.Subset.rfl x hx,hm]
  rw [nestedEntropy,nestedEntropy,he,nestedLogTerm,nestedEnergy]
  have hw (B : LocalObs D q) : regionEmbed h q (β • B) = β • regionEmbed h q B :=
    (regionEmbed h q).toLinearMap.map_smul_of_tower β _
  simp only [X,map_add,map_sub,hw,LinearMap.map_smul_of_tower,Matrix.mul_add,Matrix.mul_sub,
    Matrix.mul_smul,trace_add,trace_sub,trace_smul,Complex.real_smul,Complex.re_ofReal_mul,
    Complex.add_re,Complex.sub_re]
  ring

end StationaryStates.Common
