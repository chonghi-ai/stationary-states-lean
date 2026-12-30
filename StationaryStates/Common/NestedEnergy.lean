import StationaryStates.Common.OrbitMidpointSize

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
def nestedEntropy (Y : Finset (Fin d → ℤ)) (ρ : Density (Config Y q)) (x : Fin d → ℤ) : ℝ :=
  -(ρ.mat * T Y Y x (cfc Real.log ρ.mat + β • boxHamiltonian Y q Φ)).trace.re

def nestedLogTerm (h : D ⊆ Y) (ρ : Density (Config D q)) (σ : Density (Config Y q))
    (x : Fin d → ℤ) : ℝ :=
  -(σ.mat * T Y D x (cfc Real.log σ.mat - regionEmbed h q (cfc Real.log ρ.mat))).trace.re

def nestedEnergy (h : D ⊆ Y) :=
  boxHamiltonian Y q Φ - regionEmbed h q (boxHamiltonian D q Φ)

omit [NeZero q] in
theorem nested_embed_sum (h : D ⊆ Y) :
    regionEmbed h q (boxHamiltonian D q Φ) =
      ∑ Z ∈ D.powerset, ambientInteraction Φ Y Z := by
  rw [boxHamiltonian,map_sum, Finset.sum_subtype D.powerset
    (fun Z => (Iff.rfl : Z ∈ D.powerset ↔ Z ∈ D.powerset))]
  refine Finset.sum_congr rfl fun Z _ => ?_
  rw [regionEmbed_trans,ambientInteraction,dif_pos ((Finset.mem_powerset.mp Z.property).trans h)]

omit [NeZero q] in
theorem nestedEnergy_sum (h : D ⊆ Y) :
    nestedEnergy Φ h = ∑ Z ∈ Y.powerset \ D.powerset, ambientInteraction Φ Y Z := by
  have hp : D.powerset ⊆ Y.powerset := fun _ hz =>
    Finset.mem_powerset.mpr ((Finset.mem_powerset.mp hz).trans h)
  have he := nested_embed_sum Φ (Finset.Subset.refl Y)
  rw [regionEmbed_self] at he
  rw [nestedEnergy,nested_embed_sum,he,Finset.sum_sdiff_eq_sub hp]

end StationaryStates.Common
