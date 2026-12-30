import StationaryStates.Common.MatchedPauli

noncomputable section
namespace StationaryStates.Common
open scoped Matrix.Norms.L2Operator
open Filter Topology UniformSpace

open Matrix
variable {ι : Type} [Fintype ι] [DecidableEq ι] (J : ℝ) (hJ : 0 < J)
    (H : Obs ι) (hH : H.IsHermitian)

omit [Fintype ι] [DecidableEq ι] in
include hH in
theorem scaledChain_hermitian : (J⁻¹ • H).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, star_trivial, hH.eq]

omit [Fintype ι] [DecidableEq ι] in
include hJ in
theorem scaledChain_cancel : litScaledH (Real.sqrt 8 * J) (J⁻¹ • H) = H := by
  have he : litScale (Real.sqrt 8 * J) = J := by
    rw [litScale, mul_comm, mul_div_cancel_right₀ _ (by positivity)]
  rw [litScaledH, he, Complex.coe_smul, smul_inv_smul₀ hJ.ne']

include hJ in
theorem scaledChain_gibbs : thermalDensity (Real.sqrt 8 * J) (J⁻¹ • H) =
    thermalDensity litBeta H := by
  rw [← litScaledH_density, scaledChain_cancel J hJ]

include hJ hH in
theorem scaledChain_generator {α : Type} [Fintype α] (S : α → Obs ι) (ρ : Obs ι) :
    let hK := scaledChain_hermitian J H hH
    litPreGen (Real.sqrt 8 * J) (J⁻¹ • H) hK.eigenvalues hK.eigenvectorUnitary S ρ =
    litPreGen (Real.sqrt 8) H hH.eigenvalues hH.eigenvectorUnitary S ρ := by
  let hK := scaledChain_hermitian J H hH
  dsimp only
  rw [litPreGen_eq_timePreGen (by positivity) _ hK _ _ (box_diagonal _ hK),
    litPreGen_sqrt_eight (by positivity) _ hH _ _ (box_diagonal _ hH) _ rfl]
  simp only [scaledChain_cancel J hJ]

theorem GraphRange.range {d q R : ℕ}
    {Φ : (Z : Finset (Fin d → ℤ)) → LocalObs Z q} (hr : GraphRange Φ R) :
    InteractionRange Φ R := by
  intro Z hz x hx y hy
  refine (dist_pi_le_iff (Nat.cast_nonneg R)).mpr fun i => ?_
  exact (Finset.single_le_sum (f := fun j => dist (y j) (x j))
    (fun _ _ => dist_nonneg) (Finset.mem_univ i)).trans (hr Z hz x hx y hy)

end StationaryStates.Common
