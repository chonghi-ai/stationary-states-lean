import StationaryStates.Common.UcpLrCharge
import StationaryStates.Common.UcpLrWeight

/-! B v4 L2213–2233. The Hamiltonian difference contains exactly the
new subsets. The operator estimate retains all spatial constants. -/
noncomputable section
namespace StationaryStates.Common

open Matrix
open scoped Matrix.Norms.L2Operator

variable {d q R : ℕ} {X D Y : Finset (Fin d → ℤ)} {μ v C J : ℝ}
    {Φ : (Z : Finset (Fin d → ℤ)) → LocalObs Z q}

theorem lr_embedded_hamiltonian (Φ : (Z : Finset (Fin d → ℤ)) → LocalObs Z q) (h : D ⊆ Y) :
    regionEmbed h q (boxHamiltonian D q Φ) = ∑ Z ∈ D.powerset, ambientInteraction Φ Y Z := by
  rw [boxHamiltonian, map_sum, Finset.sum_subtype D.powerset
    (fun Z => (Iff.rfl : Z ∈ D.powerset ↔ Z ∈ D.powerset))]
  refine Finset.sum_congr rfl fun Z _ => ?_
  rw [regionEmbed_trans, ambientInteraction, dif_pos ((Finset.mem_powerset.mp Z.property).trans h)]

theorem lr_hamiltonian_diff (Φ : (Z : Finset (Fin d → ℤ)) → LocalObs Z q) (h : D ⊆ Y) :
    boxHamiltonian Y q Φ - regionEmbed h q (boxHamiltonian D q Φ) =
      ∑ Z ∈ Y.powerset \ D.powerset, ambientInteraction Φ Y Z := by
  have he := lr_embedded_hamiltonian Φ (Finset.Subset.refl Y)
  rw [regionEmbed_self] at he
  rw [he, lr_embedded_hamiltonian, Finset.sum_sdiff_eq_sub (Finset.powerset_mono.mpr h)]

theorem FiniteLR0.boundary_estimate (hl : FiniteLR0 Φ C μ v) (hΦ : ∀ Z, (Φ Z).IsHermitian)
    (hd : 1 ≤ d) (hq : 1 ≤ q) (hC : 1 ≤ C) (hμ : 0 < μ) (hv : 0 < v)
    (hr : InteractionRange Φ R) (hj : SiteStrength Φ J) (hJ : 0 ≤ J)
    (hX : X ⊆ D) (h : D ⊆ Y) (r : ℝ) (hz : ∀ y ∈ Y \ D, ∀ x ∈ X, r ≤ dist y x)
    (A : LocalObs X q) (t : ℝ) :
    let W := boxHamiltonian Y q Φ - regionEmbed h q (boxHamiltonian D q Φ)
    let T := boxEvolution (regionEmbed h q (boxHamiltonian D q Φ)) t
      (regionEmbed (hX.trans h) q A)
    ‖W * T - T * W‖ ≤
      2 * C * ‖A‖ * Real.exp (μ*v*|t|) * (((R : ℝ)+1)^d * Real.exp (μ*R) *
        (J * ((X.card : ℝ) * (lrC3 d μ * Real.exp (-(μ/2)*r))))) := by
  intro W T
  have hp : 0 ≤ C := zero_le_one.trans hC
  have hs := lr_interaction_sum hμ hr hj X D Y
  have hsp := lrDoubleSum_far hd hμ X (Y \ D) r hz
  have hb := hs.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsp hJ)
    (by positivity))
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hb (by positivity))
  unfold W T
  rw [lr_hamiltonian_diff Φ h, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib,
    Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun Z hZ => ?_)
  have g : Z ⊆ Y := Finset.mem_powerset.mp (Finset.mem_sdiff.mp hZ).1
  have hu := hl.outer_bound hΦ hq hC hμ hv hX h g t A (Φ Z)
  dsimp only at hu
  rw [regionEmbed_evolution, regionEmbed_trans] at hu
  rwa [ambientInteraction, dif_pos g]

end StationaryStates.Common
