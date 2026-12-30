import StationaryStates.Common.IncidentTerms

/-! A commuting summand which commutes with the input drops out at every
real time. No commutation of the incident part with the input is assumed. -/
noncomputable section
namespace StationaryStates.Common

open Matrix
open scoped Matrix.Norms.Operator

variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem boxEvolution_drop_commuting {H B A : Obs ι} (h : Commute H B)
    (ha : Commute B A) (t : ℝ) :
    boxEvolution (H + B) t A = boxEvolution H t A := by
  let c := Complex.I * (t : ℂ)
  have hpos := NormedSpace.exp_add_of_commute ((h.smul_left c).smul_right c)
  have hneg := NormedSpace.exp_add_of_commute ((h.symm.smul_left (-c)).smul_right (-c))
  have hcancel : NormedSpace.exp (c • B) * NormedSpace.exp ((-c) • B) = 1 := by
    rw [neg_smul, ← NormedSpace.exp_add_of_commute (Commute.refl (c • B)).neg_right,
      add_neg_cancel, NormedSpace.exp_zero]
  change NormedSpace.exp (c • (H + B)) * A * NormedSpace.exp ((-c) • (H + B)) =
    NormedSpace.exp (c • H) * A * NormedSpace.exp ((-c) • H)
  rw [smul_add, smul_add, hpos, add_comm ((-c) • H), hneg,
    Matrix.mul_assoc _ (NormedSpace.exp (c • B)) A, (ha.smul_left c).exp_left.eq,
    Matrix.mul_assoc, Matrix.mul_assoc A, ← Matrix.mul_assoc (NormedSpace.exp (c • B)),
    hcancel, Matrix.one_mul, Matrix.mul_assoc]

theorem commute_boxEvolution {H B A : Obs ι} (h : Commute B H) (ha : Commute B A)
    (t : ℝ) : Commute B (boxEvolution H t A) := by
  rw [boxEvolution]
  exact (((h.smul_right _).exp_right).mul_right ha).mul_right ((h.smul_right _).exp_right)

variable {d q : ℕ} (Φ : (Z : Finset (Fin d → ℤ)) → LocalObs Z q)
    (hc : InteractionCommutes Φ) {Y D D' : Finset (Fin d → ℤ)} {x : Fin d → ℤ}

include hc in
theorem boxEvolution_incident (h : D ⊆ Y) (hx : x ∈ Y) (A : LocalObs {x} q) (t : ℝ) :
    boxEvolution (regionEmbed h q (boxHamiltonian D q Φ)) t
      (regionEmbed (Finset.singleton_subset_iff.mpr hx) q A) =
    boxEvolution (incidentHamiltonian Φ Y D x) t
      (regionEmbed (Finset.singleton_subset_iff.mpr hx) q A) := by
  rw [embedded_hamiltonian_split Φ Y D x h]
  exact boxEvolution_drop_commuting (incident_remote_commute Φ Y D x hc h)
    (remote_site_commute Φ Y D x h hx A) t

include hc in
theorem boxEvolution_site_eq_of_far {R : ℕ} (hr : InteractionRange Φ R)
    (h : D ⊆ D') (g : D' ⊆ Y) (hx : x ∈ D) (hfar : ∀ z ∈ D' \ D, (R : ℝ) < dist z x)
    (A : LocalObs {x} q) (t : ℝ) :
    let S := regionEmbed (Finset.singleton_subset_iff.mpr (g (h hx))) q A
    boxEvolution (regionEmbed g q (boxHamiltonian D' q Φ)) t S =
      boxEvolution (regionEmbed (h.trans g) q (boxHamiltonian D q Φ)) t S := by
  dsimp only
  rw [boxEvolution_incident Φ hc g (g (h hx)), boxEvolution_incident Φ hc (h.trans g) (g (h hx)),
    incidentHamiltonian_eq_of_far Φ Y D x hr h hfar]

end StationaryStates.Common
