import StationaryStates.Common.ThermalFinite

noncomputable section
namespace StationaryStates.Common
open scoped Matrix.Norms.L2Operator
open Filter Topology UniformSpace

variable {d q : ℕ} {E : Type} [CStarAlgebra E]
    (ι : ∀ n : ℕ, LocalObs (latticeBox d n) q →⋆ₐ[ℂ] E)
    (hiso : ∀ n A, ‖ι n A‖ = ‖A‖)
    (hcomp : ∀ {m n : ℕ} (h : m ≤ n) (A : LocalObs (latticeBox d m) q),
      ι n (regionEmbed (latticeBox_mono h) q A) = ι m A)
    (hdense : Dense (⋃ n, Set.range (ι n)))
    (Φ : (Z : Finset (Fin d → ℤ)) → LocalObs Z q) (hΦ : ∀ Z, (Φ Z).IsHermitian)
    (hq : 1 ≤ q) {X D D' : Finset (Fin d → ℤ)}

theorem thermalPhase_add (D : Finset (Fin d → ℤ)) (t s : ℝ) :
    thermalPhase ι Φ D (t+s) = thermalPhase ι Φ D t * thermalPhase ι Φ D s := by
  let +nondep : NormedAlgebra ℚ (LocalObs D q) := .restrictScalars ℚ ℂ _
  unfold thermalPhase relativePhase
  rw [add_smul, NormedSpace.exp_add_of_commute
    (((Commute.refl _).smul_left t).smul_right s),map_mul]

theorem thermalFinite_group (D : Finset (Fin d → ℤ)) (A : E) (t s : ℝ) :
    thermalFinite ι Φ D A (t+s) =
      thermalFinite ι Φ D (thermalFinite ι Φ D A s) t := by
  simp only [thermalFinite, neg_add_rev, thermalPhase_add, mul_assoc]

theorem thermalFinite_zero (D : Finset (Fin d → ℤ)) (A : E) :
    thermalFinite ι Φ D A 0 = A := by
  simp only [thermalFinite, neg_zero, thermalPhase, relativePhase, zero_smul, NormedSpace.exp_zero,
    map_one, one_mul, mul_one]

theorem thermalFinite_mul (D : Finset (Fin d → ℤ)) (A B : E) (t : ℝ) :
    thermalFinite ι Φ D (A*B) t = thermalFinite ι Φ D A t * thermalFinite ι Φ D B t := by
  unfold thermalFinite
  let U := thermalPhase ι Φ D t
  let V := thermalPhase ι Φ D (-t)
  have he : V * U = 1 := thermalPhase_cancel ι Φ D t
  change U * (A * B) * V = U * A * V * (U * B * V)
  rw [mul_assoc (U * A) V, ← mul_assoc V, ← mul_assoc V, he, one_mul]
  simp only [mul_assoc]

include hΦ in
theorem thermalPhase_star (D : Finset (Fin d → ℤ)) (t : ℝ) :
    star (thermalPhase ι Φ D t) = thermalPhase ι Φ D (-t) := by
  have h := (thermalPhase_unitary ι Φ hΦ D t).2
  calc
    _ = 1 * star (thermalPhase ι Φ D t) := (one_mul _).symm
    _ = _ := by rw [← thermalPhase_cancel ι Φ D t, mul_assoc, h, mul_one]

include hΦ in
theorem thermalFinite_star (D : Finset (Fin d → ℤ)) (A : E) (t : ℝ) :
    thermalFinite ι Φ D (star A) t = star (thermalFinite ι Φ D A t) := by
  simp only [thermalFinite, star_mul, thermalPhase_star ι Φ hΦ, neg_neg, mul_assoc]

end StationaryStates.Common
