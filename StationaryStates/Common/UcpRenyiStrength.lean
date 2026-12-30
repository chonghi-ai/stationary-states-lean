import StationaryStates.Batch52

/-! B v4 L333–339. The infinite incidence norm in the trace-distance
constant is a finite sum by the interaction range hypothesis. -/
noncomputable section
namespace StationaryStates.Common

open scoped Matrix.Norms.L2Operator

variable {d q : ℕ} (Φ : (Z : Finset (Fin d → ℤ)) → LocalObs Z q)

def originInteractionNorm : ℝ :=
  ∑' Z, if (0 : Fin d → ℤ) ∈ Z then ‖Φ Z‖ else 0

theorem originInteractionNorm_nonneg : 0 ≤ originInteractionNorm Φ :=
  tsum_nonneg fun _ => by split <;> simp

theorem originInteractionNorm_eq {R : ℕ} (hr : InteractionRange Φ R) :
    originInteractionNorm Φ = ∑ Z ∈ (latticeBall R (0 : Fin d → ℤ)).powerset,
      if (0 : Fin d → ℤ) ∈ Z then ‖Φ Z‖ else 0 := by
  refine tsum_eq_sum (s := (latticeBall R (0 : Fin d → ℤ)).powerset) ?_
  intro Z hz
  by_cases h : (0 : Fin d → ℤ) ∈ Z
  · have he : Φ Z = 0 := by
      by_contra hn
      exact hz (Finset.mem_powerset.mpr fun x hx =>
        (mem_latticeBall R 0 x).mpr (hr Z hn 0 h x hx))
    rw [if_pos h, he, norm_zero]
  · rw [if_neg h]

theorem originInteractionNorm_strength {R : ℕ} (hr : InteractionRange Φ R)
    (ht : InteractionTranslates Φ) : SiteStrength Φ (originInteractionNorm Φ) := by
  rw [originInteractionNorm_eq Φ hr]
  exact siteStrength_translate Φ hr ht.norm_eq

end StationaryStates.Common
