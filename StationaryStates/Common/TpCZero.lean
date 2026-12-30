import StationaryStates.Common.TpCTrace

/-! Recover the scalar from the identity, including the zero case. -/
noncomputable section
namespace StationaryStates.Common
open scoped Matrix.Norms.L2Operator

variable {D : Finset ToricSite} {ω : TpMean}

theorem tpCentral_card (hw : TpCentral D ω) (A : LocalObs D 4) :
    (Fintype.card (Config D 4) : ℂ) * ω (regionToAmbient (quasiInclusion 2 4) D A) =
      A.trace * ω 1 := by
  let k : Config D 4 := fun _ => 0
  have hv := tpCentral_trace hw 1 k
  rw [map_one,Matrix.trace_one] at hv
  rw [tpCentral_trace hw A k,hv,mul_left_comm]

theorem tpCentral_zero (hw : TpCentral D ω) (hz : ω 1 = 0) {A : TpAlg} (hA : tpLocal D A) :
    ω A = 0 := by
  obtain ⟨B,rfl⟩ := hA
  have hv := tpCentral_card hw B
  rw [hz,mul_zero] at hv
  have hn : (Fintype.card (Config D 4) : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
  exact (mul_eq_zero.mp hv).resolve_left hn

end StationaryStates.Common
