import StationaryStates.Common.OrbitToricProjector
import StationaryStates.Common.KmsEntireDense
import StationaryStates.Common.ThermalShift

/-! The PP projector normalization halves the real-time parameter.
Consequently β in the signed interaction corresponds to 2β for PP. -/
noncomputable section
namespace StationaryStates.Common
open scoped Matrix.Norms.L2Operator

theorem relativePhase_half_offset {ι : Type} [Fintype ι] [DecidableEq ι]
    (H : Obs ι) (c : ℂ) (t : ℝ) :
    relativePhase ((1/2 : ℂ) • H + c • 1) t =
      NormedSpace.exp (Complex.I * t * c) • relativePhase H (t/2) := by
  let +nondep : NormedAlgebra ℚ (Obs ι) := .restrictScalars ℚ ℂ _
  have ht : Complex.I * (t:ℂ) * (1/2) = Complex.I * ((t/2 : ℝ) : ℂ) := by
    push_cast
    ring
  rw [relativePhase_eq,relativePhase_eq,smul_add,smul_smul,smul_smul,ht,
    NormedSpace.exp_add_of_commute ((Commute.one_right _).smul_right _),
    ← Algebra.algebraMap_eq_smul_one,← NormedSpace.algebraMap_exp_comm,
    Algebra.algebraMap_eq_smul_one,mul_smul_comm,mul_one]

theorem toricPhase_half (D : Finset ToricSite) (t : ℝ) :
    thermalPhase (quasiInclusion 2 4) toricProjector D t =
      NormedSpace.exp (Complex.I * t * toricConstant D) •
        thermalPhase (quasiInclusion 2 4) toricInteraction D (t/2) := by
  unfold thermalPhase
  rw [toricProjector_energy,relativePhase_half_offset,map_smul]

theorem toricFinite_half (D : Finset ToricSite) (A : QuasiLocal 2 4) (t : ℝ) :
    thermalFinite (quasiInclusion 2 4) toricProjector D A t =
      thermalFinite (quasiInclusion 2 4) toricInteraction D A (t/2) := by
  unfold thermalFinite
  rw [toricPhase_half,toricPhase_half,neg_div,Complex.ofReal_neg,mul_neg,neg_mul,
    smul_mul_assoc,smul_mul_assoc,mul_smul_comm,smul_smul,← NormedSpace.exp_add,
    add_neg_cancel,NormedSpace.exp_zero,one_smul]

theorem toricLimit_half (A : QuasiLocal 2 4) (t : ℝ) :
    thermalLimit (quasiInclusion 2 4) toricProjector A t =
      thermalLimit (quasiInclusion 2 4) toricInteraction A (t/2) := by
  unfold thermalLimit
  exact congrArg (limUnder Filter.atTop) (funext fun D => toricFinite_half D A t)

theorem toric_temperature (β : ℝ) (ν : QuasiLocal 2 4 →L[ℂ] ℂ) :
    EntireKMS β (thermalLimit (quasiInclusion 2 4) toricInteraction) ν ↔
      EntireKMS (2*β) (thermalLimit (quasiInclusion 2 4) toricProjector) ν := by
  constructor
  · intro h
    refine ⟨h.1,fun A B hb ht => ?_⟩
    let C := fun z : ℂ => B (2*z)
    have hd : Differentiable ℂ C := hb.comp (by fun_prop : Differentiable ℂ (fun z : ℂ => 2*z))
    have he (t : ℝ) : thermalLimit (quasiInclusion 2 4) toricInteraction (C 0) t = C t := by
      have hu := ht (2*t)
      rw [toricLimit_half,mul_div_cancel_left₀ _ (by norm_num),Complex.ofReal_mul,
        Complex.ofReal_ofNat] at hu
      simpa only [C,mul_zero] using hu
    simpa only [C,mul_zero,Complex.ofReal_mul,Complex.ofReal_ofNat,mul_assoc] using h.2 A C hd he
  · intro h
    refine ⟨h.1,fun A B hb ht => ?_⟩
    let C := fun z : ℂ => B (z/2)
    have hd : Differentiable ℂ C := hb.comp (by fun_prop : Differentiable ℂ (fun z : ℂ => z/2))
    have he (t : ℝ) : thermalLimit (quasiInclusion 2 4) toricProjector (C 0) t = C t := by
      simp only [C,zero_div,toricLimit_half,ht,Complex.ofReal_div,Complex.ofReal_ofNat]
    have hu := h.2 A C hd he
    simp only [C,zero_div,Complex.ofReal_mul,Complex.ofReal_ofNat,mul_assoc] at hu
    rwa [mul_div_cancel_left₀ _ (by norm_num : (2:ℂ) ≠ 0)] at hu

end StationaryStates.Common
