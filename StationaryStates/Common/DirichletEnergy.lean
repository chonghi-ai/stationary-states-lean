import StationaryStates.Common.DirichletSymmetry

/-! A Lemma 5.2. The frequency expression extends continuously to both
ends of the strip even though we transform qₛ only for |s| < 1/2. -/

noncomputable section
namespace StationaryStates.Common
open Matrix MeasureTheory
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder

variable {ι : Type} [Fintype ι] [DecidableEq ι]

variable {ξ : Type} [Fintype ξ] (σ : Obs ι) (ν : ξ → ℝ) (C : ξ → Obs ι)


def epStrip (β s : ℝ) : ℂ :=
  epAverage β 0 (epGap ν) (epAmplitude σ ν C s 0 (β*s))

theorem epStrip_continuous (hσ : σ.PosDef) (β : ℝ) :
    Continuous (epStrip σ ν C β) := by
  unfold epStrip epAverage
  exact continuous_finset_sum _ fun p _ => continuous_const.mul
    (epAmplitude_continuous σ ν C hσ (fun _ => 0) (fun s => β*s)
      continuous_const (by fun_prop) p)

theorem epStrip_eq {β s : ℝ} (hβ : 0 < β) (hs : |s| < 1/2) :
    let G := epSignal ν C (β*(s/2))
    Integrable (fun u => entropyQ β s u * (epKernel σ s (G u) (G u)).re) volume ∧
    (∫ u, entropyQ β s u * (epKernel σ s (G u) (G u)).re) = (epStrip σ ν C β s).re := by
  dsimp only
  simp_rw [epKernel_signal]
  obtain ⟨hi, he⟩ := epWave_average hβ hs (epGap ν)
    (epAmplitude σ ν C s (β*(s/2)) (β*(s/2)))
  refine ⟨by simpa only [Complex.re_ofReal_mul] using (show Integrable (fun u => ((entropyQ β s u : ℂ) * epWave (epGap ν) (epAmplitude σ ν C s (β*(s/2)) (β*(s/2))) u).re) volume from hi.re), ?_⟩
  rw [epStrip, epAverage_symmetry, ← he]
  simpa only [Complex.re_ofReal_mul] using (show (∫ u, ((entropyQ β s u : ℂ) * epWave (epGap ν) (epAmplitude σ ν C s (β*(s/2)) (β*(s/2))) u).re) = (∫ u, (entropyQ β s u : ℂ) * epWave (epGap ν) (epAmplitude σ ν C s (β*(s/2)) (β*(s/2))) u).re from integral_re hi)

theorem epStrip_interval (hσ : σ.PosDef) {β : ℝ} (hβ : 0 < β) (a b : ℝ) :
    (∫ u, (entropyQ β 0 u:ℂ) * (∫ s in a..b,
      epKernel σ s (epSignal ν C 0 u) (epSignal ν C (β*s) u))).re =
      ∫ s in a..b, (epStrip σ ν C β s).re := by
  simp_rw [epKernel_signal]
  rw [epWave_interval hβ (r:=0) (by norm_num) (epGap ν)
    (fun s => epAmplitude σ ν C s 0 (β*s))
    (epAmplitude_continuous σ ν C hσ (fun _ => 0) (fun s => β*s)
      continuous_const (by fun_prop))]
  exact (Complex.reCLM.intervalIntegral_comp_comm
    ((epStrip_continuous σ ν C hσ β).intervalIntegrable a b)).symm

end StationaryStates.Common
