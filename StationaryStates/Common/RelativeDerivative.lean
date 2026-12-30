import StationaryStates.Common.RelativeRemainder
import StationaryStates.Common.RelativeContinuity

noncomputable section
namespace StationaryStates.Common
open scoped Matrix.Norms.L2Operator
open Filter Topology UniformSpace

open Matrix
open scoped ComplexOrder MatrixOrder
variable {ι : Type} [Fintype ι] [DecidableEq ι]
theorem relativeEntropy_hasDerivWithinAt (σ : ℝ → Density ι) (γ : Density ι)
    (hσ : ∀ t : ℝ, 0 ≤ t → (σ t).mat.PosDef) (s : ℝ) (hs : 0 ≤ s) (V : Obs ι)
    (h : HasDerivWithinAt (fun t => (σ t).mat) V (Set.Ici 0) s) :
    HasDerivWithinAt (fun t => relativeEntropy (σ t) γ)
      (V * entropyX (σ s).mat γ.mat).trace.re (Set.Ici 0) s := by
  let l := 𝓝[Set.Ici 0 \ {s}] s
  let D := slope (fun t => (σ t).mat) s
  let X := fun t => entropyX (σ t).mat γ.mat
  let f := slope (fun t => relativeEntropy (σ t) γ) s
  let g := fun t => (D t * X s).trace.re
  have hd : Tendsto D l (𝓝 V) := hasDerivWithinAt_iff_tendsto_slope.mp h
  have hx : Tendsto X l (𝓝 (X s)) :=
    (entropyX_tendsto γ hσ s hs h.continuousWithinAt).mono_left
      (nhdsWithin_mono _ Set.diff_subset)
  have hg : Tendsto g l (𝓝 ((V * X s).trace.re)) :=
    (realTrace_continuous.tendsto _).comp (hd.mul_const (X s))
  have hr : Tendsto (fun t => (D t * (X t - X s)).trace.re) l (𝓝 0) := by
    have hh := (realTrace_continuous.tendsto _).comp (hd.mul (hx.sub_const (X s)))
    simpa only [Function.comp_def,sub_self,Matrix.mul_zero,trace_zero,Complex.zero_re] using hh
  have he : Tendsto (fun t => f t - g t) l (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (tendsto_zero_iff_norm_tendsto_zero.mp hr)
      (Eventually.of_forall fun _ => norm_nonneg _) ?_
    have hh : ∀ᶠ t in l, 0 ≤ t := mem_of_superset self_mem_nhdsWithin Set.diff_subset
    filter_upwards [hh] with t ht
    simp only [Real.norm_eq_abs,f,g,X,D,slope_def_module,smul_eq_mul]
    exact relativeEntropy_remainder (σ t) (σ s) γ (hσ t ht) (hσ s hs) _
  rw [hasDerivWithinAt_iff_tendsto_slope]
  simpa only [sub_add_cancel,zero_add] using he.add hg

end StationaryStates.Common
