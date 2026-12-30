import StationaryStates.Common.SiteLimitNet

/-! Shell decay and absolute norm summability on the local algebra. -/

noncomputable section
namespace StationaryStates.Common

open scoped Matrix.Norms.L2Operator Topology
open Filter

variable {d q : ℕ} {E : Type} [CStarAlgebra E]
    (ι : ∀ n : ℕ, LocalObs (latticeBox d n) q →⋆ₐ[ℂ] E)
    (hiso : ∀ n A, ‖ι n A‖ = ‖A‖)
    (hcomp : ∀ {m n : ℕ} (h : m ≤ n) (A : LocalObs (latticeBox d m) q),
      ι n (regionEmbed (latticeBox_mono h) q A) = ι m A)
    (hdense : Dense (⋃ n : ℕ, Set.range (ι n)))
    (T : FiniteSystem d q) (hc : SystemCompatible T)
    {M : ℝ} (hb : SystemBound T M)
    {D D' : Finset (Fin d → ℤ)} {x : Fin d → ℤ} (hx : x ∈ D)
    {e : ℕ → ℝ} (hl : SystemLocality T e)
    (he : Tendsto e atTop (𝓝 0))
    (hs : SystemSupport T) (h1 : SystemKillsOne T) (he0 : ∀ j, 0 ≤ e j)
    (hsumm : Summable (fun j : ℕ => if 0 < j then (j : ℝ)^(d-1) * e j else 0))
    (hd : 1 ≤ d)

include hiso hcomp hdense hc hb hl he hs h1 he0

theorem siteLimit_far (n : ℕ) (A : LocalObs (latticeBox d n) q) (j : ℕ)
    (hj : 1 ≤ j) (x : Fin d → ℤ) (hxj : x ∈ boxShell d n j) :
    ‖siteLimit ι T x (ι n A)‖ ≤ e j * ‖A‖ := by
  have ht := (siteLimit_apply_tendsto ι hiso hcomp hdense T hc hb hl he x (ι n A)).comp
    (siteBoxes_cofinal d)
  apply le_of_tendsto ht.norm
  filter_upwards [eventually_ge_atTop n, ambient_cover_eventually {x}] with m hnm hxm
  have hx' : x ∈ latticeBox d m := hxm (Finset.mem_singleton_self x)
  have hW := latticeBox_mono (d := d) hnm
  change ‖quasiSite ι T (latticeBox d m) x (ι n A)‖ ≤ _
  rw [← hcomp hnm, quasiSite_apply ι hiso hcomp hdense T hc hb hx' (Finset.Subset.refl _), hiso]
  have h := system_far_bound T e he0 hs h1 hl n j hW hj x hx' hxj
    (regionEmbed hW q A) ⟨A,rfl⟩
  have hnorm : ‖regionEmbed hW q A‖ = ‖A‖ := by
    rw [← hiso m, hcomp hnm, hiso]
  rwa [hnorm] at h

include hsumm hd

theorem siteLimit_tail (n : ℕ) (A : LocalObs (latticeBox d n) q) (m : ℕ) :
    let f := fun y => ‖siteLimit ι T y (ι n A)‖
    Summable (outerError d n m f) ∧
      (∑' y, outerError d n m f y) ≤ shellD2 d n m e * ‖A‖ := by
  intro f
  exact (far_tail_bound d n m hd ‖A‖ e f (norm_nonneg A) he0 (fun _ => norm_nonneg _)
    hsumm (fun j hj => siteLimit_far ι hiso hcomp hdense T hc hb hl he hs h1 he0 n A j
      (by omega))).2

theorem latticeGenerator_abs (n : ℕ) (A : LocalObs (latticeBox d n) q) :
    Summable (fun x => ‖siteLimit ι T x (ι n A)‖) := by
  have hl' := (siteLimit_tail ι hiso hcomp hdense T hc hb hl he hs h1 he0 hsumm hd n A 0).1
  apply Summable.of_norm_bounded_eventually hl'
  filter_upwards [(latticeBox d (n+0)).finite_toSet.compl_mem_cofinite] with y hy
  change y ∉ latticeBox d (n+0) at hy
  rw [outerError, if_neg hy, Real.norm_of_nonneg (norm_nonneg _)]

theorem latticeGenerator_summable (n : ℕ) (A : LocalObs (latticeBox d n) q) :
    Summable (fun x => siteLimit ι T x (ι n A)) :=
  (latticeGenerator_abs ι hiso hcomp hdense T hc hb hl he hs h1 he0 hsumm hd n A).of_norm

end StationaryStates.Common
