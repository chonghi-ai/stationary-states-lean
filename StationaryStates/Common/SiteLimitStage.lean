import StationaryStates.Common.ExtendBound

/-! A finite-region generator acting on observables supported in arbitrary boxes. -/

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

theorem siteCover_exists (D : Finset (Fin d → ℤ)) (n : ℕ) :
    ∃ m, n ≤ m ∧ D ⊆ latticeBox d m := by
  simpa only [zero_add] using finite_latticeBox_cover 0 n D

def siteCover (D : Finset (Fin d → ℤ)) (n : ℕ) : ℕ :=
  (siteCover_exists D n).choose

theorem siteCover_ge (D : Finset (Fin d → ℤ)) (n : ℕ) : n ≤ siteCover D n :=
  (siteCover_exists D n).choose_spec.1

theorem siteCover_sub (D : Finset (Fin d → ℤ)) (n : ℕ) :
    D ⊆ latticeBox d (siteCover D n) :=
  (siteCover_exists D n).choose_spec.2

def siteStage (D : Finset (Fin d → ℤ)) (x : Fin d → ℤ) (n : ℕ) :
    LocalObs (latticeBox d n) q →L[ℂ] E :=
  let k := siteCover D n
  ((ι k).toAlgHom.toLinearMap.comp ((T (latticeBox d k) D x).comp
    (regionEmbed (latticeBox_mono (siteCover_ge D n)) q).toAlgHom.toLinearMap)).toContinuousLinearMap

include hcomp hc hx in
theorem siteStage_change {m n r : ℕ} (hm : r ≤ m) (hn : r ≤ n)
    (hDm : D ⊆ latticeBox d m) (hDn : D ⊆ latticeBox d n) (A : LocalObs (latticeBox d r) q) :
    ι m (T (latticeBox d m) D x (regionEmbed (latticeBox_mono hm) q A)) =
    ι n (T (latticeBox d n) D x (regionEmbed (latticeBox_mono hn) q A)) := by
  rw [← hcomp (le_max_left m n), ← hcomp (le_max_right m n),
    ← hc _ _ D _ hDm x hx, ← hc _ (latticeBox d n) D _ hDn x hx,
    regionEmbed_trans, regionEmbed_trans]

include hcomp hc hx in
theorem siteStage_apply {m n : ℕ} (h : m ≤ n) (hD : D ⊆ latticeBox d n)
    (A : LocalObs (latticeBox d m) q) :
    siteStage ι T D x m A = ι n (T (latticeBox d n) D x (regionEmbed (latticeBox_mono h) q A)) :=
  siteStage_change ι hcomp T hc hx (siteCover_ge D m) h (siteCover_sub D m) hD A

include hcomp hc hx in
theorem siteStage_compat {m n : ℕ} (h : m ≤ n) (A : LocalObs (latticeBox d m) q) :
    siteStage ι T D x n (regionEmbed (latticeBox_mono h) q A) = siteStage ι T D x m A := by
  rw [siteStage_apply ι hcomp T hc hx (h.trans (siteCover_ge D n)) (siteCover_sub D n),
    siteStage_apply ι hcomp T hc hx (siteCover_ge D n) (siteCover_sub D n),
    regionEmbed_trans]

include hiso hcomp hb hx in
theorem siteStage_bound (n : ℕ) (A : LocalObs (latticeBox d n) q) :
    ‖siteStage ι T D x n A‖ ≤ M * ‖A‖ := by
  let k := siteCover D n
  let B := regionEmbed (latticeBox_mono (siteCover_ge D n)) q A
  have hB : ‖B‖ = ‖A‖ := by
    rw [← hiso k, hcomp (siteCover_ge D n), hiso]
  change ‖ι k (T (latticeBox d k) D x B)‖ ≤ M * ‖A‖
  rw [hiso, ← hB]
  exact ContinuousLinearMap.le_of_opNorm_le _ (hb _ D (siteCover_sub D n) x hx) B

end StationaryStates.Common
