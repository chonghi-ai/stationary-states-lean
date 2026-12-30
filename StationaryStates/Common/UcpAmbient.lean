import StationaryStates.Common.UcpExponential
import StationaryStates.Common.SiteLimitFinite

/-! The finite interior dynamics acting on arbitrary quasi-local observables.
The interaction region in each site term is the whole finite box. -/
noncomputable section
namespace StationaryStates.Common

open scoped Matrix.Norms.L2Operator

variable {d q : ℕ} {E : Type} [CStarAlgebra E]
    (ι : ∀ n : ℕ, LocalObs (latticeBox d n) q →⋆ₐ[ℂ] E)
    (hiso : ∀ n A, ‖ι n A‖ = ‖A‖)
    (hcomp : ∀ {m n : ℕ} (h : m ≤ n) (A : LocalObs (latticeBox d m) q),
      ι n (regionEmbed (latticeBox_mono h) q A) = ι m A)
    (hdense : Dense (⋃ n, Set.range (ι n)))
    (T : FiniteSystem d q) (hc : SystemCompatible T)
    {M : ℝ} (hb : SystemBound T M)

def ambientGenerator (H : ℕ) : E →L[ℂ] E :=
  ∑ x ∈ bulkInterior d H, quasiSite ι T (latticeBox d H) x

def ambientFlow (H : ℕ) (t : ℝ) : E →L[ℂ] E :=
  ambientExp (ambientGenerator ι T H) t

theorem ambientInterior_sub (d H : ℕ) : bulkInterior d H ⊆ latticeBox d H :=
  latticeBox_mono (Nat.sub_le _ _)

include hiso hcomp hdense hc hb

theorem ambientGenerator_apply {H n : ℕ} (hH : H ≤ n)
    (A : LocalObs (latticeBox d n) q) :
    ambientGenerator ι T H (ι n A) =
      ι n ((∑ x ∈ bulkInterior d H, T (latticeBox d n) (latticeBox d H) x) A) := by
  rw [ambientGenerator, ContinuousLinearMap.sum_apply, LinearMap.sum_apply, map_sum]
  exact Finset.sum_congr rfl fun x hx =>
    quasiSite_apply ι hiso hcomp hdense T hc hb (ambientInterior_sub d H hx)
      (latticeBox_mono hH) A

theorem ambientFlow_apply {H n : ℕ} (hH : H ≤ n)
    (A : LocalObs (latticeBox d n) q) (t : ℝ) :
    ambientFlow ι T H t (ι n A) =
      ι n (opExp t (∑ x ∈ bulkInterior d H, T (latticeBox d n) (latticeBox d H) x) A) :=
  ambientExp_intertwine _ (ι n) _ (ambientGenerator_apply ι hiso hcomp hdense T hc hb hH) A t

theorem ambientFlow_trajectory {r H : ℕ} (hH : r ≤ H)
    (A : LocalObs (latticeBox d r) q) (t : ℝ) :
    ambientFlow ι T H t (ι r A) = ι H (interiorTrajectory T A H hH t) := by
  rw [← hcomp hH, ambientFlow_apply ι hiso hcomp hdense T hc hb (le_refl H)]
  rfl

theorem ambientGenerator_local {r H : ℕ} (hH : r ≤ H)
    (A : LocalObs (latticeBox d r) q) :
    ambientGenerator ι T H (ι r A) =
      ι H ((∑ x ∈ bulkInterior d H, T (latticeBox d H) (latticeBox d H) x)
        (regionEmbed (latticeBox_mono hH) q A)) := by
  rw [← hcomp hH, ambientGenerator_apply ι hiso hcomp hdense T hc hb (le_refl H)]

end StationaryStates.Common
