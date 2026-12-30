import StationaryStates.Common.IsingFinite
import StationaryStates.Common.ClassicalClusters
import StationaryStates.Common.HeatForm
import StationaryStates.Common.IsingNorm

noncomputable section
namespace StationaryStates.Common
open scoped Matrix.Norms.L2Operator
open Filter Topology UniformSpace

variable (β κ J : ℝ) (hκ : 0 < κ)
    (P : ℝ → QuasiLocal 2 2 →L[ℂ] QuasiLocal 2 2)

def CylinderGenerator (J : ℝ) (r : ℝ → ℝ)
    (Y : Finset (Fin 2 → ℤ)) (f : Config Y 2 → ℂ) (B : QuasiLocal 2 2) : Prop :=
  ∀ η, isingEval η B = ∑ x ∈ Y, (r (isingDelta J x η) : ℂ) *
    (f (isingAssign Y (isingFlip x η)) - f (isingAssign Y η))

def SpinFlipFlow (J : ℝ) (r : ℝ → ℝ) : Prop :=
  (∀ t, 0 ≤ t → Set.MapsTo (P t) isingDiagonal isingDiagonal) ∧
  (∀ A ∈ isingDiagonal, P 0 A = A) ∧
  (∀ A ∈ isingDiagonal, ∀ t s, 0 ≤ t → 0 ≤ s → P (t+s) A = P t (P s A)) ∧
  (∀ A ∈ isingDiagonal, ContinuousOn (fun t => P t A) (Set.Ici 0)) ∧
  (∀ t, 0 ≤ t → P t 1 = 1 ∧ ∀ A ∈ isingDiagonal, ‖P t A‖ ≤ ‖A‖) ∧
  (∀ Y f, ∃ B ∈ isingDiagonal,
    HasDerivWithinAt (fun t => P t (isingCylinder Y f)) B (Set.Ici 0) 0 ∧
      CylinderGenerator J r Y f B)

theorem spinFlipFlow_of_generator (hp : QuasiDynamics (isingSystem β κ J hκ) P)
    (hD : ∀ t, 0 ≤ t → Set.MapsTo (P t) isingDiagonal isingDiagonal)
    (hG : ∀ Y f,
      let B := latticeGenerator (quasiInclusion 2 2) (isingSystem β κ J hκ)
        (isingCylinder Y f)
      B ∈ isingDiagonal ∧ CylinderGenerator J (isingRate β κ) Y f B) :
    SpinFlipFlow P J (isingRate β κ) := by
  obtain ⟨_,_,hz,hs,hc,hu,_,hd,_⟩ := hp
  refine ⟨hD,fun _ _ => by rw [hz];rfl,fun A _ t s ht hs' => ?_,fun _ _ => hc _,
    fun t ht => ⟨(hu t ht).1,fun A _ => ?_⟩,fun Y f => ?_⟩
  · rw [hs _ _ ht hs']
    rfl
  · simpa only [one_mul] using (P t).le_of_opNorm_le (hu t ht).2.2 A
  · exact ⟨_,(hG Y f).1,(hd Y (Matrix.diagonal f)).2.2,(hG Y f).2⟩

end StationaryStates.Common
