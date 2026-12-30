import StationaryStates.Batch384

noncomputable section
namespace StationaryStates.Common
open MeasureTheory Filter Topology
open scoped Matrix.Norms.L2Operator

variable (J : ℝ) (r : ℝ → ℝ) (Y : Finset (Fin 2 → ℤ)) (f : Config Y 2 → ℂ)

/-- Classical cylinder averages, without a reference to a quantum flow. -/
def ksAverage (μ : SpinMeasure) (Y : Finset (Fin 2 → ℤ)) (f : Config Y 2 → ℂ) : ℂ :=
  ∫ η, f (isingAssign Y η) ∂μ

def ksPatch (Y : Finset (Fin 2 → ℤ)) (x : Fin 2 → ℤ) := Y ∪ latticeBall 1 x

def ksUpdate (x : Fin 2 → ℤ) (σ : Config (ksPatch Y x) 2) : ℂ :=
  let η := isingRead σ
  (r (isingDelta J x η) : ℂ) * (f (isingAssign Y (isingFlip x η)) - f (isingAssign Y η))

theorem ksUpdate_eval (x : Fin 2 → ℤ) (η : IsingOmega) :
    ksUpdate J r Y f x (isingAssign (ksPatch Y x) η) =
    (r (isingDelta J x η) : ℂ) * (f (isingAssign Y (isingFlip x η)) - f (isingAssign Y η)) := by
  have h (z : ↥Y) : isingRead (isingAssign (ksPatch Y x) η) z.val = η z.val :=
    isingRead_assign _ (Finset.mem_union_left _ z.property)
  have a : isingAssign Y (isingRead (isingAssign (ksPatch Y x) η)) = isingAssign Y η :=
    funext h
  have b : isingAssign Y (isingFlip x (isingRead (isingAssign (ksPatch Y x) η))) =
      isingAssign Y (isingFlip x η) := by
    funext z
    simp only [isingAssign,isingFlip,h z]
  dsimp only [ksUpdate]
  rw [isingDelta_read J x η (show latticeBall 1 x ⊆ ksPatch Y x from Finset.subset_union_right),
    a,b]

theorem ksPatch_card (x : Fin 2 → ℤ) : (ksPatch Y x).card ≤ Y.card + 9 := by
  apply (Finset.card_union_le _ _).trans
  rw [card_latticeBall]
  norm_num

theorem ksAverage_bound (μ : SpinMeasure) : ‖ksAverage μ Y f‖ ≤ ‖f‖ := by
  have h := norm_integral_le_of_norm_le_const (μ := (μ : Measure IsingOmega))
    (f := fun η => f (isingAssign Y η)) (C := ‖f‖)
    (Eventually.of_forall (fun η => norm_le_pi_norm f (isingAssign Y η)))
  simpa only [ksAverage,probReal_univ,mul_one] using h

theorem ksAverage_ext {μ ν : SpinMeasure}
    (h : ∀ Y f, ksAverage μ Y f = ksAverage ν Y f) : μ = ν := by
  apply measureLaw_injective
  funext Z σ
  have he := h Z (fun τ => if τ = σ then 1 else 0)
  unfold ksAverage at he
  rw [measureLaw_integral μ Z (fun τ => if τ = σ then (1 : ℂ) else 0),
    measureLaw_integral ν Z (fun τ => if τ = σ then (1 : ℂ) else 0)] at he
  simp only [smul_ite,smul_zero,Finset.sum_ite_eq',
    Finset.mem_univ,if_true,Complex.real_smul,mul_one] at he
  exact Complex.ofReal_injective he

end StationaryStates.Common
