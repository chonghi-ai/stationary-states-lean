import StationaryStates.Common.GaussIDNormalization
import StationaryStates.Common.MatchedBound

noncomputable section
namespace StationaryStates.Common
open scoped Matrix.Norms.L2Operator
open Filter Topology UniformSpace

open Matrix
open scoped ComplexOrder MatrixOrder
variable {d q : ℕ} [NeZero q] {α : Type} [Fintype α]
    (Φ : (Z : Finset (Fin d → ℤ)) → LocalObs Z q) (hΦ : ∀ Z, (Φ Z).IsHermitian)
    (F : (x : Fin d → ℤ) → α → LocalObs {x} q) (hd : 1 ≤ d) (hq : 1 ≤ q)
    (R : ℕ) (hR : 1 ≤ R) (hr : InteractionRange Φ R) (htr : InteractionTranslates Φ)
    (hf : SiteTranslates F) (hF : ∀ x a, (F x a).IsHermitian)
    (h0 : Φ ∅ = 0) (θ : ℝ) (hθ : 0 < θ)

theorem litBeta_positive : 0 < litBeta := by rw [litBeta_eq];positivity

def gaussianBoxAction (N : ℕ) (ρ : LocalObs (latticeBox d N) q) :=
  let Λ := latticeBox d N
  let H := boxHamiltonian Λ q Φ
  let hH := boxHamiltonian_hermitian Λ q Φ hΦ
  litPreGen (Real.sqrt 8) H hH.eigenvalues hH.eigenvectorUnitary
    (litInputs Λ q (fun x => F x.val)) ρ

omit [NeZero q] in
theorem gaussianBoxAction_eq (N : ℕ) (ρ : LocalObs (latticeBox d N) q) :
    gaussianBoxAction Φ hΦ F N ρ = (litRate:ℂ) • (lindbladBoxes litBeta litKappa litKappa_pos Φ hΦ F) N ρ := by
  have hH := boxHamiltonian_hermitian (latticeBox d N) q Φ hΦ
  unfold gaussianBoxAction litInputs lindbladBoxes
  rw [litPreGen_sum,lindbladPreSum,LinearMap.sum_apply,Finset.smul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  exact litPreGen_sqrt_eight (by positivity) _ hH _ _ (box_diagonal _ hH) _ rfl ρ

def gaussianBoxes : BoxPredual d q :=
  fun N => {
    toFun := gaussianBoxAction Φ hΦ F N
    map_add' := by intros; simp only [gaussianBoxAction_eq,map_add,smul_add]
    map_smul' := by
      intro a ρ
      simp only [gaussianBoxAction_eq,map_smul,RingHom.id_apply]
      exact smul_comm _ _ _
  }

omit [NeZero q] in
theorem gaussian_cdl_scale (N : ℕ) (ρ : LocalObs (latticeBox d N) q) :
    (lindbladBoxes litBeta litKappa litKappa_pos Φ hΦ F) N ρ = ((litRate⁻¹:ℝ):ℂ) • (gaussianBoxes Φ hΦ F) N ρ := by
  change _ = _ • gaussianBoxAction Φ hΦ F N ρ
  rw [gaussianBoxAction_eq,Complex.ofReal_inv,inv_smul_smul₀ (Complex.ofReal_ne_zero.mpr litRate_pos.ne')]

theorem gaussian_ggw_scale (N : ℕ) (ρ : LocalObs (latticeBox d N) q) :
    (lindbladBoxes litBeta litKappa litKappa_pos Φ hΦ F) N ρ = (((q:ℝ)^2/litRate:ℝ):ℂ) • (gaussianBoxes Φ hΦ (fun x a => (q:ℂ)⁻¹ • F x a)) N ρ := by
  rw [Complex.ofReal_div,Complex.ofReal_pow,Complex.ofReal_natCast]
  exact litGGW_identification (latticeBox d N) q (fun x => F x.val) Φ hΦ (NeZero.pos q) ρ

end StationaryStates.Common
