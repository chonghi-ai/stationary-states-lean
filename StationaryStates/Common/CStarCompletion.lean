import StationaryStates.Batch52

noncomputable section
namespace StationaryStates.Common
open scoped Matrix.Norms.L2Operator
open Filter Topology UniformSpace

variable {A : Type} [SeminormedRing A] [StarRing A]

theorem preStar_uniform (hs : ∀ x : A, ‖star x‖ = ‖x‖) :
    UniformContinuous (star : A → A) := by
  suffices h : Isometry (star : A → A) from h.uniformContinuous
  rw [isometry_iff_dist_eq]
  intro x y
  rw [dist_eq_norm, dist_eq_norm, ← star_sub, hs]

def completionStarRing (hs : ∀ x : A, ‖star x‖ = ‖x‖) : StarRing (Completion A) where
  star := Completion.map star
  star_involutive := by
    intro x
    induction x using Completion.induction_on with
    | hp =>
      exact isClosed_eq (Completion.continuous_map.comp Completion.continuous_map) continuous_id
    | ih x => rw [Completion.map_coe (preStar_uniform hs), Completion.map_coe (preStar_uniform hs), star_star]
  star_mul x y := by
    change Completion.map (star : A → A) (x*y) = Completion.map star y * Completion.map star x
    induction x, y using Completion.induction_on₂ with
    | hp =>
      exact isClosed_eq ((Completion.continuous_map (f := (star : A → A))).comp (continuous_fst.mul continuous_snd))
        (((Completion.continuous_map (f := (star : A → A))).comp continuous_snd).mul
          ((Completion.continuous_map (f := (star : A → A))).comp continuous_fst))
    | ih x y =>
      rw [← Completion.coe_mul, Completion.map_coe (preStar_uniform hs), star_mul,
        Completion.map_coe (preStar_uniform hs), Completion.map_coe (preStar_uniform hs),
        Completion.coe_mul]
  star_add x y := by
    change Completion.map (star : A → A) (x+y) = Completion.map star x + Completion.map star y
    induction x, y using Completion.induction_on₂ with
    | hp =>
      exact isClosed_eq ((Completion.continuous_map (f := (star : A → A))).comp (continuous_fst.add continuous_snd))
        (((Completion.continuous_map (f := (star : A → A))).comp continuous_fst).add
          ((Completion.continuous_map (f := (star : A → A))).comp continuous_snd))
    | ih x y =>
      rw [← Completion.coe_add, Completion.map_coe (preStar_uniform hs), star_add,
        Completion.map_coe (preStar_uniform hs), Completion.map_coe (preStar_uniform hs),
        Completion.coe_add]

variable [NormedAlgebra ℂ A] [StarModule ℂ A]

def completionCStar (hs : ∀ x : A, ‖star x‖ = ‖x‖)
    (ha : ∀ x : A, ‖star x * x‖ = ‖x‖ * ‖x‖) : CStarAlgebra (Completion A) := by
  letI : StarRing (Completion A) := completionStarRing hs
  have sc : Continuous (star : Completion A → Completion A) := Completion.continuous_map
  have st (x : A) : star (x : Completion A) = (↑(star x) : Completion A) :=
    Completion.map_coe (preStar_uniform hs) x
  letI : NormedAlgebra ℂ (Completion A) := { norm_smul_le := norm_smul_le }
  letI : StarModule ℂ (Completion A) := by
    constructor
    intro z x
    induction x using Completion.induction_on with
    | hp =>
      exact isClosed_eq (sc.comp ((continuous_const (y := z)).smul continuous_id))
        ((continuous_const (y := star z)).smul sc)
    | ih x => rw [← Completion.coe_smul, st, star_smul, st, Completion.coe_smul]
  letI : CStarRing (Completion A) := by
    constructor
    intro x
    induction x using Completion.induction_on with
    | hp => exact isClosed_le (continuous_norm.mul continuous_norm) (sc.mul continuous_id).norm
    | ih x =>
      rw [st, ← Completion.coe_mul, Completion.norm_coe, Completion.norm_coe, ha]
  exact {}

end StationaryStates.Common
