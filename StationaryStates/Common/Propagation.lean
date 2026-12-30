import StationaryStates.Common.PropagationAdvance

/-! Keep one outer input and one horizon for every depth and every site. -/
noncomputable section
namespace StationaryStates.Common

open MeasureTheory
open scoped Matrix.Norms.L2Operator

variable {Ω ι : Type} [DecidableEq Ω] {X R Y : Finset Ω} {h : X ⊆ Y} {q : ℕ}
variable (I : Finset ι) (D : ι → Finset Ω) (hD : ∀ i, D i ⊆ Y)
variable (T : ι → LocalObs Y q →ₗ[ℂ] LocalObs Y q)
variable {Q : LocalObs Y q →ₗ[ℂ] LocalObs Y q}

variable (hT : ∀ i ∈ I, BoxSupported (hD i) (T i)) (hT1 : ∀ i ∈ I, T i 1 = 0)
variable (hR : R ⊆ Y) (B : LocalObs R q) (m : ℝ) (b : ℕ) (s : ℝ)
variable (hm : 0 ≤ m) (hM : ∀ i ∈ I, ‖(T i).toContinuousLinearMap‖ ≤ m)
variable (hb : ∀ i ∈ I, (nearIndices I D (D i)).card ≤ b)
variable (hU : ∀ t ∈ Set.Icc 0 s, ∀ P, ‖opExp t (∑ i ∈ I, T i) P‖ ≤ ‖P‖)
variable (hF : ∀ i ∈ I, ∀ t ∈ Set.Icc 0 s, ∀ P, ‖opExp t (farSum I D T (D i)) P‖ ≤ ‖P‖)
include hD hT hT1 hm hM hb hU hF

/-- At depth zero the last index may meet R. At a successor, use T i as the test. -/
theorem propagation_term (n : ℕ) :
    let A := regionEmbed hR q B
    let U := ∑ j ∈ I, T j
    ∀ i ∈ I, Safe I D R n (D i) → ∀ u ∈ Set.Icc 0 s,
      ‖T i (opExp u U A)‖ ≤ m * ‖A‖ * (b : ℝ)^n * propagationWeight m u n := by
  intro A U
  induction n with
  | zero =>
    intro i hi _ u hu
    have he := (T i).toContinuousLinearMap.le_opNorm (opExp u U A)
    have hm' := mul_le_mul (hM i hi) (hU u hu A) (norm_nonneg (opExp u U A)) hm
    simpa only [propagationWeight, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one,
      mul_one] using he.trans hm'
  | succ n ih =>
    intro i hi hsafe u hu
    obtain ⟨hd, hn⟩ := (safe_succ_iff I D R (D i) n).mp hsafe
    have hv : ∀ t ∈ Set.Icc 0 u, ∀ P, ‖opExp t (farSum I D T (D i)) P‖ ≤ ‖P‖ :=
      fun t ht => hF i hi t ⟨ht.1, ht.2.trans hu.2⟩
    have he := propagation_advance I D hD T hT (hT i hi) (hT1 i hi) hR hd u hu.1 B hv m b n
      (fun j hj v hvt => ih j ((mem_nearIndices I D (D i) j).mp hj).1 (hn j hj)
        v ⟨hvt.1, hvt.2.trans hu.2⟩)
    refine he.trans ?_
    have hc : ((nearIndices I D (D i)).card : ℝ) ≤ (b : ℝ) := Nat.cast_le.mpr (hb i hi)
    have hbase := mul_le_mul_of_nonneg_right (hM i hi) (norm_nonneg A)
    have hcount := mul_le_mul hbase hc (Nat.cast_nonneg _) (mul_nonneg hm (norm_nonneg A))
    have hpow := mul_le_mul_of_nonneg_right hcount (pow_nonneg (Nat.cast_nonneg b : (0:ℝ) ≤ b) n)
    refine (mul_le_mul_of_nonneg_right hpow (propagationWeight_nonneg hm hu.1 (n+1))).trans_eq ?_
    rw [pow_succ]
    ring

variable (hQ : BoxSupported h Q) (h1 : Q 1 = 0) (hs : 0 ≤ s)
variable (hV : ∀ t ∈ Set.Icc 0 s, ∀ P, ‖opExp t (farSum I D T X) P‖ ≤ ‖P‖)
include hQ h1 hs hV

/-- One initial neighborhood, then k-1 factors b. The norm is taken after embedding. -/
theorem propagation_bound (k : ℕ) (hk : 1 ≤ k) (hsafe : Safe I D R k X) :
    let A := regionEmbed hR q B
    let U := ∑ i ∈ I, T i
    ‖Q (opExp s U A)‖ ≤ ‖Q.toContinuousLinearMap‖ * ‖A‖ * (nearIndices I D X).card *
      (b : ℝ)^(k-1) * (m*s)^k / (k.factorial : ℝ) := by
  cases k with
  | zero => exact (Nat.not_succ_le_zero 0 hk).elim
  | succ n =>
    intro A U
    obtain ⟨hd, hn⟩ := (safe_succ_iff I D R X n).mp hsafe
    have hi := propagation_term I D hD T hT hT1 hR B m b s hm hM hb hU hF n
    have he := propagation_advance I D hD T hT hQ h1 hR hd s hs B hV m b n
      (fun i hit => hi i ((mem_nearIndices I D X i).mp hit).1 (hn i hit))
    simpa only [propagationWeight, Nat.succ_sub_one, ← mul_div_assoc] using he

end StationaryStates.Common
