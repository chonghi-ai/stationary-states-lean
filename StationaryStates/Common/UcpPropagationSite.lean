import StationaryStates.Common.UcpBallFlow

/-! A v5 Lemma 7.1 applied to the genuine site generators and the exact
comparison estimate at B v4 L1543–1553. -/
noncomputable section
namespace StationaryStates.Common

open scoped Matrix.Norms.L2Operator

variable {d q : ℕ} [NeZero q]
    (T : FiniteSystem d q) (hc : SystemCompatible T) {M : ℝ} (hb : SystemBound T M)
    (hg : ∀ Y D x, GKForm (T Y D x)) (hs : SystemSupport T)
    (I : Finset (Fin d → ℤ)) (m : ℕ)
    {X Y : Finset (Fin d → ℤ)} {Q : QuasiLocal d q →L[ℂ] QuasiLocal d q}
    (hQ : AmbientSupported (quasiInclusion d q) X Q) (h1 : Q 1 = 0)
    {A : QuasiLocal d q}

include hc hb hg hs hQ h1

theorem quasiSite_propagation (hA : A ∈ Set.range (regionToAmbient (quasiInclusion d q) Y))
    (s : ℝ) (ht : 0 ≤ s) (k : ℕ) (hk : 1 ≤ k)
    (hsep : ∀ x ∈ X, ∀ y ∈ Y, 2 * (m : ℝ) * ((k-1 : ℕ) : ℝ) < dist x y) :
    ‖Q (quasiBallFlow T I m s A)‖ ≤
      ‖Q‖ * ‖A‖ * (nearIndices Finset.univ (ballSupport I m) X).card *
      (4 * (m : ℝ) + 1)^(d*(k-1)) * (M*s)^k / (k.factorial : ℝ) := by
  have hp := quasiSite_ball_profile T hc hb hg hs I m
  exact quasi_propagation I m
    (fun i => quasiSite (quasiInclusion d q) T (ballSupport I m i) i.val)
    (fun i => (hp i).1) (fun i => (hp i).2.1) M (fun i => (hp i).2.2)
    hQ h1 hA s ht k hk hsep

theorem quasiSite_boundary_estimate (N r : ℕ) (hA : A ∈ Set.range (quasiInclusion d q r))
    {s t : ℝ} (ht : s ∈ Set.Icc 0 t) (k : ℕ) (hk : 1 ≤ k) (hsize : r + 2*m*k ≤ N)
    (y : Fin d → ℤ) (hy : y ∉ latticeBox d (N-m)) (hX : X ⊆ latticeBall m y) :
    ‖Q (quasiBallFlow T (latticeBox d (N-m)) m s A)‖ ≤
      ‖Q‖ * ‖A‖ * ((4 * (m : ℝ) + 1)^d * M * t)^k / (k.factorial : ℝ) := by
  have hA' : A ∈ Set.range (regionToAmbient (quasiInclusion d q) (latticeBox d r)) := by
    obtain ⟨B,hB⟩ := hA
    exact ⟨B, (regionToAmbient_box (quasiInclusion d q) quasiInclusion_comp r B).trans hB⟩
  have hM : 0 ≤ M := (norm_nonneg (T (latticeBall m y) (latticeBall m y) y).toContinuousLinearMap).trans
    (hb _ _ (Finset.Subset.refl _) y (center_in_ball m y))
  let J := latticeBox d (N-m)
  have hp := quasiSite_ball_profile T hc hb hg hs J m
  have hsep := boundary_separation N m r k hk hsize hy hX
  have hm := quasi_propagation_ball J m
    (fun i => quasiSite (quasiInclusion d q) T (ballSupport J m i) i.val)
    (fun i => (hp i).1) (fun i => (hp i).2.1) M (fun i => (hp i).2.2)
    hQ h1 hA' s ht.1 k hk (fun x hx z hz => (hsep x hx z hz).1.trans_lt (hsep x hx z hz).2)
    hM y hX
  refine hm.trans ?_
  have hs0 := ht.1
  gcongr
  exact ht.2

theorem quasiSite_key_estimate (N r : ℕ) (hm : 1 ≤ m) (hN : r + 2*m ≤ N)
    (hA : A ∈ Set.range (quasiInclusion d q r)) {s t : ℝ} (ht : s ∈ Set.Icc 0 t)
    (y : Fin d → ℤ) (hy : y ∉ latticeBox d (N-m)) (hX : X ⊆ latticeBall m y) :
    let k := (N-r)/(2*m)
    ‖Q (quasiBallFlow T (latticeBox d (N-m)) m s A)‖ ≤
      ‖Q‖ * ‖A‖ * ((4 * (m : ℝ) + 1)^d * M * t)^k / (k.factorial : ℝ) :=
  quasiSite_boundary_estimate T hc hb hg hs m hQ h1 N r hA ht _
    (cut_depth_bounds N m r hm hN).1 (cut_depth_bounds N m r hm hN).2.1 y hy hX

end StationaryStates.Common
