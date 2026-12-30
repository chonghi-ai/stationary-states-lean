import StationaryStates.Common.UcpRenyiTransfer

/-! B v4 Proposition 8.7, first inequality. Each predual is the
exponential of the actual sum of generators, without factorization. -/
noncomputable section
namespace StationaryStates.Common

open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator

variable {Ω : Type} [DecidableEq Ω] {Λ I : Finset Ω} (hI : I ⊆ Λ)
    (q : ℕ) (β κ : ℝ) (hκ : 0 < κ) (H : LocalObs Λ q) (hH : H.IsHermitian)
    {α : ↥I → Type} [∀ x, Fintype (α x)] (F : (x : ↥I) → α x → LocalObs {x.val} q)
    (θ : ℝ) (hθ : 0 ≤ θ)

theorem lindbladSum_gk : GKForm (lindbladSum hI q β κ hκ H hH F) :=
  gkForm_sum Finset.univ _ (fun x _ => timeGen_gk β κ hκ H hH (siteInputs hI q F x))

include hθ in
theorem clockSum_gk : GKForm (clockSum hI q β κ hκ H hH F θ) :=
  gkForm_sum Finset.univ _ (fun x _ =>
    gkForm_update (gkForm_cp (timeGen_gk β κ hκ H hH (siteInputs hI q F x)) hθ)
      (clockUpdate_one β κ hκ H hH (siteInputs hI q F x) θ))

theorem lindbladPreSum_density {t : ℝ} (ht : 0 ≤ t) (ρ : Density (Config Λ q)) :
    ∃ σ : Density (Config Λ q), σ.mat = opExp t (lindbladPreSum hI q β κ hκ H hH F) ρ.mat :=
  gkFlow_density (lindbladSum_dual hI q β κ hκ H hH F)
    (lindbladSum_gk hI q β κ hκ H hH F) ht ρ

include hθ in
theorem clockPreSum_density {t : ℝ} (ht : 0 ≤ t) (ρ : Density (Config Λ q)) :
    ∃ σ : Density (Config Λ q), σ.mat = opExp t (clockPreSum hI q β κ hκ H hH F θ) ρ.mat :=
  gkFlow_density (clockSum_dual hI q β κ hκ H hH F θ)
    (clockSum_gk hI q β κ hκ H hH F θ hθ) ht ρ

variable [NeZero q]

include hθ in
theorem clockSum_renyi_contraction (hF : ∀ x i, (F x i).IsHermitian)
    (s₀ : ℝ) (hs : 0 ≤ s₀) (hB : ∀ x, ∑ i, ‖F x i‖^2 ≤ s₀) (k : ℝ)
    (hc : RenyiContraction (boxGibbs β H hH) (lindbladPreSum hI q β κ hκ H hH F) k) :
    RenyiContraction (boxGibbs β H hH) (clockPreSum hI q β κ hκ H hH F θ)
      (clockRate (clockMass β κ s₀) θ * k) :=
  renyi_contraction_transfer _ (boxGibbs_faithful β H hH) _ _
    (lindbladPreSum_sandwich hI q β κ hκ H hH F hF) k _ _
    (clockPreSum_sandwich hI q β κ hκ H hH F θ hF) (clockSum_dual hI q β κ hκ H hH F θ)
    (clockSum_gk hI q β κ hκ H hH F θ hθ) _
    (clockRate_nonneg (clockMass_nonneg β κ hs) hθ)
    (fun A => (clockSum_comparison hI q β κ hκ H hH F hF s₀ hs hB θ hθ A).2) hc

end StationaryStates.Common
