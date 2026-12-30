import StationaryStates.Batch52

noncomputable section
namespace StationaryStates.Common
open scoped Matrix.Norms.L2Operator
open Filter Topology UniformSpace

def balanceBoundary (d i l : ℕ) := latticeBox d (i+2*l) \ latticeBox d i

def balanceEta (d R : ℕ) (c : ℝ) (e : ℕ → ℝ) (i l N : ℕ) : ℝ :=
  c * (latticeBox d N).card *
    (2*(∑' j, shellTailTerm d N (l-R) e j) + 3*(balanceBoundary d i l).card * e (l+1))

def balanceIndex (L : ℕ → ℕ) (i k : ℕ) : ℕ :=
  (fun r => r + 2*L r)^[k] i

def balanceWeight (d i l : ℕ) : ℝ :=
  (balanceBoundary d i l).card * (2*(l:ℝ)+1)^(2*d)

def scaleErrors (d R : ℕ) (c : ℝ) (e : ℕ → ℝ) (L : ℕ → ℕ) (i k : ℕ) : ℝ :=
  let r := balanceIndex L i k
  let s := balanceIndex L i (k+1)
  balanceEta d R c e r (L r) (s + L s)

def scaleWeights (d : ℕ) (L : ℕ → ℕ) (i k : ℕ) : ℝ :=
  let r := balanceIndex L i k
  balanceWeight d r (L r)

def ScaleCriterion (d R : ℕ) (c : ℝ) (e : ℕ → ℝ) (L : ℕ → ℕ) : Prop :=
  Monotone L ∧ (∀ i, R ≤ L i) ∧
  (∀ i, ¬ Summable (fun k => (scaleWeights d L i k)⁻¹)) ∧
  (∀ i, Summable (scaleErrors d R c e L i)) ∧
  Tendsto (fun i => ∑' k, scaleErrors d R c e L i k) atTop (𝓝 0)

theorem balanceIndex_zero (L : ℕ → ℕ) (i : ℕ) : balanceIndex L i 0 = i := rfl

theorem balanceIndex_succ (L : ℕ → ℕ) (i k : ℕ) :
    balanceIndex L i (k+1) = balanceIndex L i k + 2*L (balanceIndex L i k) :=
  Function.iterate_succ_apply' _ _ _

end StationaryStates.Common
