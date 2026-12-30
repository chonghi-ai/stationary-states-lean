# Paper A · Lean 4 index

**[Stationary states of quantum Gibbs samplers on the infinite lattice](https://www.alphaxiv.org/abs/2612.stationary-states-quantum-gibbs-samplers-infinite-lattice)**

Tsung-Hsi Tsai · alphaXiv v1 · 29 December 2026 · Manuscript v7 · 31 pages

[Shared project and build instructions](README.md) · [Paper B index](PAPER-B.md) · [Paper B on alphaXiv](https://www.alphaxiv.org/abs/2612.stationary-states-quantum-gibbs-samplers-low-dimensions)

The formalisation is based on manuscript v5. Page numbers and statement labels refer to the published v7 PDF. The index maps **20 statements** to **53 distinct declarations** through **56 source links**, including definitions. The original Lean checks were incremental through Batch 402. RC1 packaging used static checks only.

PDF SHA-256 · `889ad87633611fb5da7d66c1c300dd17bec77a2d59d937adc77449d0e1edf7bb`

## Three results to inspect first

The model on $\mathbb{Z}^d$ with $d\ge 1$ and single-site dimension $q\ge 2$ has a translation-invariant finite-range self-adjoint interaction and translates of a finite family of self-adjoint couplings generating the site algebra. The sampler uses a single Gaussian weight, with $\beta,\kappa>0$. The two forms are the Lindblad sum and the Poisson-clock sampler with update time $\theta>0$.

1. **[Theorem 2.1](#theorem-21) · Local characterisation.** An arbitrary state is KMS if and only if every site generator annihilates it.
2. **[Theorem 2.2](#theorem-22) · Stationarity.** Every translation-invariant stationary state is KMS.
3. **[Theorem 2.5](#theorem-25) · Limit points.** From a translation-invariant initial state, every weak-star limit point as time tends to infinity is a translation-invariant KMS state. The trajectory need not converge.

## Scope of the proofs

- **After Corollary 2.6.** Araki's one-dimensional uniqueness theorem [2] is a separate literature result. The formal equivalence in 2.6 does not require that theorem.
- **Proposition 9.4.** For the planar zero-field ferromagnetic Ising model with nearest-neighbour coupling $J>0$, use the specified Lindblad sampler with site couplings $X,Z$, $\beta J>\beta_0^{\mathrm{KS}}$ and $\beta\kappa^2\ge 24J$. Section 9.3 adapts the heat-bath argument of Köppl and Steenbeck [20] to the rates in (9.3). This adaptation lies outside the formalisation. The explicit hypothesis `KSBorelInput` requires two distinct specified Gibbs phases. It also requires a dense set of translation-invariant classical initial laws for each of which **one and the same solution** has both phases as limit points. Lean identifies the classical evolution and transfers the conclusion to diagonal restrictions. The result does not count all quantum limit points or assert density among all quantum initial states.

The three results listed above do not depend on either of these literature inputs. The formal proof of Theorem 2.2 goes through Theorem 2.5 and the integrated defect bound of Proposition 9.1.

## Inspecting a type

After [building the cumulative module](README.md#build-the-project), copy this entire block to `Inspect.lean` in a working copy. Follow the [inspection instructions](README.md#inspect-the-statements). Read the hypotheses in each type and unfold the relevant predicates. An axiom list alone cannot reveal mathematical premises passed as parameters.

```lean
import StationaryStates.Batch402
open StationaryStates.Common
set_option pp.proofs false
set_option pp.explicit true
#check translated_lindblad_iff_denseKMS
#check translated_clock_iff_denseKMS
#check denseKMS_iff_entireKMS
#check translated_stationary_iff_denseKMS
#check translated_attraction
#check KMSAttraction.cluster
#print KSBorelInput
#check propositionA94_borel_all
```

## Statement index

18 proved under the stated hypotheses, one earlier proof and one transfer with a literature input.

**Proved** includes conditional statements with their original hypotheses. **Earlier** denotes a proof carried forward from an earlier check. **Input** denotes a proved implication from a specified literature input. Status applies to the paper result as a whole. An entry marked `def` specifies part of a statement. All other links point to theorems.

Each page number gives the start of a statement in the PDF identified above. Use statement numbers across editions. Gaps in the numbering correspond to remarks. Each link goes to the declaration's first line. The middle column gives the first batch containing the declaration. Unless fully qualified, names lie in `StationaryStates.Common`. Read any preceding section variables and `include` directives with the declaration.

### Characterisation and dynamics

#### Theorem 2.1

**Proved** · p. 8

Every site generator annihilates a state exactly when the state is KMS. No translation assumption on the state is needed. The clock version uses a positive update time.

| Lean declaration | Batch | Source |
|---|---:|---|
| `translated_lindblad_iff_denseKMS` | 268 | [OrbitLocalKMS.lean · L51](StationaryStates/Common/OrbitLocalKMS.lean#L51) |
| `translated_clock_iff_denseKMS` | 268 | [OrbitLocalKMS.lean · L59](StationaryStates/Common/OrbitLocalKMS.lean#L59) |
| `denseKMS_iff_entireKMS` | 197 | [KmsEntireDense.lean · L59](StationaryStates/Common/KmsEntireDense.lean#L59) |

#### Theorem 2.2

**Proved** · p. 8

For a translation-invariant state, stationarity for either full generator implies the KMS condition. The Lean proof uses the limit-point result in 2.5.

| Lean declaration | Batch | Source |
|---|---:|---|
| `translated_stationary_iff_denseKMS` | 307 | [OrbitGlobalKMS.lean · L47](StationaryStates/Common/OrbitGlobalKMS.lean#L47) |
| `translated_attraction` | 307 | [OrbitGlobalKMS.lean · L27](StationaryStates/Common/OrbitGlobalKMS.lean#L27) |

#### Corollary 2.3

**Proved** · p. 8

Within the translation-invariant class the converse follows by summing the site identities. Both forms give the same stationary states.

| Lean declaration | Batch | Source |
|---|---:|---|
| `translated_stationary_iff_denseKMS` | 307 | [OrbitGlobalKMS.lean · L47](StationaryStates/Common/OrbitGlobalKMS.lean#L47) |
| `QuasiSiteStationary.fixed` | 160 | [OrbitClockTests.lean · L28](StationaryStates/Common/OrbitClockTests.lean#L28) |

#### Proposition 2.4

**Proved** · p. 8

Interior updates converge in norm on local observables uniformly on bounded time intervals. The resulting strongly continuous unital completely positive semigroup fixes exactly the stationary states.

| Lean declaration | Batch | Source |
|---|---:|---|
| `def quasiLocalCStar` | 65 | [QuasiLocal.lean · L13](StationaryStates/Common/QuasiLocal.lean#L13) |
| `translated_dynamics` | 107 | [OrbitModel.lean · L21](StationaryStates/Common/OrbitModel.lean#L21) |
| `stationaryStates_dynamics` | 109 | [LatticeDynamics.lean · L52](StationaryStates/Common/LatticeDynamics.lean#L52) |
| `sampler_formulas` | 103 | [InfiniteFormula.lean · L33](StationaryStates/Common/InfiniteFormula.lean#L33) |

#### Theorem 2.5

**Proved** · p. 8

From a translation-invariant initial state, weak-star limit points exist as time tends to infinity. Every such limit point is a translation-invariant KMS state.

| Lean declaration | Batch | Source |
|---|---:|---|
| `translated_attraction` | 307 | [OrbitGlobalKMS.lean · L27](StationaryStates/Common/OrbitGlobalKMS.lean#L27) |
| `KMSAttraction.cluster` | 307 | [OrbitCharacterization.lean · L17](StationaryStates/Common/OrbitCharacterization.lean#L17) |

#### Corollary 2.6

**Proved** · p. 9

A periodic translation-invariant state is fixed. Uniqueness within the translation-invariant KMS class is equivalent to convergence to a common state from all translation-invariant initial states.

| Lean declaration | Batch | Source |
|---|---:|---|
| `KMSAttraction.periodic` | 307 | [OrbitCharacterization.lean · L27](StationaryStates/Common/OrbitCharacterization.lean#L27) |
| `KMSAttraction.unique_iff` | 307 | [OrbitConvergenceCriterion.lean · L33](StationaryStates/Common/OrbitConvergenceCriterion.lean#L33) |
| `translated_attraction` | 307 | [OrbitGlobalKMS.lean · L27](StationaryStates/Common/OrbitGlobalKMS.lean#L27) |

### Local generators

#### Lemma 3.1

**Earlier** · p. 9

The site generator in a finite box satisfies detailed balance. It preserves the Gibbs state in the dual picture and is self-adjoint and nonpositive in the Gibbs inner product.

| Lean declaration | Batch | Source |
|---|---:|---|
| `lemma31_region` | 16 | [BoxLemma.lean · L34](StationaryStates/Common/BoxLemma.lean#L34) |

#### Lemma 3.2

**Proved** · p. 10

The distance to the complement controls both operator-norm errors. The clock estimate retains the factor θ.

| Lean declaration | Batch | Source |
|---|---:|---|
| `lemmaA32` | 380 | [OrbitLocality.lean · L18](StationaryStates/Common/OrbitLocality.lean#L18) |
| `lattice_infDist_compl` | 380 | [OrbitBoundaryDistance.lean · L7](StationaryStates/Common/OrbitBoundaryDistance.lean#L7) |
| `siteLimit_formula` | 103 | [InfiniteFormula.lean · L19](StationaryStates/Common/InfiniteFormula.lean#L19) |
| `translated_clock_limit` | 91 | [UcpClockModel.lean · L28](StationaryStates/Common/UcpClockModel.lean#L28) |

#### Lemma 3.3

**Proved** · p. 11

A state fixed by a single update at one positive time annihilates the corresponding generator, and conversely.

| Lean declaration | Batch | Source |
|---|---:|---|
| `translated_one_update` | 135 | [StepDecay.lean · L50](StationaryStates/Common/StepDecay.lean#L50) |
| `translated_clock_kernel` | 135 | [StepDecay.lean · L58](StationaryStates/Common/StepDecay.lean#L58) |

### Entropy production

#### Lemma 5.1

**Proved** · p. 12

The Fourier kernel identity gives the weighted commutator representation of the Dirichlet form, including integrability.

| Lean declaration | Batch | Source |
|---|---:|---|
| `lemma51` | 245 | [DirichletForm.lean · L26](StationaryStates/Common/DirichletForm.lean#L26) |
| `lemma51_integrable` | 245 | [DirichletForm.lean · L17](StationaryStates/Common/DirichletForm.lean#L17) |
| `entropyQ_hat` | 240 | [EntropyConvolution.lean · L18](StationaryStates/Common/EntropyConvolution.lean#L18) |

#### Lemma 5.2

**Proved** · p. 13

For a faithful density matrix, the entropy production is an integral of squared commutator norms. The endpoints have measure zero.

| Lean declaration | Batch | Source |
|---|---:|---|
| `lemma52` | 263 | [DirichletExpose.lean · L51](StationaryStates/Common/DirichletExpose.lean#L51) |
| `lemma52_inner` | 262 | [DirichletStrip.lean · L30](StationaryStates/Common/DirichletStrip.lean#L30) |
| `lemma52_outer` | 262 | [DirichletStrip.lean · L59](StationaryStates/Common/DirichletStrip.lean#L59) |

#### Proposition 5.3

**Proved** · p. 13

For a measurable complex weight of finite weighted cost and a faithful density matrix, the quarter-shift bound uses the Hilbert–Schmidt norm. Shifted Gaussian weights give the half-shift trace-norm estimate.

| Lean declaration | Batch | Source |
|---|---:|---|
| `proposition53` | 266 | [UcpDefectProposition.lean · L26](StationaryStates/Common/UcpDefectProposition.lean#L26) |
| `proposition53_half` | 266 | [UcpDefectProposition.lean · L45](StationaryStates/Common/UcpDefectProposition.lean#L45) |
| `proposition53_ae` | 399 | [DefectLebesgue.lean · L40](StationaryStates/Common/DefectLebesgue.lean#L40) |

### Propagation and entropy balance

#### Lemma 7.1

**Proved** · p. 16

Propagation for a finite update family allows arbitrary support. The bound keeps the strict distance condition, the count of initial balls and the factorial denominator.

| Lean declaration | Batch | Source |
|---|---:|---|
| `lemmaA71` | 379 | [OrbitPropagationRegion.lean · L31](StationaryStates/Common/OrbitPropagationRegion.lean#L31) |
| `quasi_propagation` | 128 | [UcpPropagationQuasi.lean · L22](StationaryStates/Common/UcpPropagationQuasi.lean#L22) |

#### Lemma 7.2

**Proved** · p. 16

The interior error and the exterior tail decay faster than any inverse power over fixed time windows. This gives approximate invariance in the bulk for stationary states.

| Lean declaration | Batch | Source |
|---|---:|---|
| `translated_bulk` | 119 | [OrbitBulkModel.lean · L19](StationaryStates/Common/OrbitBulkModel.lean#L19) |

#### Lemma 7.3

**Proved** · p. 18

The integrated entropy production equals a relative entropy difference. The boundary bound is uniform in the stationary state and the regularisation parameter.

| Lean declaration | Batch | Source |
|---|---:|---|
| `lemma73` | 345 | [UcpBalanceModel.lean · L20](StationaryStates/Common/UcpBalanceModel.lean#L20) |

#### Proposition 7.5

**Proved** · p. 19

For any stationary state and fixed KMS test, the sites where the defect is at least a given positive threshold have upper Banach density zero. The estimate does not exclude a defect at an individual site.

| Lean declaration | Batch | Source |
|---|---:|---|
| `propositionA75` | 346 | [BalanceDensity.lean · L21](StationaryStates/Common/BalanceDensity.lean#L21) |
| `KMSInDensity.shifted_entire` | 343 | [OrbitDensityTests.lean · L27](StationaryStates/Common/OrbitDensityTests.lean#L27) |

### Uniqueness of the dynamics

#### Lemma 8.1

**Proved** · p. 21

A strongly continuous contraction semigroup with the prescribed local right derivatives is unique. Translation covariance follows. See the definition of `QuasiUnique` for the comparison class.

| Lean declaration | Batch | Source |
|---|---:|---|
| `translated_dynamics_unique` | 112 | [OrbitCovariantModel.lean · L21](StationaryStates/Common/OrbitCovariantModel.lean#L21) |
| `QuasiUnique.eq` | 112 | [OrbitSymmetry.lean · L37](StationaryStates/Common/OrbitSymmetry.lean#L37) |
| `def QuasiUnique` | 112 | [OrbitSymmetry.lean · L20](StationaryStates/Common/OrbitSymmetry.lean#L20) |

### Limit points and the Ising example

#### Proposition 9.1

**Proved** · p. 22

Along either flow from a translation-invariant state, each specified defect test is square integrable in time with a bound independent of the initial state.

| Lean declaration | Batch | Source |
|---|---:|---|
| `translated_lindblad_bound` | 303 | [OrbitSquareBounds.lean · L31](StationaryStates/Common/OrbitSquareBounds.lean#L31) |
| `translated_clock_bound` | 303 | [OrbitSquareBounds.lean · L44](StationaryStates/Common/OrbitSquareBounds.lean#L44) |

#### Lemma 9.3

**Proved** · p. 24

On the diagonal algebra the five spin-flip rates satisfy detailed balance. They are nonincreasing in the energy change exactly when βκ² ≥ 24J.

| Lean declaration | Batch | Source |
|---|---:|---|
| `isingSite_diagonal` | 366 | [IsingSite.lean · L45](StationaryStates/Common/IsingSite.lean#L45) |
| `isingSite_eval` | 366 | [IsingClassical.lean · L45](StationaryStates/Common/IsingClassical.lean#L45) |
| `isingRate_balance` | 344 | [IsingRate.lean · L21](StationaryStates/Common/IsingRate.lean#L21) |
| `isingRate_order_iff` | 344 | [IsingRate.lean · L27](StationaryStates/Common/IsingRate.lean#L27) |
| `isingDiagonal_adjoin` | 378 | [IsingAdjoin.lean · L45](StationaryStates/Common/IsingAdjoin.lean#L45) |
| `isingDiagonalEquiv_isometry` | 378 | [IsingIdentification.lean · L44](StationaryStates/Common/IsingIdentification.lean#L44) |

#### Proposition 9.4

**Input** · p. 26

Assuming the classical two-phase input, both phases are limit points of the same restricted trajectory for a dense Gδ set of translation-invariant classical initial laws. The lifted trajectory fails to converge.

| Lean declaration | Batch | Source |
|---|---:|---|
| `propositionA94_borel` | 397 | [DlrBorelTransfer.lean · L41](StationaryStates/Common/DlrBorelTransfer.lean#L41) |
| `propositionA94_borel_all` | 397 | [DlrBorelTransfer.lean · L47](StationaryStates/Common/DlrBorelTransfer.lean#L47) |
| `ksForward_unique` | 386 | [KsUnique.lean · L36](StationaryStates/Common/KsUnique.lean#L36) |
| `ksOrbit_forward` | 387 | [KsOrbit.lean · L28](StationaryStates/Common/KsOrbit.lean#L28) |
| `dlrBorel_iff` | 396 | [DlrBorelEquiv.lean · L39](StationaryStates/Common/DlrBorelEquiv.lean#L39) |
| `ksNearest_iff` | 400 | [IsingNearest.lean · L44](StationaryStates/Common/IsingNearest.lean#L44) |
| `nearestGibbs_iff` | 400 | [IsingNearest.lean · L28](StationaryStates/Common/IsingNearest.lean#L28) |
