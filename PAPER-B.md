# Paper B · Lean 4 index

**[Stationary states of quantum Gibbs samplers in one and two dimensions](https://www.alphaxiv.org/abs/2612.stationary-states-quantum-gibbs-samplers-low-dimensions)**

Tsung-Hsi Tsai · alphaXiv v1 · 30 December 2026 · Manuscript v6 · 43 pages

[Shared project and build instructions](README.md) · [Paper A index](PAPER-A.md) · [Paper A on alphaXiv](https://www.alphaxiv.org/abs/2612.stationary-states-quantum-gibbs-samplers-infinite-lattice)

The formalisation is based on manuscript v4. Page numbers and statement labels refer to the published v6 PDF. The index maps **34 statements** to **90 distinct declarations** through **94 source links**, including definitions. The original Lean checks were incremental through Batch 402. RC1 packaging used static checks only.

PDF SHA-256 · `0f74f984aaec577df236b0c7d47fd4540874e844737af2c07569405c3e75accd`

## Three results to inspect first

The model on $\mathbb{Z}^d$ with $d\ge 1$ and single-site dimension $q\ge 2$ has a translation-invariant finite-range self-adjoint interaction and translates of a finite family of self-adjoint couplings generating the site algebra. The sampler uses a single Gaussian weight, with $\beta,\kappa>0$. The two forms are the Lindblad sum and the Poisson-clock sampler with update time $\theta>0$.

1. **[Theorem 2.1](#theorem-21) · Stationarity.** In one dimension, and in two dimensions for commuting interactions, every stationary state is KMS. The state need not be translation invariant.
2. **[Corollary 2.2](#corollary-22) · Time averages.** In this regime, if the KMS state is unique, then time averages converge to it from every initial state. Pointwise convergence for arbitrary initial states requires further arguments.
3. **[Corollary 2.4](#corollary-24) · Binary toric code.** On the infinite plane, the KMS state is unique for every finite positive inverse temperature. The project proves uniqueness directly and applies it to both samplers.

## Scope of the proofs

- **Corollary 2.2.** The implication from uniqueness to convergence of time averages is internal. The premise appears inside `CesaroConclusion`. Automatic uniqueness on a general chain is the separate result of Araki (1975, Theorem 1).
- **Corollary 2.3.** `BorelPhaseInput` supplies the classical Aizenman–Higuchi classification of planar Ising Gibbs measures. Lean transfers this decomposition to quantum states.
- **Corollary 2.4.** The Lean proof `tpProjector_unique` supplies the projector-model premise at twice the inverse temperature. The endpoint `corollaryB24_internal` needs no external toric-code uniqueness theorem.
- **Theorems 2.7–2.9.** Use the paper's matched parameters $\beta=\sqrt{8}$ and $\kappa=1/\sqrt{2}$ with the specified couplings. The finite-box rates must be positive and uniform in the box size. Theorem 2.7 uses `GGWChainInput` for relative entropy decay (GGW, Theorem 1.1, Eq. (1.4)). Theorem 2.8 uses `CDLInput` with `BoxDivergenceDecay` (CDL, Theorem 3.2(ii)). For 2.9(i) the input is `CDLUnitInput` (CDL, Theorem 3.2(i)). For 2.9(ii) it is `CDLInput` with `BoxRenyiDecay` (CDL, Theorem 3.2(ii)). Relative entropy decay alone does not supply the order-two contraction used for the clock transfer.
- **Remark 8.8(iv).** The further relative entropy claim uses CDL, Theorem 3.3. The contraction factor must be the same for all tensor powers and all input states, including states entangled across copies. This additional argument is outside the count below. Theorem 2.9 does not require it.

Theorem 2.1 uses the entropy balance and recursion of Section 6. It requires neither a finite-box mixing rate nor a uniqueness theorem. The numerical observations in Section 9 are outside the Lean claims. The three programs discussed in the paper are outside this source distribution. They correspond to 14 of the 19 observations. Items 6, 9, 10, 17 and 18 were calculated separately.

## Inspecting a type

After [building the cumulative module](README.md#build-the-project), copy this entire block to `Inspect.lean` in a working copy. Follow the [inspection instructions](README.md#inspect-the-statements). Read the hypotheses in each type and unfold the relevant predicates. An axiom list alone cannot reveal mathematical premises passed as parameters.

```lean
import StationaryStates.Batch402
open StationaryStates.Common
set_option pp.proofs false
set_option pp.explicit true
#check theoremB21
#print CesaroConclusion
#check corollaryB22
#check tpKms_unique
#check corollaryB24_internal
#print BorelPhaseInput
#check corollaryB23_borel
```

## Statement index

28 proved under the stated hypotheses, one earlier proof, one split result and four transfers with literature inputs.

**Proved** includes conditional statements with their original hypotheses. **Earlier** denotes a proof carried forward from an earlier check. **Input** denotes a proved implication from a specified literature input. **Split** separates a proved implication from a further assertion supplied by the literature. Status applies to the paper result as a whole. An entry marked `def` specifies part of a statement. All other links point to theorems.

Each page number gives the start of a statement in the PDF identified above. Use statement numbers across editions. Gaps in the numbering correspond to remarks. Each link goes to the declaration's first line. The middle column gives the first batch containing the declaration. Unless fully qualified, names lie in `StationaryStates.Common`. Read any preceding section variables and `include` directives with the declaration.

### Classification and examples

#### Theorem 2.1

**Proved** · p. 8

Stationarity implies the KMS condition in one dimension and for commuting interactions in two dimensions. The formal result also supplies the converse for both samplers.

| Lean declaration | Batch | Source |
|---|---:|---|
| `theoremB21` | 340 | [BalanceClassification.lean · L42](StationaryStates/Common/BalanceClassification.lean#L42) |
| `lowDimensional_stationary` | 340 | [BalanceLowDimension.lean · L38](StationaryStates/Common/BalanceLowDimension.lean#L38) |

#### Corollary 2.2

**Split** · p. 8

Under 2.1, uniqueness among all KMS states gives weak-star convergence of time averages for every initial state. Araki supplies automatic uniqueness in one dimension.

| Lean declaration | Batch | Source |
|---|---:|---|
| `corollaryB22` | 340 | [BalanceClassification.lean · L49](StationaryStates/Common/BalanceClassification.lean#L49) |
| `quasi_cesaro_kms` | 324 | [OrbitCesaroKMS.lean · L30](StationaryStates/Common/OrbitCesaroKMS.lean#L30) |
| `theoremB21` | 340 | [BalanceClassification.lean · L42](StationaryStates/Common/BalanceClassification.lean#L42) |

#### Corollary 2.3

**Input** · p. 9

For the zero-field nearest-neighbour ferromagnetic Ising model on the plane, the classical phase classification gives all stationary states by diagonal lifting. A single coefficient works for every event. The two phases may coincide.

| Lean declaration | Batch | Source |
|---|---:|---|
| `corollaryB23_borel` | 397 | [DlrBorelTransfer.lean · L15](StationaryStates/Common/DlrBorelTransfer.lean#L15) |
| `dlrBorel_iff` | 396 | [DlrBorelEquiv.lean · L39](StationaryStates/Common/DlrBorelEquiv.lean#L39) |
| `borelPhase_transfer` | 396 | [DlrBorelEquiv.lean · L50](StationaryStates/Common/DlrBorelEquiv.lean#L50) |
| `ising_stationary_integral` | 372 | [ClassicalPhases.lean · L33](StationaryStates/Common/ClassicalPhases.lean#L33) |
| `nearestPhase_iff` | 400 | [IsingNearest.lean · L39](StationaryStates/Common/IsingNearest.lean#L39) |
| `nearestGibbs_iff` | 400 | [IsingNearest.lean · L28](StationaryStates/Common/IsingNearest.lean#L28) |
| `isingSegment_integral` | 372 | [ClassicalPhases.lean · L16](StationaryStates/Common/ClassicalPhases.lean#L16) |
| `ising_phase_stationary` | 364 | [UcpDlrIsing.lean · L39](StationaryStates/Common/UcpDlrIsing.lean#L39) |

#### Corollary 2.4

**Proved** · p. 9

In the binary toric code on the infinite plane with two qubits per site, the KMS state is unique at every finite positive inverse temperature. Both samplers have this unique stationary state and all time averages converge to it.

| Lean declaration | Batch | Source |
|---|---:|---|
| `corollaryB24_internal` | 394 | [TpConclusion.lean · L36](StationaryStates/Common/TpConclusion.lean#L36) |
| `tpKms_unique` | 394 | [TpConclusion.lean · L13](StationaryStates/Common/TpConclusion.lean#L13) |
| `tpProjector_unique` | 394 | [TpConclusion.lean · L21](StationaryStates/Common/TpConclusion.lean#L21) |
| `tpPair_exchange` | 393 | [TpKExchange.lean · L34](StationaryStates/Common/TpKExchange.lean#L34) |
| `tpGlobal_unique` | 392 | [TpLocalUnique.lean · L40](StationaryStates/Common/TpLocalUnique.lean#L40) |

### From mixing in boxes to convergence on the lattice

#### Proposition 2.5

**Proved** · p. 10

Assume the stated full-box mixing-time limit for every positive accuracy. This yields norm convergence on observables, weak-star convergence from every state, uniqueness and convergence of local Gibbs expectations.

| Lean declaration | Batch | Source |
|---|---:|---|
| `translated_box_mixing` | 198 | [MixingTheorem.lean · L46](StationaryStates/Common/MixingTheorem.lean#L46) |
| `def QuasiMixingTheorem` | 198 | [MixingTheorem.lean · L20](StationaryStates/Common/MixingTheorem.lean#L20) |
| `def QuasiEquilibrium` | 192 | [MixingConclusion.lean · L18](StationaryStates/Common/MixingConclusion.lean#L18) |

#### Corollary 2.6

**Proved** · p. 10

A uniform finite-box trace-norm decay estimate with polynomial volume prefactor gives a local exponential estimate for each strictly smaller positive rate.

| Lean declaration | Batch | Source |
|---|---:|---|
| `translated_box_mixing` | 198 | [MixingTheorem.lean · L46](StationaryStates/Common/MixingTheorem.lean#L46) |
| `def QuasiRate` | 178 | [MixingRate.lean · L15](StationaryStates/Common/MixingRate.lean#L15) |

#### Theorem 2.7

**Input** · p. 10

The finite-chain relative entropy estimate of GGW gives the Lindblad rate for the specified trace-orthogonal traceless basis. The proof rescales the couplings by 1/q.

| Lean declaration | Batch | Source |
|---|---:|---|
| `theoremB27` | 370 | [MatchedChain.lean · L27](StationaryStates/Common/MatchedChain.lean#L27) |
| `ChainBasis.normalized` | 370 | [MatchedFrame.lean · L35](StationaryStates/Common/MatchedFrame.lean#L35) |
| `litGGW_identification` | 164 | [GaussIDNormalization.lean · L60](StationaryStates/Common/GaussIDNormalization.lean#L60) |

#### Theorem 2.8

**Input** · p. 10

The small-interaction estimate of CDL supplies Lindblad decay for the full nonidentity Pauli family with range measured in graph distance. The threshold includes equality.

| Lean declaration | Batch | Source |
|---|---:|---|
| `theoremB28_graph` | 382 | [MatchedSmall.lean · L23](StationaryStates/Common/MatchedSmall.lean#L23) |
| `matched_graph_distance` | 353 | [MatchedRange.lean · L19](StationaryStates/Common/MatchedRange.lean#L19) |
| `matched_small` | 353 | [MatchedRange.lean · L35](StationaryStates/Common/MatchedRange.lean#L35) |

#### Theorem 2.9

**Input** · p. 10

The clock conclusion uses separate order-two Rényi estimates for nearest-neighbour chains and small interactions, followed by 8.7. Either branch suffices under its own hypotheses.

| Lean declaration | Batch | Source |
|---|---:|---|
| `theoremB29_chain` | 384 | [MatchedOpenChain.lean · L34](StationaryStates/Common/MatchedOpenChain.lean#L34) |
| `theoremB29_small` | 382 | [MatchedSmall.lean · L31](StationaryStates/Common/MatchedSmall.lean#L31) |
| `chain_unit_bonds` | 383 | [UcpChainBonds.lean · L55](StationaryStates/Common/UcpChainBonds.lean#L55) |
| `scaledChain_decay` | 381 | [ChainEstimate.lean · L22](StationaryStates/Common/ChainEstimate.lean#L22) |
| `proposition87` | 173 | [UcpRenyiProposition.lean · L22](StationaryStates/Common/UcpRenyiProposition.lean#L22) |

### Locality

#### Proposition 3.1

**Proved** · p. 12

The model yields the locality estimate LR′ directly, including the infinite-volume case. The appendix hypothesis LR₀ is unnecessary here.

| Lean declaration | Batch | Source |
|---|---:|---|
| `translated_fullLR` | 83 | [ThermalLR.lean · L48](StationaryStates/Common/ThermalLR.lean#L48) |

#### Lemma 3.2

**Proved** · p. 12

Distance to the added sites controls the boundary error for nested regions and the infinite-volume limit. The clock estimate retains the factor θ.

| Lean declaration | Batch | Source |
|---|---:|---|
| `translated_boundary` | 89 | [QuasiBoundary.lean · L23](StationaryStates/Common/QuasiBoundary.lean#L23) |

#### Lemma 3.3

**Proved** · p. 13

Both forms admit a nonnegative nonincreasing locality profile with summable weighted tail. Commuting interactions allow truncation at the range.

| Lean declaration | Batch | Source |
|---|---:|---|
| `translated_quasiLocality` | 81 | [SiteLimitModels.lean · L58](StationaryStates/Common/SiteLimitModels.lean#L58) |
| `commuting_quasiLocality` | 81 | [SiteLimitModels.lean · L41](StationaryStates/Common/SiteLimitModels.lean#L41) |

#### Lemma 3.4

**Proved** · p. 13

The far-support bounds apply to the closed algebra of any distant set, including infinite sets, in finite and infinite volume. The self-adjoint bound allows scalar shifts.

| Lean declaration | Batch | Source |
|---|---:|---|
| `translated_quasiFar` | 98 | [UcpFarModel.lean · L40](StationaryStates/Common/UcpFarModel.lean#L40) |
| `commuting_quasiFar` | 98 | [UcpFarModel.lean · L31](StationaryStates/Common/UcpFarModel.lean#L31) |
| `def QuasiRegionFar` | 398 | [FarClosedRegion.lean · L28](StationaryStates/Common/FarClosedRegion.lean#L28) |
| `quasiFarEstimate_closed` | 398 | [FarClosedRegion.lean · L12](StationaryStates/Common/FarClosedRegion.lean#L12) |
| `quasiSiteFar.region` | 398 | [FarClosedRegion.lean · L35](StationaryStates/Common/FarClosedRegion.lean#L35) |
| `model_regionFar` | 398 | [FarRegionModels.lean · L18](StationaryStates/Common/FarRegionModels.lean#L18) |
| `translated_regionFar` | 398 | [FarRegionModels.lean · L36](StationaryStates/Common/FarRegionModels.lean#L36) |
| `commuting_regionFar` | 398 | [FarRegionModels.lean · L27](StationaryStates/Common/FarRegionModels.lean#L27) |

### Entropy production and one-sided loss

#### Lemma 4.1

**Proved** · p. 14

The trace-pairing adjoint satisfies the half-defect identity even for singular density matrices.

| Lean declaration | Batch | Source |
|---|---:|---|
| `halfDefect_predual` | 213 | [HalfIdentity.lean · L35](StationaryStates/Common/HalfIdentity.lean#L35) |

#### Lemma 4.2

**Proved** · p. 15

A faithful input and finite weighted cost give the half-defect estimate. The drift terms are integrable. The two kernel costs are finite, using 4.3 for the drift kernel.

| Lean declaration | Batch | Source |
|---|---:|---|
| `lemma42a` | 271 | [UcpFluxSchwarz.lean · L31](StationaryStates/Common/UcpFluxSchwarz.lean#L31) |
| `lemma42b` | 288 | [FluxDrift.lean · L54](StationaryStates/Common/FluxDrift.lean#L54) |
| `lemma42b_integrable` | 288 | [FluxDrift.lean · L47](StationaryStates/Common/FluxDrift.lean#L47) |
| `lemma42c` | 302 | [GaussianKappa.lean · L44](StationaryStates/Common/GaussianKappa.lean#L44) |
| `lemma42a_ae` | 399 | [DefectLebesgue.lean · L56](StationaryStates/Common/DefectLebesgue.lean#L56) |

#### Lemma 4.3

**Proved** · p. 16

The lower bound on the kernel and decay of the drift yield finite cost at every positive inverse temperature.

| Lean declaration | Batch | Source |
|---|---:|---|
| `lemma43` | 300 | [DriftKappa.lean · L27](StationaryStates/Common/DriftKappa.lean#L27) |

#### Proposition 4.4

**Proved** · p. 16

For a faithful density matrix and a positive test, the one-sided Lindblad loss admits both a second-moment estimate and a coarse operator-norm estimate.

| Lean declaration | Batch | Source |
|---|---:|---|
| `proposition44` | 305 | [UcpFluxProposition.lean · L18](StationaryStates/Common/UcpFluxProposition.lean#L18) |

#### Corollary 4.5

**Proved** · p. 17

Zero entropy production at a faithful state forces the full trace-pairing adjoint to annihilate its density matrix.

| Lean declaration | Batch | Source |
|---|---:|---|
| `corollary45` | 305 | [UcpFluxProposition.lean · L29](StationaryStates/Common/UcpFluxProposition.lean#L29) |

#### Proposition 4.7

**Proved** · p. 17

The one-step bound compares a faithful reference state with a possibly singular state using relative entropy. The Lean name predates the numbering of Remark 4.6.

| Lean declaration | Batch | Source |
|---|---:|---|
| `proposition46` | 296 | [PinskerLoss.lean · L33](StationaryStates/Common/PinskerLoss.lean#L33) |

### Conditional surprisal

#### Lemma 5.1

**Proved** · p. 18

The conditional surprisal of a faithful joint state is positive semidefinite. Its second moment has a bound depending only on the first subsystem dimension. This includes a trivial second factor.

| Lean declaration | Batch | Source |
|---|---:|---|
| `lemmaB51` | 310 | [UcpSurprisalTensor.lean · L45](StationaryStates/Common/UcpSurprisalTensor.lean#L45) |
| `lemmaB51_trivial` | 312 | [UcpSurprisalLift.lean · L11](StationaryStates/Common/UcpSurprisalLift.lean#L11) |

### Boundary balance and recursion

#### Lemma 6.1

**Proved** · p. 19

There exists a KMS state with explicit strictly positive lower bounds for all its finite-volume marginals.

| Lean declaration | Batch | Source |
|---|---:|---|
| `faithful_kms_exists` | 212 | [OrbitFaithfulKMS.lean · L24](StationaryStates/Common/OrbitFaithfulKMS.lean#L24) |

#### Lemma 6.2

**Proved** · p. 20

The midpoint state obeys the logarithmic estimate. Restriction to nested regions preserves the locality profile in the entropy comparison.

| Lean declaration | Batch | Source |
|---|---:|---|
| `nestedEntropy_transfer` | 316 | [NestedTransfer.lean · L36](StationaryStates/Common/NestedTransfer.lean#L36) |
| `nestedLogMonotone_lindblad` | 317 | [DpiNested.lean · L58](StationaryStates/Common/DpiNested.lean#L58) |
| `nestedLogMonotone_clock` | 317 | [DpiNested.lean · L64](StationaryStates/Common/DpiNested.lean#L64) |
| `quasiSiteLocality.restrict` | 401 | [LocalityRestriction.lean · L13](StationaryStates/Common/LocalityRestriction.lean#L13) |

#### Corollary 6.3

**Proved** · p. 20

For a faithful input, the square root of the relevant entropy production controls the trace-norm error for each form.

| Lean declaration | Batch | Source |
|---|---:|---|
| `lindblad_nested_small` | 314 | [OrbitLindbladLoss.lean · L36](StationaryStates/Common/OrbitLindbladLoss.lean#L36) |
| `clock_nested_small` | 315 | [OrbitClockLoss.lean · L40](StationaryStates/Common/OrbitClockLoss.lean#L40) |

#### Lemma 6.4

**Proved** · p. 21

The same profile controls the flux bound, coarse bound and approximate monotonicity. For the truncated profile the error vanishes at layer widths at least twice the range.

| Lean declaration | Batch | Source |
|---|---:|---|
| `lemmaB64` | 330 | [BalanceFlux.lean · L47](StationaryStates/Common/BalanceFlux.lean#L47) |
| `translated_balance` | 337 | [BalanceModels.lean · L25](StationaryStates/Common/BalanceModels.lean#L25) |
| `balanceEta_zero` | 313 | [BalanceSizes.lean · L43](StationaryStates/Common/BalanceSizes.lean#L43) |
| `uniformBalance_of_locality` | 337 | [BalanceUniform.lean · L39](StationaryStates/Common/BalanceUniform.lean#L39) |
| `locality_same_profile` | 401 | [LocalityRestriction.lean · L30](StationaryStates/Common/LocalityRestriction.lean#L30) |

#### Lemma 6.5

**Earlier** · p. 22

The recursion, divergent reciprocal weight sum and summable errors bound the first term by the error sum.

| Lean declaration | Batch | Source |
|---|---:|---|
| `StationaryStates.B.lemma65` | 01 | [Recursion.lean · L96](StationaryStates/B/Recursion.lean#L96) |

#### Proposition 6.6

**Proved** · p. 23

Given the prescribed scales, the divergent reciprocal sum and a finite error sum tending to zero, the midpoint bound implies the KMS condition for every stationary state.

| Lean declaration | Batch | Source |
|---|---:|---|
| `propositionB66_prescribed` | 373 | [UcpCriterionScales.lean · L29](StationaryStates/Common/UcpCriterionScales.lean#L29) |
| `boxJ_criterion` | 333 | [BalanceRecursion.lean · L41](StationaryStates/Common/BalanceRecursion.lean#L41) |
| `translated_scale_decay` | 337 | [BalanceModels.lean · L42](StationaryStates/Common/BalanceModels.lean#L42) |
| `PrescribedScales.from_ambient` | 401 | [LocalityRestriction.lean · L37](StationaryStates/Common/LocalityRestriction.lean#L37) |

### Finite-volume comparisons

#### Lemma 8.1

**Proved** · p. 28

The propagation estimate is shared with Paper A, Lemma 7.1. It covers a closed algebra of arbitrary support.

| Lean declaration | Batch | Source |
|---|---:|---|
| `lemmaA71` | 379 | [OrbitPropagationRegion.lean · L31](StationaryStates/Common/OrbitPropagationRegion.lean#L31) |
| `quasi_propagation` | 128 | [UcpPropagationQuasi.lean · L22](StationaryStates/Common/UcpPropagationQuasi.lean#L22) |

#### Lemma 8.2

**Proved** · p. 28

For a given admissible locality profile, the two errors in the comparison with full-box evolution retain that profile for all nonnegative times, m ≥ 1 and N ≥ r + 2m.

| Lean declaration | Batch | Source |
|---|---:|---|
| `quasiFlow_comparison` | 111 | [ScaleLimit.lean · L42](StationaryStates/Common/ScaleLimit.lean#L42) |
| `translated_flow_scales` | 114 | [ScaleModels.lean · L54](StationaryStates/Common/ScaleModels.lean#L54) |
| `def GivenWeightComparison` | 402 | [FlowGivenWeight.lean · L34](StationaryStates/Common/FlowGivenWeight.lean#L34) |
| `quasiFlow_given_weight` | 402 | [FlowGivenWeight.lean · L42](StationaryStates/Common/FlowGivenWeight.lean#L42) |
| `lemmaB82_given` | 402 | [FlowGivenWeight.lean · L74](StationaryStates/Common/FlowGivenWeight.lean#L74) |
| `comparison_weight_mono` | 402 | [FlowGivenWeight.lean · L19](StationaryStates/Common/FlowGivenWeight.lean#L19) |

#### Corollary 8.3

**Proved** · p. 29

The exponential or truncated profile gives superpolynomial accuracy uniformly on a fixed local box over the stated growing time windows.

| Lean declaration | Batch | Source |
|---|---:|---|
| `translated_flow_scales` | 114 | [ScaleModels.lean · L54](StationaryStates/Common/ScaleModels.lean#L54) |
| `def QuasiFlowScales` | 113 | [ScaleStatement.lean · L21](StationaryStates/Common/ScaleStatement.lean#L21) |
| `commuting_flow_scales` | 114 | [ScaleModels.lean · L23](StationaryStates/Common/ScaleModels.lean#L23) |
| `quasiFlowScales_of_dynamics` | 113 | [ScaleStatement.lean · L49](StationaryStates/Common/ScaleStatement.lean#L49) |

#### Lemma 8.4

**Proved** · p. 32

At the specified Gaussian parameter point, rescaling the Hamiltonian matches the Gibbs density and fixes the time factor in the literature generator.

| Lean declaration | Batch | Source |
|---|---:|---|
| `litSampler_identification` | 151 | [GaussIDSites.lean · L53](StationaryStates/Common/GaussIDSites.lean#L53) |
| `litScaledH_density` | 149 | [GaussIDScaling.lean · L39](StationaryStates/Common/GaussIDScaling.lean#L39) |

#### Lemma 8.6

**Proved** · p. 34

The clock Dirichlet form is bounded below by the Lindblad form times the explicit positive update factor.

| Lean declaration | Batch | Source |
|---|---:|---|
| `lemma86` | 141 | [UcpClockLemma.lean · L19](StationaryStates/Common/UcpClockLemma.lean#L19) |

#### Proposition 8.7

**Proved** · p. 34

Assuming sandwiched order-two Rényi contraction for the Lindblad flow, the clock flow inherits a rescaled contraction and a trace-norm decay bound.

| Lean declaration | Batch | Source |
|---|---:|---|
| `proposition87` | 173 | [UcpRenyiProposition.lean · L22](StationaryStates/Common/UcpRenyiProposition.lean#L22) |

### Appendix A

#### Lemma A.1

**Proved** · p. 40

The commutator bound extends to all matrices on the enlarged support after adjoining a disjoint region, with a factor of two.

| Lean declaration | Batch | Source |
|---|---:|---|
| `lemmaA1` | 195 | [UcpTwirlRegion.lean · L48](StationaryStates/Common/UcpTwirlRegion.lean#L48) |
| `ambient_twirl_bound` | 200 | [UcpTwirlQuasi.lean · L19](StationaryStates/Common/UcpTwirlQuasi.lean#L19) |

#### Proposition A.2

**Proved** · p. 40

The stated LR₀ hypothesis gives LR′ with explicit constants. Zero interaction is handled separately.

| Lean declaration | Batch | Source |
|---|---:|---|
| `propositionA2` | 211 | [UcpLrThermal.lean · L63](StationaryStates/Common/UcpLrThermal.lean#L63) |
