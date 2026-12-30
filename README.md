# Stationary states of quantum Gibbs samplers

**Lean 4 · RC1** · Tsung-Hsi Tsai · [MIT License](LICENSE) · [Distribution notes](NOTICE.md)

This project accompanies two papers. Open the index for the paper you are reading to find the starting page of each statement, its hypotheses and the corresponding Lean declarations.

| Paper on alphaXiv | Statement index | Formalisation based on | Published manuscript |
|---|---|---|---|
| A · [Stationary states of quantum Gibbs samplers on the infinite lattice](https://www.alphaxiv.org/abs/2612.stationary-states-quantum-gibbs-samplers-infinite-lattice) | [20 statements · 56 links](PAPER-A.md) | v5 | v7 · alphaXiv v1 · 29 December 2026 |
| B · [Stationary states of quantum Gibbs samplers in one and two dimensions](https://www.alphaxiv.org/abs/2612.stationary-states-quantum-gibbs-samplers-low-dimensions) | [34 statements · 94 links](PAPER-B.md) | v4 | v6 · alphaXiv v1 · 30 December 2026 |

**For a full project build, use [`lake build StationaryStates.Batch402`](#build-the-project).** The compatibility file [StationaryStates.lean](StationaryStates.lean) imports only Batch 01. The two papers share modules and should be built together.

## Where to start

| Question | Paper | Results |
|---|---|---|
| How do site generators characterise KMS states? | A | [Theorem 2.1](PAPER-A.md#theorem-21) |
| What follows from translation invariance of the state? | A | [Stationarity, Theorem 2.2](PAPER-A.md#theorem-22) · [Limit points, Theorem 2.5](PAPER-A.md#theorem-25) |
| When can translation invariance of the state be dropped? | B | [Theorem 2.1](PAPER-B.md#theorem-21) in one dimension and for commuting interactions in two dimensions |
| What does uniqueness imply for time averages? | B | [Corollary 2.2](PAPER-B.md#corollary-22) · [Planar binary toric code, Corollary 2.4](PAPER-B.md#corollary-24) |

The 150 source links identify 139 distinct declarations, including eight definitions. Four declarations appear in both indices. Each source link ends in a line number such as `#L42`. In a local editor, open the named file at that line. The indices follow the published numbering, including [B 4.7](PAPER-B.md#proposition-47), whose Lean name retains an earlier number.

## Scope of verification

The original checks were incremental through Batch 402. Of the 54 indexed statements, 46 have proofs under their stated hypotheses and two use earlier checked proofs ([A 3.1](PAPER-A.md#lemma-31) and [B 6.5](PAPER-B.md#lemma-65)). The other six have the following qualifications.

- **B 2.2** proves convergence of time averages under uniqueness. Araki supplies general one-dimensional uniqueness separately, as in the discussion following A 2.6. The project proves uniqueness for the planar binary toric code in B 2.4.
- **[A 9.4](PAPER-A.md#proposition-94)** assumes the classical two-phase conclusion for the rates in (9.3). The adaptation of the heat-bath argument in Section 9.3 lies outside Lean.
- **[B 2.3](PAPER-B.md#corollary-23)** uses the classical Ising phase classification. **[B 2.7](PAPER-B.md#theorem-27), [2.8](PAPER-B.md#theorem-28) and [2.9](PAPER-B.md#theorem-29)** use specified finite-volume estimates. The two branches of 2.9 have different inputs.

The indices spell out the assumptions for [A](PAPER-A.md#scope-of-the-proofs) and [B](PAPER-B.md#scope-of-the-proofs). Read the types together with their definitions. A premise supplied as a theorem parameter can be absent from an axiom report. The checks do not establish the applicability of external results, the additional argument in B Remark 8.8(iv), the wording of the papers or any numerical observations.

## Check the files

RC1 was assembled using **static checks only**. All 1,332 Lean files and three project configuration files are byte-identical to the archived source set. No clean build, kernel replay or numerical experiment was run for this packaging step. The distribution excludes build products, dependencies, historical audit logs and scripts, numerical programs and manuscripts.

From the extracted directory containing this file, verify the 1,343 entries in [SHA256SUMS](SHA256SUMS). The list excludes itself. Use one of the following commands.

```sh
# Linux
sha256sum --check --quiet SHA256SUMS

# macOS
shasum -a 256 -c SHA256SUMS
```

## Build the project

Use a fresh working copy with Git and a Lean toolchain manager such as elan. The original environment was Linux x86-64. The following files fix the build inputs.

| File | Setting |
|---|---|
| [lean-toolchain](lean-toolchain) | Lean 4.28.0 |
| [lakefile.toml](lakefile.toml) | `autoImplicit = false` and the mathlib requirement |
| [lake-manifest.json](lake-manifest.json) | Nine pinned dependencies, including mathlib at `8f9d9cff6bd728b17a24e163c9402775d9e6a365` |

Provide the pinned dependencies locally or allow Lake to fetch them. Keep the manifest unchanged. Run the following command from the project root.

```sh
lake build StationaryStates.Batch402
```

The [cumulative module](StationaryStates/Batch402.lean) reaches all 1,331 modules under `StationaryStates/`, including Batches 01–402. The separate compatibility file accounts for the remaining Lean source. If a build fails, record the toolchain version, the dependency revisions and the first error.

## Inspect the statements

After the build, copy the complete Lean block from [Paper A](PAPER-A.md#inspecting-a-type) or [Paper B](PAPER-B.md#inspecting-a-type) into `Inspect.lean` next to this guide. Run the command below, then replace the block to inspect the other paper.

```sh
lake env lean -DautoImplicit=false Inspect.lean
```

The examples display selected types and definitions. A separate kernel replay of compiled modules would require its own check.

## Authorship and citation

Both papers disclose that ChatGPT and Claude carried out the formulation of the research questions, literature review, mathematical derivations, manuscript preparation and Lean formalisation. Tsung-Hsi Tsai coordinated the research and has not independently verified the mathematical arguments or their formalisation.

When citing a result, identify the paper, its statement number and the software version or commit. Cite both papers when using results from both. The [distribution notes](NOTICE.md) distinguish the project licence from the terms for the papers and dependencies.
