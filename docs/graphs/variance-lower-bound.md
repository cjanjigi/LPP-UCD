<!-- Generated from variance-lower-bound.json by scripts/render-graphs.mjs. -->

# Dependency graph: variance lower bound

[Variance lower bounds for passage times in directed last-passage percolation](../../manuscripts/variance-lower-bound/variance-lpp-standalone.pdf) · [Interactive graph](https://cjanjigi.github.io/LPP-UCD/?graph=variance-lower-bound)

An arrow from A to B means that the written proof of B uses A.

```mermaid
flowchart LR
  G0["Main results"]
  G1["Translation rates"]
  G2["Excursions and the a priori bound"]
  G3["Balanced transfers"]
  G4["Changing the weight of one block"]
  G5["Transfer at one scale"]
  G6["Transfers at many scales"]
  G7["The compulsory vertex"]
  G1 --> G2
  G1 --> G3
  G1 --> G4
  G2 --> G5
  G3 --> G5
  G4 --> G5
  G5 --> G6
  G6 --> G7
  G7 --> G0
```

| Lean | Meaning | Results |
| :--- | :--- | ---: |
| ✓ Formalized | The statement is proved in Lean, and the comparator checks it. | 3 |
| • Lean lemma | The Lean proof contains a result that plays this role. Its form can differ from the text. | 37 |
| ○ Not formalized | There is no Lean statement. | 1 |
| Remark | A comment in the text. | 1 |

## Main results

The density bound, the variance bound it implies, and the reduction to dyadic path lengths.

```mermaid
flowchart TD
  R0["<b>Theorem 2.1</b><br/>Density bound for the passage time"]:::formalized
  R1["<b>Lemma 2.2</b><br/>A bounded density forces a large variance"]:::formalized
  R2["<b>Corollary 2.3</b><br/>Variance and concentration bounds"]:::formalized
  R3["<b>Remark 2.4</b><br/>Consequence for the fluctuation exponent"]
  R4["<b>Lemma 3.4</b><br/>Conditional density given the geodesic"]
  R5["<b>Lemma 3.7</b><br/>Reduction to powers of two"]
  R6["<b>Corollary 6.1</b><br/>Layered graphs"]:::none
  R7(["Proposition 3.5"]):::outside
  R8(["Proposition 3.6"]):::outside
  R9(["Lemma 3.1"]):::outside
  R10(["Lemma 5.22"]):::outside
  R4 --> R0
  R7 --> R0
  R8 --> R0
  R5 --> R0
  R0 --> R2
  R1 --> R2
  R2 --> R3
  R9 --> R4
  R0 --> R6
  R7 --> R6
  R10 --> R6
  classDef formalized stroke:#287255,stroke-width:3px
  classDef none stroke-dasharray:5 4
  classDef outside stroke-dasharray:2 3
```

| Result | | Page | Lean |
| :--- | :--- | ---: | :--- |
| **Theorem&nbsp;2.1** | Density bound for the passage time | 3 | ✓ Formalized<br>[`lc`](../../VarianceBound/Fluctuation/Frozen/Results/Lc.lean#L16) |
| **Lemma&nbsp;2.2** | A bounded density forces a large variance | 4 | ✓ Formalized<br>[`dens_var`](../../VarianceBound/Fluctuation/Frozen/Results/DensVar.lean#L19)<br>The moment bound assumes that the moment of order $`q`$ is finite. |
| **Corollary&nbsp;2.3** | Variance and concentration bounds | 4 | ✓ Formalized<br>[`lcvar`](../../VarianceBound/Fluctuation/Frozen/Results/LcVar.lean#L35) |
| **Remark&nbsp;2.4** | Consequence for the fluctuation exponent | 4 | Remark<br>The lower bound on the liminf is part of Corollary 2.3. |
| **Lemma&nbsp;3.4** | Conditional density given the geodesic | 7 | [`conditional_cap`](../../VarianceBound/Core/ConditionalDensity.lean#L86) |
| **Lemma&nbsp;3.7** | Reduction to powers of two | 8 | [`normalized_density`](../../VarianceBound/Proof/GeneralDensity.lean#L181) |
| **Corollary&nbsp;6.1** | Layered graphs | 26 | ○ Not formalized |

## Translation rates

How much a log-concave law changes under a small translation.

```mermaid
flowchart TD
  R0["<b>Lemma 3.1</b><br/>Formula for the translation rate"]
  R1["<b>Lemma 3.2</b><br/>Comparison with the Hellinger integral"]
  R2["<b>Lemma 3.3</b><br/>Translation rate through test functions"]
  R0 --> R1
```

| Result | | Page | Lean |
| :--- | :--- | ---: | :--- |
| **Lemma&nbsp;3.1** | Formula for the translation rate | 5 | [`rate_peak`](../../VarianceBound/Comparison/TranslationRate.lean#L218), [`overlap_bound`](../../VarianceBound/Comparison/Overlap.lean#L69) |
| **Lemma&nbsp;3.2** | Comparison with the Hellinger integral | 6 | [`hellinger_rate`](../../VarianceBound/Comparison/Overlap.lean#L271) |
| **Lemma&nbsp;3.3** | Translation rate through test functions | 6 | [`translation_dual`](../../VarianceBound/Comparison/SmoothTests.lean#L299) |

## Excursions and the a priori bound

Optimality of the geodesic as a family of gap conditions, and a first bound on translation rates.

```mermaid
flowchart TD
  R0["<b>Proposition 3.5</b><br/>A priori bound on translation rates"]
  R1["<b>Lemma 4.1</b><br/>Optimality through excursions"]
  R2["<b>Lemma 4.2</b><br/>Near-tie rates are finite and additive"]
  R3["<b>Lemma 4.3</b><br/>Translation rates bound near ties"]
  R4["<b>Lemma 4.4</b><br/>A tail inequality for log-concave densities"]
  R5["<b>Lemma 4.5</b><br/>Translation rate of a block of weights"]
  R6["<b>Lemma 4.6</b><br/>Estimate for one path segment"]
  R7(["Lemma 3.1"]):::outside
  R8(["Lemma 3.3"]):::outside
  R5 --> R0
  R6 --> R0
  R2 --> R3
  R7 --> R3
  R8 --> R5
  R4 --> R5
  classDef outside stroke-dasharray:2 3
```

| Result | | Page | Lean |
| :--- | :--- | ---: | :--- |
| **Proposition&nbsp;3.5** | A priori bound on translation rates | 7 | [`apriori_rates`](../../VarianceBound/Core/Apriori.lean#L185) |
| **Lemma&nbsp;4.1** | Optimality through excursions | 9 | [`excursion_decomposition`](../../VarianceBound/Fluctuation/Model/ExcursionAux.lean#L255) |
| **Lemma&nbsp;4.2** | Near-tie rates are finite and additive | 9 | [`gap_rate_exists`](../../VarianceBound/Core/NearTie.lean#L112), [`near_tie_union`](../../VarianceBound/Core/NearTie.lean#L236) |
| **Lemma&nbsp;4.3** | Translation rates bound near ties | 10 | [`balanced_gap_flux`](../../VarianceBound/Core/Flux.lean#L172) |
| **Lemma&nbsp;4.4** | A tail inequality for log-concave densities | 10 | [`survival_log_deriv`](../../VarianceBound/Core/Survival.lean#L121) |
| **Lemma&nbsp;4.5** | Translation rate of a block of weights | 10 | [`short_block_rate`](../../VarianceBound/Core/ShortBlock.lean#L442) |
| **Lemma&nbsp;4.6** | Estimate for one path segment | 11 | [`segment_second_moment`](../../VarianceBound/Core/SegmentTail.lean#L386) |

## Balanced transfers

Near equality of translation rates across scales forces near invariance under moving weight between two blocks.

```mermaid
flowchart TD
  R0["<b>Lemma 5.1</b><br/>Near equality gives a cheap balanced transfer"]
  R1["<b>Lemma 5.2</b><br/>Loss of Hellinger distance under projection"]
  R2["<b>Lemma 5.3</b><br/>The remaining fibers"]
  R3(["Lemma 3.1"]):::outside
  R4(["Lemma 3.2"]):::outside
  R3 --> R0
  R4 --> R0
  R1 --> R0
  R2 --> R0
  R3 --> R2
  classDef outside stroke-dasharray:2 3
```

| Result | | Page | Lean |
| :--- | :--- | ---: | :--- |
| **Lemma&nbsp;5.1** | Near equality gives a cheap balanced transfer | 12 | [`balance`](../../VarianceBound/Comparison/Balance.lean#L209) |
| **Lemma&nbsp;5.2** | Loss of Hellinger distance under projection | 12 | [`affinity_loss`](../../VarianceBound/Comparison/AffinityLoss.lean#L578) |
| **Lemma&nbsp;5.3** | The remaining fibers | 13 | [`fiber_rate_mean`](../../VarianceBound/Comparison/BalanceAux.lean#L152), [`fiber_rate_clip`](../../VarianceBound/Comparison/BalanceAux.lean#L249) |

## Changing the weight of one block

A change of variables that changes a block sum in the environment while keeping the local optimality conditions.

```mermaid
flowchart TD
  R0["<b>Lemma 5.4</b><br/>Changing a block sum at fixed quantiles"]
  R1["<b>Lemma 5.5</b><br/>A lattice inequality for partial sums"]
  R2["<b>Lemma 5.6</b><br/>Monotone conditional laws"]
  R3["<b>Lemma 5.7</b><br/>Long excursions and disjoint buffers"]
  R4["<b>Lemma 5.8</b><br/>The fiber density and the local mass"]
  R5["<b>Lemma 5.9</b><br/>A lower bound on the local derivative"]
  R6(["Lemma 3.1"]):::outside
  R2 --> R0
  R1 --> R2
  R0 --> R3
  R3 --> R4
  R6 --> R5
  R4 --> R5
  classDef outside stroke-dasharray:2 3
```

| Result | | Page | Lean |
| :--- | :--- | ---: | :--- |
| **Lemma&nbsp;5.4** | Changing a block sum at fixed quantiles | 14 | [`lift_bounds`](../../VarianceBound/Core/Lift.lean#L86), [`quantile_chart`](../../VarianceBound/Core/QuantileChartLaw.lean#L519) |
| **Lemma&nbsp;5.5** | A lattice inequality for partial sums | 15 | [`kernel_mtp_marginal`](../../VarianceBound/Core/LatticeMarginal.lean#L252) |
| **Lemma&nbsp;5.6** | Monotone conditional laws | 15 | [`cdf_order`](../../VarianceBound/Core/QuantileChartAux.lean#L339) |
| **Lemma&nbsp;5.7** | Long excursions and disjoint buffers | 16 | [`exterior_gap_lift`](../../VarianceBound/Core/Lift.lean#L206) |
| **Lemma&nbsp;5.8** | The fiber density and the local mass | 17 | [`ratio_monotone`](../../VarianceBound/Core/FiberRatio.lean#L446), [`positive_pressure_peak`](../../VarianceBound/Core/PressureMassAux.lean#L470) |
| **Lemma&nbsp;5.9** | A lower bound on the local derivative | 17 | [`pressure_mass_test`](../../VarianceBound/Core/PressureMass.lean#L578) |

## Transfer at one scale

A transfer of weight between two blocks succeeds with probability bounded below.

```mermaid
flowchart TD
  R0["<b>Lemma 5.10</b><br/>Consequences of a regular scale"]
  R1["<b>Lemma 5.11</b><br/>What becomes an equality at the minimal block sum"]
  R2["<b>Lemma 5.12</b><br/>A transfer rarely stops"]
  R3["<b>Lemma 5.13</b><br/>The two local derivatives nearly agree"]
  R4["<b>Lemma 5.14</b><br/>A transfer nearly preserves the conditional law"]
  R5["<b>Proposition 5.15</b><br/>A successful transfer at one scale"]
  R6(["Lemma 3.2"]):::outside
  R7(["Lemma 4.3"]):::outside
  R8(["Lemma 5.1"]):::outside
  R9(["Lemma 4.2"]):::outside
  R10(["Lemma 5.4"]):::outside
  R11(["Lemma 5.7"]):::outside
  R12(["Lemma 3.1"]):::outside
  R13(["Lemma 5.9"]):::outside
  R6 --> R0
  R7 --> R0
  R8 --> R0
  R9 --> R2
  R10 --> R2
  R11 --> R2
  R0 --> R2
  R1 --> R2
  R12 --> R3
  R0 --> R3
  R2 --> R3
  R3 --> R4
  R13 --> R5
  R3 --> R5
  R4 --> R5
  classDef outside stroke-dasharray:2 3
```

| Result | | Page | Lean |
| :--- | :--- | ---: | :--- |
| **Lemma&nbsp;5.10** | Consequences of a regular scale | 18 | [`regular_rates`](../../VarianceBound/Core/RegularScale.lean#L25), [`exceptional_flux`](../../VarianceBound/Core/RegularScale.lean#L118) |
| **Lemma&nbsp;5.11** | What becomes an equality at the minimal block sum | 19 | [`lower_stop`](../../VarianceBound/Core/StopRateAux.lean#L436) |
| **Lemma&nbsp;5.12** | A transfer rarely stops | 19 | [`stop_rate`](../../VarianceBound/Core/StopRate.lean#L442) |
| **Lemma&nbsp;5.13** | The two local derivatives nearly agree | 20 | [`pressure_diff`](../../VarianceBound/Core/PressureDifference.lean#L491) |
| **Lemma&nbsp;5.14** | A transfer nearly preserves the conditional law | 20 | [`small_transfer`](../../VarianceBound/Core/TransferLaw.lean#L164) |
| **Proposition&nbsp;5.15** | A successful transfer at one scale | 21 | [`productive_pairs`](../../VarianceBound/Core/ProductivePair.lean#L560) |

## Transfers at many scales

Transfers at a positive fraction of the scales succeed simultaneously.

```mermaid
flowchart TD
  R0["<b>Lemma 5.16</b><br/>Few irregular scales"]
  R1["<b>Lemma 5.17</b><br/>Many good scales"]
  R2["<b>Lemma 5.18</b><br/>Minimal failing sets are rare"]
  R3["<b>Lemma 5.19</b><br/>Location of the excursion that causes a failure"]
  R4["<b>Lemma 5.20</b><br/>Probability of a failure at a fixed level"]
  R5["<b>Lemma 5.21</b><br/>Averaging over the level"]
  R6(["Lemma 3.2"]):::outside
  R7(["Proposition 5.15"]):::outside
  R8(["Lemma 5.7"]):::outside
  R9(["Lemma 4.2"]):::outside
  R10(["Lemma 5.4"]):::outside
  R11(["Lemma 4.3"]):::outside
  R6 --> R0
  R7 --> R1
  R0 --> R1
  R5 --> R2
  R8 --> R3
  R9 --> R4
  R10 --> R4
  R7 --> R4
  R3 --> R4
  R11 --> R5
  R3 --> R5
  R4 --> R5
  classDef outside stroke-dasharray:2 3
```

| Result | | Page | Lean |
| :--- | :--- | ---: | :--- |
| **Lemma&nbsp;5.16** | Few irregular scales | 22 | [`good_scale_count`](../../VarianceBound/Core/GoodScales.lean#L329)<br>Proved inside `good_scale_count`. |
| **Lemma&nbsp;5.17** | Many good scales | 22 | [`good_scale_count`](../../VarianceBound/Core/GoodScales.lean#L329) |
| **Lemma&nbsp;5.18** | Minimal failing sets are rare | 23 | [`minimal_failure_count`](../../VarianceBound/Core/MinimalFailure.lean#L269) |
| **Lemma&nbsp;5.19** | Location of the excursion that causes a failure | 23 | [`tying_excursion`](../../VarianceBound/Core/TyingExcursion.lean#L446) |
| **Lemma&nbsp;5.20** | Probability of a failure at a fixed level | 24 | [`first_hit_bound`](../../VarianceBound/Core/FirstHit.lean#L593) |
| **Lemma&nbsp;5.21** | Averaging over the level | 24 | [`minimal_set_probability`](../../VarianceBound/Core/FailureAverage.lean#L260) |

## The compulsory vertex

Comparing only with paths through one vertex turns the transfers into a gain that grows with the path length.

```mermaid
flowchart TD
  R0["<b>Proposition 3.6</b><br/>The exceptional geodesics are rare"]
  R1["<b>Lemma 5.22</b><br/>Counting compulsory vertices"]
  R2["<b>Lemma 5.23</b><br/>A level with many simultaneous transfers"]
  R3["<b>Lemma 5.24</b><br/>Using only half of each transfer"]
  R4(["Lemma 5.17"]):::outside
  R5(["Lemma 5.18"]):::outside
  R6(["Lemma 4.1"]):::outside
  R7(["Lemma 5.4"]):::outside
  R8(["Lemma 5.7"]):::outside
  R9(["Proposition 5.15"]):::outside
  R4 --> R0
  R5 --> R0
  R1 --> R0
  R2 --> R1
  R3 --> R1
  R4 --> R2
  R5 --> R2
  R6 --> R3
  R7 --> R3
  R8 --> R3
  R9 --> R3
  classDef outside stroke-dasharray:2 3
```

| Result | | Page | Lean |
| :--- | :--- | ---: | :--- |
| **Proposition&nbsp;3.6** | The exceptional geodesics are rare | 8 | [`polynomial_bad_mass`](../../VarianceBound/Core/ParameterChoices.lean#L232) |
| **Lemma&nbsp;5.22** | Counting compulsory vertices | 25 | [`bad_path_mass`](../../VarianceBound/Core/BadPaths.lean#L169) |
| **Lemma&nbsp;5.23** | A level with many simultaneous transfers | 25 | [`surviving_scales`](../../VarianceBound/Core/SurvivingScales.lean#L234) |
| **Lemma&nbsp;5.24** | Using only half of each transfer | 25 | [`compulsory_mass_gain`](../../VarianceBound/Core/CompulsoryVertex.lean#L600) |
