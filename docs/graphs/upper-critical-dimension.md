<!-- Generated from upper-critical-dimension.json by scripts/render-graphs.mjs. -->

# Dependency graph: upper critical dimension

[Absence of a finite upper critical dimension in directed last-passage percolation](../../manuscripts/upper-critical-dimension/kpz-upper-critical-dimension.pdf) · [Interactive graph](https://cjanjigi.github.io/LPP-UCD/?graph=upper-critical-dimension)

An arrow from A to B means that the written proof of B uses A.

```mermaid
flowchart LR
  G0["The density bound for heights"]
  G1["Width and height differences"]
  G2["The flat and the stationary interface"]
  G3["The upper critical dimension"]
  G0 --> G1
  G1 --> G2
  G2 --> G3
```

| Lean | Meaning | Results |
| :--- | :--- | ---: |
| ◐ Formalized for $`A_+`$ | The statement is proved in Lean, and the comparator checks it, for the step set $`A_+=\{0,e_1,\dots,e_D\}`$ only. | 6 |
| • Lean lemma | The Lean proof contains a result that plays this role. Its form can differ from the text. | 5 |
| ○ Not formalized | There is no Lean statement. | 3 |
| Assumption | Assumed in the text. | 1 |
| Remark | A comment in the text. | 2 |

## The density bound for heights

The density bound of the first manuscript, restated for growth models and applied conditionally on the past.

```mermaid
flowchart TD
  R0["<b>Theorem 3.1</b><br/>Density bound for one height"]:::partial
  R1["<b>Lemma 3.2</b><br/>Heights conditionally on the past"]
  R2["<b>Lemma 3.3</b><br/>A bounded density forces a large second moment"]
  R0 --> R1
  classDef partial stroke:#b48336,stroke-width:3px
```

| Result | | Page | Lean |
| :--- | :--- | ---: | :--- |
| **Theorem&nbsp;3.1** | Density bound for one height | 6 | ◐ Formalized for $`A_+`$<br>[`density`](../../VarianceBound/GrowthRoughness/Frozen/Results/Density.lean#L19) |
| **Lemma&nbsp;3.2** | Heights conditionally on the past | 7 | [`conditional_height_laws`](../../VarianceBound/GrowthRoughness/Proofs/ConditionalHeights.lean#L336) |
| **Lemma&nbsp;3.3** | A bounded density forces a large second moment | 7 | [`bounded_density_bounds`](../../VarianceBound/GrowthRoughness/Proofs/DensityBounds.lean#L17), [`hasDensityBound_sub`](../../VarianceBound/GrowthRoughness/Proofs/DifferenceDensity.lean#L15) |

## Width and height differences

The interface has small width only with small probability.

```mermaid
flowchart TD
  R0["<b>Theorem 2.1</b><br/>The width is rarely small"]:::partial
  R1["<b>Corollary 2.2</b><br/>Typical size of the width"]:::partial
  R2["<b>Corollary 2.3</b><br/>An almost sure bound"]:::none
  R3["<b>Proposition 2.4</b><br/>Differences of heights"]:::none
  R4["<b>Lemma 4.1</b><br/>Sampling sites from a narrow interface"]
  R5(["Lemma 3.2"]):::outside
  R6(["Lemma 3.3"]):::outside
  R5 --> R0
  R4 --> R0
  R0 --> R1
  R0 --> R2
  R5 --> R3
  R6 --> R3
  classDef partial stroke:#b48336,stroke-width:3px
  classDef none stroke-dasharray:5 4
  classDef outside stroke-dasharray:2 3
```

| Result | | Page | Lean |
| :--- | :--- | ---: | :--- |
| **Theorem&nbsp;2.1** | The width is rarely small | 4 | ◐ Formalized for $`A_+`$<br>[`width_bound`](../../VarianceBound/GrowthRoughness/Frozen/Results/WidthBound.lean#L21) |
| **Corollary&nbsp;2.2** | Typical size of the width | 4 | ◐ Formalized for $`A_+`$<br>[`width_moments`](../../VarianceBound/GrowthRoughness/Frozen/Results/WidthMoments.lean#L20)<br>The bounds on the mean and the root mean square assume that these are finite. |
| **Corollary&nbsp;2.3** | An almost sure bound | 4 | ○ Not formalized |
| **Proposition&nbsp;2.4** | Differences of heights | 4 | ○ Not formalized |
| **Lemma&nbsp;4.1** | Sampling sites from a narrow interface | 8 | [`sample_far_close`](../../VarianceBound/GrowthRoughness/Proofs/SampleSites.lean#L270) |

## The flat and the stationary interface

The two limits that define the growth and roughness exponents.

```mermaid
flowchart TD
  R0["<b>Theorem 2.5</b><br/>Growth from a flat interface"]:::partial
  R1["<b>Theorem 2.6</b><br/>The stationary interface"]:::partial
  R2["<b>Lemma 5.1</b><br/>An event that erases the initial profile"]
  R3["<b>Lemma 5.2</b><br/>Oscillation of the profile"]
  R4(["Corollary 2.2"]):::outside
  R5(["Theorem 3.1"]):::outside
  R6(["Lemma 3.3"]):::outside
  R4 --> R0
  R5 --> R0
  R6 --> R0
  R4 --> R1
  R2 --> R1
  R3 --> R1
  classDef partial stroke:#b48336,stroke-width:3px
  classDef outside stroke-dasharray:2 3
```

| Result | | Page | Lean |
| :--- | :--- | ---: | :--- |
| **Theorem&nbsp;2.5** | Growth from a flat interface | 4 | ◐ Formalized for $`A_+`$<br>[`growth_width_exists_unique`](../../VarianceBound/GrowthRoughness/Frozen/Results/GrowthWidthExistsUnique.lean#L19), [`growth`](../../VarianceBound/GrowthRoughness/Frozen/Results/Growth.lean#L22) |
| **Theorem&nbsp;2.6** | The stationary interface | 5 | ◐ Formalized for $`A_+`$<br>[`stationary_law`](../../VarianceBound/GrowthRoughness/Frozen/Results/StationaryLaw.lean#L20), [`stationary_width`](../../VarianceBound/GrowthRoughness/Frozen/Results/StationaryWidth.lean#L20), [`stationary_lower_bound`](../../VarianceBound/GrowthRoughness/Frozen/Results/StationaryLowerBound.lean#L20) |
| **Lemma&nbsp;5.1** | An event that erases the initial profile | 9 | [`exists_reset_event`](../../VarianceBound/GrowthRoughness/Proofs/ResetEvent.lean#L154) |
| **Lemma&nbsp;5.2** | Oscillation of the profile | 10 | [`deterministicWidth_le_noiseRange`](../../VarianceBound/GrowthRoughness/Proofs/SpanBound.lean#L124) |

## The upper critical dimension

Bounds on the exponents, and what they imply under universality.

```mermaid
flowchart TD
  R0["<b>Corollary 2.7</b><br/>Bounds on the exponents"]:::partial
  R1["<b>Assumption 2.8</b><br/>KPZ universality"]
  R2["<b>Corollary 2.9</b><br/>The KPZ class, assuming universality"]:::none
  R3["<b>Remark 2.10</b><br/>The two restrictions in the assumption"]
  R4["<b>Remark 2.11</b><br/>Behavior of the bound in high dimensions"]
  R5(["Theorem 2.5"]):::outside
  R6(["Theorem 2.6"]):::outside
  R5 --> R0
  R6 --> R0
  R0 --> R2
  R1 --> R2
  R0 --> R3
  R1 --> R3
  R0 --> R4
  classDef partial stroke:#b48336,stroke-width:3px
  classDef none stroke-dasharray:5 4
  classDef outside stroke-dasharray:2 3
```

| Result | | Page | Lean |
| :--- | :--- | ---: | :--- |
| **Corollary&nbsp;2.7** | Bounds on the exponents | 5 | ◐ Formalized for $`A_+`$<br>[`exponents`](../../VarianceBound/GrowthRoughness/Frozen/Results/Exponents.lean#L21) |
| **Assumption&nbsp;2.8** | KPZ universality | 5 | Assumption<br>This is a conjecture. Corollary 2.9 takes it as a hypothesis. |
| **Corollary&nbsp;2.9** | The KPZ class, assuming universality | 6 | ○ Not formalized |
| **Remark&nbsp;2.10** | The two restrictions in the assumption | 6 | Remark |
| **Remark&nbsp;2.11** | Behavior of the bound in high dimensions | 6 | Remark |
