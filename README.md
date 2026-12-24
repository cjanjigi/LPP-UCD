# LPP-UCD

[![Lean kernel](https://github.com/cjanjigi/LPP-UCD/actions/workflows/lean.yml/badge.svg?branch=main&event=push)](https://github.com/cjanjigi/LPP-UCD/actions/workflows/lean.yml)
[![con-leche](https://github.com/cjanjigi/LPP-UCD/actions/workflows/con-leche.yml/badge.svg?branch=main&event=push)](https://github.com/cjanjigi/LPP-UCD/actions/workflows/con-leche.yml)

This project is part of a collaborative effort to understand higher-dimensional KPZ theory. In directed last-passage percolation with i.i.d. weights having a log-concave density, the passage-time variance grows at least as a power of the path length, with an exponent proportional to $`1/d^2`$ in dimension $`d`$. This rules out a finite upper critical dimension in the sense of a vanishing passage-time fluctuation exponent. A follow-up note establishes the corresponding result for the spatial roughness exponent. The argument can also be used to bound other exponents.

The manuscripts present the arguments in a simple but nontrivial setting to make the main ideas easier to follow. Both manuscripts were written by AI, and the proofs have yet to receive careful human review. The main results are formalized in Lean within the [scope](#lean) stated below.

We invite anyone interested to work through the proofs with us, help write an account that reflects our shared understanding, and develop follow-up projects together.

| Manuscript | Written by | |
| :--- | :--- | :--- |
| [Variance lower bounds for passage times in directed last-passage percolation](manuscripts/variance-lower-bound/variance-lpp-standalone.pdf) ([TeX](manuscripts/variance-lower-bound/variance-lpp-standalone.tex)) | Claude Opus 5.5 and Astra 6.3 | [Dependency graph](docs/graphs/variance-lower-bound.md) |
| [Absence of a finite upper critical dimension in directed last-passage percolation](manuscripts/upper-critical-dimension/kpz-upper-critical-dimension.pdf) ([TeX](manuscripts/upper-critical-dimension/kpz-upper-critical-dimension.tex)) | Claude Opus 5.6 and Astra 6.3 | [Dependency graph](docs/graphs/upper-critical-dimension.md) |

## Variance lower bound

Let $`d\ge2`$ and let $`(\omega_x)_{x\in\mathbb{Z}_{\ge0}^d}`$ be i.i.d. with a log-concave density $`f`$. For $`z\in\mathbb{Z}_{\ge0}^d`$ let $`n=z_1+\dots+z_d`$ and

```math
L_{0,z}=\max_{\pi}\sum_{j=0}^{n-1}\omega_{\pi_j},
```

where the maximum is over up-right paths $`\pi_0=0,\pi_1,\dots,\pi_n=z`$.

**Theorem 2.1 and Corollary 2.3.** There are an absolute constant $`c>0`$ and constants $`C_d<\infty`$ such that, for all such $`f`$ and all $`z`$ with $`n\ge1`$, the density of $`L_{0,z}`$ is at most $`C_d\lVert f\rVert_\infty n^{-c/d^2}`$, and

```math
\textup{Var}\,L_{0,z}\ \ge\ \frac{n^{2c/d^2}}{12\,C_d^2\,\lVert f\rVert_\infty^2}.
```

The density bound also holds with an arbitrary deterministic reward at the endpoint.

## Upper critical dimension

Let $`D\ge1`$, let $`A`$ be $`\{0,e_1,\dots,e_D\}`$ or $`\{0,\pm e_1,\dots,\pm e_D\}`$, and let $`\eta_t(x)`$ be i.i.d. with a log-concave density $`f`$. On the torus $`(\mathbb{Z}/L\mathbb{Z})^D`$ let

```math
h_{t+1}(x)=\eta_t(x)+\max_{a\in A}h_t(x+a),
```

and let $`W_L(t)`$ be the spatial standard deviation of $`h_t`$. Let $`c\in(0,1]`$ be an absolute constant and $`a_D=c/(D+1)^2`$.

**Theorem 2.1.** For each $`D\ge1`$ and $`k\ge2`$ there is $`C_{D,k}<\infty`$ such that, for all $`L\ge16k`$, $`t\ge1`$ and $`u>0`$, and every initial profile independent of the noise,

```math
\mathbb{P}(W_L(t)\le u)\le\bigl(C_{D,k}\,\lVert f\rVert_\infty\,u\,\min(t,L)^{-a_D}\bigr)^{k-1}.
```

**Corollary 2.7.** Let $`w(t)^2=\lim_{L\to\infty}\mathbb{E}[W_L(t)^2]`$ for the flat initial profile $`h_0=0`$, and let $`W_{\textup{sat}}(L)^2`$ be the mean of the squared width under the stationary law. For every $`D\ge1`$,

```math
\liminf_{t\to\infty}\frac{\log w(t)}{\log t}\ge a_D>0
\qquad\text{and}\qquad
\liminf_{L\to\infty}\frac{\log W_{\textup{sat}}(L)}{\log L}\ge a_D>0.
```

So for these models neither the growth exponent nor the roughness exponent vanishes in any finite dimension.

**Corollary 2.9.** The same bounds hold for the exponents of the strong-coupling KPZ class if KPZ universality, stated as Assumption 2.8, holds.

## Lean

| Manuscript | Result | Lean |
| :--- | :--- | :--- |
| Variance lower bound | Theorem 2.1 | [`lc`](VarianceBound/Fluctuation/Frozen/Results/Lc.lean) |
| | Lemma 2.2 | [`dens_var`](VarianceBound/Fluctuation/Frozen/Results/DensVar.lean) |
| | Corollary 2.3 | [`lcvar`](VarianceBound/Fluctuation/Frozen/Results/LcVar.lean) |
| Upper critical dimension | Theorem 2.1 | [`width_bound`](VarianceBound/GrowthRoughness/Frozen/Results/WidthBound.lean) |
| | Corollary 2.2 | [`width_moments`](VarianceBound/GrowthRoughness/Frozen/Results/WidthMoments.lean) |
| | Theorem 2.5 | [`growth_width_exists_unique`](VarianceBound/GrowthRoughness/Frozen/Results/GrowthWidthExistsUnique.lean), [`growth`](VarianceBound/GrowthRoughness/Frozen/Results/Growth.lean) |
| | Theorem 2.6 | [`stationary_law`](VarianceBound/GrowthRoughness/Frozen/Results/StationaryLaw.lean), [`stationary_width`](VarianceBound/GrowthRoughness/Frozen/Results/StationaryWidth.lean), [`stationary_lower_bound`](VarianceBound/GrowthRoughness/Frozen/Results/StationaryLowerBound.lean) |
| | Corollary 2.7 | [`exponents`](VarianceBound/GrowthRoughness/Frozen/Results/Exponents.lean) |
| | Theorem 3.1 | [`density`](VarianceBound/GrowthRoughness/Frozen/Results/Density.lean) |

The results on the upper critical dimension are formalized for the step set $`\{0,e_1,\dots,e_D\}`$ only.

Not formalized: Corollary 6.1 of the first manuscript, and Corollary 2.3, Proposition 2.4 and Corollary 2.9 of the second.

The proofs use only the axioms `propext`, `Classical.choice` and `Quot.sound`. The statements are collected in [`Challenge`](Challenge). Those of the first manuscript are written from Mathlib alone, and those of the second import their definitions from the library.

The Lean kernel workflow builds and replays the default library with `lake check`. The con-leche workflow checks both sets of challenge statements and their proof dependencies with Lean's comparator and the bundled con-leche checker. The pinned toolchain is Lean 4.38.0-rc2.

These commands run the same checks locally on Linux with bubblewrap and jq, or on macOS with jq.

```sh
lake exe cache get
lake check
bash scripts/check-con-leche.sh comparator/variance-lower-bound.json
bash scripts/check-con-leche.sh comparator/upper-critical-dimension.json
```

## License

[Apache 2.0](LICENSE).
