# LPP-UCD

[![Lean kernel](https://github.com/cjanjigi/LPP-UCD/actions/workflows/lean.yml/badge.svg?branch=main&event=push)](https://github.com/cjanjigi/LPP-UCD/actions/workflows/lean.yml)
[![con-leche](https://github.com/cjanjigi/LPP-UCD/actions/workflows/con-leche.yml/badge.svg?branch=main&event=push)](https://github.com/cjanjigi/LPP-UCD/actions/workflows/con-leche.yml)

This project is part of a collaborative effort to understand higher-dimensional KPZ theory. In directed last-passage percolation with i.i.d. weights having a log-concave density, the passage-time variance grows at least as a power of the path length, with exponent $`2c/d^2`$ for an absolute constant $`c>0`$ in every dimension $`d\ge2`$. Wherever the passage-time fluctuation exponent exists, this lower bound rules out its vanishing. A follow-up note gives positive lower bounds on the growth and spatial roughness exponents for two related growth models.

The manuscripts present the arguments in a simple but nontrivial setting to make the main ideas easier to follow. Both manuscripts were written by AI, and the proofs have yet to receive careful human review. The main results are formalized in Lean within the [scope](#lean) stated below.

I invite anyone interested to help understand the proofs, write them up in a way that reflects what the community learns, and develop follow-up projects together.

To take part, e-mail [cjanjigi@purdue.edu](mailto:cjanjigi@purdue.edu).

| Manuscript | Written by | |
| :--- | :--- | :--- |
| [Variance lower bounds for passage times in directed last-passage percolation](manuscripts/variance-lower-bound/variance-lpp-standalone.pdf) ([TeX](manuscripts/variance-lower-bound/variance-lpp-standalone.tex)) | Claude Opus 5.5 and Astra 6.3 | [Dependency graph](docs/graphs/variance-lower-bound.md) |
| [Absence of a finite upper critical dimension in directed last-passage percolation](manuscripts/upper-critical-dimension/kpz-upper-critical-dimension.pdf) ([TeX](manuscripts/upper-critical-dimension/kpz-upper-critical-dimension.tex)) | Claude Opus 5.6 and Astra 6.3 | [Dependency graph](docs/graphs/upper-critical-dimension.md) |

## Citation guide

If you cite a result from this repository, credit **Claude Opus** and **ChatGPT Astra**. Include the manuscript title and the theorem, lemma, or corollary number when applicable.

> Claude Opus and ChatGPT Astra. *[Variance lower bounds for passage times in directed last-passage percolation](manuscripts/variance-lower-bound/variance-lpp-standalone.pdf)*, Corollary 2.3.

## Variance lower bound

In dimension $`d\ge2`$, assign independent real weights $`\omega_x`$ to the vertices $`x\in\mathbb{Z}_{\ge0}^d`$, all with the same log-concave density $`f`$. Write $`\lVert f\rVert_\infty`$ for the essential supremum of this density. For an endpoint $`z=(z_1,\dots,z_d)`$ in this lattice, its level is $`n=z_1+\dots+z_d`$. The passage time from the origin to $`z`$ is

```math
L_{0,z}=\max_{\pi}\sum_{j=0}^{n-1}\omega_{\pi_j},
```

where the maximum is over paths $`\pi_0=0,\pi_1,\dots,\pi_n=z`$ that increase one coordinate by one at each step. The sum scores the vertices before the endpoint.

**Theorem 2.1 and Corollary 2.3.** There are an absolute constant $`c>0`$ and constants $`C_d<\infty`$ such that, for all such $`f`$ and all $`z`$ with $`n\ge1`$, the density of $`L_{0,z}`$ is at most $`C_d\lVert f\rVert_\infty n^{-c/d^2}`$, and

```math
\textup{Var}\,L_{0,z}\ \ge\ \frac{n^{2c/d^2}}{12\,C_d^2\,\lVert f\rVert_\infty^2}.
```

Both bounds also hold when maximizing over all $`n`$-step paths from the origin and adding a deterministic reward $`b(\pi_n)`$ to the weight sum of each path. The reward may be $`-\infty`$ at some endpoints and must be finite for at least one endpoint at level $`n`$.

## Upper critical dimension

Let $`\Lambda_L=(\mathbb{Z}/L\mathbb{Z})^D`$ be the torus of side length $`L\ge2`$ in dimension $`D\ge1`$. The step set $`A`$ is either $`\{0,e_1,\dots,e_D\}`$ or $`\{0,\pm e_1,\dots,\pm e_D\}`$, where $`e_i`$ is the unit step in coordinate $`i`$. The noise variables $`\eta_t(x)`$ are independent over sites $`x`$ and integer times $`t\ge0`$, with common log-concave density $`f`$. From an initial height profile $`h_0`$, the height $`h_t(x)`$ at site $`x`$ and time $`t`$ evolves by

```math
h_{t+1}(x)=\eta_t(x)+\max_{a\in A}h_t(x+a),
```

The interface width $`W_L(t)`$ measures how much the heights at time $`t`$ vary across the $`L^D`$ sites. It is their spatial standard deviation, with $`\bar h_t`$ the spatial mean.

```math
\bar h_t=\frac{1}{L^D}\sum_{x\in\Lambda_L}h_t(x),
\qquad
W_L(t)=\left(\frac{1}{L^D}\sum_{x\in\Lambda_L}(h_t(x)-\bar h_t)^2\right)^{1/2}.
```

Let $`c\in(0,1]`$ be the absolute constant in the density bound of Theorem 3.1, and set $`a_D=c/(D+1)^2`$.

**Theorem 2.1.** For each $`D\ge1`$ and integer $`k\ge2`$ there is $`C_{D,k}<\infty`$ such that, for all $`L\ge16k`$, $`t\ge1`$ and width thresholds $`u>0`$, and every initial profile independent of the noise,

```math
\mathbb{P}(W_L(t)\le u)\le\bigl(C_{D,k}\,\lVert f\rVert_\infty\,u\,\min(t,L)^{-a_D}\bigr)^{k-1}.
```

**Corollary 2.7.** From the flat initial profile $`h_0=0`$, let $`w(t)`$ be the nonnegative square root of $`\lim_{L\to\infty}\mathbb{E}[W_L(t)^2]`$, the large-torus limit at fixed time. At fixed $`L`$, let $`W_{\textup{sat}}(L)`$ be the root mean square width under the stationary law of the height profile modulo additive constants. For every $`D\ge1`$,

```math
\liminf_{t\to\infty}\frac{\log w(t)}{\log t}\ge a_D>0
\qquad\text{and}\qquad
\liminf_{L\to\infty}\frac{\log W_{\textup{sat}}(L)}{\log L}\ge a_D>0.
```

These lower bounds hold in every finite dimension for the two step sets above. When the logarithmic ratios converge, their limits give the growth and roughness exponents.

**Corollary 2.9.** Under the universality assumption in the paper, which includes a model of the form above in the strong-coupling KPZ class in each dimension, the same bounds hold for the class's growth and roughness exponents.

## Lean

[MainTheorems.lean](VarianceBound/MainTheorems.lean) collects the main statements from both manuscripts with the model definitions they use and links each statement to its checked proof.

| Manuscript | Result | Readable Lean statement |
| :--- | :--- | :--- |
| Variance lower bound | Theorem 2.1 | [`lc`](VarianceBound/MainTheorems.lean#L124) |
| | Lemma 2.2 | [`dens_var`](VarianceBound/MainTheorems.lean#L139) |
| | Corollary 2.3 | [`lcvar`](VarianceBound/MainTheorems.lean#L151) |
| Upper critical dimension | Theorem 2.1 | [`width_bound`](VarianceBound/MainTheorems.lean#L346) |
| | Corollary 2.2 | [`width_moments`](VarianceBound/MainTheorems.lean#L368) |
| | Theorem 2.5 | [`growth_width_exists_unique`](VarianceBound/MainTheorems.lean#L376), [`growth`](VarianceBound/MainTheorems.lean#L384) |
| | Theorem 2.6 | [`stationary_law`](VarianceBound/MainTheorems.lean#L399), [`stationary_width`](VarianceBound/MainTheorems.lean#L409), [`stationary_lower_bound`](VarianceBound/MainTheorems.lean#L421) |
| | Corollary 2.7 | [`exponents`](VarianceBound/MainTheorems.lean#L437) |
| | Theorem 3.1 | [`density`](VarianceBound/MainTheorems.lean#L338) |

The results on the upper critical dimension are formalized for the step set $`\{0,e_1,\dots,e_D\}`$ only. The Lean statements use finite moments for the moment bound in Lemma 2.2 and the mean and root-mean-square bounds in Corollary 2.2.

Not formalized: Corollary 6.1 of the first manuscript, and Corollary 2.3, Proposition 2.4 and Corollary 2.9 of the second.

The comparator configurations permit only `propext`, `Classical.choice` and `Quot.sound` in the checked proofs. The files in [`Challenge`](Challenge) supply the statements for comparison. Those of the first manuscript are written from Mathlib alone, and those of the second import their definitions from the library.

The Lean kernel workflow builds and replays the default library with `lake check`. The con-leche workflow checks both sets of challenge statements and their proof dependencies with Lean's comparator and the bundled con-leche checker. The pinned toolchain is Lean 4.38.0-rc2.

These commands run the same checks locally with Elan and jq. On Linux, Lake also requires bubblewrap with a working sandbox.

```sh
lake exe cache get
lake check
bash scripts/check-con-leche.sh comparator/variance-lower-bound.json
bash scripts/check-con-leche.sh comparator/upper-critical-dimension.json
```

## License

[Apache 2.0](LICENSE).
