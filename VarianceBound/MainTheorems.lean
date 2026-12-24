module

public import VarianceBound.Statements

@[expose] public section

/-!
# Main theorems on passage-time fluctuations and interface width

The definitions used in the statements are introduced alongside the two models.
The displayed defining equations are checked by Lean, and each theorem below
uses the corresponding proof in the library.
-/

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal Topology BigOperators

universe u

namespace VarianceBound.MainTheorems

namespace LastPassage

open VarianceBound.Fluctuation

/-!
## Directed last-passage percolation

A vertex has d nonnegative integer coordinates. Its level is their sum.
A path starts at its prescribed vertex, takes one positive coordinate step at
a time, and scores the first n vertices of an n-step path. In particular, it
scores the initial vertex and leaves out the terminal vertex.

`PathsTo x y hxy` consists of those paths that start at x and finish at y.
`Gz ω z` maximizes the score from 0 to z. The rewarded time `F ω b hb`
maximizes over all level-n endpoints after adding their deterministic rewards.
A reward of `⊥` rules out that endpoint. At least one endpoint must have a
finite reward.
-/

example (d : ℕ) : Vertex d = (Fin d → ℕ) := rfl

example {d : ℕ} (z : Vertex d) : level z = ∑ i, z i := rfl

example {d n : ℕ} : LevelVertex d n = {z : Vertex d // level z = n} := rfl

example {d n : ℕ} : Reward d n = (LevelVertex d n → WithBot ℝ) := rfl

example {d n : ℕ} {x : Vertex d} (π : Fluctuation.Path x n) :
    π.vertex 0 = x :=
  π.start

example {d n : ℕ} {x : Vertex d} (π : Fluctuation.Path x n) (j : Fin n) :
    ∃ i : Fin d, π.vertex j.succ = π.vertex j.castSucc + Pi.single i 1 :=
  π.step j

example {d : ℕ} (x y : Vertex d) (hxy : x ≤ y) :
    PathsTo x y hxy = {π : Fluctuation.Path x (level (y - x)) //
      π.vertex (Fin.last _) = y} :=
  rfl

example {d n : ℕ} (π : Fluctuation.Path (0 : Vertex d) n) :
    π.endpoint.val = π.vertex (Fin.last n) :=
  rfl

example {Ω : Type*} {d n : ℕ} {x : Vertex d}
    (ω : Vertex d → Ω → ℝ) (π : Fluctuation.Path x n) (a : Ω) :
    pathWeight ω π a = ∑ j : Fin n, ω (π.vertex j.castSucc) a := rfl

example {Ω : Type*} {d : ℕ} (ω : Vertex d → Ω → ℝ) (z : Vertex d) (a : Ω) :
    Gz ω z a = ⨆ π : PathsTo 0 z (Vertex.zero_le z), pathWeight ω π.val a := rfl

example {Ω : Type*} {d n : ℕ} (ω : Vertex d → Ω → ℝ)
    (b : Reward d n) (hb : ∃ z, b z ≠ ⊥) :
    F ω b hb = fun a =>
      ⨆ π : {π : Fluctuation.Path (0 : Vertex d) n // b π.endpoint ≠ ⊥},
        pathWeight ω π.val a + (b π.val.endpoint).unbot π.property := rfl

/-!
The weights are jointly independent with common Lebesgue density f. A density
is log-concave if it is nonnegative, integrates to one, and satisfies the
weighted geometric-mean inequality. The norm ‖f‖∞ is the essential supremum.
-/

example (f : ℝ → ℝ) : LogConcaveDensity f ↔
    Measurable f ∧ (∀ x, 0 ≤ f x) ∧ Integrable f volume ∧ (∫ x, f x) = 1 ∧
      ∀ (x y θ : ℝ), 0 < θ → θ < 1 → f x ^ θ * f y ^ (1 - θ) ≤ f (θ * x + (1 - θ) * y) :=
  Iff.rfl

example {Ω : Type*} [MeasurableSpace Ω] {d : ℕ} (P : Measure Ω)
    [IsProbabilityMeasure P] (f : ℝ → ℝ) (hf : LogConcaveDensity f) (ω : Vertex d → Ω → ℝ) :
    IIDWeights P f hf ω ↔
      iIndepFun ω P ∧
        ∀ x, MeasurePreserving (ω x) P (volume.withDensity (ENNReal.ofReal ∘ f)) :=
  Iff.rfl

example (f : ℝ → ℝ) :
    densityNorm (ENNReal.ofReal ∘ f) = essSup (ENNReal.ofReal ∘ f) volume := rfl

example {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (X : Ω → ℝ) (cap : ℝ≥0∞) :
    HasDensityBound P X cap ↔ Measurable X ∧ HasPDF X P volume ∧
      densityNorm (pdf X P volume) ≤ cap :=
  Iff.rfl

/-!
In Corollary 2.3, `DensityBound c d hd C` is the density estimate in
Theorem 2.1 with c, d and C fixed.
-/

example (c : ℝ) (d : ℕ) (hd : 2 ≤ d) (C : ℝ≥0) :
    DensityBound.{u} c d hd C ↔
      ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (f : ℝ → ℝ) (ω : Vertex d → Ω → ℝ) (hf : LogConcaveDensity f),
        IIDWeights P f hf ω →
        ∀ (n : ℕ), 1 ≤ n → ∀ (b : Reward d n) (hb : ∃ z, b z ≠ ⊥),
          HasDensityBound P (F ω b hb)
            ((C : ℝ≥0∞) * densityNorm (ENNReal.ofReal ∘ f) *
              ENNReal.ofReal ((n : ℝ) ^ (-(c / (d : ℝ)^2)))) :=
  Iff.rfl

/-- Theorem 2.1. One absolute c works in every dimension. The constant C
depends on d and is uniform over the common density, path length, and reward. -/
theorem lc :
    ∃ c : ℝ, 0 < c ∧
      ∀ d : ℕ, 2 ≤ d → ∃ C : ℝ≥0,
        ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
          (f : ℝ → ℝ) (ω : Vertex d → Ω → ℝ) (hf : LogConcaveDensity f),
          IIDWeights P f hf ω →
          ∀ (n : ℕ), 1 ≤ n → ∀ (b : Reward d n) (hb : ∃ z, b z ≠ ⊥),
            HasDensityBound P (F ω b hb)
              ((C : ℝ≥0∞) * densityNorm (ENNReal.ofReal ∘ f) *
                ENNReal.ofReal ((n : ℝ) ^ (-(c / (d : ℝ)^2)))) :=
  Fluctuation.lc.{u}

/-- Lemma 2.2. A density bounded by κ bounds the mass of every interval of
radius s by 2κs. The same cap gives lower bounds on centered absolute moments
and on the variance. The real-valued moment bounds use finite moments. -/
theorem dens_var {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : Ω → ℝ) (κ : ℝ≥0) (hX : HasDensityBound P X κ) :
    (∀ (a s : ℝ), 0 < s → P {ω | |X ω - a| ≤ s} ≤ ENNReal.ofReal (2 * (κ : ℝ) * s)) ∧
    (∀ (q : ℝ), 0 < q → MemLp X (ENNReal.ofReal q) P →
      (2 * (κ : ℝ)) ^ (-q) / (q + 1) ≤ ⨅ a : ℝ, ∫ ω, |X ω - a| ^ q ∂P) ∧
    (MemLp X 2 P → 1 / (12 * (κ : ℝ)^2) ≤ variance X P) :=
  Fluctuation.dens_var P X κ hX

/-- Corollary 2.3. Using the constants from the density bound, the variance grows
at least as n^(2c/d²), both at a fixed endpoint and with a terminal reward.
The remaining clauses give an interval mass bound and its consequences along
arbitrary sequences of endpoints at level n. -/
theorem lcvar (c : ℝ) (hc : 0 < c) (d : ℕ) (hd : 2 ≤ d) (C : ℝ≥0)
    (hC : DensityBound.{u} c d hd C)
    {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (f : ℝ → ℝ) (ω : Vertex d → Ω → ℝ) (hf : LogConcaveDensity f) (hω : IIDWeights P f hf ω) :
    let α := c / (d : ℝ)^2
    let M := densityNorm (ENNReal.ofReal ∘ f)
    let varianceBound (n : ℕ) :=
      (n : ℝ) ^ (((2 : ℕ) : ℝ) * α) / (((12 : ℕ) : ℝ) * (C : ℝ)^2 * M.toReal^2)
    let concentration (X : Ω → ℝ) (s : ℝ) := ⨆ a : ℝ, P {x | |X x - a| ≤ s}
    (∀ (n : ℕ), 1 ≤ n → ∀ z : LevelVertex d n,
      varianceBound n ≤ variance (Gz ω z.val) P) ∧
    (∀ (n : ℕ), 1 ≤ n → ∀ (b : Reward d n) (hb : ∃ z, b z ≠ ⊥),
      varianceBound n ≤ variance (F ω b hb) P) ∧
    (∀ (n : ℕ), 1 ≤ n → ∀ (z : LevelVertex d n) (s : ℝ), 0 < s →
      concentration (Gz ω z.val) s ≤
        2 * (C : ℝ≥0∞) * M * ENNReal.ofReal (s * (n : ℝ) ^ (-α))) ∧
    (∀ z : (n : ℕ) → LevelVertex d n,
      ((2 * α : ℝ) : EReal) ≤ liminf
        (fun n : ℕ => ((Real.log (variance (Gz ω (z (n + 2)).val) P) /
          Real.log ((n + 2 : ℕ) : ℝ) : ℝ) : EReal)) atTop) ∧
    (∀ (z : (n : ℕ) → LevelVertex d n) (s : ℕ → ℝ),
      Asymptotics.IsLittleO atTop s (fun n : ℕ => (n : ℝ) ^ α) →
      Tendsto (fun n => concentration (Gz ω (z n).val) (s n)) atTop (𝓝 0)) :=
  Fluctuation.lcvar c hc d hd C hC P f ω hf hω

end LastPassage

namespace InterfaceGrowth

open VarianceBound.Fluctuation VarianceBound.GrowthRoughness

/-!
## Interface growth and stationary roughness

The Lean model uses the step set {0, e₁, …, e_D} in D spatial dimensions.
The substrate is ℤᴰ or the torus (ℤ/Lℤ)ᴰ with L ≥ 2. Noise is i.i.d. over
time and space with the same log-concave density f as above.

At each update the height at x is the fresh noise at x plus the maximum
previous height over x and its forward unit neighbors. The width W_L(t)
is the spatial standard deviation on the torus. A centered profile
represents a profile modulo additive constants by setting its height at
the origin to zero.
-/

example : TorusSize = {L : ℕ // 2 ≤ L} := rfl

example (D : ℕ+) : Sites D .infinite = (Fin (D : ℕ) → ℤ) := rfl

example (D : ℕ+) (L : TorusSize) :
    Sites D (.torus L) = (Fin (D : ℕ) → ZMod (L : ℕ)) :=
  rfl

example {Ω : Type*} [MeasurableSpace Ω] {D : ℕ+} {S : Substrate}
    (P : Measure Ω) [IsProbabilityMeasure P] (f : ℝ → ℝ) (hf : LogConcaveDensity f)
    (η : ℕ × Sites D S → Ω → ℝ) :
    IIDNoise P f hf η ↔ iIndepFun η P ∧
      ∀ i, MeasurePreserving (η i) P (volume.withDensity (ENNReal.ofReal ∘ f)) :=
  Iff.rfl

example {Ω : Type*} [MeasurableSpace Ω] {D : ℕ+} {S : Substrate}
    (P : Measure Ω) [IsProbabilityMeasure P] (η : ℕ × Sites D S → Ω → ℝ)
    (h₀ : Ω → Sites D S → ℝ) :
    IsIndependentInitial P η h₀ ↔ Measurable h₀ ∧ IndepFun h₀ (fun ω i => η i ω) P :=
  Iff.rfl

example {D : ℕ+} {S : Substrate} (h η : Sites D S → ℝ) (x : Sites D S) :
    update h η x = η x + (Aplus D S).sup' (Aplus_nonempty D S) (fun a => h (x + a)) :=
  rfl

example {Ω : Type*} {D : ℕ+} {S : Substrate} (η : ℕ × Sites D S → Ω → ℝ)
    (h₀ : Ω → Sites D S → ℝ) (t : ℕ) (ω : Ω) :
    height η h₀ 0 ω = h₀ ω ∧
      height η h₀ (t + 1) ω = update (height η h₀ t ω) (fun x => η (t, x) ω) :=
  ⟨rfl, rfl⟩

example {D : ℕ+} {L : TorusSize} (h : Sites D (.torus L) → ℝ) :
    letI : NeZero (L : ℕ) := ⟨by have := L.property; omega⟩
    meanHeight h = (∑ x, h x) / (L.val : ℝ) ^ (D : ℕ) :=
  rfl

example {D : ℕ+} {L : TorusSize} (h : Sites D (.torus L) → ℝ) :
    letI : NeZero (L : ℕ) := ⟨by have := L.property; omega⟩
    widthSq (D := D) (L := L) h = (∑ x, (h x - meanHeight (D := D) (L := L) h)^2) / (L.val : ℝ) ^ (D : ℕ) :=
  rfl

example {Ω : Type*} {D : ℕ+} {L : TorusSize} (η : ℕ × Sites D (.torus L) → Ω → ℝ)
    (h₀ : Ω → Sites D (.torus L) → ℝ) (t : ℕ) (ω : Ω) :
    widthAt η h₀ t ω = Real.sqrt (widthSq (height η h₀ t ω)) :=
  rfl

example (D : ℕ+) (L : TorusSize) :
    CenteredProfile D L = {h : Sites D (.torus L) → ℝ // h 0 = 0} :=
  rfl

example (c : ℝ) (hc : c ∈ Set.Ioc (0 : ℝ) 1) (D : ℕ+) :
    aD c hc D = c / (((D : ℕ) + 1 : ℕ) : ℝ)^2 :=
  rfl

/-!
The m-step passage height `Hm η m x g` maximizes the score of a backward
path started at x. It scores its first m vertices against the noise at times
m − 1, …, 0 and adds the terminal reward g at its endpoint.
`IsDensityConstant` and `IsMomentConstant` package the uniform bounds in
Theorem 3.1 and Corollary 2.2. The density window is unrestricted on ℤᴰ
and restricts m to at most L on the torus.

For flat initial conditions, `IsGrowthWidth D f hf t ht w` says w is the
nonnegative square root of the large-torus limit of the expected squared
width at time t. The law `noiseLaw` is the product law of the noise field,
and `deterministicHeight g t z` runs the height recursion from the fixed
profile g with noise sample z. A stationary law is unchanged by one time step.
The process of centered profiles is updated by a fresh layer of noise and
then recentered at the origin. Its law at time t is `lawAt f hf ν t`.
`saturationWidth` is the square root of the expected squared width under the
stationary law.
-/

example (m : ℕ+) : DensityWindow .infinite m ↔ True := Iff.rfl

example (m : ℕ+) (L : TorusSize) : DensityWindow (.torus L) m ↔ (m : ℕ) ≤ L.val :=
  Iff.rfl

example (c : ℝ) (hc : c ∈ Set.Ioc (0 : ℝ) 1) (D : ℕ+) (C : ℝ≥0) :
    IsDensityConstant.{u} c hc D C ↔
      1 ≤ C ∧
        ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
          (S : Substrate) (f : ℝ → ℝ) (hf : LogConcaveDensity f)
          (η : ℕ × Sites D S → Ω → ℝ), IIDNoise (D := D) (S := S) P f hf η →
          ∀ (m : ℕ+), DensityWindow S m →
            ∀ (x : Sites D S) (g : Sites D S → ℝ),
              HasDensityBound P (Hm (D := D) (S := S) η m x g)
                ((C : ℝ≥0∞) * densityNorm (ENNReal.ofReal ∘ f) *
                  ENNReal.ofReal ((m : ℝ) ^ (-aD c hc D))) := by
  constructor
  · rintro ⟨hC, estimate⟩
    exact ⟨hC, estimate⟩
  · rintro ⟨hC, estimate⟩
    exact ⟨hC, estimate⟩

example (c : ℝ) (hc : c ∈ Set.Ioc (0 : ℝ) 1) (D : ℕ+)
    (cD : ℝ) (hcD : 0 < cD) :
    IsMomentConstant.{u} c hc D cD hcD ↔
      ∀ (f : ℝ → ℝ) (hf : LogConcaveDensity f) (L : TorusSize), 32 ≤ L.val →
        ∀ (t : ℕ), 1 ≤ t →
          ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
            (η : ℕ × Sites D (.torus L) → Ω → ℝ), IIDNoise (D := D) (S := .torus L) P f hf η →
            ∀ (h₀ : Ω → Sites D (.torus L) → ℝ), IsIndependentInitial (D := D) (S := .torus L) P η h₀ →
              let W := widthAt (D := D) (L := L) η h₀ t
              let b := cD * (densityNorm (ENNReal.ofReal ∘ f)).toReal⁻¹ *
                ((min t L.val : ℕ) : ℝ) ^ aD c hc D
              (Integrable W P → b ≤ ∫ ω, W ω ∂P) ∧
              (∀ v : ℝ, 1 / 2 ≤ P {ω | W ω ≤ v} ∧ 1 / 2 ≤ P {ω | v ≤ W ω} →
                b ≤ v) ∧
              (MemLp W 2 P → b ≤ Real.sqrt (∫ ω, (W ω)^2 ∂P)) :=
  Iff.rfl

example (D : ℕ+) (f : ℝ → ℝ) (hf : LogConcaveDensity f)
    (t : ℕ) (ht : 1 ≤ t) (w : ℝ) :
    IsGrowthWidth D f hf t ht w ↔ 0 ≤ w ∧
      (∃ _hfin : ∀ L : TorusSize,
          Integrable (deterministicWidthSq (D := D) (L := L) 0 t) (noiseLaw D (.torus L) f hf).val,
        Tendsto (fun L : TorusSize =>
          ∫ z, deterministicWidthSq (D := D) (L := L) 0 t z ∂(noiseLaw D (.torus L) f hf).val)
          atTop (𝓝 (w ^ 2))) :=
  Iff.rfl

example (D : ℕ+) (f : ℝ → ℝ) (hf : LogConcaveDensity f) (w : {t : ℕ // 2 ≤ t} → ℝ) :
    IsGrowthWidthFamily D f hf w ↔
      ∀ t : {t : ℕ // 2 ≤ t}, IsGrowthWidth D f hf t.val (by have := t.property; omega) (w t) :=
  Iff.rfl

example {D : ℕ+} {L : TorusSize} (f : ℝ → ℝ) (hf : LogConcaveDensity f)
    (μ : ProbabilityMeasure (CenteredProfile D L)) :
    IsStationary f hf μ ↔ lawAt f hf μ 1 = μ :=
  Iff.rfl

example {D : ℕ+} {L : TorusSize} {f : ℝ → ℝ} {hf : LogConcaveDensity f}
    (μ : ProbabilityMeasure (CenteredProfile D L)) (hμ : IsStationary f hf μ)
    (hfin : Integrable (profileWidthSq (D := D) (L := L)) μ.val) :
    saturationWidth μ hμ hfin = Real.sqrt (∫ h, profileWidthSq (D := D) (L := L) h ∂μ.val) :=
  rfl

/-- Theorem 3.1. A single c ∈ (0, 1] works in every dimension. For each D,
`IsDensityConstant` gives a C_D ≥ 1 such that the density of the m-step
passage height, with any deterministic real-valued endpoint reward, is bounded by
C_D ‖f‖∞ `m^(-a_D)`. On the torus the bound applies up to m = L. -/
theorem density :
    ∃ (c : ℝ) (hc : c ∈ Set.Ioc (0 : ℝ) 1),
      ∀ D : ℕ+, ∃ C : ℝ≥0, IsDensityConstant.{u} c hc D C :=
  GrowthRoughness.density.{u}

/-- Theorem 2.1. The probability that W_L(t) is at most ε is bounded by
(C_Dk ‖f‖∞ ε `min(t, L)^(-a_D)`)^(k − 1), uniformly over initial profiles
independent of the entire noise field. -/
theorem width_bound (c : ℝ) (hc : c ∈ Set.Ioc (0 : ℝ) 1)
    (hDensity : ∀ D : ℕ+, ∃ C : ℝ≥0, IsDensityConstant.{u} c hc D C)
    (D : ℕ+) (k : ℕ) (hk : 2 ≤ k) :
    ∃ (Cdk : ℝ≥0) (_hCdk : 0 < Cdk),
      ∀ (f : ℝ → ℝ) (hf : LogConcaveDensity f)
        (L : TorusSize) (_hL : 16 * k ≤ L.val) (t : ℕ) (ht : 1 ≤ t)
        (Ω : Type u) [_mΩ : MeasurableSpace Ω] (P : Measure Ω) [_hP : IsProbabilityMeasure P]
        (η : ℕ × Sites D (.torus L) → Ω → ℝ) (_hη : IIDNoise (D := D) (S := .torus L) P f hf η)
        (h₀ : Ω → Sites D (.torus L) → ℝ)
        (_hh₀ : IsIndependentInitial (D := D) (S := .torus L) P η h₀),
        let W := widthAt (D := D) (L := L) η h₀ t
        ∀ (ε : ℝ) (_hε : 0 < ε),
          let s : {n : ℕ // 1 ≤ n} := ⟨min t L.val, le_min ht (by omega)⟩
          P {ω | W ω ≤ ε} ≤
            ((Cdk : ℝ≥0∞) * densityNorm (ENNReal.ofReal ∘ f) *
              ENNReal.ofReal (ε * (s.val : ℝ) ^ (-aD c hc D))) ^ (k - 1) :=
  GrowthRoughness.width_bound c hc hDensity D k hk

/-- Corollary 2.2. For L ≥ 32 and t ≥ 1, the median, mean and root mean square
of W_L(t) are at least c_D `min(t, L)^a_D`/‖f‖∞ when the initial profile is
independent of the noise. The mean and root mean square bounds assume the
corresponding moments are finite. -/
theorem width_moments (c : ℝ) (hc : c ∈ Set.Ioc (0 : ℝ) 1)
    (hDensity : ∀ D : ℕ+, ∃ C : ℝ≥0, IsDensityConstant.{u} c hc D C) (D : ℕ+) :
    ∃ (cD : ℝ) (hcD : 0 < cD), IsMomentConstant.{u} c hc D cD hcD :=
  GrowthRoughness.width_moments c hc hDensity D

/-- Theorem 2.5. With flat initial height, the expected squared width at
fixed positive time converges as L → ∞. The unique nonnegative square
root of this limit is w(t), as specified by `IsGrowthWidth`. -/
theorem growth_width_exists_unique (D : ℕ+) (f : ℝ → ℝ) (hf : LogConcaveDensity f)
    (t : ℕ) (ht : 1 ≤ t) :
    ∃! w : ℝ, IsGrowthWidth D f hf t ht w :=
  GrowthRoughness.growth_width_exists_unique D f hf t ht

/-- Theorem 2.5. The square of w(t) is the variance of the height at the origin
in the flat infinite-lattice process. The moment constant c_D also gives
the lower bound c_D `t^a_D`/‖f‖∞ for w(t). -/
theorem growth (c : ℝ) (hc : c ∈ Set.Ioc (0 : ℝ) 1)
    (hDensity : ∀ D : ℕ+, ∃ C : ℝ≥0, IsDensityConstant.{u} c hc D C) (D : ℕ+)
    (cD : ℝ) (hcD : 0 < cD) (hMoment : IsMomentConstant.{u} c hc D cD hcD)
    (f : ℝ → ℝ) (hf : LogConcaveDensity f) (t : ℕ) (ht : 1 ≤ t)
    (w : ℝ) (hw : IsGrowthWidth D f hf t ht w) :
    let P := (noiseLaw D .infinite f hf).val
    let X := fun z => deterministicHeight (D := D) (S := .infinite) 0 t z 0
    ∃ _hX : MemLp X 2 P,
      w ^ 2 = variance X P ∧
      cD * (densityNorm (ENNReal.ofReal ∘ f)).toReal⁻¹ * (t : ℝ) ^ aD c hc D ≤ w :=
  GrowthRoughness.growth c hc hDensity D cD hcD hMoment f hf t ht w hw

/-- Theorem 2.6(a). The profile chain has a unique stationary probability
law μ. From every starting law ν, its time-t law converges to μ in
total variation. -/
theorem stationary_law (D : ℕ+) (L : TorusSize) (f : ℝ → ℝ) (hf : LogConcaveDensity f) :
    (∃! μ : ProbabilityMeasure (CenteredProfile D L), lawAt f hf μ 1 = μ) ∧
    (∀ μ : ProbabilityMeasure (CenteredProfile D L), lawAt f hf μ 1 = μ →
      ∀ ν : ProbabilityMeasure (CenteredProfile D L),
        Tendsto (fun t => tvDist (lawAt f hf ν t).val μ.val) atTop (𝓝 0)) :=
  GrowthRoughness.stationary_law D L f hf

/-- Theorem 2.6(b). The stationary mean squared width is finite and equals
the large-time limit of the expected squared width from each deterministic
initial profile g. Its square root is `saturationWidth`. -/
theorem stationary_width (D : ℕ+) (L : TorusSize) (f : ℝ → ℝ) (hf : LogConcaveDensity f)
    (μ : ProbabilityMeasure (CenteredProfile D L)) (hμ : IsStationary f hf μ) :
    ∃ hfin : Integrable (profileWidthSq (D := D) (L := L)) μ.val,
      ∀ g : Sites D (.torus L) → ℝ,
        let P := (noiseLaw D (.torus L) f hf).val
        let Wsq := deterministicWidthSq (D := D) (L := L) g
        ∃ _hfin_t : ∀ t : ℕ, Integrable (Wsq t) P,
          Tendsto (fun t => ∫ z, Wsq t z ∂P) atTop (𝓝 (saturationWidth μ hμ hfin ^ 2)) :=
  GrowthRoughness.stationary_width D L f hf μ hμ

/-- Theorem 2.6(c). For L ≥ 32, the stationary root mean squared width is
at least c_D `L^a_D`/‖f‖∞, with the same moment constant c_D. -/
theorem stationary_lower_bound (c : ℝ) (hc : c ∈ Set.Ioc (0 : ℝ) 1)
    (hDensity : ∀ D : ℕ+, ∃ C : ℝ≥0, IsDensityConstant.{u} c hc D C) (D : ℕ+)
    (cD : ℝ) (hcD : 0 < cD) (hMoment : IsMomentConstant.{u} c hc D cD hcD)
    (L : TorusSize) (hL : 32 ≤ L.val) (f : ℝ → ℝ) (hf : LogConcaveDensity f)
    (μ : ProbabilityMeasure (CenteredProfile D L)) (hμ : IsStationary f hf μ) :
    ∃ hfin : Integrable (profileWidthSq (D := D) (L := L)) μ.val,
      let s : {n : ℕ // 1 ≤ n} := ⟨L.val, by omega⟩
      cD * (densityNorm (ENNReal.ofReal ∘ f)).toReal⁻¹ * (s.val : ℝ) ^ aD c hc D ≤
        saturationWidth μ hμ hfin :=
  GrowthRoughness.stationary_lower_bound c hc hDensity D cD hcD hMoment L hL f hf μ hμ

/-- Corollary 2.7. The lower growth and roughness exponents are the extended-real
liminfs of log w(t)/log t and log W_sat(L)/log L. Here w is the family of
flat-profile growth widths, and each μ L is a stationary profile law.
Both widths are positive on the indicated index sets, and both exponents
are at least a_D > 0. -/
theorem exponents (c : ℝ) (hc : c ∈ Set.Ioc (0 : ℝ) 1)
    (hDensity : ∀ D : ℕ+, ∃ C : ℝ≥0, IsDensityConstant.{u} c hc D C) (D : ℕ+)
    (f : ℝ → ℝ) (hf : LogConcaveDensity f)
    (w : {t : ℕ // 2 ≤ t} → ℝ)
    (hw : IsGrowthWidthFamily D f hf w)
    (μ : (L : {L : TorusSize // 32 ≤ L.val}) → ProbabilityMeasure (CenteredProfile D L.val))
    (hμ : ∀ L, IsStationary f hf (μ L)) :
    ∃ (_hwPos : ∀ t, 0 < w t)
      (hfin : ∀ L, Integrable (profileWidthSq (D := D) (L := L.val)) (μ L).val),
      let Wsat (L : {L : TorusSize // 32 ≤ L.val}) :=
        saturationWidth (D := D) (L := L.val) (f := f) (hf := hf) (μ L) (hμ L) (hfin L)
      ∃ _hsPos : ∀ L, 0 < Wsat L,
        (aD c hc D : EReal) ≤
          liminf (fun t => ((Real.log (w t) / Real.log (t.val : ℝ) : ℝ) : EReal)) atTop ∧
        (aD c hc D : EReal) ≤
          liminf (fun L => ((Real.log (Wsat L) / Real.log (L.val.val : ℝ) : ℝ) : EReal)) atTop ∧
        0 < aD c hc D :=
  GrowthRoughness.exponents c hc hDensity D f hf w hw μ hμ

end InterfaceGrowth

end VarianceBound.MainTheorems
