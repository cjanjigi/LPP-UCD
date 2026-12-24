module

public import Mathlib.Probability.Density
public import Mathlib.Probability.Moments.Variance

@[expose] public section

/-!
# Statements: variance lower bounds for passage times

This file states the results for up-right paths in ℕᵈ with i.i.d. real vertex weights.
An n-step path collects the weight at its start and at each intermediate vertex.
Its terminal vertex contributes only the deterministic reward, when one is specified.

- `Gz ω z` is the maximum path weight from 0 to z.
- `F ω b hb` is the maximum over all endpoints at level n, with reward b.
  A reward of `⊥` excludes that endpoint, and `hb` says at least one endpoint is allowed.
- `densityNorm (ENNReal.ofReal ∘ f)` is the Lebesgue essential supremum ‖f‖∞.

The three paper statements are Lemma 2.2 (`dens_var`), Theorem 2.1 (`lc`), and
Corollary 2.3 (`lcvar`). For the formulas together with the checked proofs,
see `VarianceBound.MainTheorems`. The auxiliary statements record the measurability,
moment, and positivity facts used by the comparator.
-/

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal Topology

namespace VarianceBound.Fluctuation

universe u

/-- The lattice ℤᵈ₊ in `sec:setting`, with its coordinatewise order. -/
abbrev Vertex (d : ℕ) := (_i : Fin d) → ℕ

/-- The level of a vertex, as in `sec:setting`. -/
def level {d : ℕ} (x : Vertex d) : ℕ := ∑ i, x i

/-- An n-step up-right path π starting at x in `sec:setting`. Its terminal site is
the last vertex of the sequence. -/
structure Path {d : ℕ} (x : Vertex d) (n : ℕ) where
  vertex : (_j : Fin (n + 1)) → Vertex d
  start : vertex 0 = x
  step : ∀ j : Fin n, ∃ i : Fin d, vertex j.succ = vertex j.castSucc + Pi.single i 1

/-- The up-right path family from x to y in `G`, with length equal to the level
of the displacement y − x. -/
abbrev PathsTo {d : ℕ} (x y : Vertex d) (_hxy : x ≤ y) :=
  {π : Path x (level (y - x)) // π.vertex (Fin.last _) = y}

/-- The weight sum of π in `G` and `F-reward`, including the start and excluding the end. -/
noncomputable def pathWeight {Ω : Type*} {d n : ℕ} {x : Vertex d}
    (ω : (_x : Vertex d) → (_a : Ω) → ℝ) (π : Path x n) (a : Ω) : ℝ :=
  ∑ j : Fin n, ω (π.vertex j.castSucc) a

/-- The last-passage time G(x,y) in `G`, on coordinatewise ordered pairs of sites. -/
noncomputable def G {Ω : Type*} {d : ℕ} (ω : (_x : Vertex d) → (_a : Ω) → ℝ)
    (x y : Vertex d) (hxy : x ≤ y) (a : Ω) : ℝ :=
  ⨆ π : PathsTo x y hxy, pathWeight ω π.val a

/-- Every lattice vertex in `sec:setting` is coordinatewise above the origin. -/
theorem Vertex.zero_le {d : ℕ} (z : Vertex d) : 0 ≤ z := by
  sorry

/-- The point-to-point time G_z = G(0,z) in `G`. -/
noncomputable def Gz {Ω : Type*} {d : ℕ} (ω : (_x : Vertex d) → (_a : Ω) → ℝ) (z : Vertex d) : (_a : Ω) → ℝ :=
  G ω 0 z (Vertex.zero_le z)

/-- The level-n vertices in `F-reward`. -/
abbrev LevelVertex (d n : ℕ) := {x : Vertex d // level x = n}

/-- The level of vertex πⱼ of a path from the origin in `sec:setting` is j. -/
theorem Path.level_eq {d n : ℕ} (π : Path (0 : Vertex d) n) (j : Fin (n + 1)) :
    level (π.vertex j) = j := by
  sorry

/-- The endpoint πₙ of an origin path, on the level-n carrier used in `F-reward`. -/
def Path.endpoint {d n : ℕ} (π : Path (0 : Vertex d) n) : LevelVertex d n :=
  let j := Fin.last n
  ⟨π.vertex j, π.level_eq j⟩

/-- The endpoint reward b in `F-reward`, allowed to take the value −∞. -/
abbrev Reward (d n : ℕ) := (_z : LevelVertex d n) → WithBot ℝ

/-- The time F in `F-reward`. The real maximum runs over paths whose terminal
reward is finite. -/
noncomputable def F {Ω : Type*} {d n : ℕ} (ω : (_x : Vertex d) → (_a : Ω) → ℝ)
    (b : Reward d n) (_hb : ∃ z, b z ≠ ⊥) : (_a : Ω) → ℝ :=
  let OriginPaths := Path (0 : Vertex d) n
  let finiteReward (π : OriginPaths) := b π.endpoint ≠ ⊥
  fun a => ⨆ π : Subtype finiteReward,
    pathWeight ω π.val a + (b π.val.endpoint).unbot (@Subtype.property OriginPaths finiteReward π)

/-- A log-concave probability density f in `thm:lc`. We use the pointwise weighted
geometric mean definition of log-concavity, including densities that vanish. The endpoints
of the interpolation inequality are identities. -/
def LogConcaveDensity (f : (_x : ℝ) → ℝ) : Prop :=
  Measurable f ∧ (∀ x, 0 ≤ f x) ∧ Integrable f volume ∧ (∫ x, f x) = 1 ∧
    ∀ (x y θ : ℝ) (_hθ₀ : 0 < θ) (_hθ₁ : θ < 1),
      f x ^ θ * f y ^ (1 - θ) ≤ f (θ * x + (1 - θ) * y)

/-- The i.i.d. field ω of `sec:setting` with common Lebesgue density f as in `thm:lc`. -/
def IIDWeights {Ω : Type*} [mΩ : MeasurableSpace Ω] {d : ℕ} (P : Measure Ω)
    [_hP : IsProbabilityMeasure P] (f : (_x : ℝ) → ℝ) (_hf : LogConcaveDensity f) (ω : (_x : Vertex d) → (_a : Ω) → ℝ) : Prop :=
  iIndepFun ω P ∧ ∀ x, MeasurePreserving (ω x) P (volume.withDensity (ENNReal.ofReal ∘ f))

/-- The Lebesgue essential supremum ‖f‖∞ in `target`. The extended nonnegative
codomain represents an unbounded density by ⊤. -/
noncomputable def densityNorm (f : (_x : ℝ) → ℝ≥0∞) : ℝ≥0∞ :=
  essSup f volume

/-- The assertion in `thm:lc` and `lm:dens-var` that X admits a Lebesgue density f_X
with essential supremum at most the given cap. -/
def HasDensityBound {Ω : Type*} [_mΩ : MeasurableSpace Ω] (P : Measure Ω)
    [_hP : IsProbabilityMeasure P] (X : (_a : Ω) → ℝ) (cap : ℝ≥0∞) : Prop :=
  Measurable X ∧ HasPDF X P volume ∧ densityNorm (pdf X P volume) ≤ cap

/-- The finite density cap κ of `lm:dens-var` is positive, since the density has mass one. -/
theorem density_cap_pos {Ω : Type*} [_mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [_hP : IsProbabilityMeasure P] {X : (_a : Ω) → ℝ} {cap : ℝ≥0∞} (h : HasDensityBound P X cap) :
    0 < cap := by
  sorry

/-- The exponent c/d² in `target` and `cor:lcvar`. -/
noncomputable def decayExponent (c : ℝ) (d : ℕ) (_hd : 2 ≤ d) : ℝ :=
  c / (d : ℝ)^2

/-- The property of c and C_d in `thm:lc`, uniformly over the weight space, law, path
length and reward. The nonnegative real C represents a finite density-bound constant. -/
def DensityBound (c : ℝ) (d : ℕ) (hd : 2 ≤ d) (C : ℝ≥0) : Prop :=
  let cap (f : (_x : ℝ) → ℝ) (n : ℕ) (_hn : 1 ≤ n) :=
    (C : ℝ≥0∞) * densityNorm (ENNReal.ofReal ∘ f) *
      ENNReal.ofReal ((n : ℝ) ^ (-decayExponent c d hd))
  ∀ (Ω : Type u) [_mΩ : MeasurableSpace Ω] (P : Measure Ω) [_hP : IsProbabilityMeasure P]
    (f : (_x : ℝ) → ℝ) (ω : (_x : Vertex d) → (_a : Ω) → ℝ) (hf : LogConcaveDensity f) (_hω : IIDWeights P f hf ω),
    ∀ (n : ℕ) (hn : 1 ≤ n) (b : Reward d n) (hb : ∃ z, b z ≠ ⊥),
      HasDensityBound P (F ω b hb) (cap f n hn)

/-- The probability P(|X − a| ≤ s) in `lm:dens-var` and `cor:lcvar`. -/
def ballMass {Ω : Type*} [_mΩ : MeasurableSpace Ω] (P : Measure Ω)
    [_hP : IsProbabilityMeasure P] (X : (_a : Ω) → ℝ) (_hX : Measurable X) (a s : ℝ) : ℝ≥0∞ :=
  P.toOuterMeasure.measureOf {x | |X x - a| ≤ s}

/-- The real moment E|X − a|^q in `dens-var`, on integrable inputs. -/
noncomputable def centeredMoment {Ω : Type*} [_mΩ : MeasurableSpace Ω] (P : Measure Ω)
    [_hP : IsProbabilityMeasure P] (X : (_a : Ω) → ℝ) (_hX : Measurable X) (q a : ℝ) (_hq : 0 < q)
    (_h : Integrable (fun x => |X x - a| ^ q) P) : ℝ :=
  ∫ x, |X x - a| ^ q ∂P

/-- Every centered absolute qth power in `dens-var` is integrable under the stated moment premise. -/
theorem integrable_centered_power {Ω : Type*} [_mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [_hP : IsProbabilityMeasure P] {X : (_a : Ω) → ℝ} {q : ℝ}
    (hq : 0 < q) (hX : MemLp X (ENNReal.ofReal q) P) (a : ℝ) :
    Integrable (fun x => |X x - a| ^ q) P := by
  sorry

/-- The infimum over a of the real moments E|X − a|^q in `dens-var` with the
moment premise. Its range is nonempty and bounded below by zero. -/
noncomputable def momentInf {Ω : Type*} [_mΩ : MeasurableSpace Ω] (P : Measure Ω)
    [_hP : IsProbabilityMeasure P] (X : (_a : Ω) → ℝ) (hX : Measurable X) (q : ℝ) (hq : 0 < q)
    (hXq : MemLp X (ENNReal.ofReal q) P) : ℝ :=
  ⨅ a : ℝ, centeredMoment P X hX q a hq (integrable_centered_power hq hXq a)

/-- Lemma 2.2. A density bounded by κ bounds the mass of every interval of
radius s by 2κs. The same cap gives lower bounds on centered absolute moments
and on the variance. The real-valued moment bounds use finite moments. -/
theorem dens_var {Ω : Type*} [_mΩ : MeasurableSpace Ω] (P : Measure Ω) [_hP : IsProbabilityMeasure P]
    (X : (_a : Ω) → ℝ) (κ : ℝ≥0) (hX : HasDensityBound P X κ) :
    let hκ : (0 : ℝ) < κ := NNReal.coe_pos.mpr (ENNReal.coe_pos.mp (density_cap_pos hX))
    let intervalCap (s : ℝ) := ENNReal.ofReal (2 * (κ : ℝ) * s)
    let momentLowerBound (q : ℝ) (_hq : 0 < q) (_hκ : (0 : ℝ) < κ) :=
      (2 * (κ : ℝ)) ^ (-q) / (q + 1)
    let varianceBound (_hκ : (0 : ℝ) < κ) := 1 / (12 * (κ : ℝ)^2)
    (∀ (a s : ℝ) (_hs : 0 < s), ballMass P X hX.1 a s ≤ intervalCap s) ∧
    (∀ (q : ℝ) (hq : 0 < q) (hXq : MemLp X (ENNReal.ofReal q) P),
      momentLowerBound q hq hκ ≤ momentInf P X hX.1 q hq hXq) ∧
    (∀ _hL2 : MemLp X 2 P, varianceBound hκ ≤ variance X P) := by
  sorry

/-- The supremum over centers of P(|X − a| ≤ s) in `cor:lcvar`. It lies in [0,1]
for a probability measure, and is defined for every real radius. -/
noncomputable def maxBallMass {Ω : Type*} [_mΩ : MeasurableSpace Ω] (P : Measure Ω)
    [_hP : IsProbabilityMeasure P] (X : (_a : Ω) → ℝ) (hX : Measurable X) (s : ℝ) : ℝ≥0∞ :=
  ⨆ a : ℝ, ballMass P X hX a s

/-- The common lower bound for Var G_z and Var F in `lc-var`, with M = ‖f‖∞
finite and positive. -/
noncomputable def varianceLowerBound (C : ℝ≥0) (M : ℝ≥0∞) (α : ℝ) (n : ℕ)
    (_hn : 1 ≤ n) (_hC : 0 < C) (_hM : 0 < M) (_hMfinite : M < ⊤) : ℝ :=
  (n : ℝ) ^ (((2 : ℕ) : ℝ) * α) / (((12 : ℕ) : ℝ) * (C : ℝ)^2 * M.toReal^2)

/-- The logarithmic ratio log(Var G_{zₙ}) / log n in `cor:lcvar` on the domain where
ordinary variance and both logarithms are defined, with nonzero denominator. -/
noncomputable def logVarianceRatio {Ω : Type*} [_mΩ : MeasurableSpace Ω] (P : Measure Ω)
    [_hP : IsProbabilityMeasure P] (X : (_a : Ω) → ℝ) (_hX : Measurable X) (n : ℕ) (_hn : 2 ≤ n)
    (_hL2 : MemLp X ((2 : ℕ) : ℝ≥0∞) P)
    (_hpos : 0 < variance X P) : ℝ :=
  Real.log (variance X P) / Real.log (n : ℝ)

/-- The Lebesgue essential supremum of the log-concave probability density
in `thm:lc` and `lc-var` is strictly positive and finite. -/
theorem density_norm_pos_finite {f : (_x : ℝ) → ℝ} (hf : LogConcaveDensity f) :
    0 < densityNorm (ENNReal.ofReal ∘ f) ∧ densityNorm (ENNReal.ofReal ∘ f) < ⊤ := by
  sorry

/-- For the common law in `thm:lc`, the passage time F of `F-reward` is measurable
and square-integrable, as required to use ordinary variance in `cor:lcvar`. -/
theorem F_measurable_memLp {Ω : Type*} [_mΩ : MeasurableSpace Ω] {d n : ℕ} {P : Measure Ω}
    [_hP : IsProbabilityMeasure P] {f : (_x : ℝ) → ℝ} {hf : LogConcaveDensity f} {ω : (_x : Vertex d) → (_a : Ω) → ℝ}
    (hω : IIDWeights P f hf ω) (b : Reward d n) (hb : ∃ z, b z ≠ ⊥) :
    Measurable (F ω b hb) ∧ MemLp (F ω b hb) 2 P := by
  sorry

/-- The point-to-point time G_z of `G` has the same measurability and square-integrability
properties for `cor:lcvar` as its single-endpoint reward representation. -/
theorem Gz_measurable_memLp {Ω : Type*} [_mΩ : MeasurableSpace Ω] {d n : ℕ} {P : Measure Ω}
    [_hP : IsProbabilityMeasure P] {f : (_x : ℝ) → ℝ} {hf : LogConcaveDensity f} {ω : (_x : Vertex d) → (_a : Ω) → ℝ}
    (hω : IIDWeights P f hf ω) (z : LevelVertex d n) :
    Measurable (Gz ω z.val) ∧ MemLp (Gz ω z.val) 2 P := by
  sorry

/-- The density-bound constant C_d of `thm:lc` is positive on the standing weight
model, so the denominator in `lc-var` is nonzero. -/
theorem bound_const_pos (c : ℝ) {d : ℕ} (hd : 2 ≤ d) {C : ℝ≥0}
    (hC : DensityBound.{u} c d hd C)
    {Ω : Type u} [_mΩ : MeasurableSpace Ω] {P : Measure Ω} [_hP : IsProbabilityMeasure P]
    {f : (_x : ℝ) → ℝ} {hf : LogConcaveDensity f} {ω : (_x : Vertex d) → (_a : Ω) → ℝ}
    (hω : IIDWeights P f hf ω) : 0 < C := by
  sorry

/-- At positive levels the density bound of `thm:lc` gives positive variance
of G_z, as required for the logarithm in `cor:lcvar`. -/
theorem variance_Gz_pos (c : ℝ) {d : ℕ} (hd : 2 ≤ d) {C : ℝ≥0}
    (hC : DensityBound.{u} c d hd C)
    {Ω : Type u} [_mΩ : MeasurableSpace Ω] {P : Measure Ω} [_hP : IsProbabilityMeasure P]
    {f : (_x : ℝ) → ℝ} {hf : LogConcaveDensity f} {ω : (_x : Vertex d) → (_a : Ω) → ℝ}
    (hω : IIDWeights P f hf ω) {n : ℕ} (hn : 1 ≤ n) (z : LevelVertex d n) :
    0 < variance (Gz ω z.val) P := by
  sorry

/-- Theorem 2.1. One absolute c works in every dimension. The constant C
depends on d and is uniform over the common density, path length, and reward.
The density of F has essential supremum at most `C * ‖f‖∞ * n^(-c/d²)`. -/
theorem lc :
    ∃ c : ℝ, 0 < c ∧ ∀ (d : ℕ) (hd : 2 ≤ d), ∃ C : ℝ≥0, DensityBound.{u} c d hd C := by
  sorry

/-- Corollary 2.3. Using the constants from the density bound, the variance grows
at least `n^(2c/d²) / (12 * C² * ‖f‖∞²)`, both at a fixed endpoint and with
a terminal reward.
The remaining clauses give an interval mass bound and its consequences along
arbitrary sequences of endpoints at level n. -/
theorem lcvar (c : ℝ) (hc : 0 < c) (d : ℕ) (hd : 2 ≤ d) (C : ℝ≥0)
    (hC : DensityBound.{u} c d hd C)
    {Ω : Type u} [_mΩ : MeasurableSpace Ω] (P : Measure Ω) [_hP : IsProbabilityMeasure P]
    (f : (_x : ℝ) → ℝ) (ω : (_x : Vertex d) → (_a : Ω) → ℝ) (hf : LogConcaveDensity f) (hω : IIDWeights P f hf ω) :
    let α := decayExponent c d hd
    let M := densityNorm (ENNReal.ofReal ∘ f)
    let hM := density_norm_pos_finite hf
    let lowerBound (n : ℕ) (hn : 1 ≤ n) :=
      varianceLowerBound C M α n hn (bound_const_pos c hd hC hω) hM.1 hM.2
    let intervalCap (n : ℕ) (_hn : 1 ≤ n) (s : ℝ) :=
      2 * (C : ℝ≥0∞) * M * ENNReal.ofReal (s * (n : ℝ) ^ (-α))
    let passageVariance (X : (_a : Ω) → ℝ) (_hL2 : MemLp X 2 P) := variance X P
    let measurableGz {n : ℕ} (z : LevelVertex d n) : Measurable (Gz ω z.val) :=
      (Gz_measurable_memLp hω z).1
    (∀ (n : ℕ) (hn : 1 ≤ n) (z : LevelVertex d n),
      lowerBound n hn ≤ passageVariance (Gz ω z.val) (Gz_measurable_memLp hω z).2) ∧
    (∀ (n : ℕ) (hn : 1 ≤ n) (b : Reward d n) (hb : ∃ z, b z ≠ ⊥),
      lowerBound n hn ≤ passageVariance (F ω b hb) (F_measurable_memLp hω b hb).2) ∧
    (∀ (n : ℕ) (hn : 1 ≤ n) (z : LevelVertex d n) (s : ℝ) (_hs : 0 < s),
      maxBallMass P (Gz ω z.val) (measurableGz z) s ≤ intervalCap n hn s) ∧
    (∀ z : (n : ℕ) → LevelVertex d n,
      ((2 * α : ℝ) : EReal) ≤
        liminf (fun n : ℕ =>
          (logVarianceRatio P (Gz ω (z (n + 2)).val) (measurableGz (z (n + 2))) (n + 2)
            (Nat.le_add_left 2 n) (Gz_measurable_memLp hω (z (n + 2))).2
            (variance_Gz_pos c hd hC hω ((Nat.le_succ 1).trans (Nat.le_add_left 2 n))
              (z (n + 2))) : EReal)) atTop) ∧
    (∀ (z : (n : ℕ) → LevelVertex d n) (s : (_n : ℕ) → ℝ),
      ∀ _hs : Asymptotics.IsLittleO atTop s (fun n : ℕ => (n : ℝ) ^ α),
        Tendsto (fun n => maxBallMass P (Gz ω (z n).val) (measurableGz (z n)) (s n))
          atTop (𝓝 0)) := by
  sorry

end VarianceBound.Fluctuation
