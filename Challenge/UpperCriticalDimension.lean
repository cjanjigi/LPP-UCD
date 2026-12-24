module

public import VarianceBound.Fluctuation.Frozen.Setting.LogConcaveDensity
public import VarianceBound.GrowthRoughness.Frozen.Setting.TorusSize
public import VarianceBound.GrowthRoughness.Frozen.Setting.Sites
public import VarianceBound.GrowthRoughness.Frozen.Setting.SitesZero
public import VarianceBound.GrowthRoughness.Frozen.Setting.IIDNoise
public import VarianceBound.GrowthRoughness.Frozen.Setting.IsIndependentInitial
public import VarianceBound.GrowthRoughness.Frozen.Setting.WidthAt
public import VarianceBound.GrowthRoughness.Frozen.Setting.AD
public import VarianceBound.GrowthRoughness.Frozen.Setting.IsDensityConstant
public import VarianceBound.GrowthRoughness.Frozen.Setting.WidthProbabilityBound
public import VarianceBound.GrowthRoughness.Frozen.Setting.WidthLowerBound
public import VarianceBound.GrowthRoughness.Frozen.Stationary.NoiseLaw
public import VarianceBound.GrowthRoughness.Frozen.Stationary.DeterministicHeight
public import VarianceBound.GrowthRoughness.Frozen.Stationary.DeterministicWidthSq
public import VarianceBound.GrowthRoughness.Frozen.Stationary.ExpectedWidthSq
public import VarianceBound.GrowthRoughness.Frozen.Stationary.IsGrowthWidth
public import VarianceBound.GrowthRoughness.Frozen.Stationary.CenteredProfile
public import VarianceBound.GrowthRoughness.Frozen.Stationary.ProfileWidthSq
public import VarianceBound.GrowthRoughness.Frozen.Stationary.LawAt
public import VarianceBound.GrowthRoughness.Frozen.Stationary.IsStationary
public import VarianceBound.GrowthRoughness.Frozen.Stationary.SaturationWidth
public import VarianceBound.GrowthRoughness.Frozen.Stationary.IsGrowthWidthFamily
public import VarianceBound.GrowthRoughness.Frozen.Stationary.LowerGrowthExponent
public import VarianceBound.GrowthRoughness.Frozen.Stationary.LowerRoughnessExponent
public import VarianceBound.GrowthRoughness.Frozen.Results.IsMomentConstant
public import Mathlib.MeasureTheory.Measure.TotalVariation.Defs
public import Mathlib.Probability.Moments.Variance

@[expose] public section

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal Topology

namespace VarianceBound.GrowthRoughness

open VarianceBound.Fluctuation

universe u

/-!
# Absence of a finite upper critical dimension

In spatial dimension `D ≥ 1`, the sites are ℤᴰ or the torus (ℤ/Lℤ)ᴰ.
The step set `Aplus` is {0, e₁, …, e_D}. The height recursion `height` adds
the fresh noise ηₜ(x) to the maximum of hₜ(x + a) over these steps. The noise
is i.i.d. over time and space with common log-concave density `f`.

On the torus, `widthAt` is W_L(t), the spatial standard deviation of hₜ.
The width depends only on the profile modulo additive constants.
`CenteredProfile` uses the representative with height zero at the origin.

The exponent `aD c hc D` is c/(D + 1)². The density norm appearing below
is the Lebesgue essential supremum ‖f‖∞. The comparison checks these
statements against the checked declarations in `VarianceBound`.
The formulas and proofs are collected in `VarianceBound.MainTheorems`.
-/

/-- Theorem 3.1. A single c ∈ (0, 1] works in every dimension. For each D,
`IsDensityConstant` gives a C_D ≥ 1 such that the density of the m-step
passage height, with any real-valued deterministic endpoint reward, is bounded by
C_D ‖f‖∞ `m^(-a_D)`. On the torus the bound applies up to m = L. -/
theorem density :
    ∃ (c : ℝ) (hc : c ∈ Set.Ioc (0 : ℝ) 1),
      ∀ D : ℕ+, ∃ C : ℝ≥0, IsDensityConstant.{u} c hc D C := by
  sorry

/-- Theorem 2.1. The probability that W_L(t) is at most ε is bounded by
(C_Dk ‖f‖∞ ε `min(t, L)^(-a_D)`)^(k − 1), uniformly over initial profiles
independent of the entire noise field. -/
theorem width_bound (c : ℝ) (hc : c ∈ Set.Ioc (0 : ℝ) 1)
    (_hDensity : ∀ D : ℕ+, ∃ C : ℝ≥0, IsDensityConstant.{u} c hc D C) (D : ℕ+) (k : ℕ) (hk : 2 ≤ k) :
    ∃ (Cdk : ℝ≥0) (hCdk : 0 < Cdk),
      ∀ (f : ℝ → ℝ) (hf : LogConcaveDensity f)
        (L : TorusSize) (_hL : 16 * k ≤ L.val) (t : ℕ) (ht : 1 ≤ t)
        (Ω : Type u) [_mΩ : MeasurableSpace Ω] (P : Measure Ω) [_hP : IsProbabilityMeasure P]
        (η : ℕ × Sites D (.torus L) → Ω → ℝ) (_hη : IIDNoise (D := D) (S := .torus L) P f hf η)
        (h₀ : Ω → Sites D (.torus L) → ℝ)
        (_hh₀ : IsIndependentInitial (D := D) (S := .torus L) P η h₀),
        let W := widthAt (D := D) (L := L) η h₀ t
        ∀ (u : ℝ) (hu : 0 < u),
          P {ω | W ω ≤ u} ≤
            widthProbabilityBound c hc D k hk Cdk hCdk f hf (min t L.val)
              (le_min ht (by omega)) u hu := by
  sorry

/-- Corollary 2.2. For L ≥ 32 and t ≥ 1, with an initial profile independent
of the noise, the median, mean and root mean square of W_L(t) are at least c_D `min(t, L)^a_D`/‖f‖∞. The mean and root mean square
bounds assume the corresponding moments are finite. -/
theorem width_moments (c : ℝ) (hc : c ∈ Set.Ioc (0 : ℝ) 1)
    (_hDensity : ∀ D : ℕ+, ∃ C : ℝ≥0, IsDensityConstant.{u} c hc D C) (D : ℕ+) :
    ∃ (cD : ℝ) (hcD : 0 < cD), IsMomentConstant.{u} c hc D cD hcD := by
  sorry

/-- Theorem 2.5. With flat initial height, the expected squared width at
fixed positive time converges as L → ∞. The unique nonnegative square
root of this limit is w(t), as specified by `IsGrowthWidth`. -/
theorem growth_width_exists_unique (D : ℕ+) (f : ℝ → ℝ) (hf : LogConcaveDensity f)
    (t : ℕ) (ht : 1 ≤ t) :
    ∃! w : ℝ, IsGrowthWidth D f hf t ht w := by
  sorry

/-- Theorem 2.5. The square of w(t) is the variance of the height at the origin
in the flat infinite-lattice process. The moment constant c_D also gives
the lower bound c_D `t^a_D`/‖f‖∞ for w(t). -/
theorem growth (c : ℝ) (hc : c ∈ Set.Ioc (0 : ℝ) 1)
    (_hDensity : ∀ D : ℕ+, ∃ C : ℝ≥0, IsDensityConstant.{u} c hc D C) (D : ℕ+)
    (cD : ℝ) (hcD : 0 < cD) (_hMoment : IsMomentConstant.{u} c hc D cD hcD)
    (f : ℝ → ℝ) (hf : LogConcaveDensity f) (t : ℕ) (ht : 1 ≤ t)
    (w : ℝ) (_hw : IsGrowthWidth D f hf t ht w) :
    let P := (noiseLaw D .infinite f hf).val
    let X := fun z => deterministicHeight (D := D) (S := .infinite) 0 t z 0
    ∃ _hX : MemLp X 2 P,
      w ^ 2 = variance X P ∧ widthLowerBound c hc D cD hcD f hf t ht ≤ w := by
  sorry

/-- Theorem 2.6(a). The profile chain has a unique stationary probability
law μ. From every starting law ν, its time-t law converges to μ in
total variation. -/
theorem stationary_law (D : ℕ+) (L : TorusSize) (f : ℝ → ℝ) (hf : LogConcaveDensity f) :
    (∃! μ : ProbabilityMeasure (CenteredProfile D L), IsStationary f hf μ) ∧
    (∀ μ : ProbabilityMeasure (CenteredProfile D L), IsStationary f hf μ →
      ∀ ν : ProbabilityMeasure (CenteredProfile D L),
        Tendsto (fun t => tvDist (lawAt f hf ν t).val μ.val) atTop (𝓝 0)) := by
  sorry

/-- Theorem 2.6(b). The stationary mean squared width is finite and equals
the large-time limit of the expected squared width from each deterministic
initial profile g. Its square root is `saturationWidth`. -/
theorem stationary_width (D : ℕ+) (L : TorusSize) (f : ℝ → ℝ) (hf : LogConcaveDensity f)
    (μ : ProbabilityMeasure (CenteredProfile D L)) (hμ : IsStationary f hf μ) :
    ∃ hfin : Integrable (profileWidthSq (D := D) (L := L)) μ.val,
      ∀ g : Sites D (.torus L) → ℝ,
        ∃ hfin_t : ∀ t : ℕ, Integrable (deterministicWidthSq (D := D) (L := L) g t)
            (noiseLaw D (.torus L) f hf).val,
          Tendsto (fun t => expectedWidthSq (D := D) (L := L) f hf g t (hfin_t t))
            atTop (𝓝 (saturationWidth μ hμ hfin ^ 2)) := by
  sorry

/-- Theorem 2.6(c). For L ≥ 32, the stationary root mean squared width is
at least c_D `L^a_D`/‖f‖∞, with the same moment constant c_D. -/
theorem stationary_lower_bound (c : ℝ) (hc : c ∈ Set.Ioc (0 : ℝ) 1)
    (_hDensity : ∀ D : ℕ+, ∃ C : ℝ≥0, IsDensityConstant.{u} c hc D C) (D : ℕ+)
    (cD : ℝ) (hcD : 0 < cD) (_hMoment : IsMomentConstant.{u} c hc D cD hcD)
    (L : TorusSize) (hL : 32 ≤ L.val) (f : ℝ → ℝ) (hf : LogConcaveDensity f)
    (μ : ProbabilityMeasure (CenteredProfile D L)) (hμ : IsStationary f hf μ) :
    ∃ hfin : Integrable (profileWidthSq (D := D) (L := L)) μ.val,
      widthLowerBound c hc D cD hcD f hf L.val (by omega) ≤
        saturationWidth μ hμ hfin := by
  sorry

/-- Corollary 2.7. The lower growth and roughness exponents are the extended-real
liminfs of log w(t)/log t and log W_sat(L)/log L. Here w is the family of
flat-profile growth widths, and each μ L is a stationary profile law.
Both widths are positive on the indicated index sets, and both exponents
are at least a_D > 0. -/
theorem exponents (c : ℝ) (hc : c ∈ Set.Ioc (0 : ℝ) 1)
    (_hDensity : ∀ D : ℕ+, ∃ C : ℝ≥0, IsDensityConstant.{u} c hc D C) (D : ℕ+)
    (f : ℝ → ℝ) (hf : LogConcaveDensity f)
    (w : {t : ℕ // 2 ≤ t} → ℝ)
    (hw : IsGrowthWidthFamily D f hf w)
    (μ : (L : {L : TorusSize // 32 ≤ L.val}) → ProbabilityMeasure (CenteredProfile D L.val))
    (hμ : ∀ L, IsStationary f hf (μ L)) :
    ∃ (hwPos : ∀ t, 0 < w t)
      (hfin : ∀ L, Integrable (profileWidthSq (D := D) (L := L.val)) (μ L).val),
      let sat (L : {L : TorusSize // 32 ≤ L.val}) :=
        saturationWidth (D := D) (L := L.val) (f := f) (hf := hf) (μ L) (hμ L) (hfin L)
      ∃ hsPos : ∀ L, 0 < sat L,
        (aD c hc D : EReal) ≤ lowerGrowthExponent (D := D) (f := f) (hf := hf) w hw hwPos ∧
        (aD c hc D : EReal) ≤ lowerRoughnessExponent (D := D) (f := f) (hf := hf) μ hμ hfin hsPos ∧
        0 < aD c hc D := by
  sorry

end VarianceBound.GrowthRoughness
