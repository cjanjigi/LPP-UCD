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

@[expose] public section

/-!
# Statements: the upper critical dimension

The main theorems of `manuscripts/upper-critical-dimension` for the step set
{0, e₁, …, e_D}: Theorem 3.1 (`density`), Theorem 2.1 (`width_bound`), Corollary 2.2
(`width_moments`), Theorem 2.5 (`growth_width_exists_unique`, `growth`), Theorem 2.6
(`stationary_law`, `stationary_width`, `stationary_lower_bound`) and Corollary 2.7
(`exponents`). The definitions are imported from the library.
`lake comparator` checks that `VarianceBound` proves these statements.
-/

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal Topology

namespace VarianceBound.GrowthRoughness

open VarianceBound.Fluctuation

universe u

/-- The absolute exponent numerator c and dimension-dependent finite cap constant C_D
of `thm:density` for A₊. -/
theorem density :
    ∃ (c : ℝ) (hc : c ∈ Set.Ioc (0 : ℝ) 1),
      ∀ D : ℕ+, ∃ C : ℝ≥0, IsDensityConstant.{u} c hc D C := by
  sorry

/-- The small-width bound `thm:width` for A₊, uniformly over independent initial profiles. -/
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

/-- There is a positive c_D depending only on D for the width lower bounds of
`cor:moments`, with a separate finiteness premise for each. -/
theorem width_moments (c : ℝ) (hc : c ∈ Set.Ioc (0 : ℝ) 1)
    (_hDensity : ∀ D : ℕ+, ∃ C : ℝ≥0, IsDensityConstant.{u} c hc D C) (D : ℕ+) :
    ∃ (cD : ℝ) (hcD : 0 < cD), IsMomentConstant.{u} c hc D cD hcD := by
  sorry

/-- For fixed positive t, `wt` defines w(t) as the unique nonnegative square root of
the limiting expected squared width from flat initial profiles. -/
theorem growth_width_exists_unique (D : ℕ+) (f : ℝ → ℝ) (hf : LogConcaveDensity f)
    (t : ℕ) (ht : 1 ≤ t) :
    ∃! w : ℝ, IsGrowthWidth D f hf t ht w := by
  sorry

/-- In `thm:growth`, the flat-profile limit is the one-site height variance on ℤ^D,
and w(t) satisfies the lower bound with the c_D of `cor:moments`. -/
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

/-- In `thm:stat(a)`, μ_L is the unique invariant probability law and attracts the
time-t profile law from every initial law in total variation. -/
theorem stationary_law (D : ℕ+) (L : TorusSize) (f : ℝ → ℝ) (hf : LogConcaveDensity f) :
    (∃! μ : ProbabilityMeasure (CenteredProfile D L), IsStationary f hf μ) ∧
    (∀ μ : ProbabilityMeasure (CenteredProfile D L), IsStationary f hf μ →
      ∀ ν : ProbabilityMeasure (CenteredProfile D L),
        Tendsto (fun t => tvDist (lawAt f hf ν t).val μ.val) atTop (𝓝 0)) := by
  sorry

/-- The saturation moment under μ_L is finite and is the limit of the expected squared
width from each deterministic initial profile, as in `thm:stat(b)`. -/
theorem stationary_width (D : ℕ+) (L : TorusSize) (f : ℝ → ℝ) (hf : LogConcaveDensity f)
    (μ : ProbabilityMeasure (CenteredProfile D L)) (hμ : IsStationary f hf μ) :
    ∃ hfin : Integrable (profileWidthSq (D := D) (L := L)) μ.val,
      ∀ g : Sites D (.torus L) → ℝ,
        ∃ hfin_t : ∀ t : ℕ, Integrable (deterministicWidthSq (D := D) (L := L) g t)
            (noiseLaw D (.torus L) f hf).val,
          Tendsto (fun t => expectedWidthSq (D := D) (L := L) f hf g t (hfin_t t))
            atTop (𝓝 (saturationWidth μ hμ hfin ^ 2)) := by
  sorry

/-- The `thm:stat(c)` lower bound on W̃_sat(L), with the c_D of `cor:moments`. -/
theorem stationary_lower_bound (c : ℝ) (hc : c ∈ Set.Ioc (0 : ℝ) 1)
    (_hDensity : ∀ D : ℕ+, ∃ C : ℝ≥0, IsDensityConstant.{u} c hc D C) (D : ℕ+)
    (cD : ℝ) (hcD : 0 < cD) (_hMoment : IsMomentConstant.{u} c hc D cD hcD)
    (L : TorusSize) (hL : 32 ≤ L.val) (f : ℝ → ℝ) (hf : LogConcaveDensity f)
    (μ : ProbabilityMeasure (CenteredProfile D L)) (hμ : IsStationary f hf μ) :
    ∃ hfin : Integrable (profileWidthSq (D := D) (L := L)) μ.val,
      widthLowerBound c hc D cD hcD f hf L.val (by omega) ≤
        saturationWidth μ hμ hfin := by
  sorry

/-- Both extended-real lower exponents in `cor:exps` are bounded below by a_D > 0,
over t ≥ 2 and L ≥ 32. -/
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
