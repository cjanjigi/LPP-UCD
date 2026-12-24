module

public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
public import Mathlib.Algebra.GroupWithZero.Indicator

@[expose] public section

namespace VarianceBound

open scoped ENNReal

/-- Zero-aware log-concavity with strictly positive weights. -/
def LogConcave₀ {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (f : E → ℝ≥0∞) : Prop :=
  ∀ x y : E, ∀ a b : ℝ,
    0 < a → 0 < b → a + b = 1 →
      f x ^ a * f y ^ b ≤ f (a • x + b • y)

local notation "LC" => LogConcave₀

private theorem geom_self (c : ℝ≥0∞) {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) : c ^ a * c ^ b = c := by
  rw [← ENNReal.rpow_add_of_nonneg a b ha hb, hab, ENNReal.rpow_one]

-- The plan retains `hu` and `hv`. Strict comparison suffices even at zero.
set_option linter.unusedVariables false in
/-- Increasing both positive inputs strictly increases the
weighted geometric mean. -/
theorem geom_lt {u v U W : ℝ≥0∞} {a b : ℝ}
    (hu : 0 < u) (hv : 0 < v) (hU : u < U) (hW : v < W)
    (ha : 0 < a) (hb : 0 < b) :
    u ^ a * v ^ b < U ^ a * W ^ b := by
  -- Positive powers preserve the strict input comparisons.
  have hUa := ENNReal.rpow_lt_rpow hU ha
  have hWb := ENNReal.rpow_lt_rpow hW hb
  exact ENNReal.mul_lt_mul hUa hWb

section Module

variable {E : Type*} [AddCommMonoid E] [Module ℝ E]
variable {p q : E → ℝ≥0∞} {s : Set E} {f : E → ℝ}

/-- Each strict superlevel set of a log-concave function is convex. -/
theorem lc_levels (hp : LC p) (c : ℝ≥0∞) : Convex ℝ {x | c < p x} := by
  -- The positive-weight criterion incorporates the endpoint cases of convexity.
  apply convex_iff_forall_pos.mpr
  intro x hx y hy a b ha hb hab
  change c < p x at hx
  change c < p y at hy
  change c < p (a • x + b • y)
  -- Compare the endpoint geometric mean with the level and the interpolated value.
  have hgeom : c < p x ^ a * p y ^ b := by
    by_cases hc : c = 0
    · subst c
      exact ENNReal.mul_pos_iff.mpr
        ⟨ENNReal.rpow_pos_of_nonneg hx ha.le, ENNReal.rpow_pos_of_nonneg hy hb.le⟩
    · rw [← geom_self c ha.le hb.le hab]
      exact geom_lt (pos_iff_ne_zero.mpr hc) (pos_iff_ne_zero.mpr hc) hx hy ha hb
  exact hgeom.trans_le (hp x y a b ha hb hab)

/-- The pointwise minimum of log-concave functions is log-concave. -/
theorem lc_min (hp : LC p) (hq : LC q) : LC (fun x => min (p x) (q x)) := by
  intro x y a b ha hb hab
  -- Bound the same geometric mean separately using each input function.
  have hp_geom : min (p x) (q x) ^ a * min (p y) (q y) ^ b ≤ p (a • x + b • y) :=
    (mul_le_mul' (ENNReal.rpow_le_rpow (min_le_left _ _) ha.le)
      (ENNReal.rpow_le_rpow (min_le_left _ _) hb.le)).trans (hp x y a b ha hb hab)
  have hq_geom : min (p x) (q x) ^ a * min (p y) (q y) ^ b ≤ q (a • x + b • y) :=
    (mul_le_mul' (ENNReal.rpow_le_rpow (min_le_right _ _) ha.le)
      (ENNReal.rpow_le_rpow (min_le_right _ _) hb.le)).trans (hq x y a b ha hb hab)
  exact le_min hp_geom hq_geom

/-- The pointwise product of log-concave functions is log-concave. -/
theorem lc_mul (hp : LC p) (hq : LC q) : LC (fun x => p x * q x) := by
  intro x y a b ha hb hab
  -- Distribute the powers and group the factors belonging to each function.
  have hgeom : (p x * q x) ^ a * (p y * q y) ^ b =
      (p x ^ a * p y ^ b) * (q x ^ a * q y ^ b) := by
    rw [ENNReal.mul_rpow_of_nonneg _ _ ha.le, ENNReal.mul_rpow_of_nonneg _ _ hb.le,
      mul_mul_mul_comm]
  change (p x * q x) ^ a * (p y * q y) ^ b ≤ p (a • x + b • y) * q (a • x + b • y)
  rw [hgeom]
  exact mul_le_mul' (hp x y a b ha hb hab) (hq x y a b ha hb hab)

-- The plan retains `hc`. The diagonal identity also holds at infinity.
set_option linter.unusedVariables false in
/-- Multiplication by a finite constant preserves log-concavity. -/
theorem lc_scale (hp : LC p) (c : ℝ≥0∞) (hc : c < ⊤) : LC (fun x => c * p x) := by
  -- The constant function satisfies the interpolation inequality with equality.
  have hc_lc : LC (fun _ : E => c) := by
    intro x y a b ha hb hab
    exact (geom_self c ha.le hb.le hab).le
  exact lc_mul hc_lc hp

/-- Restriction by the indicator of a convex set preserves
log-concavity. -/
theorem lc_indicator (hp : LC p) (hs : Convex ℝ s) : LC (s.indicator p) := by
  -- The indicator of the constant one function is log-concave on the ambient module.
  have hs_lc : LC (s.indicator (fun _ : E => (1 : ℝ≥0∞))) := by
    intro x y a b ha hb hab
    by_cases hx : x ∈ s
    · by_cases hy : y ∈ s
      · have hxy := hs hx hy ha.le hb.le hab
        simp only [Set.indicator_of_mem, hx, hy, hxy, ENNReal.one_rpow, mul_one, le_refl]
      · rw [Set.indicator_of_notMem hy, ENNReal.zero_rpow_of_pos hb, mul_zero]
        exact zero_le
    · rw [Set.indicator_of_notMem hx, ENNReal.zero_rpow_of_pos ha, zero_mul]
      exact zero_le
  -- The restricted density is the product of this indicator and the density.
  have hind : s.indicator p =
      (fun x => s.indicator (fun _ : E => (1 : ℝ≥0∞)) x * p x) := by
    funext x
    simpa only [one_mul] using Set.indicator_mul_left (i := x) s (fun _ : E => (1 : ℝ≥0∞)) p
  rw [hind]
  exact lc_mul hs_lc hp

private theorem log_geom {u v a b : ℝ} (hu : 0 < u) (hv : 0 < v) :
    Real.log (u ^ a * v ^ b) = a * Real.log u + b * Real.log v := by
  rw [Real.log_mul (Real.rpow_pos_of_pos hu a).ne' (Real.rpow_pos_of_pos hv b).ne',
    Real.log_rpow hu, Real.log_rpow hv]

/-- A nonnegative real function is log-concave precisely when
its positivity set is convex and its logarithm is concave there. -/
theorem lc_log (hf : ∀ x, 0 ≤ f x) :
    LC (ENNReal.ofReal ∘ f) ↔
      Convex ℝ {x | 0 < f x} ∧ ConcaveOn ℝ {x | 0 < f x} (Real.log ∘ f) := by
  -- The extended inequality and the real-power inequality agree at nonnegative values.
  have hofReal (x y z : E) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
      ENNReal.ofReal (f x) ^ a * ENNReal.ofReal (f y) ^ b ≤ ENNReal.ofReal (f z) ↔
        f x ^ a * f y ^ b ≤ f z := by
    rw [ENNReal.ofReal_rpow_of_nonneg (hf x) ha, ENNReal.ofReal_rpow_of_nonneg (hf y) hb,
      ← ENNReal.ofReal_mul (Real.rpow_nonneg (hf x) a), ENNReal.ofReal_le_ofReal_iff (hf z)]
  constructor
  · intro hlc
    -- The positivity set is the extended strict superlevel set at zero.
    have hconvex : Convex ℝ {x | 0 < f x} := by
      simpa only [Function.comp_apply, ENNReal.ofReal_pos] using lc_levels hlc 0
    refine ⟨hconvex, hconvex, ?_⟩
    intro x hx y hy a b ha hb hab
    -- A zero weight reduces the concavity inequality to the other endpoint.
    rcases ha.eq_or_lt with rfl | ha
    · have hb_one : b = 1 := by simpa only [zero_add] using hab
      simp [hb_one]
    rcases hb.eq_or_lt with rfl | hb
    · have ha_one : a = 1 := by simpa only [add_zero] using hab
      simp [ha_one]
    -- A positive real geometric mean allows logarithms in the interpolation bound.
    have hreal := (hofReal x y (a • x + b • y) ha.le hb.le).mp (hlc x y a b ha hb hab)
    have hpos := mul_pos (Real.rpow_pos_of_pos hx a) (Real.rpow_pos_of_pos hy b)
    have hlog := Real.log_le_log hpos hreal
    rw [log_geom hx hy] at hlog
    exact hlog
  · rintro ⟨hconvex, hlog⟩ x y a b ha hb hab
    apply (hofReal x y (a • x + b • y) ha.le hb.le).mpr
    -- If an endpoint vanishes, the real mean vanishes and nonnegativity suffices.
    by_cases hx : 0 < f x
    · by_cases hy : 0 < f y
      · -- The interpolated point is positive, so exponentiation recovers the real bound.
        have hz := hconvex hx hy ha.le hb.le hab
        have hlog_le : a * Real.log (f x) + b * Real.log (f y) ≤
            Real.log (f (a • x + b • y)) := hlog.2 hx hy ha.le hb.le hab
        rw [← log_geom hx hy] at hlog_le
        have hexp := Real.exp_le_exp.mpr hlog_le
        rw [Real.exp_log (mul_pos (Real.rpow_pos_of_pos hx a) (Real.rpow_pos_of_pos hy b)),
          Real.exp_log hz] at hexp
        exact hexp
      · have hy_zero := le_antisymm (le_of_not_gt hy) (hf y)
        rw [hy_zero, Real.zero_rpow hb.ne', mul_zero]
        exact hf _
    · have hx_zero := le_antisymm (le_of_not_gt hx) (hf x)
      rw [hx_zero, Real.zero_rpow ha.ne', zero_mul]
      exact hf _

end Module

/-- Precomposing with an affine map preserves log-concavity. -/
theorem lc_pull {E E' : Type*} [AddCommGroup E] [Module ℝ E]
    [AddCommGroup E'] [Module ℝ E'] {p : E' → ℝ≥0∞}
    (hp : LC p) (T : E →ᵃ[ℝ] E') : LC (p ∘ T) := by
  intro x y a b ha hb hab
  -- The affine map preserves the interpolant with the same weights.
  change p (T x) ^ a * p (T y) ^ b ≤ p (T (a • x + b • y))
  rw [Convex.combo_affine_apply hab]
  exact hp (T x) (T y) a b ha hb hab

end VarianceBound
