module

public import VarianceBound.Analysis.LogConcavity
public import VarianceBound.Common.Basic
import Mathlib.MeasureTheory.Integral.Marginal
import VarianceBound.Analysis.LinePL

@[expose] public section

open MeasureTheory
open scoped ENNReal

namespace VarianceBound

local notation "LC" => LogConcave₀

variable {E I : Type*} [AddCommMonoid E] [Module ℝ E]

/-- The log-concavity step for integration on the
line uses measurability of each section. -/
private theorem lc_lintegral_line {h : E × ℝ → ℝ≥0∞}
    (hm : ∀ x, Measurable (fun s => h (x, s))) (hl : LC h) :
    LC (fun x => ∫⁻ s, h (x, s)) := by
  intro x₀ x₁ a b ha hb hab
  let x := a • x₀ + b • x₁
  -- Restrict joint log-concavity to the line over the interpolated base point.
  have htarget : LC (fun s : ℝ => h (x, s)) := by
    intro s t c d hc hd hcd
    have hbase : c • x + d • x = x := by rw [← add_smul, hcd, one_smul]
    have hpair : c • (x, s) + d • (x, t) = (x, c • s + d • t) :=
      Prod.ext hbase rfl
    simpa only [hpair] using hl (x, s) (x, t) c d hc hd hcd
  -- Joint log-concavity compares the two endpoint sections with that target.
  have hinterp (s t : ℝ) : h (x₀, s) ^ a * h (x₁, t) ^ b ≤ h (x, a * s + b * t) :=
    hl (x₀, s) (x₁, t) a b ha hb hab
  have hPL : PLHyp (fun s => h (x₀, s)) (fun s => h (x₁, s)) (fun s => h (x, s)) a b :=
    ⟨hm x₀, hm x₁, hm x, ha, hb, hab, lc_levels htarget, hinterp⟩
  exact pl_line hPL

/-- Coordinate replacement
commutes with interpolation. -/
private theorem update_interp [DecidableEq I] (u v : V I) (i : I) (s t a b : ℝ) :
    Function.update (a • u + b • v) i (a * s + b * t) =
      a • Function.update u i s + b • Function.update v i t := by
  -- At the replaced coordinate use the inserted values, and elsewhere use the old values.
  funext j
  by_cases hji : j = i
  · subst j
    simp only [Pi.add_apply, Pi.smul_apply, Function.update_self, smul_eq_mul]
  · simp only [Pi.add_apply, Pi.smul_apply, Function.update_of_ne hji]

/-- Integrating after replacement of one
coordinate preserves joint log-concavity. -/
private theorem lc_lintegral_update [DecidableEq I] {q : E × V I → ℝ≥0∞}
    (hm : ∀ x, Measurable (fun u => q (x, u))) (hl : LC q) (i : I) :
    LC (fun w : E × V I => ∫⁻ s : ℝ, q (w.1, Function.update w.2 i s)) := by
  let h : (E × V I) × ℝ → ℝ≥0∞ := fun w => q (w.1.1, Function.update w.1.2 i w.2)
  -- With the base fixed, insertion into coordinate i is measurable.
  have hsection (w : E × V I) : Measurable (fun s => h (w, s)) :=
    (hm w.1).comp (measurable_update w.2)
  -- Replacement commutes with interpolation, including along a single section.
  have hlog : LC h := by
    intro p r a b ha hb hab
    change q (p.1.1, Function.update p.1.2 i p.2) ^ a *
        q (r.1.1, Function.update r.1.2 i r.2) ^ b ≤
      q (a • p.1.1 + b • r.1.1, Function.update (a • p.1.2 + b • r.1.2) i (a * p.2 + b * r.2))
    rw [update_interp]
    exact hl (p.1.1, Function.update p.1.2 i p.2)
      (r.1.1, Function.update r.1.2 i r.2) a b ha hb hab
  exact lc_lintegral_line hsection hlog

/-- Partial marginals are jointly log-concave
and measurable in the coordinates at every fixed base point. -/
private theorem lc_lmarginal [DecidableEq I] {h : E × V I → ℝ≥0∞}
    (hm : ∀ x, Measurable (fun u => h (x, u))) (hl : LC h) (S : Finset I) :
    LC (fun w : E × V I => lmarginal (fun _ => volume) S (fun u => h (w.1, u)) w.2) ∧
      ∀ x, Measurable (lmarginal (fun _ => volume) S (fun u => h (x, u))) := by
  let q (S : Finset I) (w : E × V I) := lmarginal (fun _ => volume) S (fun u => h (w.1, u)) w.2
  -- Every partial marginal has measurable coordinate sections.
  have hsection (S : Finset I) (x : E) : Measurable (fun u => q S (x, u)) :=
    (hm x).lmarginal _
  refine ⟨?_, hsection S⟩
  change LC (q S)
  induction S using Finset.induction_on with
  | empty =>
      -- Integrating the empty set of coordinates recovers the original function.
      simpa only [q, lmarginal_empty, Prod.mk.eta] using hl
  | @insert i S hi ih =>
      -- Tonelli rewrites the inserted coordinate as the line integral from Lemma 18.
      have hinsert (w : E × V I) :
          q (insert i S) w = ∫⁻ s : ℝ, q S (w.1, Function.update w.2 i s) :=
        lmarginal_insert _ (hm w.1) hi w.2
      rw [funext hinsert]
      exact lc_lintegral_update (hsection S) ih i

variable [MeasurableSpace E] [Fintype I]

/-- The extended Lebesgue
marginal of a measurable log-concave function is measurable and log-concave. -/
theorem prekopa {h : E × V I → ℝ≥0∞} (hm : Measurable h) (hl : LC h) :
    Measurable (fun x => ∫⁻ y, h (x, y)) ∧ LC (fun x => ∫⁻ y, h (x, y)) := by
  classical
  -- The joint measurable integrand gives measurability directly.
  refine ⟨hm.lintegral_prod_right', ?_⟩
  have hsection (x : E) : Measurable (fun u => h (x, u)) := hm.comp measurable_prodMk_left
  -- The full partial marginal is constant in the coordinate argument.
  have hfull := (lc_lmarginal hsection hl Finset.univ).1
  have hzero (x : E) : lmarginal (fun _ => volume) Finset.univ (fun u => h (x, u)) 0 =
      ∫⁻ y, h (x, y) := by rw [lmarginal_univ, volume_pi]
  -- Restrict the jointly log-concave full marginal to the zero coordinate vector.
  intro x₀ x₁ a b ha hb hab
  have hinterp : a • (x₀, (0 : V I)) + b • (x₁, (0 : V I)) = (a • x₀ + b • x₁, 0) := by
    refine Prod.ext rfl ?_
    change a • (0 : V I) + b • 0 = 0
    rw [smul_zero, smul_zero, add_zero]
  have hrestrict := hfull (x₀, 0) (x₁, 0) a b ha hb hab
  rw [hinterp] at hrestrict
  simpa only [hzero] using hrestrict

/-- A nonnegative measurable
log-concave integrand with integrable sections has a measurable nonnegative
real marginal whose extended lift is log-concave. -/
theorem prekopa_real {h : E × V I → ℝ} (hm : Measurable h)
    (hn : ∀ w, 0 ≤ h w) (hl : LC (ENNReal.ofReal ∘ h))
    (hf : ∀ x, Integrable (fun y => h (x, y)) volume) :
    Measurable (fun x => ∫ y, h (x, y)) ∧
    (∀ x, 0 ≤ ∫ y, h (x, y)) ∧ LC (fun x => ENNReal.ofReal (∫ y, h (x, y))) := by
  -- Apply the extended theorem to the nonnegative lift of the integrand.
  let H (x : E) := ∫⁻ y, ENNReal.ofReal (h (x, y))
  have hH : Measurable H ∧ LC H := prekopa hm.ennreal_ofReal hl
  -- Each real section integral is the real value of its finite extended integral.
  have hnonneg (x : E) : 0 ≤ᵐ[volume] (fun y => h (x, y)) :=
    Filter.Eventually.of_forall fun y => hn (x, y)
  have hfinite (x : E) : H x ≠ ⊤ :=
    (lintegral_ofReal_ne_top_iff_integrable (hf x).aestronglyMeasurable (hnonneg x)).2 (hf x)
  have hreal (x : E) : (∫ y, h (x, y)) = (H x).toReal :=
    integral_eq_lintegral_of_nonneg_ae (hnonneg x) (hf x).aestronglyMeasurable
  -- The real values are measurable and nonnegative.
  have hmReal : Measurable (fun x => ∫ y, h (x, y)) := by
    rw [funext hreal]
    exact hH.1.ennreal_toReal
  have hmarginal_nonneg (x : E) : 0 ≤ ∫ y, h (x, y) :=
    (hreal x).symm ▸ ENNReal.toReal_nonneg
  refine ⟨hmReal, hmarginal_nonneg, ?_⟩
  intro x₀ x₁ a b ha hb hab
  -- Convert the extended inequality using finiteness at the interpolated point.
  have hinterpReal :
      (∫ y, h (x₀, y)) ^ a * (∫ y, h (x₁, y)) ^ b ≤ ∫ y, h (a • x₀ + b • x₁, y) := by
    have hle := ENNReal.toReal_mono (hfinite (a • x₀ + b • x₁)) (hH.2 x₀ x₁ a b ha hb hab)
    simpa only [ENNReal.toReal_mul, ← ENNReal.toReal_rpow, ← hreal] using hle
  -- Encode the real inequality as log-concavity of the nonnegative lift.
  have hinterpLift := ENNReal.ofReal_le_ofReal hinterpReal
  rw [ENNReal.ofReal_mul (Real.rpow_nonneg (hmarginal_nonneg x₀) a),
    ← ENNReal.ofReal_rpow_of_nonneg (hmarginal_nonneg x₀) ha.le,
    ← ENNReal.ofReal_rpow_of_nonneg (hmarginal_nonneg x₁) hb.le] at hinterpLift
  exact hinterpLift

end VarianceBound
