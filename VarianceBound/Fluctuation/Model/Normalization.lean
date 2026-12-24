module

public import VarianceBound.Common.Final
public import VarianceBound.Fluctuation.Frozen.Results.DensityBound
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import VarianceBound.Analysis.DensityEnvelope
import VarianceBound.Proofs.Results.HasDensityBoundIffExists
import VarianceBound.Proofs.Setting.FIsGreatest

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

namespace VarianceBound.Fluctuation

universe u

/-- The change of variables in `sec:lc` sends the density of a real variable
through positive multiplication with the reciprocal Jacobian. -/
private theorem map_mul_density {g : ℝ → ℝ} (hg : Measurable g) {s : ℝ} (hs : 0 < s) :
    (μf g).map (s * ·) = μf (fun x => s⁻¹ * g (s⁻¹ * x)) := by
  let p : ℝ → ℝ≥0∞ := fun x => ENNReal.ofReal (g (s⁻¹ * x))
  have hp : Measurable p := hg.ennreal_ofReal.comp (measurable_const_mul s⁻¹)
  -- Substitute the inverse multiplication on each measurable test set.
  calc
    (μf g).map (s * ·) = ((volume : Measure ℝ).map (s * ·)).withDensity p := by
      ext t ht
      rw [Measure.map_apply (measurable_const_mul s) ht, μf,
        withDensity_apply _ ((measurable_const_mul s) ht), withDensity_apply _ ht,
        setLIntegral_map ht hp (measurable_const_mul s)]
      simp only [p, Function.comp_apply, ← mul_assoc, inv_mul_cancel₀ hs.ne', one_mul]
    _ = μf (fun x => s⁻¹ * g (s⁻¹ * x)) := by
      -- The image of Lebesgue measure supplies the reciprocal Jacobian.
      rw [Real.map_volume_mul_left hs.ne', abs_of_pos (inv_pos.mpr hs),
        withDensity_smul_measure, ← withDensity_smul _ hp, μf]
      congr 1
      funext x
      exact (ENNReal.ofReal_mul (inv_pos.mpr hs).le).symm

/-- The density rescaling in `sec:lc` multiplies the essential supremum by
the reciprocal scale, since a positive dilation preserves Lebesgue null sets. -/
private theorem densityNorm_mul {g : ℝ → ℝ} (hg : Measurable g) {s : ℝ} (hs : 0 < s) :
    densityNorm (ENNReal.ofReal ∘ fun x => s⁻¹ * g (s⁻¹ * x)) =
      ENNReal.ofReal s⁻¹ * densityNorm (ENNReal.ofReal ∘ g) := by
  have hcomp :
      essSup (fun x : ℝ => ENNReal.ofReal (g (s⁻¹ * x))) volume =
        essSup (ENNReal.ofReal ∘ g) volume := by
    change essSup ((fun x : ℝ => ENNReal.ofReal (g x)) ∘ (s⁻¹ * ·)) volume = _
    rw [← essSup_map_measure_of_measurable hg.ennreal_ofReal
      (measurable_const_mul s⁻¹).aemeasurable, Real.map_volume_mul_left (inv_ne_zero hs.ne'),
      inv_inv, abs_of_pos hs, essSup_ennreal_smul_measure (ENNReal.ofReal_pos.mpr hs).ne']
    rfl
  change essSup (fun x : ℝ => ENNReal.ofReal (s⁻¹ * g (s⁻¹ * x))) volume = _
  simp_rw [ENNReal.ofReal_mul (inv_pos.mpr hs).le, ENNReal.essSup_const_mul, hcomp, densityNorm]

/-- Positive dilation preserves the log-concave probability density and
open positivity set used in `sec:lc`. -/
private theorem openDensity_mul {g : ℝ → ℝ} (hg : OpenDensity g) {s : ℝ} (hs : 0 < s) :
    OpenDensity (fun x => s⁻¹ * g (s⁻¹ * x)) := by
  have hi := inv_pos.mpr hs
  have hmeas := hg.1.1.comp (measurable_const_mul s⁻¹)
  have hint := hg.1.2.2.1.comp_mul_left' hi.ne'
  refine ⟨⟨hmeas.const_mul _, fun x => mul_nonneg hi.le (hg.1.2.1 _),
    hint.const_mul _, ?_, ?_⟩, ?_⟩
  · -- The reciprocal factor cancels the change in Lebesgue measure.
    rw [integral_const_mul, Measure.integral_comp_inv_mul_left, hg.1.2.2.2.1,
      abs_of_pos hs, smul_eq_mul, mul_one, inv_mul_cancel₀ hs.ne']
  · -- The geometric mean has total degree one.
    intro x y θ hθ₀ hθ₁
    dsimp only
    have hpow : (s⁻¹) ^ θ * (s⁻¹) ^ (1 - θ) = s⁻¹ := by
      rw [← Real.rpow_add hi, add_sub_cancel, Real.rpow_one]
    have harg : s⁻¹ * (θ * x + (1 - θ) * y) =
        θ * (s⁻¹ * x) + (1 - θ) * (s⁻¹ * y) := by ring
    rw [Real.mul_rpow hi.le (hg.1.2.1 _), Real.mul_rpow hi.le (hg.1.2.1 _),
      mul_mul_mul_comm, hpow, harg]
    exact mul_le_mul_of_nonneg_left (hg.1.2.2.2.2 _ _ _ hθ₀ hθ₁) hi.le
  · -- Positivity is the preimage of the original open support.
    have hopen := hg.2.preimage (continuous_const.mul continuous_id :
      Continuous (fun x : ℝ => s⁻¹ * x))
    convert hopen using 1
    ext x
    exact mul_pos_iff_of_pos_left hi

/-- Scaling the weights and rewards in `F-reward` by the same positive
number scales the finite maximum by that number, as used in `sec:lc`. -/
private theorem F_mul {Ω : Type*} {d n : ℕ} (ω : Vertex d → Ω → ℝ)
    (b : Reward d n) (hb : ∃ z, b z ≠ ⊥) {s : ℝ} (hs : 0 < s) :
    ∃ hb' : ∃ z, WithBot.map (s * ·) (b z) ≠ ⊥,
      F (fun x a => s * ω x a) (fun z => WithBot.map (s * ·) (b z)) hb' =
        (s * ·) ∘ F ω b hb := by
  -- A finite reward stays finite under multiplication.
  have hb' : ∃ z, WithBot.map (s * ·) (b z) ≠ ⊥ := by
    obtain ⟨z, hz⟩ := hb
    exact ⟨z, fun hz' => hz (WithBot.map_eq_bot_iff.mp hz')⟩
  refine ⟨hb', ?_⟩
  funext a
  -- Every path score scales, with bottom scores preserved.
  have hscore (π : Path (0 : Vertex d) n) :
      WithBot.map (s * ·) ((pathWeight ω π a : WithBot ℝ) + b π.endpoint) =
        (pathWeight (fun x a => s * ω x a) π a : WithBot ℝ) +
          WithBot.map (s * ·) (b π.endpoint) := by
    have hweight : pathWeight (fun x a => s * ω x a) π a = s * pathWeight ω π a := by
      simp only [pathWeight, Finset.mul_sum]
    rw [hweight]
    by_cases hr : b π.endpoint = ⊥
    · simp only [hr, WithBot.add_bot, WithBot.map_bot]
    · rw [← WithBot.coe_unbot _ hr, ← WithBot.coe_add, WithBot.map_coe, WithBot.map_coe,
        ← WithBot.coe_add, mul_add]
  have hmono : Monotone (WithBot.map (s * ·)) := fun _ _ h =>
    (WithBot.map_le_map_iff (s * ·) (fun {_ _} => mul_le_mul_iff_right₀ hs)).mpr h
  -- The scaled version of an attaining score still dominates every path.
  have hmax := F_isGreatest_provider ω b hb a
  have hscaled := F_isGreatest_provider (fun x a => s * ω x a)
    (fun z => WithBot.map (s * ·) (b z)) hb' a
  have hscaled' :
      IsGreatest (Set.range fun π : Path (0 : Vertex d) n =>
        (pathWeight (fun x a => s * ω x a) π a : WithBot ℝ) +
          WithBot.map (s * ·) (b π.endpoint)) (↑(s * F ω b hb a)) := by
    constructor
    · obtain ⟨π, hπ⟩ := hmax.1
      exact ⟨π, (hscore π).symm.trans (congrArg (WithBot.map (s * ·)) hπ)⟩
    · rintro _ ⟨π, rfl⟩
      dsimp only
      rw [← hscore π]
      exact hmono (hmax.2 (Set.mem_range_self π))
  exact WithBot.coe_eq_coe.mp (le_antisymm (hscaled'.2 hscaled.1) (hscaled.2 hscaled'.1))

/-- Undo the normalization in `sec:lc` to obtain `target`, keeping the same
exponent parameter and dimension-dependent constant. -/
theorem denormalize (c : ℝ) (d : ℕ) (hd : 2 ≤ d) (C : ℝ≥0)
    (h : NormalizedBound.{u} c d hd C) : DensityBound.{u} c d hd C := by
  intro Ω _ P _ f ω hf hω n hn b hb
  -- Choose the open representative and the positive finite scale M.
  let M := densityNorm (ENNReal.ofReal ∘ f)
  obtain ⟨hMpos, hMfinite, g, hg, hglaw, hgM⟩ := density_support hf
  change densityNorm (ENNReal.ofReal ∘ g) = M at hgM
  let a := M.toReal
  have ha : 0 < a := ENNReal.toReal_pos hMpos.ne' hMfinite.ne
  have haM : ENNReal.ofReal a = M := ENNReal.ofReal_toReal hMfinite.ne
  -- The dilated weight density has essential supremum one.
  let g' : ℝ → ℝ := fun x => a⁻¹ * g (a⁻¹ * x)
  have hg' : Normalized g' := by
    refine ⟨openDensity_mul hg ha, ?_⟩
    rw [densityNorm_mul hg.1.1 ha, hgM, ← haM, ← ENNReal.ofReal_mul (inv_pos.mpr ha).le,
      inv_mul_cancel₀ ha.ne', ENNReal.ofReal_one]
  -- Each scaled site has this new law and the sites stay independent.
  let ω' : Vertex d → Ω → ℝ := fun x y => a * ω x y
  have hsite : MeasurePreserving (a * ·) (μf f) (μf g') := by
    rw [← hglaw]
    exact ⟨measurable_const_mul a, map_mul_density hg.1.1 ha⟩
  have hω' : IIDWeights P g' hg'.1.1 ω' :=
    ⟨hω.1.comp (fun _ => (a * ·)) (fun _ => hsite.measurable),
      fun x => hsite.comp (hω.2 x)⟩
  -- Scale the finite rewards with the weights and pass to the scaled maximum.
  let b' : Reward d n := fun z => WithBot.map (a * ·) (b z)
  obtain ⟨hb', hF⟩ := F_mul ω b hb ha
  change F ω' b' hb' = (a * ·) ∘ F ω b hb at hF
  -- Apply the normalized estimate with the original c, d, C and n.
  let cap : ℝ≥0∞ := (C : ℝ≥0∞) * ENNReal.ofReal ((n : ℝ) ^ (-decayExponent c d hd))
  have hnormalized : HasDensityBound P (F ω' b' hb') cap :=
    h Ω P g' ω' hg' hω' n hn b' hb'
  obtain ⟨hF', q, hq, hqnonneg, hqlaw, hqcap⟩ :=
    (hasDensityBound_iff_exists_provider P _ cap).mp hnormalized
  -- Undo the dilation on the passage time and on its density.
  have hback : (a⁻¹ * ·) ∘ F ω' b' hb' = F ω b hb := by
    rw [hF]
    funext y
    simp only [Function.comp_apply, ← mul_assoc, inv_mul_cancel₀ ha.ne', one_mul]
  have hq'law : Measure.map (F ω b hb) P = μf (fun x => a * q (a * x)) := by
    rw [← hback, ← Measure.map_map (measurable_const_mul a⁻¹) hF', hqlaw]
    change Measure.map (a⁻¹ * ·) (μf q) = _
    simpa only [inv_inv] using map_mul_density hq (inv_pos.mpr ha)
  have hq'norm :
      densityNorm (ENNReal.ofReal ∘ fun x => a * q (a * x)) =
        M * densityNorm (ENNReal.ofReal ∘ q) := by
    simpa only [inv_inv, haM] using densityNorm_mul hq (inv_pos.mpr ha)
  refine (hasDensityBound_iff_exists_provider P _ _).mpr
    ⟨hback ▸ (measurable_const_mul a⁻¹).comp hF', fun x => a * q (a * x),
      (hq.comp (measurable_const_mul a)).const_mul a,
      fun x => mul_nonneg ha.le (hqnonneg _), hq'law, ?_⟩
  calc
    _ = M * densityNorm (ENNReal.ofReal ∘ q) := hq'norm
    _ ≤ M * cap := by gcongr
    _ = _ := by
      change M * cap = (C : ℝ≥0∞) * M * ENNReal.ofReal ((n : ℝ) ^ (-decayExponent c d hd))
      dsimp only [cap]
      ac_rfl

end VarianceBound.Fluctuation
