module

public import VarianceBound.Common.Basic
public import VarianceBound.Analysis.LogConcavity
import Mathlib.Analysis.Convex.Continuous

@[expose] public section

namespace VarianceBound

open MeasureTheory Measure Set
open scoped ENNReal

local notation "LC" => LogConcave₀

section Support

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
variable {ι : Type*} [Fintype ι] {p : E → ℝ≥0∞}

/-- The positivity set of a
marginal is the open convex projection of the density's open positivity set. -/
theorem marginal_pos [BorelSpace E] [FiniteDimensional ℝ E] {h : E × V ι → ℝ≥0∞}
    (hm : Measurable h) (hl : LC h) (ho : IsOpen {w | 0 < h w}) :
    {x | 0 < ∫⁻ y : V ι, h (x, y)} = Prod.fst '' {w | 0 < h w} ∧
      IsOpen {x | 0 < ∫⁻ y : V ι, h (x, y)} ∧
      Convex ℝ {x | 0 < ∫⁻ y : V ι, h (x, y)} := by
  have hprojection : {x | 0 < ∫⁻ y : V ι, h (x, y)} = Prod.fst '' {w | 0 < h w} := by
    ext x
    -- The positive section is open by continuity of the section map.
    have hsection_open : IsOpen {y : V ι | 0 < h (x, y)} :=
      ho.preimage (Continuous.prodMk_right x)
    have hsection_meas : Measurable (fun y : V ι => h (x, y)) :=
      hm.comp measurable_prodMk_left
    -- A positive integral is equivalent to positive section volume and hence nonemptiness.
    have hsection_pos : (0 < ∫⁻ y : V ι, h (x, y)) ↔
        {y : V ι | 0 < h (x, y)}.Nonempty := by
      rw [lintegral_pos_iff_support hsection_meas]
      simpa only [Function.support, pos_iff_ne_zero] using
        hsection_open.measure_pos_iff (volume : Measure (V ι))
    change (0 < ∫⁻ y : V ι, h (x, y)) ↔ x ∈ Prod.fst '' {w | 0 < h w}
    rw [hsection_pos]
    constructor
    · rintro ⟨y, hy⟩
      exact ⟨(x, y), hy, rfl⟩
    · rintro ⟨⟨_, y⟩, hy, rfl⟩
      exact ⟨y, hy⟩
  -- The coordinate projection is both open and linear.
  have hopen := isOpenMap_fst _ ho
  have hconvex := (lc_levels hl 0).linear_image (LinearMap.fst ℝ E (V ι))
  exact ⟨hprojection, hprojection.symm ▸ hopen, hprojection.symm ▸ hconvex⟩

/-- A finite log-concave density is continuous on its
open positivity set, and all its strict superlevel sets are open. -/
theorem lc_continuous [BorelSpace E] [FiniteDimensional ℝ E] (_hm : Measurable p) (hl : LC p)
    (hf : ∀ x, p x < ⊤) (ho : IsOpen {x | 0 < p x}) :
    ContinuousOn (fun x => (p x).toReal) {x | 0 < p x} ∧
      ∀ c : ℝ≥0∞, IsOpen {x | c < p x} := by
  -- Finiteness identifies the extended density with its nonnegative real values.
  let f : E → ℝ := fun x => (p x).toReal
  have hrepr : ENNReal.ofReal ∘ f = p :=
    funext fun x => ENNReal.ofReal_toReal (hf x).ne
  have hsupport : {x | 0 < f x} = {x | 0 < p x} := by
    ext x
    change 0 < f x ↔ 0 < p x
    rw [← ENNReal.ofReal_pos, show ENNReal.ofReal (f x) = p x from congrFun hrepr x]
  have hlf : LC (ENNReal.ofReal ∘ f) := hrepr.symm ▸ hl
  -- Lemma 4 makes the log concave on the open positive support.
  have hlog : ConcaveOn ℝ {x | 0 < p x} (Real.log ∘ f) := by
    rw [← hsupport]
    exact ((lc_log (fun _ => ENNReal.toReal_nonneg)).mp hlf).2
  have hlog_cont := hlog.continuousOn ho
  -- Exponentiation recovers the density throughout that support.
  have hexp_cont := Real.continuous_exp.comp_continuousOn hlog_cont
  have hf_cont : ContinuousOn f {x | 0 < p x} := by
    refine hexp_cont.congr fun x hx => ?_
    have hx_pos : x ∈ {x | 0 < f x} := hsupport.symm ▸ hx
    exact (Real.exp_log hx_pos).symm
  refine ⟨hf_cont, fun c => ?_⟩
  -- A strict superlevel lies in the support and is relatively open there.
  by_cases hc : c = ⊤
  · simp [hc]
  · have hlevel : {x | c < p x} = {x | 0 < p x} ∩ f ⁻¹' Ioi c.toReal := by
      ext x
      change c < p x ↔ 0 < p x ∧ c.toReal < (p x).toReal
      rw [ENNReal.toReal_lt_toReal hc (hf x).ne]
      exact ⟨fun hx => ⟨zero_le.trans_lt hx, hx⟩, And.right⟩
    rw [hlevel]
    exact hf_cont.isOpen_inter_preimage ho isOpen_Ioi

end Support

section Peak

variable {ι : Type*} {p : ℝ × V ι → ℝ≥0∞}

/-- A strict cut of the essential
peak is equivalent to positivity of the corresponding section volume. -/
private theorem lt_peak_iff (y : V ι) (c : ℝ≥0∞) :
    c < Peak p y ↔ 0 < volume {s : ℝ | c < p (s, y)} := by
  -- The peak is the least almost-everywhere bound of the section.
  have hae : Peak p y ≤ c ↔ ∀ᵐ s ∂(volume : Measure ℝ), p (s, y) ≤ c := by
    constructor
    · intro h
      exact (ENNReal.ae_le_essSup (fun s : ℝ => p (s, y))).mono
        (fun _ hs => hs.trans h)
    · exact essSup_le_of_ae_le c
  -- Such an upper bound is equivalent to a null strict superlevel section.
  have hzero : Peak p y ≤ c ↔ volume {s : ℝ | c < p (s, y)} = 0 := by
    rw [hae, ae_iff]
    simp only [not_le]
  simpa only [not_le, pos_iff_ne_zero] using not_congr hzero

/-- A jointly measurable density has a measurable
fiber essential peak, using measurability of section volumes
(`measurable_measure_prodMk_right`). -/
theorem measurable_peak [Fintype ι] (hp : Measurable p) : Measurable (Peak p) := by
  apply measurable_of_Ioi
  intro c
  -- The strict superlevel set is measurable, so its section volumes are measurable.
  have hlevel : MeasurableSet {z : ℝ × V ι | c < p z} :=
    measurableSet_lt measurable_const hp
  have hvolume : Measurable (fun y : V ι => volume {s : ℝ | c < p (s, y)}) :=
    measurable_measure_prodMk_right hlevel
  -- The upper-ray preimage of the peak is the positivity set of these volumes.
  have hpreimage : Peak p ⁻¹' Ioi c = {y | 0 < volume {s : ℝ | c < p (s, y)}} :=
    Set.ext fun y => lt_peak_iff y c
  rw [hpreimage]
  exact measurableSet_lt measurable_const hvolume

/-- With open strict fiber levels, each essential
peak equals the pointwise supremum. -/
theorem peak_eq_iSup [Fintype ι] (ho : ∀ y c, IsOpen {s | c < p (s, y)}) :
    ∀ y, Peak p y = ⨆ s, p (s, y) := by
  intro y
  apply le_antisymm
  · -- The pointwise supremum is an almost-everywhere upper bound.
    exact essSup_le_iSup
  · -- Each cut below the supremum has a nonempty open strict superlevel section.
    apply le_of_forall_lt
    intro c hc
    have hnonempty : {s : ℝ | c < p (s, y)}.Nonempty := lt_iSup_iff.mp hc
    have hvolume := (ho y c).measure_pos volume hnonempty
    exact (lt_peak_iff y c).mpr hvolume

end Peak

end VarianceBound
