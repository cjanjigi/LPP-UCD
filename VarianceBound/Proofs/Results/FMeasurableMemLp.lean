module

public import VarianceBound.Fluctuation.Frozen.Setting.Vertex
public import VarianceBound.Fluctuation.Frozen.Setting.LogConcaveDensity
public import VarianceBound.Fluctuation.Frozen.Setting.IIDWeights
public import VarianceBound.Fluctuation.Frozen.Setting.Reward
public import VarianceBound.Fluctuation.Frozen.Setting.F
public import VarianceBound.Fluctuation.Frozen.Setting.Path
public import VarianceBound.Fluctuation.Frozen.Setting.PathEndpoint
public import VarianceBound.Fluctuation.Frozen.Setting.PathWeight
public import VarianceBound.Proofs.Setting.PathFinite
public import VarianceBound.Proofs.Setting.FIsGreatest
public import VarianceBound.Proofs.Results.DensityGeometry

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal Topology

namespace VarianceBound.Fluctuation

private theorem logConcave_right_tail {f : ℝ → ℝ} (hf : LogConcaveDensity f) :
    ∃ y k A : ℝ, 0 < y ∧ k < 0 ∧ ∀ x, y < x → f x ≤ Real.exp (A + k * x) := by
  obtain ⟨a, _, _, ha, _⟩ := logConcave_positive_pair hf
  let l := max a 0 + 1
  let r := l + 4 / f a
  -- A long interval to the right has some point below half the anchor density.
  have hcut : ∃ y ∈ Icc l r, f y ≤ f a / 2 := by
    by_contra! h
    have hinterval := interval_density_lower hf
      (show l ≤ r from le_add_of_nonneg_right (by positivity))
      (fun x hx => (h x hx).le)
    have hlength : (r - l) * (f a / 2) = 2 := by
      dsimp [r]
      field_simp
      ring
    rw [hlength] at hinterval
    norm_num at hinterval
  obtain ⟨y, hy, hyf⟩ := hcut
  have hay : a < y := (le_max_left a 0).trans_lt ((lt_add_one (max a 0)).trans_le hy.1)
  have hypos : 0 < y := by dsimp [l] at hy; linarith [le_max_right a 0, hy.1]
  let k := (Real.log (f a / 2) - Real.log (f a)) / (y - a)
  have hk : k < 0 := div_neg_of_neg_of_pos
    (sub_neg.mpr (Real.log_lt_log (by positivity) (by linarith))) (sub_pos.mpr hay)
  refine ⟨y, k, Real.log (f a) - k * a, hypos, hk, fun x hx => ?_⟩
  rcases eq_or_lt_of_le (hf.2.1 x) with hzero | hfx
  · rw [← hzero]
    exact (Real.exp_pos _).le
  -- The log-concavity inequality at y controls the slope from a to x.
  have hax := hay.trans hx
  let t := (y - a) / (x - a)
  have ht : 0 < t := div_pos (sub_pos.mpr hay) (sub_pos.mpr hax)
  have ht' : t < 1 := (div_lt_one (sub_pos.mpr hax)).mpr (by linarith)
  have hcombine : t * x + (1 - t) * a = y := by
    dsimp [t]
    field_simp
    ring
  have hgeometric := hf.2.2.2.2 x a t ht ht'
  rw [hcombine] at hgeometric
  have hlogs := Real.log_le_log (mul_pos (Real.rpow_pos_of_pos hfx _) (Real.rpow_pos_of_pos ha _))
    (hgeometric.trans hyf)
  rw [Real.log_mul (Real.rpow_pos_of_pos hfx _).ne' (Real.rpow_pos_of_pos ha _).ne',
    Real.log_rpow hfx, Real.log_rpow ha] at hlogs
  have hslope : Real.log (f x) - Real.log (f a) ≤ k * (x - a) := by
    have htbound : t * (Real.log (f x) - Real.log (f a)) ≤
        Real.log (f a / 2) - Real.log (f a) := by linarith
    have heq : t * (k * (x - a)) = Real.log (f a / 2) - Real.log (f a) := by
      dsimp [t, k]
      field_simp
    exact (mul_le_mul_iff_right₀ ht).mp (heq ▸ htbound)
  apply (Real.log_le_iff_le_exp hfx).mp
  linarith

private theorem logConcave_square_right {f : ℝ → ℝ} (hf : LogConcaveDensity f) :
    IntegrableOn (fun x => x ^ 2 * f x) (Ioi 0) := by
  obtain ⟨y, k, A, hy, hk, htail⟩ := logConcave_right_tail hf
  obtain ⟨B, _, hbounded⟩ := logConcave_bounded hf
  have hmeas : Measurable (fun x => x ^ 2 * f x) := (measurable_id.pow_const 2).mul hf.1
  -- The compact interval is bounded, and the exponential tail integrates against x².
  have hcentral : IntegrableOn (fun x => x ^ 2 * f x) (Icc 0 y) := by
    refine (integrableOn_const (C := y ^ 2 * B)).mono' hmeas.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg x) (hf.2.1 x))]
    exact mul_le_mul (pow_le_pow_left₀ hx.1 hx.2 _) (hbounded x) (hf.2.1 x)
      (sq_nonneg y)
  have hexp : IntegrableOn (fun x : ℝ => Real.exp A * (x ^ 2 * Real.exp (k * x))) (Ioi 0) := by
    have h := integrableOn_rpow_mul_exp_neg_mul_rpow
      (s := 2) (p := 1) (b := -k) (by norm_num) one_pos (neg_pos.mpr hk)
    simpa [IntegrableOn, Real.rpow_natCast] using h.const_mul (Real.exp A)
  have hright : IntegrableOn (fun x => x ^ 2 * f x) (Ioi y) := by
    refine (hexp.mono_set (Ioi_subset_Ioi hy.le)).mono' hmeas.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg x) (hf.2.1 x))]
    calc
      x ^ 2 * f x ≤ x ^ 2 * Real.exp (A + k * x) :=
        mul_le_mul_of_nonneg_left (htail x hx) (sq_nonneg x)
      _ = _ := by rw [Real.exp_add]; ring
  exact (hcentral.union hright).mono_set (fun x hx =>
    if hxy : x ≤ y then Or.inl ⟨hx.le, hxy⟩ else Or.inr (lt_of_not_ge hxy))

private theorem density_memLp_two {f : ℝ → ℝ} (hf : LogConcaveDensity f) :
    MemLp (id : ℝ → ℝ) 2 (volume.withDensity (ENNReal.ofReal ∘ f)) := by
  -- Reflection transfers the right-tail integrability to the left tail.
  have hneg := Measure.measurePreserving_neg (volume : Measure ℝ)
  have hreflect : LogConcaveDensity (fun x => f (-x)) := by
    refine ⟨hf.1.comp measurable_neg, fun x => hf.2.1 (-x),
      hneg.integrable_comp_of_integrable hf.2.2.1, ?_, ?_⟩
    · exact (hneg.integral_comp (MeasurableEquiv.neg ℝ).measurableEmbedding f).trans hf.2.2.2.1
    · intro x y t ht ht'
      convert hf.2.2.2.2 (-x) (-y) t ht ht' using 2
      ring
  have hleft : IntegrableOn (fun x => x ^ 2 * f x) (Iio 0) := by
    have h := (hneg.integrableOn_comp_preimage (f := fun x => x ^ 2 * f x)
      (s := Iio (0 : ℝ)) (MeasurableEquiv.neg ℝ).measurableEmbedding).mp
    apply h
    simpa [Function.comp_def] using logConcave_square_right hreflect
  have hfull : Integrable (fun x => x ^ 2 * f x) := by
    rw [← integrableOn_univ, ← Iic_union_Ici_of_le (a := (0 : ℝ)) le_rfl, integrableOn_union,
      integrableOn_Iic_iff_integrableOn_Iio, integrableOn_Ici_iff_integrableOn_Ioi]
    exact ⟨hleft, logConcave_square_right hf⟩
  -- Changing measure multiplies the second-moment integrand by f.
  apply (memLp_two_iff_integrable_sq measurable_id.aestronglyMeasurable).mpr
  apply (integrable_withDensity_iff_integrable_smul' (f := ENNReal.ofReal ∘ f)
    hf.1.ennreal_ofReal (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)).mpr
  simpa [Function.comp_apply, ENNReal.toReal_ofReal (hf.2.1 _), mul_comm] using hfull

/-- For the common law in `thm:lc`, the passage time F of `F-reward` is measurable
and square-integrable, as required to use ordinary variance in `cor:lcvar`. -/
theorem F_measurable_memLp_provider {Ω : Type*} [_mΩ : MeasurableSpace Ω] {d n : ℕ} {P : Measure Ω}
    [_hP : IsProbabilityMeasure P] {f : (_x : ℝ) → ℝ} {hf : LogConcaveDensity f} {ω : (_x : Vertex d) → (_a : Ω) → ℝ}
    (hω : IIDWeights P f hf ω) (b : Reward d n) (hb : ∃ z, b z ≠ ⊥) :
    Measurable (F ω b hb) ∧ MemLp (F ω b hb) 2 P := by
  -- The common law transfers its second moment to each weight.
  have hweight (x : Vertex d) : MemLp (ω x) 2 P := by
    have hmap := density_memLp_two hf
    rw [← (hω.2 x).map_eq] at hmap
    exact hmap.comp_of_map (hω.2 x).measurable.aemeasurable
  let Admitted := {π : Path (0 : Vertex d) n // b π.endpoint ≠ ⊥}
  let : Finite (Path (0 : Vertex d) n) := Path.finite_provider
  let : Fintype Admitted := Fintype.ofFinite _
  -- The all-path formula with zero weights witnesses a finite-reward path.
  let : Nonempty Admitted := by
    obtain ⟨π, hπ⟩ := (F_isGreatest_provider (Ω := Unit) (fun _ _ => 0) b hb ()).1
    refine ⟨⟨π, fun h => ?_⟩⟩
    change (pathWeight (fun _ (_ : Unit) => 0) π () : WithBot ℝ) + b π.endpoint = _ at hπ
    rw [h, WithBot.add_bot] at hπ
    exact WithBot.coe_ne_bot hπ.symm
  let score (π : Admitted) (a : Ω) :=
    pathWeight ω π.val a + (b π.val.endpoint).unbot π.property
  have hF : F ω b hb = Finset.univ.sup' Finset.univ_nonempty score := by
    funext a
    rw [Finset.sup'_apply, Finset.sup'_univ_eq_ciSup]
    rfl
  rw [hF]
  -- Finite maxima preserve measurability and square integrability of the real scores.
  constructor
  · apply Finset.measurable_sup'
    intro π _
    exact (Finset.measurable_sum _ fun j _ => (hω.2 (π.val.vertex j.castSucc)).measurable).add_const _
  · apply Finset.sup'_induction (p := fun X : Ω → ℝ => MemLp X 2 P) _ _ (fun _ h _ h' => h.sup h')
    intro π _
    exact (memLp_finsetSum (Finset.univ : Finset (Fin n))
      fun j _ => hweight (π.val.vertex j.castSucc)).add (memLp_const _)

end VarianceBound.Fluctuation
