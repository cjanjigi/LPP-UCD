module

public import VarianceBound.Core.LocalKernel
public import VarianceBound.Core.SegmentTailAux
public import Mathlib.Analysis.Convex.Deriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
public import Mathlib.Topology.Instances.EReal.Lemmas

@[expose] public section

open MeasureTheory Set Filter
open scoped BigOperators ENNReal Topology

namespace VarianceBound.Fluctuation

noncomputable section

variable {d n : ℕ} {b : Reward d n} {hn : 1 ≤ n} {π : Rep b hn} {f : ℝ → ℝ}

private theorem continuous_assemble_fixed (D : LocalBlock π) (e : Ext D) :
    Continuous (assemble e) := by
  classical
  apply continuous_pi
  intro x
  by_cases h : ∃ i : Fin D.length, π.val.scoredSite (D.toBlock.index i) = x
  · simpa only [assemble, dite_eq_left h] using continuous_apply (Classical.choose h)
  · simp only [assemble, dite_eq_right h]
    exact continuous_const

/-- The strict local conditions in `sec:lift` give an open feasible set.
This is the fixed-exterior version of `LocalKernel.lean`'s private `isOpen_local`. -/
theorem isOpen_feasible (hf : OpenDensity f) (D : LocalBlock π) (e : Ext D) :
    IsOpen (Feasible f D e) := by
  have hgap (g : Exc π) : Continuous (fun w => gap g (assemble e w)) := by
    simp_rw [excursion_gap_sum g (assemble e _)]
    exact continuous_const.add (continuous_finsetSum _ fun i _ =>
      ((continuous_apply (π.val.scoredSite i)).comp (continuous_assemble_fixed D e)).sub
        ((continuous_apply (g.val.val.scoredSite i)).comp (continuous_assemble_fixed D e)))
  have heq : Feasible f D e =
      (⋂ i : Fin D.length, (fun w : V (Fin D.length) => w i) ⁻¹' {x | 0 < f x}) ∩
      ⋂ g : ↥D.localExcursions, (fun w => gap g.val (assemble e w)) ⁻¹' Ioi 0 := by
    ext w
    simp [Feasible]
  rw [heq]
  exact (isOpen_iInter_of_finite fun i => hf.2.preimage (continuous_apply i)).inter
    (isOpen_iInter_of_finite fun g => isOpen_Ioi.preimage (hgap g.val))

/-- In `sec:lift`, the feasible sums form an open set since each strict feasible
vector allows a small common shift of its coordinates. -/
theorem isOpen_positive_local_sum (hf : Normalized f) (D : LocalBlock π) (e : Ext D) :
    letI : Fact (LogConcaveDensity f) := ⟨hf.1.1⟩
    IsOpen {s | 0 < k f D e s} := by
  let : Fact (LogConcaveDensity f) := ⟨hf.1.1⟩
  rw [isOpen_iff_mem_nhds]
  intro s hs
  obtain ⟨w, hw, hsum⟩ := ((local_kernel D hf).2 e).2.2.1 s |>.mp hs
  have hm : (D.length : ℝ) ≠ 0 := by
    have := D.two
    exact_mod_cast (show D.length ≠ 0 by omega)
  let move (t : ℝ) (i : Fin D.length) := w i + (t - s) / D.length
  have hmove : Continuous move := continuous_pi fun i =>
    continuous_const.add ((continuous_id.sub continuous_const).div_const _)
  have hat : move s = w := by funext i; simp [move]
  have hnear := (isOpen_feasible hf.1 D e).mem_nhds hw
  filter_upwards [hmove.continuousAt (hat.symm ▸ hnear)] with t ht
  apply ((local_kernel D hf).2 e).2.2.1 t |>.mpr
  refine ⟨move t, ht, ?_⟩
  simp only [move, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, hsum]
  field_simp
  ring

/-- In `eq:pressure`, Prékopa's kernel law makes the logarithm concave on the
positive sum interval. -/
theorem concave_log_local_sum (hf : Normalized f) (D : LocalBlock π) (e : Ext D) :
    letI : Fact (LogConcaveDensity f) := ⟨hf.1.1⟩
    ConcaveOn ℝ {s | 0 < k f D e s} (Real.log ∘ k f D e) := by
  let : Fact (LogConcaveDensity f) := ⟨hf.1.1⟩
  obtain ⟨hlc, hb, _⟩ := (local_kernel D hf).2 e
  exact ((lc_log (fun s => (hb s).1)).mp hlc).2

private theorem feasible_of_raise (D : LocalBlock π) (e : Ext D)
    {w v : V (Fin D.length)} (hw : w ∈ Feasible f D e)
    (hv : ∀ i, 0 < f (v i)) (hle : w ≤ v) : v ∈ Feasible f D e := by
  classical
  refine ⟨hv, fun g hg => (hw.2 g hg).trans_le ?_⟩
  -- Only the representative's scored sites on the disagreement interval can increase.
  have hcomp (j : Fin n) (hj : j ∈ I g) :
      ¬ ∃ i, π.val.scoredSite (D.toBlock.index i) = g.val.val.scoredSite j := by
    rintro ⟨i, hi⟩
    have hidx : D.toBlock.index i = j := Fin.ext (by
      rw [← scoredSite_level π.val, hi, scoredSite_level])
    exact (mem_excursion_levels g j).mp hj (hidx ▸ hi)
  have horig (j : Fin n) :
      assemble e w (π.val.scoredSite j) ≤ assemble e v (π.val.scoredSite j) := by
    by_cases h : ∃ i, π.val.scoredSite (D.toBlock.index i) = π.val.scoredSite j
    · simpa only [assemble, dite_eq_left h] using hle (Classical.choose h)
    · simp only [assemble, dite_eq_right h, le_refl]
  rw [excursion_gap_sum g (assemble e w), excursion_gap_sum g (assemble e v)]
  apply add_le_add_right
  apply Finset.sum_le_sum
  intro j hj
  simpa only [assemble, dite_eq_right (hcomp j hj)] using
    sub_le_sub_right (horig j) _

private theorem lt_upperSupport (hf : OpenDensity f) {x : ℝ} (hx : 0 < f x) :
    (x : EReal) < upperSupport f := by
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hf.2 x hx
  have hy : 0 < f (x + r / 2) := hball (by
    rw [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left, abs_of_pos (half_pos hr)]
    linarith)
  exact lt_sSup_iff.mpr ⟨_, ⟨_, hy, rfl⟩, EReal.coe_lt_coe_iff.mpr (by linarith)⟩

private theorem raised_constant_sum (hf : Normalized f) (D : LocalBlock π) (e : Ext D) :
    letI : Fact (LogConcaveDensity f) := ⟨hf.1.1⟩
    Nonempty (Sums f D e) → ∀ {q : ℝ}, (q : EReal) < upperSupport f →
      ∃ x : ℝ, q < x ∧ 0 < k f D e ((D.length : ℝ) * x) := by
  let : Fact (LogConcaveDensity f) := ⟨hf.1.1⟩
  rintro ⟨s⟩ q hq
  obtain ⟨w, hw, _⟩ := ((local_kernel D hf).2 e).2.2.1 s.val |>.mp s.property
  -- Raise every weight above the largest original coordinate and the chosen cutoff.
  have hlen : Nonempty (Fin D.length) := ⟨⟨0, by have := D.two; omega⟩⟩
  let M := Finset.univ.sup' Finset.univ_nonempty w
  have hM : (M : EReal) < upperSupport f := by
    obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty w
    change (↑(Finset.univ.sup' Finset.univ_nonempty w) : EReal) < _
    rw [hi]
    exact lt_upperSupport hf.1 (hw.1 i)
  have hmax : ((max q M : ℝ) : EReal) < upperSupport f := by
    rcases le_total q M with h | h
    · rwa [max_eq_right h]
    · rwa [max_eq_left h]
  obtain ⟨_, ⟨x, hx, rfl⟩, hlt⟩ := lt_sSup_iff.mp hmax
  have hlt' := EReal.coe_lt_coe_iff.mp hlt
  refine ⟨x, (le_max_left _ _).trans_lt hlt', ?_⟩
  apply ((local_kernel D hf).2 e).2.2.1 _ |>.mpr
  refine ⟨fun _ => x, feasible_of_raise D e hw (fun _ => hx) (fun i => ?_), by simp⟩
  exact ((Finset.le_sup' w (Finset.mem_univ i)).trans (le_max_right q M)).trans hlt'.le

private theorem local_sum_mass (hf : Normalized f) (D : LocalBlock π) (e : Ext D) :
    letI : Fact (LogConcaveDensity f) := ⟨hf.1.1⟩
    (∫⁻ s, ENNReal.ofReal (k f D e s)) ≤ 1 := by
  let : Fact (LogConcaveDensity f) := ⟨hf.1.1⟩
  -- The unnormalized feasible product has at most the total site-product mass.
  have hmass := withDensity_apply (μ := (volume : Measure ℝ))
    (fun s => ENNReal.ofReal (k f D e s)) MeasurableSet.univ
  rw [Measure.restrict_univ] at hmass
  rw [← hmass]
  change (volume.withDensity (ENNReal.ofReal ∘ k f D e)) univ ≤ 1
  have hsum : Measurable (fun w : Feasible f D e => ∑ i, w.val i) :=
    Finset.measurable_sum _ fun i _ => (measurable_pi_apply i).comp measurable_subtypeVal
  rw [← ((local_kernel D hf).2 e).2.2.2, Measure.map_apply hsum MeasurableSet.univ, preimage_univ]
  change (Measure.pi (fun _ : Fin D.length => μf f)).comap Subtype.val univ ≤ 1
  exact (Measure.comap_apply_le _ _ nullMeasurableSet_univ).trans
    ((measure_mono (subset_univ _)).trans_eq measure_univ)

private theorem tendsto_local_sum_atTop (hf : Normalized f) (D : LocalBlock π) (e : Ext D) :
    letI : Fact (LogConcaveDensity f) := ⟨hf.1.1⟩
    upperSum f D e = ⊤ → Tendsto (k f D e) atTop (𝓝 0) := by
  let : Fact (LogConcaveDensity f) := ⟨hf.1.1⟩
  intro hu
  have hgt (s : ℝ) : ∃ t, 0 < k f D e t ∧ s < t := by
    obtain ⟨_, ⟨t, ht, rfl⟩, hst⟩ := lt_sSup_iff.mp
      (show (s : EReal) < upperSum f D e by rw [hu]; exact EReal.coe_lt_top s)
    exact ⟨t, ht, EReal.coe_lt_coe_iff.mp hst⟩
  obtain ⟨x, hx, _⟩ := hgt 0
  let g := Real.log ∘ k f D e
  have hc : ConcaveOn ℝ {s | 0 < k f D e s} g := concave_log_local_sum hf D e
  have htail (s : ℝ) (hs : x ≤ s) : 0 < k f D e s := by
    obtain ⟨t, ht, hst⟩ := hgt s
    exact hc.1.ordConnected.out hx ht ⟨hs, hst.le⟩
  -- Finite kernel mass forces a negative secant on this positive ray.
  obtain ⟨y, hxy, hyx⟩ : ∃ y, x < y ∧ k f D e y < k f D e x := by
    by_contra! h
    have hbig : (∫⁻ s, (Ioi x).indicator (fun _ => ENNReal.ofReal (k f D e x)) s) ≤
        ∫⁻ s, ENNReal.ofReal (k f D e s) := by
      apply lintegral_mono
      intro s
      by_cases hs : s ∈ Ioi x
      · simpa only [indicator_of_mem hs] using ENNReal.ofReal_le_ofReal (h s hs)
      · simp [indicator_of_notMem hs]
    rw [lintegral_indicator_const measurableSet_Ioi, Real.volume_Ioi,
      ENNReal.mul_top (ENNReal.ofReal_pos.mpr hx).ne'] at hbig
    exact ENNReal.one_lt_top.not_ge (hbig.trans (local_sum_mass hf D e))
  let c := slope g x y
  have hneg : c < 0 := by
    rw [show c = slope g x y from rfl, slope_def_field]
    exact div_neg_of_neg_of_pos (sub_neg.mpr (Real.log_lt_log (htail y hxy.le) hyx))
      (sub_pos.mpr hxy)
  have hdom : ∀ᶠ s in atTop, k f D e s ≤ Real.exp (g y + c * (s - y)) := by
    filter_upwards [eventually_gt_atTop y] with s hys
    have hks := htail s (hxy.trans hys).le
    have hsec := hc.slope_anti_adjacent hx hks hxy hys
    rw [← slope_def_field g x y, div_le_iff₀ (sub_pos.mpr hys)] at hsec
    rw [← Real.exp_log hks]
    exact Real.exp_le_exp.mpr (by change g s ≤ _; linarith)
  have hlim : Tendsto (fun s : ℝ => Real.exp (g y + c * (s - y))) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_atBot.2 fun B => by
      filter_upwards [eventually_ge_atTop (y + (B - g y) / c)] with s hs
      have hm := mul_le_mul_of_nonpos_left (show (B - g y) / c ≤ s - y by linarith) hneg.le
      rw [mul_div_cancel₀ _ hneg.ne] at hm
      linarith)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall fun s => (((local_kernel D hf).2 e).2.1 s).1) hdom

private theorem local_sum_simplex (hf : Normalized f) (D : LocalBlock π) (e : Ext D)
    {B s : ℝ} (hB : upperSupport f = B)
    (hδ : 0 < (D.length : ℝ) * B - s) (hδ₁ : (D.length : ℝ) * B - s < 1) :
    letI : Fact (LogConcaveDensity f) := ⟨hf.1.1⟩
    k f D e s ≤ ((D.length : ℝ) * B - s) ^ (D.length - 1) / (D.length - 1).factorial := by
  let : Fact (LogConcaveDensity f) := ⟨hf.1.1⟩
  let m := D.length - 1
  have hm : m + 1 = D.length := by have := D.two; dsimp [m]; omega
  let δ := (D.length : ℝ) * B - s
  let fill (u : V (Fin m)) (i : Fin D.length) :=
    Fin.cons (α := fun _ => ℝ) (s - ∑ j, u j) u (i.cast hm.symm)
  let reflect (u : V (Fin m)) (i : Fin m) := B - u i
  let A : Set (V (Fin m)) := {u | ∑ i, u i < δ}
  let cube : Set (V (Fin m)) := univ.pi fun _ => Ioo (0 : ℝ) 1
  have hA : MeasurableSet A := measurableSet_lt
    (Finset.measurable_sum _ fun i _ => measurable_pi_apply i) measurable_const
  have hcube : MeasurableSet cube := MeasurableSet.univ_pi fun _ => measurableSet_Ioo
  have hmp : MeasurePreserving reflect volume volume :=
    MeasureTheory.volume_preserving_pi (fun _ => volume.measurePreserving_sub_left B)
  have hvol : volume (reflect ⁻¹' (A ∩ cube)) ≤ ENNReal.ofReal (δ ^ m / m.factorial) := by
    rw [hmp.measure_preimage (hA.inter hcube).nullMeasurableSet]
    have h := uniform_sum_lt_le_simplex m hδ
    rwa [← Measure.restrict_pi_pi, ← volume_pi, Measure.restrict_apply hA] at h
  -- Reflection sends every retained weight to its positive deficit below B.
  have hcontain (u : V (Fin m)) (hu : fill u ∈ Feasible f D e) :
      u ∈ reflect ⁻¹' (A ∩ cube) := by
    have hb (i : Fin D.length) : fill u i < B := by
      have hh := lt_upperSupport hf.1 (hu.1 i)
      rwa [hB, EReal.coe_lt_coe_iff] at hh
    have hfirst : s - ∑ i, u i < B := by
      have hh := hb ((0 : Fin (m + 1)).cast hm)
      change Fin.cons (α := fun _ => ℝ) (s - ∑ i, u i) u (((0 : Fin (m + 1)).cast hm).cast hm.symm) < B at hh
      rwa [Fin.cast_cast, show (Fin.cast _ (0 : Fin (m + 1))) = 0 from Fin.ext rfl, Fin.cons_zero] at hh
    have hpos (i : Fin m) : 0 < reflect u i := by
      have hh := hb (i.succ.cast hm)
      simp only [fill, Fin.cast_cast] at hh
      exact sub_pos.mpr hh
    have hsum : ∑ i, reflect u i < δ := by
      simp only [reflect, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, δ]
      have hcast : (m : ℝ) + 1 = D.length := by exact_mod_cast hm
      rw [← hcast, add_mul, one_mul]
      linarith
    exact ⟨hsum, mem_univ_pi.mpr fun i => ⟨hpos i,
      ((Finset.single_le_sum (fun j _ => (hpos j).le) (Finset.mem_univ i)).trans_lt hsum).trans hδ₁⟩⟩
  let density (u : V (Fin m)) := (fill ⁻¹' Feasible f D e).indicator
    (fun v => f (s - ∑ i, v i) * ∏ i, f (v i)) u
  have hcap (x : ℝ) : f x ≤ 1 := by
    exact ENNReal.ofReal_le_one.mp (normalized_site_cap hf x)
  -- The density is bounded by one on the feasible section.
  have hbound (u : V (Fin m)) :
      ENNReal.ofReal ‖density u‖ ≤ (reflect ⁻¹' (A ∩ cube)).indicator 1 u := by
    by_cases hu : u ∈ fill ⁻¹' Feasible f D e
    · simp only [density, indicator_of_mem hu, indicator_of_mem (hcontain u hu), Pi.one_apply,
        Real.norm_of_nonneg (mul_nonneg (hf.1.1.2.1 _) (Finset.prod_nonneg fun _ _ => hf.1.1.2.1 _))]
      exact ENNReal.ofReal_le_one.mpr
        ((mul_le_of_le_one_left (Finset.prod_nonneg fun _ _ => hf.1.1.2.1 _) (hcap _)).trans
          (Finset.prod_le_one₀ (fun _ _ => hf.1.1.2.1 _) fun _ _ => hcap _))
    · simp only [density, indicator_of_notMem hu, norm_zero, ENNReal.ofReal_zero, zero_le]
  have he : ENNReal.ofReal (k f D e s) ≤ ENNReal.ofReal (δ ^ m / m.factorial) := by
    have hnorm := eNorm_integral_le_lintegral_eNorm (μ := (volume : Measure (V (Fin m)))) density
    simp only [← ofReal_norm] at hnorm
    change ENNReal.ofReal ‖k f D e s‖ ≤ (∫⁻ u, ENNReal.ofReal ‖density u‖) at hnorm
    rw [Real.norm_of_nonneg (((local_kernel D hf).2 e).2.1 s).1] at hnorm
    exact hnorm.trans ((lintegral_mono hbound).trans
      ((lintegral_indicator_one_le _).trans hvol))
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp he

/-- In `sec:lift`, a nonempty positive sum interval ends at the scaled
support endpoint, where its kernel vanishes. -/
theorem local_sum_upper_limit (hf : Normalized f) (D : LocalBlock π) (e : Ext D) :
    letI : Fact (LogConcaveDensity f) := ⟨hf.1.1⟩
    Nonempty (Sums f D e) →
      upperSum f D e = (D.length : EReal) * upperSupport f ∧
      Tendsto (k f D e) (approachUpperSum f D e) (𝓝 0) := by
  let : Fact (LogConcaveDensity f) := ⟨hf.1.1⟩
  intro hne
  have hm : (0 : ℝ) < D.length := by exact_mod_cast (show 0 < D.length by have := D.two; omega)
  have hbot : upperSupport f ≠ ⊥ := by
    obtain ⟨s⟩ := hne
    obtain ⟨w, hw, _⟩ := ((local_kernel D hf).2 e).2.2.1 s.val |>.mp s.property
    have i : Fin D.length := ⟨0, by exact_mod_cast hm⟩
    exact ne_bot_of_gt (lt_upperSupport hf.1 (hw.1 i))
  by_cases htop : upperSupport f = ⊤
  · -- Raising all active weights yields arbitrarily large feasible sums.
    have hu : upperSum f D e = ⊤ := by
      by_contra h
      obtain ⟨y, hy, _⟩ := EReal.exists_between_coe_real (lt_top_iff_ne_top.mpr h)
      obtain ⟨x, hx, hk⟩ := raised_constant_sum hf D e hne
        (q := y / D.length) (by rw [htop]; exact EReal.coe_lt_top _)
      have hle : (((D.length : ℝ) * x : ℝ) : EReal) ≤ upperSum f D e :=
        le_sSup ⟨_, hk, rfl⟩
      have hxy : y < (D.length : ℝ) * x := by
        rw [mul_comm]
        exact (div_lt_iff₀ hm).mp hx
      exact (hy.trans (EReal.coe_lt_coe_iff.mpr hxy)).not_ge hle
    refine ⟨by rw [hu, htop, ← EReal.coe_coe_eq_natCast, EReal.coe_mul_top_of_pos hm], ?_⟩
    have hset : Iio (⊤ : EReal) = {⊤}ᶜ := by ext x; simp [lt_top_iff_ne_top]
    rw [approachUpperSum, hu, hset, EReal.nhdsWithin_top,
      Filter.comap_map EReal.coe_injective]
    exact tendsto_local_sum_atTop hf D e hu
  · -- With a finite upper bound, coordinatewise comparison gives one inequality.
    let B := (upperSupport f).toReal
    have hB' : upperSupport f = (B : EReal) := (EReal.coe_toReal htop hbot).symm
    have hu : upperSum f D e = (((D.length : ℝ) * B : ℝ) : EReal) := by
      apply le_antisymm
      · apply sSup_le
        rintro _ ⟨s, hs, rfl⟩
        obtain ⟨w, hw, rfl⟩ := ((local_kernel D hf).2 e).2.2.1 s |>.mp hs
        apply EReal.coe_le_coe_iff.mpr
        calc
          ∑ i, w i ≤ ∑ _ : Fin D.length, B := Finset.sum_le_sum fun i _ =>
            (EReal.coe_lt_coe_iff.mp (hB' ▸ lt_upperSupport hf.1 (hw.1 i))).le
          _ = _ := by simp
      · -- Raising toward B gives sums cofinal at mB.
        by_contra! h
        obtain ⟨y, hy, hyB⟩ := EReal.exists_between_coe_real h
        have hq : ((y / (D.length : ℝ) : ℝ) : EReal) < upperSupport f := by
          rw [hB', EReal.coe_lt_coe_iff, div_lt_iff₀ hm, mul_comm]
          exact EReal.coe_lt_coe_iff.mp hyB
        obtain ⟨x, hx, hk⟩ := raised_constant_sum hf D e hne hq
        have hxy : y < (D.length : ℝ) * x := by
          rw [mul_comm]
          exact (div_lt_iff₀ hm).mp hx
        have hle : (((D.length : ℝ) * x : ℝ) : EReal) ≤ upperSum f D e :=
          le_sSup ⟨_, hk, rfl⟩
        exact (hy.trans (EReal.coe_lt_coe_iff.mpr hxy)).not_ge hle
    refine ⟨by rw [hu, hB', ← EReal.coe_coe_eq_natCast, EReal.coe_mul], ?_⟩
    let U := (D.length : ℝ) * B
    have hfilter : approachUpperSum f D e = 𝓝[<] U := by
      rw [approachUpperSum, hu, nhdsWithin, Filter.comap_inf, ← EReal.isEmbedding_coe.isInducing.nhds_eq_comap,
        Filter.comap_principal, ← nhdsWithin]
      congr 1
      ext s
      exact EReal.coe_lt_coe_iff
    rw [hfilter]
    -- The simplex majorant vanishes because at least one coordinate is retained.
    have hm' : D.length - 1 ≠ 0 := by have := D.two; omega
    have hsub : Tendsto (fun s : ℝ => U - s) (𝓝[<] U) (𝓝 0) := by
      have hcont : Continuous (fun s : ℝ => U - s) := continuous_const.sub continuous_id
      simpa only [ContinuousWithinAt, sub_self] using
        (hcont.continuousWithinAt : ContinuousWithinAt _ (Iio U) U)
    have hlim : Tendsto (fun s : ℝ => (U - s) ^ (D.length - 1) / (D.length - 1).factorial)
        (𝓝[<] U) (𝓝 0) := by
      simpa only [zero_pow hm', zero_div] using (hsub.pow (D.length - 1)).div_const _
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
      (Eventually.of_forall fun s => (((local_kernel D hf).2 e).2.1 s).1) ?_
    filter_upwards [self_mem_nhdsWithin, hsub.eventually (eventually_lt_nhds zero_lt_one)]
      with s hs hs'
    exact local_sum_simplex hf D e hB' (sub_pos.mpr hs) hs'

end

end VarianceBound.Fluctuation
