module

public import VarianceBound.Core.SegmentTailAux
import Mathlib.Algebra.Ring.IsFormallyReal
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Stirling
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Layercake
import VarianceBound.Fluctuation.Model.PathFacts

@[expose] public section

open MeasureTheory Measure Set Filter
open scoped BigOperators ENNReal Topology

namespace VarianceBound.Fluctuation

noncomputable section

variable {d n : ℕ} {f : ℝ → ℝ} {C₀ : ℝ}

private theorem segment_length_ge_three (he : EligibleLengths C₀ n) (s : Segment d n C₀) :
    3 ≤ s.m.val := by
  exact_mod_cast he.1.trans s.eligible

private def segmentSum [Fact (LogConcaveDensity f)] (s : Segment d n C₀)
    (w : CubePositive d n f) : ℝ :=
  ∑ i : Fin s.m.val, Q f (w.val ⟨s.path.vertex i.castSucc, s.scored i⟩)

private theorem segmentSum_pos [Fact (LogConcaveDensity f)] (he : EligibleLengths C₀ n)
    (s : Segment d n C₀) (w : CubePositive d n f) : 0 < segmentSum s w := by
  have hm : 3 ≤ s.m.val := segment_length_ge_three he s
  have : Nonempty (Fin s.m.val) := ⟨⟨0, by omega⟩⟩
  exact Finset.sum_pos (fun _ _ => w.property _) Finset.univ_nonempty

private theorem measurable_segmentSum [Fact (LogConcaveDensity f)] (s : Segment d n C₀) :
    Measurable (segmentSum (f := f) s) :=
  Finset.measurable_sum _ fun _ _ =>
    measurable_Q.comp ((measurable_pi_apply _).comp measurable_subtypeVal)

private theorem measurable_segMax [Fact (LogConcaveDensity f)] (hd : 2 ≤ d)
    (he : EligibleLengths C₀ n) : Measurable (SegMax (f := f) hd he) := by
  classical
  change Measurable (fun w : CubePositive d n f => SegMax hd he w)
  simp only [SegMax, Finset.max'_eq_sup', Finset.sup'_image]
  let rate (s : Segment d n C₀) (w : CubePositive d n f) :=
    2 * (s.m.val : ℝ) / segmentSum s w
  have hm (s : Segment d n C₀) : Measurable (rate s) :=
    measurable_const.div (measurable_segmentSum s)
  have hne := Finset.univ_nonempty_iff.mpr (segment_nonempty hd he)
  convert Finset.measurable_sup' hne (fun s _ => hm s) using 1
  funext w
  rw [Finset.sup'_apply]
  rfl

private theorem segMax_nonneg [Fact (LogConcaveDensity f)] (hd : 2 ≤ d)
    (he : EligibleLengths C₀ n) (w : CubePositive d n f) : 0 ≤ SegMax hd he w := by
  classical
  obtain ⟨s⟩ := segment_nonempty hd he
  have hrate : 0 ≤ 2 * (s.m.val : ℝ) / segmentSum s w :=
    div_nonneg (by positivity) (segmentSum_pos he s w).le
  unfold SegMax
  exact hrate.trans (Finset.le_max' _ _ (Finset.mem_image_of_mem
    (fun s : Segment d n C₀ => 2 * (s.m.val : ℝ) / segmentSum s w) (Finset.mem_univ s)))

private theorem stirling_rate {m : ℕ} (hm : 3 ≤ m) {t : ℝ} (ht : 0 < t) :
    (2 * (m : ℝ) / t) ^ m / m.factorial ≤ (2 * Real.exp 1 / t) ^ m := by
  -- Drop the square-root factor in Stirling's lower bound.
  have hmR : (3 : ℝ) ≤ m := by exact_mod_cast hm
  have hsqrt : 1 ≤ Real.sqrt (2 * Real.pi * m) := by
    apply (Real.le_sqrt (by norm_num) (by positivity)).mpr
    have hpi := Real.pi_gt_three
    nlinarith [mul_nonneg Real.pi_pos.le (sub_nonneg.mpr hmR)]
  have hfact : ((m : ℝ) / Real.exp 1)^m ≤ m.factorial :=
    (le_mul_of_one_le_left (by positivity) hsqrt).trans (Stirling.le_factorial_stirling m)
  calc
    _ = (2 * Real.exp 1 / t)^m * (((m : ℝ) / Real.exp 1)^m / m.factorial) := by
      rw [← mul_div_assoc, ← mul_pow]
      congr 2
      field_simp
    _ ≤ (2 * Real.exp 1 / t)^m * 1 := by
      gcongr
      exact (div_le_one (by positivity)).mpr hfact
    _ = _ := mul_one _

private theorem fixed_segment_tail [Fact (LogConcaveDensity f)] (he : EligibleLengths C₀ n)
    (s : Segment d n C₀) {t : ℝ} (ht : 0 < t) :
    cubePositiveLaw d n f {w | t < 2 * (s.m.val : ℝ) / segmentSum s w} ≤
      ENNReal.ofReal ((2 * Real.exp 1 / t)^s.m.val) := by
  let a := 2 * (s.m.val : ℝ) / t
  have hm : 3 ≤ s.m.val := segment_length_ge_three he s
  have ha : 0 < a := by
    have hm' : 0 < s.m.val := by omega
    positivity
  -- Transfer the strict ratio event to the sum of independent uniforms.
  have hevent : {w : CubePositive d n f | t < 2 * (s.m.val : ℝ) / segmentSum s w} =
      (fun (w : CubePositive d n f) i =>
        Q f (w.val ⟨s.path.vertex i.castSucc, s.scored i⟩)) ⁻¹'
        {u : Fin s.m.val → ℝ | ∑ i, u i < a} := by
    ext w
    change t < 2 * (s.m.val : ℝ) / segmentSum s w ↔ segmentSum s w < a
    rw [lt_div_iff₀ (segmentSum_pos he s w), lt_div_iff₀ ht, mul_comm t]
  have hs : MeasurableSet {u : Fin s.m.val → ℝ | ∑ i, u i < a} :=
    measurableSet_lt (Finset.measurable_sum _ fun i _ => measurable_pi_apply i) measurable_const
  rw [hevent, (segment_survival_law (f := f) s).measure_preimage hs.nullMeasurableSet]
  exact (uniform_sum_lt_le_simplex _ ha).trans (ENNReal.ofReal_le_ofReal (stirling_rate hm ht))

private theorem segment_count (m : Fin (d * n + 2)) :
    (Finset.univ.filter (fun s : Segment d n C₀ => s.m = m)).card ≤
      (n + 1)^d * d^m.val := by
  classical
  let F := (Finset.univ : Finset (Segment d n C₀)).filter (fun s => s.m = m)
  let code (x : BoxVertex d n) := Classical.choose (path_code x.val m.val)
  let startPath (s : F) : Path s.val.start.val m.val :=
    (congrArg (fun l : Fin (d * n + 2) => Path s.val.start.val l.val)
      (Finset.mem_filter.mp s.property).2) ▸ s.val.path
  let e (s : F) : BoxVertex d n × (Fin m.val → Fin d) :=
    (s.val.start, code s.val.start (startPath s))
  have hinj : Function.Injective e := by
    rintro ⟨⟨k, x, p, hp, hs⟩, hk⟩ ⟨⟨l, y, q, hq, ht⟩, hl⟩ h
    have hk' : k = m := (Finset.mem_filter.mp hk).2
    have hl' : l = m := (Finset.mem_filter.mp hl).2
    subst k
    subst l
    have hxy : x = y := congrArg Prod.fst h
    subst y
    have hpq : p = q := Classical.choose_spec (path_code x.val m.val) (congrArg Prod.snd h)
    subst q
    rfl
  have hcard := Fintype.card_le_of_injective e hinj
  have hvertex : Fintype.card (BoxVertex d n) ≤ (n + 1)^d := by
    simpa only [Nat.card_eq_fintype_card] using (vertex_count (d := d) (n := n))
  rw [Fintype.card_coe, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin,
    Fintype.card_fin] at hcard
  exact hcard.trans (Nat.mul_le_mul_right _ hvertex)

private theorem segment_geometric_sum (M L : ℕ) {q : ℝ} (hq : 0 ≤ q) (hqhalf : q ≤ 1/2) :
    ∑ m ∈ Finset.univ.filter (fun m : Fin M => L ≤ m.val), q ^ m.val ≤ 2 * q^L := by
  classical
  let A := (Finset.univ : Finset (Fin M)).filter (fun m => L ≤ m.val)
  let shift (m : Fin M) := m.val - L
  have hshift : Set.InjOn shift A := by
    intro a ha b hb hab
    have ha' := (Finset.mem_filter.mp ha).2
    have hb' := (Finset.mem_filter.mp hb).2
    apply Fin.ext
    change a.val - L = b.val - L at hab
    omega
  have hqabs : |q| < 1 := by rw [abs_of_nonneg hq]; linarith
  have hseries := (summable_geometric_of_abs_lt_one hqabs).sum_le_tsum
    (A.image shift) (fun j _ => pow_nonneg hq j)
  rw [tsum_geometric_of_abs_lt_one hqabs] at hseries
  have hsum : ∑ m ∈ A, q^m.val = q^L * ∑ j ∈ A.image shift, q^j := by
    rw [Finset.mul_sum, Finset.sum_image hshift]
    apply Finset.sum_congr rfl
    intro m hm
    rw [← pow_add, Nat.add_sub_of_le (Finset.mem_filter.mp hm).2]
  rw [hsum]
  calc
    _ ≤ q^L * (1 - q)⁻¹ := mul_le_mul_of_nonneg_left hseries (pow_nonneg hq _)
    _ ≤ q^L * 2 := by
      gcongr
      apply (inv_le_iff_one_le_mul₀ (by linarith : 0 < 1 - q)).mpr
      linarith
    _ = _ := mul_comm _ _

private theorem cutoff_tail_bound (hn : 1 ≤ n) (he : EligibleLengths C₀ n)
    (hC₀ : C₀ * Real.log 2 = (d : ℝ) + 1) {t : ℝ}
    (ht : 4 * Real.exp 1 * d ≤ t) (ht₀ : 0 < t) :
    2 * ((n : ℝ) + 1)^d * (2 * Real.exp 1 * d / t)^⌈C₀ * Real.log (n : ℝ)⌉₊ ≤
      (2 : ℝ)^(d + 1) * (4 * Real.exp 1 * d / t)^3 := by
  let L := ⌈C₀ * Real.log (n : ℝ)⌉₊
  let a := 4 * Real.exp 1 * d / t
  have ha₀ : 0 ≤ a := by positivity
  have ha₁ : a ≤ 1 := (div_le_one ht₀).mpr ht
  have hL₃ : 3 ≤ L := by exact_mod_cast he.1.trans (Nat.le_ceil _)
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hn₀ : (0 : ℝ) < n := zero_lt_one.trans_le hnR
  -- The logarithmic cutoff absorbs the number of possible starts.
  have hhalf : (1 / 2 : ℝ)^L ≤ ((n : ℝ)^(d + 1))⁻¹ := by
    rw [← Real.rpow_natCast]
    refine (Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num)
      (Nat.le_ceil (C₀ * Real.log (n : ℝ)))).trans_eq ?_
    rw [Real.rpow_def_of_pos (by norm_num), Real.log_div (by norm_num) (by norm_num),
      Real.log_one, zero_sub, ← Real.rpow_natCast, ← Real.rpow_neg hn₀.le,
      Real.rpow_def_of_pos hn₀]
    congr 1
    push_cast
    linear_combination -(Real.log (n : ℝ)) * hC₀
  have hq : 2 * Real.exp 1 * d / t = (1 / 2) * a := by dsimp [a]; ring
  rw [hq, mul_pow]
  calc
    _ ≤ 2 * (2 * (n : ℝ))^d * (((n : ℝ)^(d + 1))⁻¹ * a^3) := by
      have hstart : ((n : ℝ) + 1)^d ≤ (2 * (n : ℝ))^d :=
        pow_le_pow_left₀ (by positivity) (by linarith) _
      have hpow := pow_le_pow_of_le_one ha₀ ha₁ hL₃
      exact mul_le_mul (mul_le_mul_of_nonneg_left hstart (by norm_num))
        (mul_le_mul hhalf hpow (pow_nonneg ha₀ _) (by positivity)) (by positivity)
        (by positivity)
    _ = (2 : ℝ)^(d + 1) * a^3 / n := by
      rw [mul_pow, pow_succ (n : ℝ)]
      have hnPow : (n : ℝ)^d ≠ 0 := pow_ne_zero _ hn₀.ne'
      rw [pow_succ (2 : ℝ)]
      field_simp
    _ ≤ _ := div_le_self (by positivity) hnR

private theorem segMax_tail [Fact (LogConcaveDensity f)] (hd : 2 ≤ d)
    (hn : 1 ≤ n) (he : EligibleLengths C₀ n) (hC₀ : C₀ * Real.log 2 = (d : ℝ) + 1)
    {t : ℝ} (ht : 4 * Real.exp 1 * d ≤ t) :
    cubePositiveLaw d n f {w | t < SegMax hd he w} ≤
      ENNReal.ofReal ((2 : ℝ)^(d + 1) * (4 * Real.exp 1 * d / t)^3) := by
  classical
  have hd₀ : 0 < d := by omega
  have ht₀ : 0 < t := (by positivity : 0 < 4 * Real.exp 1 * (d : ℝ)).trans_le ht
  let P := cubePositiveLaw d n f
  let U (s : Segment d n C₀) := {w : CubePositive d n f |
    t < 2 * (s.m.val : ℝ) / segmentSum s w}
  let r := 2 * Real.exp 1 / t
  let q := 2 * Real.exp 1 * d / t
  let L := ⌈C₀ * Real.log (n : ℝ)⌉₊
  let A := (Finset.univ : Finset (Fin (d * n + 2))).filter (fun m => L ≤ m.val)
  have hL (s : Segment d n C₀) : L ≤ s.m.val := Nat.ceil_le.mpr s.eligible
  have hqhalf : q ≤ 1 / 2 := by
    dsimp [q]
    apply (div_le_iff₀ ht₀).mpr
    linarith
  -- The maximum exceeds the level precisely when some eligible segment does.
  have htail : {w : CubePositive d n f | t < SegMax hd he w} =
      ⋃ s ∈ (Finset.univ : Finset (Segment d n C₀)), U s := by
    ext w
    simp only [SegMax, Finset.max'_eq_sup', Finset.sup'_image, Finset.lt_sup'_iff,
      Function.comp_apply, id_eq, mem_ofPred_eq, mem_iUnion,
      U, segmentSum, Finset.mem_univ, true_and, exists_const]
  rw [htail]
  calc
    _ ≤ ∑ s : Segment d n C₀, P (U s) := measure_biUnion_finset_le _ _
    _ ≤ ∑ s : Segment d n C₀, ENNReal.ofReal (r^s.m.val) :=
      Finset.sum_le_sum fun s _ => fixed_segment_tail he s ht₀
    _ = ENNReal.ofReal (∑ s : Segment d n C₀, r^s.m.val) := by
      rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ => by positivity)]
    _ ≤ ENNReal.ofReal (((n : ℝ) + 1)^d * (2 * q^L)) := by
      apply ENNReal.ofReal_le_ofReal
      -- Group the union bound by length before applying the geometric series.
      rw [← Finset.sum_fiberwise_of_maps_to (g := Segment.m)
        (t := A) (fun s _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, hL s⟩)]
      calc
        _ = ∑ m ∈ A, ((Finset.univ.filter (fun s : Segment d n C₀ => s.m = m)).card : ℝ) *
            r^m.val := by
          apply Finset.sum_congr rfl
          intro m _
          rw [← nsmul_eq_mul, ← Finset.sum_const]
          apply Finset.sum_congr rfl
          intro s hs
          rw [(Finset.mem_filter.mp hs).2]
        _ ≤ ∑ m ∈ A, ((n : ℝ) + 1)^d * q^m.val := by
          apply Finset.sum_le_sum
          intro m _
          have hc := segment_count (C₀ := C₀) m
          have hc' : ((Finset.univ.filter (fun s : Segment d n C₀ => s.m = m)).card : ℝ)
              ≤ ((n : ℝ) + 1)^d * (d : ℝ)^m.val := by exact_mod_cast hc
          rw [show q = (d : ℝ) * r from by dsimp [q, r]; ring, mul_pow, ← mul_assoc]
          exact mul_le_mul_of_nonneg_right hc' (by positivity)
        _ ≤ _ := by
          rw [← Finset.mul_sum]
          exact mul_le_mul_of_nonneg_left (segment_geometric_sum _ _ (by positivity) hqhalf)
            (by positivity)
    _ ≤ _ := ENNReal.ofReal_le_ofReal (by
      rw [show ((n : ℝ) + 1)^d * (2 * q^L) = 2 * ((n : ℝ) + 1)^d * q^L by ring]
      exact cutoff_tail_bound hn he hC₀ ht ht₀)

private theorem eligible_eventually {C₀ : ℝ} (hC₀ : 0 < C₀) :
    ∃ N : ℕ, ∀ n ≥ N, 1 ≤ n ∧ EligibleLengths C₀ n := by
  -- The logarithm tends to infinity and is eventually bounded by n/C₀.
  have hlog := Real.tendsto_log_atTop.eventually_ge_atTop (3 / C₀)
  have hsmall := Real.isLittleO_log_id_atTop.bound (inv_pos.mpr hC₀)
  have hnLog := tendsto_natCast_atTop_atTop.eventually hlog
  have hnSmall := tendsto_natCast_atTop_atTop.eventually hsmall
  refine eventually_atTop.mp ?_
  filter_upwards [eventually_ge_atTop (1 : ℕ), hnLog, hnSmall] with n hn hnLog hnSmall
  refine ⟨hn, ?_, ?_⟩
  · exact (div_le_iff₀ hC₀).mp hnLog |>.trans_eq (mul_comm _ _)
  · have hn₀ : (0 : ℝ) ≤ n := Nat.cast_nonneg _
    simp only [Real.norm_eq_abs, abs_of_nonneg hn₀, id_eq] at hnSmall
    have h := mul_le_mul_of_nonneg_left ((le_abs_self _).trans hnSmall) hC₀.le
    rwa [← mul_assoc, mul_inv_cancel₀ hC₀.ne', one_mul] at h

private theorem integral_two_mul (T : ℝ) :
    IntervalIntegrable (fun t : ℝ => 2 * t) volume 0 T ∧
      (∫ t in (0 : ℝ)..T, 2 * t) = T^2 := by
  refine ⟨(continuous_const.mul continuous_id).intervalIntegrable _ _, ?_⟩
  rw [intervalIntegral.integral_const_mul, show (fun t : ℝ => t) = (fun t => t^1) by simp,
    integral_pow]
  ring

private theorem segMax_second_moment [Fact (LogConcaveDensity f)] (hd : 2 ≤ d)
    (hn : 1 ≤ n) (he : EligibleLengths C₀ n) (hC₀ : C₀ * Real.log 2 = (d : ℝ) + 1) :
    MemLp (SegMax (f := f) hd he) 2 (cubePositiveLaw d n f) ∧
      ∫ w, (SegMax hd he w)^2 ∂cubePositiveLaw d n f ≤
        (1 + 2 * (2 : ℝ)^(d + 1)) * (4 * Real.exp 1 * d)^2 := by
  let P := cubePositiveLaw d n f
  let X := SegMax (f := f) hd he
  let T : ℝ := 4 * Real.exp 1 * d
  let K : ℝ := (2 : ℝ)^(d + 1)
  let B (t : ℝ) := P {w | t < X w} * ENNReal.ofReal (2 * t)
  have hT : 0 < T := by
    have hd₀ : 0 < d := by omega
    dsimp [T]
    positivity
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hX : Measurable X := measurable_segMax hd he
  -- Weighted layer cake gives the second moment as an integral of the strict tail.
  have hlayer : ∫⁻ w, ENNReal.ofReal ((X w)^2) ∂P = ∫⁻ t in Ioi 0, B t := by
    have h := lintegral_comp_eq_lintegral_meas_lt_mul P
      (ae_of_all _ (segMax_nonneg hd he)) hX.aemeasurable
      (g := fun t : ℝ => 2 * t) (fun t _ => (integral_two_mul t).1)
      ((ae_restrict_mem measurableSet_Ioi).mono fun t ht =>
        mul_nonneg (by norm_num) (show 0 ≤ t from (mem_Ioi.mp ht).le))
    simpa only [fun t => (integral_two_mul t).2] using h
  have hlow : ∫⁻ t in Ioc 0 T, B t ≤ ENNReal.ofReal (T^2) := by
    have hi : IntegrableOn (fun t : ℝ => 2 * t) (Ioc 0 T) :=
      (integral_two_mul T).1.1
    calc
      _ ≤ ∫⁻ t in Ioc 0 T, ENNReal.ofReal (2 * t) := by
        apply lintegral_mono
        intro t
        calc
          B t ≤ 1 * ENNReal.ofReal (2 * t) := by
            dsimp [B]
            gcongr
            exact prob_le_one
          _ = _ := one_mul _
      _ = _ := by
        rw [← ofReal_integral_eq_lintegral_ofReal hi
          ((ae_restrict_mem measurableSet_Ioc).mono fun t ht =>
            mul_nonneg (by norm_num) (show 0 ≤ t from ht.1.le))]
        rw [← intervalIntegral.integral_of_le hT.le, (integral_two_mul T).2]
  have hhigh : ∫⁻ t in Ioi T, B t ≤ ENNReal.ofReal (2 * K * T^2) := by
    have hi : IntegrableOn (fun t : ℝ => (2 * K * T^3) * t ^ (-2 : ℝ)) (Ioi T) :=
      (integrableOn_Ioi_rpow_of_lt (by norm_num) hT).const_mul _
    have hnn : ∀ᵐ t ∂(volume.restrict (Ioi T)), 0 ≤ (2 * K * T^3) * t ^ (-2 : ℝ) :=
      (ae_restrict_mem measurableSet_Ioi).mono fun t ht => by
        have ht₀ : 0 < t := hT.trans (mem_Ioi.mp ht)
        positivity
    calc
      _ ≤ ∫⁻ t in Ioi T, ENNReal.ofReal ((2 * K * T^3) * t ^ (-2 : ℝ)) := by
        apply lintegral_mono_ae
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
        have ht₀ : 0 < t := hT.trans (mem_Ioi.mp ht)
        calc
          B t ≤ ENNReal.ofReal (K * (T/t)^3) * ENNReal.ofReal (2*t) := by
            dsimp [B]
            gcongr
            exact segMax_tail hd hn he hC₀ (mem_Ioi.mp ht).le
          _ = _ := by
            rw [← ENNReal.ofReal_mul (by positivity), Real.rpow_neg ht₀.le,
              Real.rpow_two]
            congr 1
            field_simp
      _ = _ := by
        rw [← ofReal_integral_eq_lintegral_ofReal hi hnn, integral_const_mul,
          integral_Ioi_rpow_of_lt (by norm_num) hT]
        norm_num [Real.rpow_neg_one]
        congr 1
        field_simp
  have hbound : ∫⁻ w, ENNReal.ofReal ((X w)^2) ∂P ≤
      ENNReal.ofReal ((1 + 2 * K) * T^2) := by
    rw [hlayer, ← lintegral_add_compl B (measurableSet_Ioi (a := T)),
      restrict_restrict measurableSet_Ioi, restrict_restrict measurableSet_Ioi.compl]
    rw [inter_eq_self_of_subset_left (Ioi_subset_Ioi hT.le), compl_Ioi,
      Iic_inter_Ioi]
    refine (add_le_add hhigh hlow).trans_eq ?_
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1
    ring
  -- Finiteness of the layer-cake bound supplies integrability before taking the real moment.
  have hnn := ae_of_all P (fun w => sq_nonneg (X w))
  have hint : Integrable (fun w => (X w)^2) P :=
    (lintegral_ofReal_ne_top_iff_integrable (hX.pow_const 2).aestronglyMeasurable hnn).mp
      (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hbound)
  refine ⟨(memLp_two_iff_integrable_sq hX.aestronglyMeasurable).mpr hint, ?_⟩
  have hreal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hbound
  rwa [← ofReal_integral_eq_lintegral_ofReal hint hnn,
    ENNReal.toReal_ofReal (integral_nonneg fun w => sq_nonneg (X w)),
    ENNReal.toReal_ofReal (by positivity)] at hreal

/-- The eligible cube-segment maximum in `eq:Apriori` has a uniformly bounded second
moment. The cutoff, bound, and minimum size depend only on the dimension. -/
theorem segment_second_moment (d : ℕ) (hd : 2 ≤ d) :
    ∃ C₀ C₂ : ℝ, 0 < C₀ ∧ 0 < C₂ ∧ ∃ N : ℕ, ∀ n ≥ N,
      ∃ he : EligibleLengths C₀ n, ∀ f (hf : Normalized f),
        letI : Fact (LogConcaveDensity f) := ⟨hf.1.1⟩
        MemLp (SegMax hd he) 2 (cubePositiveLaw d n f) ∧
        ∫ w, (SegMax hd he w)^2 ∂cubePositiveLaw d n f ≤ C₂ := by
  let C₀ : ℝ := ((d : ℝ) + 1) / Real.log 2
  let C₂ : ℝ := (1 + 2 * (2 : ℝ)^(d + 1)) * (4 * Real.exp 1 * d)^2
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h₀ : 0 < C₀ := by dsimp [C₀]; positivity
  have h₂ : 0 < C₂ := by
    have hd₀ : 0 < d := by omega
    dsimp [C₂]
    positivity
  obtain ⟨N, hN⟩ := eligible_eventually h₀
  refine ⟨C₀, C₂, h₀, h₂, N, fun n hn => ?_⟩
  obtain ⟨hn₁, he⟩ := hN n hn
  refine ⟨he, fun f hf => ?_⟩
  let _ : Fact (LogConcaveDensity f) := ⟨hf.1.1⟩
  exact segMax_second_moment hd hn₁ he (div_mul_cancel₀ _ hlog.ne')

end
end VarianceBound.Fluctuation
