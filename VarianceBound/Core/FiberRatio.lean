module

public import VarianceBound.Common.PlanDefs
public import VarianceBound.Core.DyadicGeometry
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import VarianceBound.Core.DyadicGeometryAux
import VarianceBound.Core.FiberRatioAux
import VarianceBound.Core.Lift
import VarianceBound.Core.PressureAux
import VarianceBound.Fluctuation.Model.Excursion
import VarianceBound.Fluctuation.Model.ExcursionAux

@[expose] public section

open MeasureTheory Measure Set
open scoped BigOperators Classical ENNReal

namespace VarianceBound.Fluctuation

open FiberRatio

noncomputable section

variable {d n : ℕ} {b : Reward d n} {hn : 1 ≤ n} {f : ℝ → ℝ}

private theorem blockSum_eq_levels {π : Rep b hn} (D : LocalBlock π) (w : W d n) :
    blockSum D w = ∑ i ∈ D.levels, w (π.val.scoredSite i) := by
  let e := (D.levels.orderIsoOfFin rfl).toEquiv
  calc
    blockSum D w = ∑ i : ↥D.levels, w (π.val.scoredSite i.val) :=
      e.sum_comp (fun i => w (π.val.scoredSite i.val))
    _ = _ := Finset.sum_coe_sort D.levels (fun i => w (π.val.scoredSite i))

private theorem gap_eq_on_levels {π : Rep b hn} (g : Exc π) {w v : W d n}
    (h : ∀ x : Site d n, ∀ i ∈ I g, level x.val = i.val → w x = v x) :
    gap g w = gap g v := by
  rw [excursion_gap_sum g w, excursion_gap_sum g v]
  apply congrArg (gap g 0 + ·)
  exact Finset.sum_congr rfl fun i hi => congrArg₂ (· - ·)
    (h _ i hi (scoredSite_level π.val i)) (h _ i hi (scoredSite_level g.val.val i))

private theorem subset_buffer {π : Rep b hn} (D : LocalBlock π) :
    D.levels ⊆ D.buffer.levels :=
  DyadicGeometry.levels_subset (Nat.sub_le ..) (Nat.le_add_right ..)

private theorem record_point_of_positive (hf : OpenDensity f) (c : Cell f b hn)
    (D E : LocalBlock c.val) (h : Disjoint D.toBlock.levels E.toBlock.levels)
    (s : ℝ) (y : ResidualRecord c.val D.toBlock E.toBlock h)
    (hp : 0 < pDE hf c D E h s y) :
    ∃ w ∈ Strict f b c.val,
      record c.val (twoBlocks D.toBlock E.toBlock h) w = insertPair s y := by
  let : Fact (LogConcaveDensity f) := ⟨hf.1⟩
  let Ds := twoBlocks D.toBlock E.toBlock h
  let z : Rec c.val Ds := insertPair s y
  change 0 < (recordDensity (cellPDF hf c) c.val Ds z).toReal at hp
  -- Use the pointwise finite representative before taking real values.
  have hfinite := (record_pdf (cellPDF hf c) (cell_pdf_lc hf c) c.val Ds).2.2.1 z
  have hp' : 0 < recordDensity (cellPDF hf c) c.val Ds z :=
    (ENNReal.toReal_lt_toReal ENNReal.zero_ne_top hfinite.ne).mp hp
  -- A positive omitted-coordinate integral has a positive integrand on its fiber.
  rw [recordDensity_eq] at hp'
  obtain ⟨u, hu⟩ : ∃ u : V (Free Ds),
      0 < cellPDF hf c ((recordChart c.val Ds).symm (z, u)) := by
    by_contra! hz
    exact hp'.ne' ((lintegral_congr fun u => nonpos_iff_eq_zero.mp (hz u)).trans
      lintegral_zero)
  let w := (recordChart c.val Ds).symm (z, u)
  refine ⟨w, ?_, ?_⟩
  · by_contra hw
    change 0 < pπ c w at hu
    simp only [pπ, indicator_of_notMem hw, lt_self_iff_false] at hu
  · rw [← recordChart_fst, LinearEquiv.apply_symm_apply]

private theorem local_gap_eq_of_record (c : Cell f b hn) (Ds : Blocks n 2)
    (B : LocalBlock c.val) (j : Fin 2) (hB : Ds.val j = B.toBlock)
    (hbuf : ∀ a, a ≠ j → Disjoint B.buffer.levels (Ds.val a).levels)
    (v : V (Kept c.val Ds)) {w : W d n}
    (hr : ∀ x : Kept c.val Ds, w x.val = v x) (g : Exc c.val)
    (hI : I g ⊆ B.buffer.levels) :
    gap g (assemble (fun x =>
      if hx : ∀ a i, i ∈ (Ds.val a).levels → c.val.val.scoredSite i ≠ x.val
      then v ⟨x.val, hx⟩ else 0) (localWeights B w)) = gap g w := by
  let e : Ext B := fun x =>
    if hx : ∀ a i, i ∈ (Ds.val a).levels → c.val.val.scoredSite i ≠ x.val
    then v ⟨x.val, hx⟩ else 0
  change gap g (assemble e (localWeights B w)) = gap g w
  -- The zero-filled coordinates lie outside the buffer read by the gap.
  apply gap_eq_on_levels
  intro x i hi hlevel
  by_cases hx : ∃ k : Fin B.length, c.val.val.scoredSite (B.toBlock.index k) = x
  · simp only [assemble, dite_eq_left hx, localWeights, Classical.choose_spec hx]
  · have hkeep : ∀ a l, l ∈ (Ds.val a).levels → c.val.val.scoredSite l ≠ x := by
      intro a l hl he
      have hli : l = i := Fin.ext (by rw [← scoredSite_level c.val.val l, he, hlevel])
      subst l
      by_cases ha : a = j
      · subst a
        rw [hB] at hl
        let k := (B.levels.orderIsoOfFin rfl).symm ⟨i, hl⟩
        exact hx ⟨k, by
          change c.val.val.scoredSite ((B.levels.orderIsoOfFin rfl)
            ((B.levels.orderIsoOfFin rfl).symm ⟨i, hl⟩)).val = x
          rwa [OrderIso.apply_symm_apply]⟩
      · exact Finset.disjoint_left.mp (hbuf a ha) (hI hi) hl
    rw [assemble, dite_eq_right hx]
    simp only [e, dite_eq_left hkeep]
    exact (hr ⟨x, hkeep⟩).symm

private theorem local_feasible_of_record (c : Cell f b hn) (Ds : Blocks n 2)
    (B : LocalBlock c.val) (j : Fin 2) (hB : Ds.val j = B.toBlock)
    (hbuf : ∀ a, a ≠ j → Disjoint B.buffer.levels (Ds.val a).levels)
    (v : V (Kept c.val Ds)) {w : W d n}
    (hw : w ∈ Strict f b c.val) (hr : ∀ x : Kept c.val Ds, w x.val = v x) :
    localWeights B w ∈ Feasible f B (fun x =>
      if hx : ∀ a i, i ∈ (Ds.val a).levels → c.val.val.scoredSite i ≠ x.val
      then v ⟨x.val, hx⟩ else 0) := by
  refine ⟨fun i => hw.1 _, fun g hg => ?_⟩
  rw [local_gap_eq_of_record c Ds B j hB hbuf v hr g (Finset.mem_filter.mp hg).2.1]
  exact (excursion_rule c.val w).mp hw.2 g

/-- A positive residual fiber in `eq:ratio` has a positive second-block sum kernel for `eq:positive`. -/
theorem positive_residual_sum (hf : Normalized f) (c : Cell f b hn)
    (D E : LocalBlock c.val) (hbDE : Disjoint D.buffer.levels E.buffer.levels) :
    letI : Fact (LogConcaveDensity f) := ⟨hf.1.1⟩
    let h : Disjoint D.toBlock.levels E.toBlock.levels := local_disjoint hbDE
    ∀ {y : ResidualRecord c.val D.toBlock E.toBlock h},
      (∃ s, 0 < pDE hf.1 c D E h s y) → 0 < k f E (extE D E y) y.1 := by
  dsimp only
  intro y hy
  obtain ⟨s, hs⟩ := hy
  let h := local_disjoint hbDE
  let Ds := twoBlocks D.toBlock E.toBlock h
  obtain ⟨w, hw, hr⟩ := record_point_of_positive hf.1 c D E h s y hs
  -- Transfer the local conditions to the residual exterior and read the second sum.
  have hfeas : localWeights E w ∈ Feasible f E (extE D E y) :=
    local_feasible_of_record c Ds E 1 rfl (by
      intro a ha
      fin_cases a
      · exact hbDE.symm.mono_right (subset_buffer D)
      · exact (ha rfl).elim) y.2 hw (fun x => congrFun hr (.inr x))
  have hsum : blockSum E w = y.1 := by
    rw [blockSum_eq_levels]
    exact congrFun hr (.inl 1)
  rw [← hsum]
  exact local_sum_pos hf E _ ⟨_, hfeas⟩

/-- A positive joint record in `eq:ratio` also puts its first sum in the positive
local-kernel interval used by `eq:positive`. -/
theorem positive_first_sum (hf : Normalized f) (c : Cell f b hn)
    (D E : LocalBlock c.val) (hbDE : Disjoint D.buffer.levels E.buffer.levels) :
    letI : Fact (LogConcaveDensity f) := ⟨hf.1.1⟩
    let h : Disjoint D.toBlock.levels E.toBlock.levels := local_disjoint hbDE
    ∀ {y : ResidualRecord c.val D.toBlock E.toBlock h},
      ∀ s : ℝ, 0 < pDE hf.1 c D E h s y → 0 < k f D (extD D E y) s := by
  dsimp only
  intro y s hs
  let h := local_disjoint hbDE
  let Ds := twoBlocks D.toBlock E.toBlock h
  obtain ⟨w, hw, hr⟩ := record_point_of_positive hf.1 c D E h s y hs
  -- Transfer the local conditions to the residual exterior and read the first sum.
  have hfeas : localWeights D w ∈ Feasible f D (extD D E y) :=
    local_feasible_of_record c Ds D 0 rfl (by
      intro a ha
      fin_cases a
      · exact (ha rfl).elim
      · exact hbDE.mono_right (subset_buffer E)) y.2 hw (fun x => congrFun hr (.inr x))
  have hsum : blockSum D w = s := by
    rw [blockSum_eq_levels]
    exact congrFun hr (.inl 0)
  rw [← hsum]
  exact local_sum_pos hf D _ ⟨_, hfeas⟩

private instance uniformCube_probability {π : Rep b hn} (D : LocalBlock π) :
    IsProbabilityMeasure (uniformCube D) where
  measure_univ := by
    unfold uniformCube
    rw [Measure.pi_univ]
    have he := MeasurableEmbedding.subtypeVal
      (measurableSet_Ioo : MeasurableSet (Ioo (0 : ℝ) 1))
    simp only [he.comap_apply _ univ, Subtype.coe_image_univ, Real.volume_Ioo,
      sub_zero, ENNReal.ofReal_one, Finset.prod_const_one]

private theorem measurable_fillSum_fixed {π : Rep b hn} (D : LocalBlock π) (s : ℝ) :
    Measurable (QuantileChart.fillSum D s) := by
  apply Measurable.of_eval
  intro i
  unfold QuantileChart.fillSum
  simp only [Function.comp_apply]
  refine Fin.cases ?_ (fun j => ?_) (i.cast (by have := D.two; omega))
  · simpa only [Fin.cons_zero] using
      (show Measurable (fun v : V (Fin (D.length - 1)) => s - ∑ j, v j) from
        measurable_const.sub (Finset.measurable_sum _ fun j _ => measurable_pi_apply j))
  · simpa only [Fin.cons_succ] using (measurable_pi_apply j : Measurable fun v : V _ => v j)

section Pair

variable (hf : Normalized f) (c : Cell f b hn) (D E : LocalBlock c.val)
variable (hbDE : Disjoint D.buffer.levels E.buffer.levels)

local notation "Y" => ResidualRecord c.val D.toBlock E.toBlock (local_disjoint hbDE)

private theorem buffer_first (a : Fin 2) (ha : a ≠ 0) :
    Disjoint D.buffer.levels
      ((twoBlocks D.toBlock E.toBlock (local_disjoint hbDE)).val a).levels := by
  fin_cases a
  · exact (ha rfl).elim
  · exact hbDE.mono_right (subset_buffer E)

private def strictIndicator (y : Y) (w : V (Fin D.length) × V (Fin E.length)) : ℝ≥0∞ :=
  if pairField y w.1 w.2 ∈ Strict f b c.val then 1 else 0

include hf in
private theorem measurable_strictIndicator (y : Y) :
    Measurable (strictIndicator c D E hbDE y) := by
  have hc := (cell_law (hb := ⟨c.val.val.endpoint, c.val.property.1⟩) hf.1 c).1
  exact measurable_const.indicator (hc.preimage (measurable_pairField y))

variable [Fact (LogConcaveDensity f)]

private def retainedDensity (y : Y) : ℝ≥0∞ :=
  (∏ x, ENNReal.ofReal (f (y.2 x))) / μ f (Strict f b c.val)

omit [Fact (LogConcaveDensity f)] in
include hf in
private theorem retainedDensity_finite (y : Y) :
    retainedDensity c D E hbDE y ≠ ⊤ := by
  have hprod : (∏ x, ENNReal.ofReal (f (y.2 x))) ≤ 1 :=
    Finset.prod_le_one fun x _ => normalized_site_cap hf _
  exact ENNReal.div_ne_top (ne_top_of_le_ne_top ENNReal.one_ne_top hprod) c.property.ne'

private def quantileIndicator (y : Y) (s : Sums f D (extD D E y))
    (t : Sums f E (extE D E y)) (u : Quantiles D × Quantiles E) : ℝ≥0∞ :=
  strictIndicator c D E hbDE y
    ((quantile hf D).weights (extD D E y) s u.1, (quantile hf E).weights (extE D E y) t u.2)

private theorem measurable_weights {π : Rep b hn} {B : LocalBlock π}
    (τ : QuantileChart f B) (e : Ext B) (s : Sums f B e) :
    Measurable (τ.weights e s) :=
  measurable_subtypeVal.comp ((τ.fiber e).symm.measurable.comp
    (measurable_const.prodMk measurable_id))

omit [Fact (LogConcaveDensity f)] in
include hf in
private theorem measurable_sliceDensity {π : Rep b hn} (B : LocalBlock π)
    (e : Ext B) :
    Measurable ((Feasible f B e).indicator
      (fun w => ∏ i, ENNReal.ofReal (f (w i)))) :=
  (Finset.measurable_prod _ fun i _ => (hf.1.1.1.comp (measurable_pi_apply i)).ennreal_ofReal)
    |>.indicator (isOpen_feasible hf.1 B e).measurableSet

include hf in
private theorem cellPDF_pair_factor (y : Y) (w : V (Fin D.length)) (v : V (Fin E.length))
    (aD aE : ℝ≥0∞) (haD : aD ≠ 0) (haD' : aD ≠ ⊤) (haE : aE ≠ 0) (haE' : aE ≠ ⊤) :
    cellPDF hf.1 c (pairField y w v) =
      aD * ((aE * retainedDensity c D E hbDE y) *
        ((Feasible f D (extD D E y)).indicator (fun a => ∏ i, ENNReal.ofReal (f (a i))) w / aD *
          ((Feasible f E (extE D E y)).indicator (fun a => ∏ i, ENNReal.ofReal (f (a i))) v / aE) *
          strictIndicator c D E hbDE y (w, v))) := by
  let C := retainedDensity c D E hbDE y
  change pπ c (pairField y w v) = _
  by_cases hp : pairField y w v ∈ Strict f b c.val
  · -- A strict field already satisfies both sets of local conditions.
    obtain ⟨hw, hv, hr⟩ := pairField_coordinates y w v
    let Ds := twoBlocks D.toBlock E.toBlock (local_disjoint hbDE)
    have hfeasD : w ∈ Feasible f D (extD D E y) := hw ▸ local_feasible_of_record c Ds D 0 rfl
      (buffer_first c D E hbDE) y.2 hp hr
    have hfeasE : v ∈ Feasible f E (extE D E y) := hv ▸ local_feasible_of_record c Ds E 1 rfl (by
      intro j hj
      fin_cases j
      · exact hbDE.symm.mono_right (subset_buffer D)
      · exact (hj rfl).elim) y.2 hp hr
    rw [pπ, indicator_of_mem hp, pairField_density, indicator_of_mem hfeasD, indicator_of_mem hfeasE]
    simp only [strictIndicator, ite_eq_left hp, mul_one]
    calc
      _ = (∏ i, ENNReal.ofReal (f (w i))) * (∏ j, ENNReal.ofReal (f (v j))) * C := by
        simp only [C, retainedDensity, div_eq_mul_inv, mul_assoc]
      _ = _ := by
        symm
        calc
          _ = (aD * ((∏ i, ENNReal.ofReal (f (w i))) / aD)) *
              (aE * ((∏ j, ENNReal.ofReal (f (v j))) / aE)) * C := by change _ = _ * _ * retainedDensity c D E hbDE y; ac_rfl
          _ = _ := by rw [ENNReal.mul_div_cancel haD haD',
                          ENNReal.mul_div_cancel haE haE']
  · simp only [pπ, indicator_of_notMem hp, strictIndicator, ite_eq_right hp, mul_zero]

private def normalizedSlice {π : Rep b hn} (B : LocalBlock π) (e : Ext B)
    (s : Sums f B e) (v : V (Fin (B.length - 1))) : ℝ≥0∞ :=
  (Feasible f B e).indicator (fun w => ∏ i, ENNReal.ofReal (f (w i)))
    (QuantileChart.fillSum B s.val v) / ENNReal.ofReal (k f B e s.val)

include hf in
private theorem measurable_normalizedSlice {π : Rep b hn} (B : LocalBlock π)
    (e : Ext B) (s : Sums f B e) : Measurable (normalizedSlice B e s) :=
  ((measurable_sliceDensity hf B e).comp (measurable_fillSum_fixed B s.val)).div_const _

private theorem product_quantile_lintegral (y : Y) (s : Sums f D (extD D E y))
    (t : Sums f E (extE D E y)) :
    (∫⁻ u, quantileIndicator hf c D E hbDE y s t u ∂(uniformCube D).prod (uniformCube E)) =
      ∫⁻ z : V (Fin (D.length - 1)) × V (Fin (E.length - 1)),
        normalizedSlice D (extD D E y) s z.1 * normalizedSlice E (extE D E y) t z.2 *
          strictIndicator c D E hbDE y
            (QuantileChart.fillSum D s.val z.1, QuantileChart.fillSum E t.val z.2) := by
  let eD := extD D E y
  let eE := extE D E y
  let wD := (quantile hf D).weights eD s
  let wE := (quantile hf E).weights eE t
  let fillD := QuantileChart.fillSum D s.val
  let fillE := QuantileChart.fillSum E t.val
  let φ := strictIndicator c D E hbDE y
  let νD := (volume : Measure (V (Fin (D.length - 1)))).withDensity (normalizedSlice D eD s)
  let νE := (volume : Measure (V (Fin (E.length - 1)))).withDensity (normalizedSlice E eE t)
  have hD : (uniformCube D).map wD = νD.map fillD :=
    QuantileChart.weights_fixed_sum_law hf (quantile hf D) eD s
  have hE : (uniformCube E).map wE = νE.map fillE :=
    QuantileChart.weights_fixed_sum_law hf (quantile hf E) eE t
  -- Apply the fixed-sum law for each chart and take the product of the two laws.
  have hmD : Measurable fillD := measurable_fillSum_fixed D s.val
  have hmE : Measurable fillE := measurable_fillSum_fixed E t.val
  have hmwD : Measurable wD := measurable_weights (quantile hf D) eD s
  have hmwE : Measurable wE := measurable_weights (quantile hf E) eE t
  have hdD := measurable_normalizedSlice hf D eD s
  have hdE := measurable_normalizedSlice hf E eE t
  have hφ : Measurable φ := measurable_strictIndicator hf c D E hbDE y
  let : SFinite νE := by dsimp [νE]; infer_instance
  have hprod := congrArg₂ Measure.prod hD hE
  rw [map_prod_map _ _ hmwD hmwE, map_prod_map _ _ hmD hmE] at hprod
  change (∫⁻ u, φ (Prod.map wD wE u) ∂_) = _
  rw [← lintegral_map hφ (hmwD.prodMap hmwE), hprod, lintegral_map hφ (hmD.prodMap hmE)]
  change (∫⁻ z, φ (Prod.map fillD fillE z) ∂νD.prod νE) = _
  rw [show νD.prod νE = volume.withDensity
    (fun z => normalizedSlice D eD s z.1 * normalizedSlice E eE t z.2) from
      prod_withDensity hdD hdE]
  exact lintegral_withDensity_eq_lintegral_mul _
    ((hdD.comp measurable_fst).mul (hdE.comp measurable_snd)) (hφ.comp (hmD.prodMap hmE))

private theorem recordDensity_quantile (y : Y) (s : Sums f D (extD D E y))
    (ht : 0 < k f E (extE D E y) y.1) :
    let t : Sums f E (extE D E y) := ⟨y.1, ht⟩
    recordDensity (cellPDF hf.1 c) c.val
        (twoBlocks D.toBlock E.toBlock (local_disjoint hbDE)) (insertPair s.val y) =
      ENNReal.ofReal (k f D (extD D E y) s.val) *
        ((ENNReal.ofReal (k f E (extE D E y) t.val) * retainedDensity c D E hbDE y) *
          ∫⁻ u, quantileIndicator hf c D E hbDE y s t u ∂(uniformCube D).prod (uniformCube E)) := by
  let t : Sums f E (extE D E y) := ⟨y.1, ht⟩
  let aD := ENNReal.ofReal (k f D (extD D E y) s.val)
  let aE := ENNReal.ofReal (k f E (extE D E y) t.val)
  let C := retainedDensity c D E hbDE y
  let fillD := QuantileChart.fillSum D s.val
  let fillE := QuantileChart.fillSum E t.val
  let ing (z : V (Fin (D.length - 1)) × V (Fin (E.length - 1))) :=
    normalizedSlice D (extD D E y) s z.1 * normalizedSlice E (extE D E y) t z.2 *
      strictIndicator c D E hbDE y (fillD z.1, fillE z.2)
  have hdD := measurable_normalizedSlice hf D (extD D E y) s
  have hdE := measurable_normalizedSlice hf E (extE D E y) t
  have hfill := (measurable_fillSum_fixed D s.val).prodMap (measurable_fillSum_fixed E t.val)
  have hing : Measurable ing := ((hdD.comp measurable_fst).mul (hdE.comp measurable_snd)).mul
    ((measurable_strictIndicator hf c D E hbDE y).comp hfill)
  -- Reorder the actual omitted coordinates and factor out the two sum densities and the exterior.
  let X := V (Fin (D.length - 1)) × V (Fin (E.length - 1))
  let U := (uniformCube D).prod (uniformCube E)
  let Q : ℝ≥0∞ := ∫⁻ u, quantileIndicator hf c D E hbDE y s t u ∂U
  have hchart : Q = ∫⁻ z : X, ing z := product_quantile_lintegral hf c D E hbDE y s t
  let P := cellPDF hf.1 c
  let Ds := twoBlocks D.toBlock E.toBlock (local_disjoint hbDE)
  have hrecord : recordDensity P c.val Ds (insertPair s.val y) =
      ∫⁻ z : X, P (pairField y (fillD z.1) (fillE z.2)) :=
    recordDensity_pair P s.val y
  have hfactor (z : X) : P (pairField y (fillD z.1) (fillE z.2)) = aD * ((aE * C) * ing z) :=
    cellPDF_pair_factor hf c D E hbDE y (fillD z.1) (fillE z.2) aD aE
      (ENNReal.ofReal_pos.mpr s.property).ne' ENNReal.ofReal_ne_top
      (ENNReal.ofReal_pos.mpr ht).ne' ENNReal.ofReal_ne_top
  have hconst : (∫⁻ z : X, aD * ((aE * C) * ing z)) = aD * ((aE * C) * ∫⁻ z : X, ing z) := by
    have hm : Measurable (fun z : X => (aE * C) * ing z) := measurable_const.mul hing
    exact (lintegral_const_mul aD hm).trans
      (congrArg (aD * ·) (lintegral_const_mul (aE * C) hing))
  exact hrecord.trans ((lintegral_congr hfactor).trans
    (hconst.trans (congrArg (fun q => aD * ((aE * C) * q)) hchart.symm)))

private theorem gap_change_exterior {π : Rep b hn} (B : LocalBlock π) (g : Exc π)
    (e e' : Ext B) (w w' : V (Fin B.length)) :
    gap g (assemble e w') - gap g (assemble e w) =
      gap g (assemble e' w') - gap g (assemble e' w) := by
  have hchange (x : Site d n) :
      assemble e w' x - assemble e w x = assemble e' w' x - assemble e' w x := by
    by_cases hx : ∃ i, π.val.scoredSite (B.toBlock.index i) = x
    · simp only [assemble, dite_eq_left hx]
    · simp only [assemble, dite_eq_right hx, sub_self]
  rw [excursion_gap_sum g (assemble e w'), excursion_gap_sum g (assemble e w),
    excursion_gap_sum g (assemble e' w'), excursion_gap_sum g (assemble e' w),
    add_sub_add_left_eq_sub, add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib,
    ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ => by
    linear_combination hchange (π.val.scoredSite i) - hchange (g.val.val.scoredSite i)

private theorem pairField_strict_mono (y : Y) (s s' : Sums f D (extD D E y)) (hs : s ≤ s')
    (u : Quantiles D) (v : V (Fin E.length)) :
    pairField y ((quantile hf D).weights (extD D E y) s u) v ∈ Strict f b c.val →
    pairField y ((quantile hf D).weights (extD D E y) s' u) v ∈ Strict f b c.val := by
  intro hw
  let τ := quantile hf D
  let e := extD D E y
  let a := τ.weights e s u
  let a' := τ.weights e s' u
  let w := pairField y a v
  let w' := pairField y a' v
  let e' := exterior D (pairField y (0 : V (Fin D.length)) v)
  have ha' : a' ∈ Feasible f D e := ((τ.fiber e).symm (s', u)).property
  have hassemble : assemble e' a = w := pairField_assemble y a 0 v
  have hassemble' : assemble e' a' = w' := pairField_assemble y a' 0 v
  change w ∈ Strict f b c.val at hw
  change w' ∈ Strict f b c.val
  -- The new active weights stay in the open support, and exterior sites stay fixed.
  refine ⟨fun x => ?_, (excursion_rule c.val w').mpr ?_⟩
  · by_cases hx : ∃ i, c.val.val.scoredSite (D.toBlock.index i) = x
    · rw [← hassemble', assemble, dite_eq_left hx]
      exact ha'.1 _
    · have hsame : w' x = w x := by
        rw [← hassemble', ← hassemble, assemble, assemble, dite_eq_right hx, dite_eq_right hx]
      exact hsame.symm ▸ hw.1 x
  · intro g
    have hpos := (excursion_rule c.val w).mp hw.2 g
    by_cases hI : I g ⊆ D.buffer.levels
    · by_cases hmeet : Disjoint (I g) D.levels
      · -- Disjoint excursions read only sites with unchanged weights.
        have hgap : gap g w' = gap g w := by
          apply gap_eq_on_levels
          intro x i hi hlevel
          have hx : ¬ ∃ j, c.val.val.scoredSite (D.toBlock.index j) = x := by
            rintro ⟨j, hj⟩
            have heq : D.toBlock.index j = i :=
              Fin.ext (by rw [← scoredSite_level c.val.val _, hj, hlevel])
            exact Finset.disjoint_left.mp hmeet hi
              (heq ▸ (D.levels.orderIsoOfFin rfl j).property)
          rw [← hassemble', ← hassemble, assemble, assemble, dite_eq_right hx, dite_eq_right hx]
        exact hgap.symm ▸ hpos
      · -- Local excursions are enforced by the first chart on the residual exterior.
        have hg : g ∈ D.localExcursions := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hI, hmeet⟩
        obtain ⟨hwD, _, hr⟩ := pairField_coordinates y a' v
        have hgap : gap g (assemble e (localWeights D w')) = gap g w' :=
          local_gap_eq_of_record c _ D 0 rfl (buffer_first c D E hbDE) y.2 hr g hI
        rw [hwD] at hgap
        exact hgap ▸ ha'.2 g hg
    · -- Exterior excursions use the same increment even when the second block has nonzero weights.
      have hbound := (exterior_gap_lift τ g hI e s s' hs u).1
      have hchange := gap_change_exterior D g e' e a a'
      rw [hassemble, hassemble'] at hchange
      exact hpos.trans_le (sub_nonneg.mp (hchange.symm ▸ hbound))

end Pair

/-- On each residual fiber the density ratio in eq:ratio is nondecreasing and bounded above. -/
theorem ratio_monotone (hf : Normalized f) (c : Cell f b hn)
    (D E : LocalBlock c.val) (hbDE : Disjoint D.buffer.levels E.buffer.levels) :
    letI : Fact (LogConcaveDensity f) := ⟨hf.1.1⟩
    let h : Disjoint D.toBlock.levels E.toBlock.levels := local_disjoint hbDE
    ∀ y : ResidualRecord c.val D.toBlock E.toBlock h,
      let q := fun s : Sums f D (extD D E y) =>
        pDE hf.1 c D E h s.val y / k f D (extD D E y) s.val
      Monotone q ∧ ∃ M : ℝ, ∀ s, q s ≤ M := by
  let : Fact (LogConcaveDensity f) := ⟨hf.1.1⟩
  dsimp only
  intro y
  let q := fun s : Sums f D (extD D E y) =>
    pDE hf.1 c D E (local_disjoint hbDE) s.val y / k f D (extD D E y) s.val
  change Monotone q ∧ ∃ M : ℝ, ∀ s, q s ≤ M
  by_cases ht : 0 < k f E (extE D E y) y.1
  · let t : Sums f E (extE D E y) := ⟨y.1, ht⟩
    let B := ENNReal.ofReal (k f E (extE D E y) y.1) * retainedDensity c D E hbDE y
    let U := (uniformCube D).prod (uniformCube E)
    let J (s : Sums f D (extD D E y)) := ∫⁻ u, quantileIndicator hf c D E hbDE y s t u ∂U
    -- Cancel the first sum density on its positive domain.
    have hq (s : Sums f D (extD D E y)) : q s = (B * J s).toReal := by
      change (recordDensity (cellPDF hf.1 c) c.val
          (twoBlocks D.toBlock E.toBlock (local_disjoint hbDE)) (insertPair s.val y)).toReal /
        k f D (extD D E y) s.val = _
      rw [recordDensity_quantile hf c D E hbDE y s ht, ENNReal.toReal_mul,
        ENNReal.toReal_ofReal s.property.le, mul_div_cancel_left₀ _ s.property.ne']
    -- Each indicator is at most one and the quantile product is a probability measure.
    have hJ (s) : J s ≤ 1 := by
      calc
        J s ≤ ∫⁻ _ : Quantiles D × Quantiles E, (1 : ℝ≥0∞) ∂U :=
          lintegral_mono fun u => by
            unfold quantileIndicator strictIndicator
            split <;> simp only [le_rfl, zero_le]
        _ = 1 := by rw [lintegral_const, measure_univ, mul_one]
    have hB : B ≠ ⊤ :=
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top (retainedDensity_finite hf c D E hbDE y)
    have hfin (s) : B * J s ≠ ⊤ :=
      ENNReal.mul_ne_top hB (ne_top_of_le_ne_top ENNReal.one_ne_top (hJ s))
    refine ⟨?_, B.toReal, fun s => ?_⟩
    · intro s s' hs
      rw [hq, hq, ENNReal.toReal_le_toReal (hfin s) (hfin s')]
      apply mul_le_mul_right
      -- At fixed quantiles the surviving strict-cell indicators can only increase.
      apply lintegral_mono
      intro u
      unfold quantileIndicator strictIndicator
      split
      · rename_i hw
        rw [ite_eq_left (pairField_strict_mono hf c D E hbDE y s s' hs u.1 _ hw)]
      · exact zero_le
    · rw [hq, ENNReal.toReal_le_toReal (hfin s) hB]
      exact mul_le_of_le_one_right' (hJ s)
  · -- A nonpositive second-block kernel rules out every positive joint density on this fiber.
    have hz (s : Sums f D (extD D E y)) : q s = 0 := by
      have hnonneg : 0 ≤ pDE hf.1 c D E (local_disjoint hbDE) s.val y := ENNReal.toReal_nonneg
      have hzero := le_antisymm
        (le_of_not_gt fun hp => ht (positive_residual_sum hf c D E hbDE ⟨s.val, hp⟩)) hnonneg
      exact show pDE hf.1 c D E (local_disjoint hbDE) s.val y / _ = 0 by rw [hzero, zero_div]
    exact ⟨fun s s' _ => by rw [hz s, hz s'], 0, fun s => by rw [hz s]⟩

end

end VarianceBound.Fluctuation
