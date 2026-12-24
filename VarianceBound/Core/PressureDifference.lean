module

public import VarianceBound.Common.PlanDefs3
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Measure.TotalVariation.Basic
import Mathlib.MeasureTheory.Order.Group.Lattice
import VarianceBound.Comparison.Distances
import VarianceBound.Core.PressureDifferenceAux
import VarianceBound.Core.QuantileChartLaw
import VarianceBound.Core.RegularScale
import VarianceBound.Core.StopRate
import VarianceBound.Core.StoppedTransport
import VarianceBound.Core.StoppedTransportAux

@[expose] public section

open MeasureTheory Measure Filter Set
open scoped BigOperators Classical ENNReal NNReal Topology

namespace VarianceBound.Fluctuation

noncomputable section

section

variable {d n : ℕ} {b : Reward d n} {hn : 1 ≤ n} {f : ℝ → ℝ}

private theorem blockSum_eq_sum_levels (π : Rep b hn) (D : LocalBlock π) (w : W d n) :
    blockSum D w = ∑ i ∈ D.toBlock.levels, w (π.val.scoredSite i) := by
  calc
    _ = ∑ i : D.toBlock.levels, w (π.val.scoredSite i.val) :=
      (D.toBlock.levels.orderIsoOfFin (rfl : D.toBlock.levels.card = D.length)).sum_comp
        (fun i => w (π.val.scoredSite i.val))
    _ = _ := Finset.sum_coe_sort D.toBlock.levels (fun i => w (π.val.scoredSite i))

private theorem pair_record_measurable (π : Rep b hn) (D E : Block n)
    (h : Disjoint D.levels E.levels) : Measurable (pairRecord π D E h) := by
  apply Measurable.of_eval
  intro j
  cases j with
  | inl i => exact Finset.measurable_sum _ fun x _ => measurable_pi_apply _
  | inr x => exact measurable_pi_apply x.val

end

private theorem tvDist_map_restrict {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) [IsFiniteMeasure μ]
    {H : Set α} (hH : MeasurableSet H) {g : α → β} (hg : Measurable g) :
    tvDist ((μ.restrict H).map g) (μ.map g) = mass μ Hᶜ := by
  rw [tvDist_of_le (Measure.map_mono Measure.restrict_le_self hg),
    Measure.real, Measure.real, Measure.map_apply hg MeasurableSet.univ,
    Measure.map_apply hg MeasurableSet.univ, preimage_univ, restrict_apply_univ]
  have h := measure_add_measure_compl hH (μ := μ)
  apply_fun ENNReal.toReal at h
  rw [ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)] at h
  rw [mass, ← h, add_sub_cancel_left]

private theorem ratio_record_variation {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {m : Measure α} [IsFiniteMeasure m]
    {g : α → β} (hg : Measurable g) {r : β → ℝ≥0∞} (hr : Measurable r)
    (hfin : (∫⁻ w, r (g w) ∂m) ≠ ⊤) :
    Integrable (fun w => |(r (g w)).toReal - 1|) m ∧
      (∫ w, |(r (g w)).toReal - 1| ∂m) =
        tvDist (m.map g) ((m.withDensity (r ∘ g)).map g) := by
  have hSource := integrable_toReal_of_lintegral_ne_top (hr.comp hg).aemeasurable hfin
  have hrInt : Integrable r (m.map g) :=
    ⟨hr.aestronglyMeasurable, hasFiniteIntegral_iff_eNorm.mpr (by
      simpa only [eNorm_eq_self, lintegral_map hr hg] using hfin.lt_top)⟩
  -- The output record retains the complete ratio and therefore the full variation.
  have hPush : (m.withDensity (r ∘ g)).map g = (m.map g).withDensity r := by
    ext H hH
    rw [Measure.map_apply hg hH, withDensity_apply _ (hg hH), withDensity_apply _ hH,
      setLIntegral_map hH hr hg]
    rfl
  refine ⟨(hSource.sub (integrable_const 1)).abs, ?_⟩
  rw [hPush, tvDist_comm, tvDist_withDensity_self_eq_integral hrInt,
    integral_map (f := fun x => |1 - (r x).toReal|) hg.aemeasurable
      ((measurable_const.sub hr.ennreal_toReal).abs.aestronglyMeasurable)]
  simp only [abs_sub_comm]

-- The stopped-transport statements use the same universe name for each move statement.
/-- The successful-move error in `eq:small-jac`, using `stopped_transport`,
`move_local_sum` and `move_at_inactive`. -/
theorem small_jac_of_deps.{u_1}
    (h_stopped_transport : ∀ {d n : ℕ} {b : Reward d n} {hn : 1 ≤ n} {f : ℝ → ℝ}
      (hf : Normalized f) (c : Cell f b hn) (G : PairGeometry n),
      Nonempty (Transport hf c G) ∧ Subsingleton (Transport hf c G))
    (h_move_local_sum : ∀ {d n : ℕ} {b : Reward d n} {hn : 1 ≤ n}
      {π : Rep b hn} {f : ℝ → ℝ} {Jx : Type u_1}
      (hf : Normalized f) [Fintype Jx]
      (M : MoveFamily π Jx) (w : {w : W d n // M.Window hf w})
      (u : ℝ) (hu : u ∈ Icc (0 : ℝ) 1) (j : Jx),
      blockSum (M.block j) (M.at hf w u hu) = blockSum (M.block j) w.val + u * M.shift j)
    (h_move_at_inactive : ∀ {d n : ℕ} {b : Reward d n} {hn : 1 ≤ n}
      {π : Rep b hn} {f : ℝ → ℝ} {Jx : Type u_1}
      (hf : Normalized f) [Fintype Jx]
      (M : MoveFamily π Jx) (w : {w : W d n // M.Window hf w})
      (u : ℝ) (hu : u ∈ Icc (0 : ℝ) 1) (x : Site d n)
      (_hx : ¬ ∃ j : Jx, ∃ i : Fin (M.block j).length,
        π.val.scoredSite ((M.block j).toBlock.index i) = x),
      M.at hf w u hu x = w.val x)
    {d n : ℕ} {b : Reward d n} {hn : 1 ≤ n} {f : ℝ → ℝ}
    (hf : Normalized f) (c : Cell f b hn) (G : PairGeometry n)
    (h : ℝ) (_hh : 0 < h) :
    letI : Fact (LogConcaveDensity f) := ⟨hf.1.1⟩
    let m := ((Pπ c).restrict (U_success hf c G h)).comap Subtype.val
    let a := fun w : U_success hf c G h => |(R hf c G h w).toReal-1|
    Integrable a m ∧
      (∫ w, a w ∂m) ≤ 2 * U_bal hf.1 c G.D.toBlock G.E.toBlock G.disjoint h +
        mass (Pπ c) (U_success hf c G h)ᶜ + mass (Pπ c) (U_success hf c G (-h))ᶜ := by
  let : Fact (LogConcaveDensity f) := ⟨hf.1.1⟩
  obtain ⟨⟨τ⟩, _⟩ := h_stopped_transport hf c G
  let μ := Pπ c
  let U := U_success hf c G h
  let V := U_success hf c G (-h)
  let m : Measure U := (μ.restrict U).comap Subtype.val
  let m' : Measure V := (μ.restrict V).comap Subtype.val
  let T := τ.T h
  let ρ := R hf c G h
  let D := G.D.toBlock
  let E := G.E.toBlock
  let v := balDir c.val D E G.disjoint
  let Y₀ := pairRecord c.val D E G.disjoint
  let Y := Y₀ ∘ (incl c)
  let S := fun w => Y w + h • v.vec
  let g := fun w : U => Y (T w).val
  have hY₀ : Measurable Y₀ := pair_record_measurable _ _ _ _
  have hY : Measurable Y := hY₀.comp measurable_subtypeVal
  have hS : Measurable S := hY.add_const _
  have hg : Measurable g := hY.comp (measurable_subtypeVal.comp T.measurable)
  -- The successful endpoint has the two shifted sums and all other record entries fixed.
  have hshift (w : U) : g w = S w.val := by
    let M := pairMove c.val G h
    let x : {x : W d n // M.Window hf x} := ⟨w.val.val, w.property.choose⟩
    have hz : (T w).val.val = M.at hf x 1 (by simp) := τ.apply_T h w
    change Y₀ (T w).val.val = Y₀ w.val.val + h • v.vec
    rw [hz, show v.vec = balVec c.val D E G.disjoint from directionFor_vec _ _]
    have hBlock (j : Fin 2) :
        (M.block j).toBlock = (twoBlocks D E G.disjoint).val j := by
      fin_cases j <;> rfl
    funext j
    cases j with
    | inl j =>
      have hs := h_move_local_sum hf M.liftIndex
        (MoveFamily.liftInput hf M x)
        1 (by simp) ⟨j⟩
      rw [M.at_liftIndex hf x 1 (by simp)] at hs
      change blockSum (M.block j) (M.at hf x 1 (by simp)) =
        blockSum (M.block j) x.val + 1 * M.shift j at hs
      rw [blockSum_eq_sum_levels, blockSum_eq_sum_levels, hBlock] at hs
      fin_cases j <;>
        simpa [Y₀, pairRecord, record, balVec, sumVec, M, pairMove, D, E] using hs
    | inr x' =>
      have hinactive : ¬ ∃ j, ∃ i : Fin (M.block j).length,
          c.val.val.scoredSite ((M.block j).toBlock.index i) = x'.val := by
        rintro ⟨j, i, hi⟩
        apply x'.property j ((M.block j).toBlock.index i) _ hi
        rw [← hBlock j]
        exact (((M.block j).toBlock.levels.orderIsoOfFin rfl) i).property
      have hs := h_move_at_inactive hf M.liftIndex
        (MoveFamily.liftInput hf M x)
        1 (by simp) x'.val (fun ⟨a, i, hi⟩ => hinactive ⟨a.down, i, hi⟩)
      rw [M.at_liftIndex hf x 1 (by simp)] at hs
      change M.at hf x 1 (by simp) x'.val = x.val x'.val at hs
      simpa [Y₀, record, balVec, sumVec] using hs
  -- The image law transports the weighted input to the reverse success measure.
  have hLaw : (m.withDensity ρ).map T = m' := by
    ext H hH
    rw [Measure.map_apply T.measurable hH, withDensity_apply _ (T.measurable hH)]
    change _ = (μ.restrict V).comap Subtype.val H
    rw [Measure.comap_apply _ Subtype.val_injective
      (fun A hA => (MeasurableEmbedding.subtypeVal (τ.measurable_U (-h))).measurableSet_image.mpr hA) _
      hH, restrict_apply ((MeasurableEmbedding.subtypeVal
        (τ.measurable_U (-h))).measurableSet_image.mpr hH),
      inter_eq_left.mpr (Subtype.coe_image_subset _ _)]
    have h := τ.image_law h (T ⁻¹' H) (T.measurable hH)
    rw [Set.image_preimage_eq H T.surjective] at h
    exact h.symm
  have hfinite : (∫⁻ w, ρ w ∂m) ≠ ⊤ := by
    have hm := congrArg (fun ν : Measure V => ν univ) hLaw
    rw [Measure.map_apply T.measurable MeasurableSet.univ, preimage_univ,
      withDensity_apply _ MeasurableSet.univ, restrict_univ] at hm
    rw [hm]
    exact measure_ne_top _ _
  obtain ⟨r, hr, hr_eq⟩ := τ.ratio_record h
  have hrw : ρ = r ∘ g := funext hr_eq
  have hvar := ratio_record_variation hg hr (hrw ▸ hfinite)
  change Integrable (fun w => |((r ∘ g) w).toReal - 1|) m ∧
    (∫ w, |((r ∘ g) w).toReal - 1| ∂m) =
      tvDist (m.map g) ((m.withDensity (r ∘ g)).map g) at hvar
  rw [← hrw] at hvar
  have hμ₁ : m.map g = (μ.restrict U).map S := by
    rw [show g = S ∘ Subtype.val from funext hshift, ← Measure.map_map hS measurable_subtypeVal,
      map_comap_subtypeVal (τ.measurable_U h),
      restrict_restrict_of_subset (Subset.rfl : U ⊆ U)]
  have hμ₂ : (m.withDensity ρ).map g = (μ.restrict V).map Y := by
    rw [← show (Y ∘ (Subtype.val : V → Ωπ c)) ∘ T = g from rfl,
      ← Measure.map_map (hY.comp measurable_subtypeVal) T.measurable, hLaw,
      ← Measure.map_map hY measurable_subtypeVal, map_comap_subtypeVal (τ.measurable_U (-h)),
      restrict_restrict_of_subset (Subset.rfl : V ⊆ V)]
  -- Compare the full record laws, restoring each discarded mass once.
  let p := recordPDF (cellPDF hf.1 c) c.val (twoBlocks D E G.disjoint)
  have hp : μ.map Y = p.law := by
    have hb : ∃ z, b z ≠ ⊥ := ⟨c.val.val.endpoint, c.val.property.1⟩
    change μ.map (Y₀ ∘ incl c) = p.law
    have hIncl : Measurable (incl c) := measurable_subtypeVal
    rw [← Measure.map_map hY₀ hIncl, (cell_law (hb := hb) hf.1 c).2.1]
    exact (record_pdf (cellPDF hf.1 c) (cell_pdf_lc hf.1 c) _ _).2.2.2
  have htranslate : μ.map S = (translate p (h • v.vec)).law := by
    have hAdd : Measurable (fun x : PairRecord c.val D E G.disjoint => x + h • v.vec) :=
      measurable_id.add_const _
    rw [RecordCoordinates.translate_law, ← hp, Measure.map_map hAdd hY]
    rfl
  change Integrable (fun w => |(ρ w).toReal - 1|) m ∧
    (∫ w, |(ρ w).toReal - 1| ∂m) ≤ 2 * TV p (translate p (h • v.vec)) + mass μ Uᶜ + mass μ Vᶜ
  refine ⟨hvar.1, ?_⟩
  rw [hvar.2, hμ₁, hμ₂]
  calc
    tvDist ((μ.restrict U).map S) ((μ.restrict V).map Y) ≤
        tvDist ((μ.restrict U).map S) (μ.map S) +
          (tvDist (μ.map S) (μ.map Y) + tvDist (μ.map Y) ((μ.restrict V).map Y)) :=
      (tvDist_triangle _ (μ.map S) _).trans
        (add_le_add le_rfl (tvDist_triangle _ (μ.map Y) _))
    _ = _ := by
      rw [tvDist_map_restrict μ (τ.measurable_U h) hS,
        tvDist_comm (μ.map Y) ((μ.restrict V).map Y),
        tvDist_map_restrict μ (τ.measurable_U (-h)) hY, htranslate, hp, tvDist_comm,
        tvDist_law_eq]
      ring

private theorem ratio_eq_exp {d n : ℕ} {b : Reward d n} {hn : 1 ≤ n} {f : ℝ → ℝ}
    (hf : Normalized f) (c : Cell f b hn)
    (G : PairGeometry n) (h : ℝ) (w : U_success hf c G h) :
    letI : Fact (LogConcaveDensity f) := ⟨hf.1.1⟩
    let D := onPath c.val G.D
    let E := onPath c.val G.E
    let kD := k f D (exterior D w.val.val)
    let kE := k f E (exterior E w.val.val)
    let sD := blockSum D w.val.val
    let sE := blockSum E w.val.val
    (R hf c G h w).toReal =
      Real.exp (Real.log (kD (sD - h)) - Real.log (kD sD) +
        (Real.log (kE (sE + h)) - Real.log (kE sE))) := by
  let : Fact (LogConcaveDensity f) := ⟨hf.1.1⟩
  let D := onPath c.val G.D
  let E := onPath c.val G.E
  let kD := k f D (exterior D w.val.val)
  let kE := k f E (exterior E w.val.val)
  let sD := blockSum D w.val.val
  let sE := blockSum E w.val.val
  have hD : 0 < kD sD := strict_local_sum_pos hf c D w.val
  have hE : 0 < kE sE := strict_local_sum_pos hf c E w.val
  have hD' : 0 < kD (sD + -h) := by
    have hw := w.property.choose.2 1 (by simp) 0
    change 0 < kD (sD + 1 * -h) at hw
    simpa only [one_mul] using hw
  have hE' : 0 < kE (sE + h) := by
    have hw := w.property.choose.2 1 (by simp) 1
    change 0 < kE (sE + 1 * h) at hw
    simpa only [one_mul] using hw
  change (R hf c G h w).toReal = Real.exp
    (Real.log (kD (sD - h)) - Real.log (kD sD) + (Real.log (kE (sE + h)) - Real.log (kE sE)))
  rw [R, MoveFamily.ratio, Fin.prod_univ_two]
  change (ENNReal.ofReal (kD (sD + -h) / kD sD) *
    ENNReal.ofReal (kE (sE + h) / kE sE)).toReal = _
  rw [sub_eq_add_neg sD h, ENNReal.toReal_mul, ENNReal.toReal_ofReal (div_nonneg hD'.le hD.le),
    ENNReal.toReal_ofReal (div_nonneg hE'.le hE.le), Real.exp_add, Real.exp_sub, Real.exp_sub,
    Real.exp_log hD', Real.exp_log hD, Real.exp_log hE', Real.exp_log hE]

set_option linter.unusedVariables false in
/-- The pressure estimate in `eq:gdiff`, using `stopped_transport`, `move_local_sum`,
`move_at_active` and `move_at_inactive`, `quantile_chart`,
`stop_rate`, and `regular_rates`. -/
theorem pressure_diff_of_deps.{u_1}
    (h_stopped_transport : ∀ {d n : ℕ} {b : Reward d n} {hn : 1 ≤ n} {f : ℝ → ℝ}
      (hf : Normalized f) (c : Cell f b hn) (G : PairGeometry n),
      Nonempty (Transport hf c G) ∧ Subsingleton (Transport hf c G))
    (h_move_local_sum : ∀ {d n : ℕ} {b : Reward d n} {hn : 1 ≤ n}
      {π : Rep b hn} {f : ℝ → ℝ} {Jx : Type u_1}
      (hf : Normalized f) [Fintype Jx]
      (M : MoveFamily π Jx) (w : {w : W d n // M.Window hf w})
      (u : ℝ) (hu : u ∈ Icc (0 : ℝ) 1) (j : Jx),
      blockSum (M.block j) (M.at hf w u hu) = blockSum (M.block j) w.val + u * M.shift j)
    (h_move_at_inactive : ∀ {d n : ℕ} {b : Reward d n} {hn : 1 ≤ n}
      {π : Rep b hn} {f : ℝ → ℝ} {Jx : Type u_1}
      (hf : Normalized f) [Fintype Jx]
      (M : MoveFamily π Jx) (w : {w : W d n // M.Window hf w})
      (u : ℝ) (hu : u ∈ Icc (0 : ℝ) 1) (x : Site d n)
      (_hx : ¬ ∃ j : Jx, ∃ i : Fin (M.block j).length,
        π.val.scoredSite ((M.block j).toBlock.index i) = x),
      M.at hf w u hu x = w.val x)
    (h_move_at_active : ∀ {d n : ℕ} {b : Reward d n} {hn : 1 ≤ n}
      {π : Rep b hn} {f : ℝ → ℝ} {Jx : Type u_1}
      (hf : Normalized f) [Fintype Jx]
      (M : MoveFamily π Jx) (w : {w : W d n // M.Window hf w})
      (u : ℝ) (hu : u ∈ Icc (0 : ℝ) 1) (j : Jx) (i : Fin (M.block j).length)
      (x : Site d n) (_hx : π.val.scoredSite ((M.block j).toBlock.index i) = x),
      letI : Fact (LogConcaveDensity f) := ⟨hf.1.1⟩
      ∀ τ : QuantileChart f (M.block j),
        let D := M.block j
        let e := exterior D w.val
        let a := (τ.fiber e ⟨localWeights D w.val, w.property.1 j⟩).2
        let s : Sums f D e := ⟨blockSum D w.val + u * M.shift j, w.property.2 u hu j⟩
        M.at hf w u hu x = τ.weights e s a i)
    (h_quantile_chart : ∀ {d n : ℕ} {b : Reward d n} {hn : 1 ≤ n} {π : Rep b hn} {f : ℝ → ℝ}
      (hf : Normalized f) (D : LocalBlock π),
      letI : Fact (LogConcaveDensity f) := ⟨hf.1.1⟩
      Nonempty (QuantileChart f D) ∧ Subsingleton (QuantileChart f D))
    (h_stop_rate : ∀ {cH : Ioo (0 : ℝ) 1} (hB : Balance cH),
      ∃ C : ℝ, 0 < C ∧
        ∀ {d n : ℕ} {b : Reward d n} {hn : 1 ≤ n} {f : ℝ → ℝ}
          (hf : Normalized f) (c : Cell f b hn) (G : PairGeometry n) (ξ : ℝ),
          RegularAt hf.1 c G cH ξ →
          Filter.limsup (stopQuot hf c G) rightTime ≤ ((C*ξ*A_D hf.1 c G.P : ℝ) : EReal))
    (h_regular_rates : ∀ {cH : Ioo (0 : ℝ) 1}
      (hB : Balance cH),
      ∃ C : ℝ, 0 < C ∧ ∀ {d n : ℕ} {b : Reward d n} {hn : 1 ≤ n} {f : ℝ → ℝ}
        (hf : Normalized f) (c : Cell f b hn) (G : PairGeometry n)
        (ξ : ℝ), RegularAt hf.1 c G cH ξ →
        (∀ U ∈ Children G, A_D hf.1 c U ≤ C * A_D hf.1 c G.P) ∧
        (∀ U (hU : U ∈ Children G) U' (hU' : U' ∈ Children G) (hne : U ≠ U'),
          A_bal hf.1 c U U' (children_pairwise G hU hU' hne) ≤ ξ * A_D hf.1 c G.P) ∧
        A_bal hf.1 c G.D.toBlock G.E.toBlock G.disjoint ≤ ξ * A_D hf.1 c G.P)
    {cH : Ioo (0 : ℝ) 1} (hB : Balance cH) :
    ∃ C : ℝ, 0 < C ∧
    ∀ {d n : ℕ} {b : Reward d n} {hn : 1 ≤ n} {f : ℝ → ℝ}
      (hf : Normalized f) (c : Cell f b hn) (G : PairGeometry n) (ξ : ℝ),
      letI : Fact (LogConcaveDensity f) := ⟨hf.1.1⟩
      RegularAt hf.1 c G cH ξ →
      Integrable (pressureDiff hf c G) (Pπ c) ∧
        (∫ w, pressureDiff hf c G w ∂Pπ c) ≤ C*ξ*A_D hf.1 c G.P := by
  obtain ⟨C, hC, hStop⟩ := h_stop_rate hB
  obtain ⟨_, _, hRates⟩ := h_regular_rates hB
  refine ⟨C + 2, by linarith only [hC], ?_⟩
  intro d n b hn f hf c G ξ
  let : Fact (LogConcaveDensity f) := ⟨hf.1.1⟩
  intro hreg
  let D := onPath c.val G.D
  let E := onPath c.val G.E
  let μ := Pπ c
  let Λ := ξ * A_D hf.1 c G.P
  have hΛ : 0 ≤ Λ := mul_nonneg hreg.1.le (A_D_pos hf.1 c G.P).le
  obtain ⟨⟨τ⟩, _⟩ := h_stopped_transport hf c G
  have hBal := (hRates hf c G ξ hreg).2.2
  have hlimStop := hStop hf c G ξ hreg
  let t (j : ℕ) : PosTime := ⟨1 / ((j : ℝ) + 1), by change 0 < 1 / ((j : ℝ) + 1); positivity⟩
  have ht : Tendsto (fun j => (t j).val) atTop (𝓝[>] (0 : ℝ)) :=
    tendsto_nhdsWithin_iff.mpr ⟨tendsto_one_div_add_atTop_nhds_zero_nat,
      Eventually.of_forall fun j => (t j).property⟩
  have ht' : Tendsto t atTop rightTime := tendsto_comap_iff.mpr ht
  let a (j : ℕ) (w : Ωπ c) : ℝ :=
    if hw : w ∈ U_success hf c G (t j).val then
      |(R hf c G (t j).val ⟨w, hw⟩).toReal - 1| / (t j).val
    else 0
  let F (j : ℕ) (w : Ωπ c) := ENNReal.ofReal (a j w)
  have hF (j : ℕ) : Measurable (F j) := by
    obtain ⟨r, hr, hr_eq⟩ := τ.ratio_record (t j).val
    have hm : Measurable (R hf c G (t j).val) := by
      rw [funext hr_eq]
      exact hr.comp ((pair_record_measurable _ _ _ _).comp
        (measurable_subtypeVal.comp
          (measurable_subtypeVal.comp (τ.T (t j).val).measurable)))
    exact ENNReal.measurable_ofReal.comp
      (((hm.ennreal_toReal.sub_const 1).abs.div_const _).dite measurable_const
        (τ.measurable_U (t j).val))
  have hInt : Integrable (pressureDiff hf c G) μ :=
    ((pressure_cell_integrable hf c D).1.sub (pressure_cell_integrable hf c E).1).abs
  refine ⟨hInt, ?_⟩
  -- At the observed sums the ordinary log-kernel derivatives hold almost surely.
  have hpoint : ∀ᵐ w ∂μ, Tendsto (fun j => F j w) atTop
      (𝓝 (ENNReal.ofReal (pressureDiff hf c G w))) := by
    filter_upwards [pressure_cell_ae_hasDerivAt hf c D, pressure_cell_ae_hasDerivAt hf c E]
      with w hd he
    let sD := blockSum D w.val
    let sE := blockSum E w.val
    let logD := Real.log ∘ k f D (exterior D w.val)
    let logE := Real.log ∘ k f E (exterior E w.val)
    let L (h : ℝ) := logD (sD - h) - logD sD + (logE (sE + h) - logE sE)
    have hd₀ : HasDerivAt logD (-ψAt hf c D w) (sD - 0) := by
      simpa only [sub_zero] using hd
    have he₀ : HasDerivAt logE (-ψAt hf c E w) (sE + 0) := by
      simpa only [add_zero] using he
    have hL : HasDerivAt L (ψAt hf c D w - ψAt hf c E w) 0 := by
      have hd' : HasDerivAt (fun h => logD (sD - h)) (ψAt hf c D w) 0 := by
        refine (hd₀.scomp (0 : ℝ) ((hasDerivAt_const 0 sD).sub (hasDerivAt_id' 0))).congr_deriv ?_
        simp only [zero_sub, smul_eq_mul, neg_mul_neg, one_mul]
      have he' : HasDerivAt (fun h => logE (sE + h)) (-ψAt hf c E w) 0 := by
        refine (he₀.scomp (0 : ℝ) ((hasDerivAt_const 0 sE).add (hasDerivAt_id' 0))).congr_deriv ?_
        simp only [zero_add, one_smul]
      exact (hd'.sub_const (logD sD)).add (he'.sub_const (logE sE))
    have hL₀ : L 0 = 0 := by simp [L]
    have hExp : HasDerivAt (fun h => Real.exp (L h)) (ψAt hf c D w - ψAt hf c E w) 0 := by
      simpa only [hL₀, Real.exp_zero, one_mul] using hL.exp
    have hSlope := (hExp.tendsto_slope_zero_right.comp ht).abs
    have hSmall := ht.eventually
      (eventually_success
        (fun {d n b hn f π} => @h_quantile_chart d n b hn π f)
        (fun {d n b hn f π Jx} => @h_move_at_active d n b hn π f Jx)
        (fun {d n b hn f π Jx} => @h_move_at_inactive d n b hn π f Jx)
        hf c G w)
    apply (ENNReal.continuous_ofReal.continuousAt.tendsto.comp hSlope).congr'
    filter_upwards [hSmall] with j hj
    have hR := ratio_eq_exp hf c G (t j).val ⟨w, hj⟩
    change ENNReal.ofReal |(t j).val⁻¹ • (Real.exp (L (0 + (t j).val)) - Real.exp (L 0))| = F j w
    have hR' : (R hf c G (t j).val ⟨w, hj⟩).toReal = Real.exp (L (t j).val) := hR
    simp only [F, a, dite_eq_left hj, hR', zero_add, hL₀, Real.exp_zero, smul_eq_mul,
      abs_mul, abs_inv, abs_of_nonneg (t j).property.le, div_eq_inv_mul]
  -- Integrating the zero extension gives the normalized integral over successful inputs.
  have hJac (j : ℕ) :=
    small_jac_of_deps h_stopped_transport h_move_local_sum h_move_at_inactive
      hf c G (t j).val (t j).property
  have hFInt (j : ℕ) :
      (∫⁻ w, F j w ∂μ) = ENNReal.ofReal
        ((∫ w : U_success hf c G (t j).val, |(R hf c G (t j).val w).toReal - 1|
          ∂((μ.restrict (U_success hf c G (t j).val)).comap Subtype.val)) / (t j).val) := by
    let H := U_success hf c G (t j).val
    have hH := τ.measurable_U (t j).val
    have hInd : H.indicator (F j) = F j := by
      funext w
      by_cases hw : w ∈ H <;> simp [H, F, a, hw]
    have hcomap : (μ.restrict H).comap (Subtype.val : H → Ωπ c) = μ.comap Subtype.val := by
      have hpre : (Subtype.val : H → Ωπ c) ⁻¹' H = univ := by
        ext w
        exact iff_true_intro w.property
      rw [(MeasurableEmbedding.subtypeVal hH).comap_restrict, hpre, restrict_univ]
    rw [← hInd, lintegral_indicator hH, ← lintegral_subtype_comap hH]
    have heq (w : H) :
        F j w.val = ENNReal.ofReal (|(R hf c G (t j).val w).toReal - 1| / (t j).val) := by
      have hw : w.val ∈ U_success hf c G (t j).val := w.property
      simp only [F, a, dite_eq_left hw, Subtype.coe_eta]
    simp_rw [heq]
    rw [← hcomap, ← ofReal_integral_eq_lintegral_ofReal ((hJac j).1.div_const _)
      (Eventually.of_forall fun _ => div_nonneg (abs_nonneg _) (t j).property.le), integral_div]
  -- The right stopping bound and the balanced translation rate bound the limiting quotients.
  have hTrans (h : ℝ) (hh : 0 ≤ h) :
      U_bal hf.1 c G.D.toBlock G.E.toBlock G.disjoint h ≤
        h * A_bal hf.1 c G.D.toBlock G.E.toBlock G.disjoint :=
    (A_spec _ (record_pdf _ (cell_pdf_lc hf.1 c) _ _).2.1 _).2.2 h hh
  have hUpper (ε : ℝ) (hε : 0 < ε) : ∀ᶠ j in atTop,
      (∫⁻ w, F j w ∂μ) ≤ ENNReal.ofReal ((C + 2) * Λ + ε) := by
    have he : ∀ᶠ h in rightTime, stopQuot hf c G h < ((C * ξ * A_D hf.1 c G.P + ε : ℝ) : EReal) :=
      eventually_lt_of_limsup_lt (hlimStop.trans_lt (EReal.coe_lt_coe_iff.mpr (lt_add_of_pos_right _ hε)))
    filter_upwards [ht'.eventually he] with j hj
    have hs : _ < C * ξ * A_D hf.1 c G.P + ε := EReal.coe_lt_coe_iff.mp hj
    rw [hFInt]
    apply ENNReal.ofReal_le_ofReal
    have hjac := div_le_div_of_nonneg_right (hJac j).2 (t j).property.le
    rw [add_assoc, add_div] at hjac
    have htv := hTrans (t j).val (t j).property.le
    have hrate : (2 * U_bal hf.1 c G.D.toBlock G.E.toBlock G.disjoint (t j).val) /
        (t j).val ≤ 2 * Λ := by
      apply (div_le_iff₀ (t j).property).mpr
      calc
        _ ≤ 2 * ((t j).val * A_bal hf.1 c G.D.toBlock G.E.toBlock G.disjoint) :=
          mul_le_mul_of_nonneg_left htv (by norm_num)
        _ ≤ 2 * ((t j).val * Λ) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hBal (t j).property.le) (by norm_num)
        _ = _ := by ring
    exact hjac.trans (by dsimp [Λ] at *; nlinarith only [hrate, hs])
  -- Fatou passes the uniform bounds to the integrable absolute pressure difference.
  have hFatou : (∫⁻ w, ENNReal.ofReal (pressureDiff hf c G w) ∂μ) ≤
      liminf (fun j => ∫⁻ w, F j w ∂μ) atTop := by
    calc
      _ = ∫⁻ w, liminf (fun j => F j w) atTop ∂μ :=
        lintegral_congr_ae (hpoint.mono fun w hw => hw.liminf_eq.symm)
      _ ≤ _ := lintegral_liminf_le hF
  have hnonneg (w : Ωπ c) : 0 ≤ pressureDiff hf c G w := abs_nonneg _
  have hBound ε (hε : 0 < ε) :
      (∫ w, pressureDiff hf c G w ∂μ) ≤ (C + 2) * Λ + ε := by
    have hle := hFatou.trans (liminf_le_of_frequently_le' (hUpper ε hε).frequently)
    rw [← ofReal_integral_eq_lintegral_ofReal hInt (Eventually.of_forall hnonneg)] at hle
    exact (ENNReal.ofReal_le_ofReal_iff
      (add_nonneg (mul_nonneg (by linarith only [hC]) hΛ) hε.le)).mp hle
  have hFinal : (∫ w, pressureDiff hf c G w ∂μ) ≤ (C + 2) * Λ := by
    by_contra! h
    linarith only [h, hBound _ (half_pos (sub_pos.mpr h))]
  calc
    _ ≤ (C + 2) * Λ := hFinal
    _ = _ := by dsimp [Λ]; ring

section

variable {d n : ℕ} {b : Reward d n} {hn : 1 ≤ n} {f : ℝ → ℝ}

/-- The successful-move Jacobian error has the integrable bound of `eq:small-jac`. -/
theorem small_jac (hf : Normalized f) (c : Cell f b hn) (G : PairGeometry n)
    (h : ℝ) (_hh : 0 < h) :
    letI : Fact (LogConcaveDensity f) := ⟨hf.1.1⟩
    let m := ((Pπ c).restrict (U_success hf c G h)).comap Subtype.val
    let a := fun w : U_success hf c G h => |(R hf c G h w).toReal-1|
    Integrable a m ∧
      (∫ w, a w ∂m) ≤ 2 * U_bal hf.1 c G.D.toBlock G.E.toBlock G.disjoint h +
        mass (Pπ c) (U_success hf c G h)ᶜ + mass (Pπ c) (U_success hf c G (-h))ᶜ := by
  exact small_jac_of_deps.{0} stopped_transport move_local_sum move_at_inactive hf c G h _hh

/-- The integrable absolute pressure difference has the uniform bound of `eq:gdiff`. -/
theorem pressure_diff {cH : Ioo (0 : ℝ) 1} (hB : Balance cH) :
    ∃ C : ℝ, 0 < C ∧
    ∀ {d n : ℕ} {b : Reward d n} {hn : 1 ≤ n} {f : ℝ → ℝ}
      (hf : Normalized f) (c : Cell f b hn) (G : PairGeometry n) (ξ : ℝ),
      letI : Fact (LogConcaveDensity f) := ⟨hf.1.1⟩
      RegularAt hf.1 c G cH ξ →
      Integrable (pressureDiff hf c G) (Pπ c) ∧
        (∫ w, pressureDiff hf c G w ∂Pπ c) ≤ C*ξ*A_D hf.1 c G.P := by
  exact pressure_diff_of_deps.{0} stopped_transport move_local_sum move_at_inactive
    move_at_active quantile_chart stop_rate regular_rates hB

end

end

end VarianceBound.Fluctuation
