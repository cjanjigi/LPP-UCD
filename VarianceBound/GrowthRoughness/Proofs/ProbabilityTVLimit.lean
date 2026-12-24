module

public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.MeasureTheory.Measure.TotalVariation.Defs
import Mathlib.MeasureTheory.Measure.AddContent
import VarianceBound.GrowthRoughness.Proofs.ProbabilityTV

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal Function Topology

namespace VarianceBound.GrowthRoughness

/-- The total variation Cauchy estimate in `thm:stat(a)` gives a probability limit.
The eventwise construction fills the measure-existence step. -/
theorem exists_probability_tv_limit {α : Type*} [MeasurableSpace α]
    (μ : ℕ → ProbabilityMeasure α)
    (hC : ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ m n : ℕ, N ≤ m → N ≤ n →
      tvDist (μ m).val (μ n).val < ε) :
    ∃ ν : ProbabilityMeasure α,
      Tendsto (fun n => tvDist (μ n).val ν.val) atTop (𝓝 0) := by
  -- The event formula gives a Cauchy estimate uniform over measurable events.
  have hBounded (ρ σ : ProbabilityMeasure α) :
      BddAbove (range fun s : {s : Set α // MeasurableSet s} =>
        |(ρ : Measure α).real s.val - (σ : Measure α).real s.val|) := by
    refine ⟨1, ?_⟩
    rintro _ ⟨s, rfl⟩
    exact abs_sub_le_iff.2
      ⟨(sub_le_self _ measureReal_nonneg).trans measureReal_le_one,
        (sub_le_self _ measureReal_nonneg).trans measureReal_le_one⟩
  have hEventCauchy (ε : ℝ) (hε : 0 < ε) :
      ∃ N : ℕ, ∀ m n : ℕ, N ≤ m → N ≤ n → ∀ s : Set α, MeasurableSet s →
        |(μ m : Measure α).real s - (μ n : Measure α).real s| < ε := by
    obtain ⟨N, hN⟩ := hC (2 * ε) (mul_pos zero_lt_two hε)
    refine ⟨N, fun m n hm hn s hs => ?_⟩
    have hEvent : 2 * |(μ m : Measure α).real s - (μ n : Measure α).real s| ≤
        tvDist (μ m).val (μ n).val := by
      rw [tvDist_eq_two_iSup_event]
      exact mul_le_mul_of_nonneg_left (le_ciSup (hBounded (μ m) (μ n)) ⟨s, hs⟩) zero_le_two
    exact lt_of_mul_lt_mul_left (hEvent.trans_lt (hN m n hm hn)) zero_le_two

  -- Completeness of the reals gives a limit at each event, with the same uniform estimate.
  have hExists (s : Set α) (hs : MeasurableSet s) :
      ∃ a : ℝ, Tendsto (fun n => (μ n : Measure α).real s) atTop (𝓝 a) := by
    refine cauchySeq_tendsto_of_complete (Metric.cauchySeq_iff.2 fun ε hε => ?_)
    obtain ⟨N, hN⟩ := hEventCauchy ε hε
    exact ⟨N, fun m hm n hn => by simpa only [Real.dist_eq] using hN m n hm hn s hs⟩
  choose p hp using hExists
  have hNonneg (s : Set α) (hs : MeasurableSet s) : 0 ≤ p s hs :=
    ge_of_tendsto' (hp s hs) fun _ => measureReal_nonneg
  have hUniform (ε : ℝ) (hε : 0 < ε) :
      ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ s : Set α, ∀ hs : MeasurableSet s,
        |(μ n : Measure α).real s - p s hs| ≤ ε := by
    obtain ⟨N, hN⟩ := hEventCauchy ε hε
    refine ⟨N, fun n hn s hs => ?_⟩
    have hLimit : Tendsto (fun m => |(μ n : Measure α).real s - (μ m : Measure α).real s|)
        atTop (𝓝 |(μ n : Measure α).real s - p s hs|) :=
      (tendsto_const_nhds.sub (hp s hs)).abs
    exact le_of_tendsto hLimit ((eventually_ge_atTop N).mono fun m hm => (hN n m hn hm s hs).le)

  -- Pass normalization and finite additivity to the event limits.
  let mass := fun (s : Set α) (hs : MeasurableSet s) => ENNReal.ofReal (p s hs)
  have hMass (s : Set α) (hs : MeasurableSet s) :
      Tendsto (fun n => (μ n : Measure α) s) atTop (𝓝 (mass s hs)) := by
    simpa only [Measure.real, ENNReal.ofReal_toReal (measure_ne_top _ _)] using
      ENNReal.tendsto_ofReal (hp s hs)
  have hZero : mass ∅ MeasurableSet.empty = 0 :=
    tendsto_nhds_unique (hMass ∅ MeasurableSet.empty) (by simp only [measure_empty, tendsto_const_nhds])
  have hOne : mass univ MeasurableSet.univ = 1 :=
    tendsto_nhds_unique (hMass univ MeasurableSet.univ) (by simp only [measure_univ, tendsto_const_nhds])
  have hAdd {s t : Set α} (hs : MeasurableSet s) (ht : MeasurableSet t) (hd : Disjoint s t) :
      mass (s ∪ t) (hs.union ht) = mass s hs + mass t ht :=
    tendsto_nhds_unique (hMass (s ∪ t) (hs.union ht)) (by
      simpa only [measure_union hd ht] using (hMass s hs).add (hMass t ht))

  -- For a decreasing sequence with empty intersection, compare every event to the same μ N.
  have hContinuous {s : ℕ → Set α} (hs : ∀ k, MeasurableSet (s k)) (hAnti : Antitone s)
      (hEmpty : (⋂ k, s k) = ∅) : Tendsto (fun k => mass (s k) (hs k)) atTop (𝓝 0) := by
    have hReal : Tendsto (fun k => p (s k) (hs k)) atTop (𝓝 0) := by
      refine tendsto_order.2 ⟨fun a ha => .of_forall fun k => ?_, fun ε hε => ?_⟩
      · exact ha.trans_le (hNonneg (s k) (hs k))
      · obtain ⟨N, hN⟩ := hUniform (ε / 2) (half_pos hε)
        have hLate : Tendsto (fun k => (μ N : Measure α) (s k)) atTop (𝓝 0) := by
          simpa only [Function.comp_def, hEmpty, measure_empty] using
            tendsto_measure_iInter_atTop (fun k => (hs k).nullMeasurableSet) hAnti
              ⟨0, measure_ne_top (μ N : Measure α) (s 0)⟩
        have hLateReal : Tendsto (fun k => (μ N : Measure α).real (s k)) atTop (𝓝 0) := by
          simpa only [Function.comp_def, ENNReal.toReal_zero, Measure.real] using
            (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hLate
        exact ((tendsto_order.1 hLateReal).2 (ε / 2) (half_pos hε)).mono fun k hk => by
          have hCompare := (abs_le.1 (hN N le_rfl (s k) (hs k))).1
          linarith only [hCompare, hk]
    simpa only [ENNReal.ofReal_zero] using ENNReal.tendsto_ofReal hReal

  -- Continuity from above upgrades the finite additivity to countable additivity.
  have hRing : IsSetRing {s : Set α | MeasurableSet s} :=
    { empty_mem := MeasurableSet.empty
      union_mem := fun {_ _} hs ht => MeasurableSet.union hs ht
      sdiff_mem := fun {_ _} hs ht => MeasurableSet.diff hs ht }
  let content : AddContent ℝ≥0∞ {s : Set α | MeasurableSet s} :=
    hRing.addContent_of_union (MeasureTheory.extend mass)
      ((extend_eq mass MeasurableSet.empty).trans hZero) (fun hs ht hd => by
        rw [extend_eq mass (hs.union ht), extend_eq mass hs, extend_eq mass ht, hAdd hs ht hd])
  have hContent {s : Set α} (hs : MeasurableSet s) : content s = mass s hs :=
    extend_eq mass hs
  have hCountablyAdditive ⦃s : ℕ → Set α⦄ (hs : ∀ k, MeasurableSet (s k))
      (hd : Pairwise (Disjoint on s)) :
      mass (⋃ k, s k) (MeasurableSet.iUnion hs) = ∑' k, mass (s k) (hs k) := by
    have hFinite (t : Set α) (ht : MeasurableSet t) : content t ≠ ∞ := by
      rw [hContent ht]
      exact ENNReal.ofReal_ne_top
    have hContentContinuous ⦃t : ℕ → Set α⦄ (ht : ∀ k, MeasurableSet (t k))
        (hAnti : Antitone t) (hEmpty : (⋂ k, t k) = ∅) :
        Tendsto (fun k => content (t k)) atTop (𝓝 0) := by
      simpa only [hContent (ht _)] using hContinuous ht hAnti hEmpty
    simpa only [hContent (MeasurableSet.iUnion hs), hContent (hs _)] using
      addContent_iUnion_eq_sum_of_tendsto_zero hRing content hFinite
        hContentContinuous hs (MeasurableSet.iUnion hs) hd
  let νMeasure := Measure.ofMeasurable mass hZero hCountablyAdditive
  have hMeasure (s : Set α) (hs : MeasurableSet s) : νMeasure s = mass s hs :=
    Measure.ofMeasurable_apply s hs
  let ν : ProbabilityMeasure α := ⟨νMeasure, ⟨(hMeasure univ MeasurableSet.univ).trans hOne⟩⟩

  -- The uniform event estimate and the event formula give total variation convergence.
  have hMeasureReal (s : Set α) (hs : MeasurableSet s) : ν.val.real s = p s hs := by
    change (νMeasure s).toReal = p s hs
    rw [hMeasure s hs]
    exact ENNReal.toReal_ofReal (hNonneg s hs)
  refine ⟨ν, tendsto_order.2 ⟨fun a ha => .of_forall fun _ => ha.trans_le tvDist_nonneg,
    fun ε hε => ?_⟩⟩
  obtain ⟨N, hN⟩ := hUniform (ε / 4) (div_pos hε (by norm_num))
  exact (eventually_ge_atTop N).mono fun n hn => by
    rw [tvDist_eq_two_iSup_event]
    have hSup : (⨆ s : {s : Set α // MeasurableSet s},
        |(μ n : Measure α).real s.val - ν.val.real s.val|) ≤ ε / 4 :=
      ciSup_le fun s => by simpa only [hMeasureReal s.val s.property] using hN n hn s.val s.property
    exact (mul_le_mul_of_nonneg_left hSup zero_le_two).trans_lt (by linarith only [hε])

end VarianceBound.GrowthRoughness
