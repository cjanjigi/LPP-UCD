module

public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.MeasureTheory.Measure.TotalVariation.Defs

@[expose] public section

open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators ENNReal NNReal Topology

namespace VarianceBound.GrowthRoughness

/-- Finite additivity on a selection of cells of a measurable partition. -/
private theorem measureReal_sup_partition_cells {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsFiniteMeasure μ]
    (P : Finpartition (⊤ : {s : Set α // MeasurableSet s}))
    {Q : Finset {s : Set α // MeasurableSet s}} (hQ : Q ⊆ P.parts) :
    μ.real (Q.sup id).val = ∑ p ∈ Q, μ.real p.val := by
  have hUnion : (Q.sup id).val = ⋃ p ∈ Q, p.val :=
    (Finset.apply_sup_eq_sup_comp Subtype.val (fun _ _ => rfl) rfl).trans
      (Finset.sup_set_eq_biUnion Q Subtype.val)
  have hDisjoint : (P.parts : Set {s : Set α // MeasurableSet s}).PairwiseDisjoint
      (Subtype.val : {s : Set α // MeasurableSet s} → Set α) :=
    P.pairwiseDisjoint_apply (fun _ _ => rfl) rfl
  rw [hUnion]
  exact measureReal_biUnion_finset (hDisjoint.subset hQ) (fun p _ => p.property)

/-- The event formula for probability total variation used in `thm:stat(a)`.
It follows from `MeasureTheory.tvDist_eq_iSup_finPartition_abs` by testing an event and
its complement and grouping the cells of an arbitrary partition by sign. -/
theorem tvDist_eq_two_iSup_event {α : Type*} [MeasurableSpace α] (μ ν : ProbabilityMeasure α) :
    tvDist μ.val ν.val = 2 * ⨆ s : {s : Set α // MeasurableSet s},
      abs (μ.val.real s.val - ν.val.real s.val) := by
  classical
  have : IsProbabilityMeasure μ.val := μ.property
  have : IsProbabilityMeasure ν.val := ν.property
  let d : {s : Set α // MeasurableSet s} → ℝ := fun s => μ.val.real s.val - ν.val.real s.val
  have hEventBound : BddAbove (Set.range fun s => |d s|) := by
    refine ⟨1, ?_⟩
    rintro _ ⟨s, rfl⟩
    change |μ.val.real s.val - ν.val.real s.val| ≤ 1
    exact abs_le.2 ⟨by linarith [measureReal_nonneg (μ := μ.val) (s := s.val),
      measureReal_le_one (μ := ν.val) (s := s.val)],
      by linarith [measureReal_le_one (μ := μ.val) (s := s.val),
        measureReal_nonneg (μ := ν.val) (s := s.val)]⟩
  rw [tvDist_eq_iSup_finPartition_abs]
  change (⨆ P : Finpartition (⊤ : {s : Set α // MeasurableSet s}),
    ∑ p ∈ P.parts, |d p|) = 2 * ⨆ s, |d s|
  -- Group the cells with nonnegative mass difference into one measurable event.
  have hPartition (P : Finpartition (⊤ : {s : Set α // MeasurableSet s})) :
      ∑ p ∈ P.parts, |d p| ≤ 2 * ⨆ s, |d s| := by
    let Q := P.parts.filter (fun p => 0 ≤ d p)
    let s := Q.sup id
    have hSum {R : Finset {s : Set α // MeasurableSet s}} (hR : R ⊆ P.parts) :
        ∑ p ∈ R, d p = d (R.sup id) := by
      dsimp only [d]
      rw [Finset.sum_sub_distrib, measureReal_sup_partition_cells μ.val P hR,
        measureReal_sup_partition_cells ν.val P hR]
    have hGroup : ∑ p ∈ Q, d p = d s := hSum (Finset.filter_subset _ _)
    -- The signed sum over all cells vanishes because both measures have mass one.
    have hTotal : ∑ p ∈ P.parts, d p = 0 := by
      rw [hSum (R := P.parts) (by rfl), P.sup_parts]
      simp [d]
    have hAbs : ∑ p ∈ P.parts, |d p| = 2 * (∑ p ∈ Q, d p) := by
      rw [← sub_zero (2 * _), ← hTotal, Finset.mul_sum]
      dsimp only [Q]
      rw [Finset.sum_filter, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl (fun p _ => ?_)
      by_cases hp : 0 ≤ d p
      · rw [ite_eq_left hp, abs_of_nonneg hp, two_mul, add_sub_cancel_right]
      · rw [ite_eq_right hp, abs_of_neg (lt_of_not_ge hp), zero_sub]
    rw [hAbs, hGroup]
    exact mul_le_mul_of_nonneg_left ((le_abs_self _).trans (le_ciSup hEventBound s)) zero_le_two
  refine le_antisymm (ciSup_le hPartition) ?_
  have hPartitionBound : BddAbove (Set.range fun
      P : Finpartition (⊤ : {s : Set α // MeasurableSet s}) => ∑ p ∈ P.parts, |d p|) := by
    refine ⟨2 * ⨆ s, |d s|, ?_⟩
    rintro _ ⟨P, rfl⟩
    exact hPartition P
  -- The partition of an event and its complement contributes twice its absolute difference.
  have hTwoCells (s : {s : Set α // MeasurableSet s}) :
      2 * |d s| ≤ ⨆ P : Finpartition (⊤ : {s : Set α // MeasurableSet s}),
        ∑ p ∈ P.parts, |d p| := by
    let _ : Nonempty α := μ.nonempty
    have : Nontrivial {s : Set α // MeasurableSet s} :=
      nontrivial_of_ne ⊥ ⊤ (fun h => Set.empty_ne_univ (congrArg Subtype.val h))
    have hs : s ≠ sᶜ := ne_compl_self
    have hIndep : ({s, sᶜ} : Finset _).SupIndep id :=
      (Finset.supIndep_pair hs).2 disjoint_compl_right
    let P : Finpartition (⊤ : {s : Set α // MeasurableSet s}) :=
      Finpartition.ofErase {s, sᶜ} hIndep
        (by rw [Finset.sup_insert, Finset.sup_singleton]; exact sup_compl_eq_top)
    have hCompl : d sᶜ = -d s := by
      change μ.val.real s.valᶜ - ν.val.real s.valᶜ = -(μ.val.real s.val - ν.val.real s.val)
      rw [measureReal_compl s.property, measureReal_compl s.property]
      simp only [probReal_univ]
      ring
    have hCells : ∑ p ∈ P.parts, |d p| = 2 * |d s| := by
      change ∑ p ∈ ({s, sᶜ} : Finset _).erase ⊥, |d p| = 2 * |d s|
      rw [Finset.sum_erase _ (by simp [d]), Finset.sum_pair hs, hCompl, abs_neg, two_mul]
    exact hCells ▸ le_ciSup hPartitionBound P
  rw [← le_div_iff₀' (show (0 : ℝ) < 2 by norm_num)]
  exact ciSup_le fun s => (le_div_iff₀' (by norm_num)).2 (hTwoCells s)

end VarianceBound.GrowthRoughness
