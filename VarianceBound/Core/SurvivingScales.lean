module

public import VarianceBound.Common.PlanDefs3

import VarianceBound.Core.FailureAverageAux
import VarianceBound.Core.TyingExcursion
import VarianceBound.Core.ProductivePair

@[expose] public section

open MeasureTheory Set
open scoped BigOperators Classical

namespace VarianceBound.Fluctuation

noncomputable section

section

variable {d J r : ℕ} {cH : Ioo (0 : ℝ) 1} {κ : PairConstants} {L : ℝ}

private theorem survivor_subset_success (s : FixedScales d J r cH κ L)
    (o : Fin (2^J)) (w : Ωπ s.cell) (S : Finset (Fin s.K))
    (hS : S ⊆ s.survivor o w) : simultaneousSuccess s o w S := by
  by_contra hfail
  -- Any failing subset contains an inclusion-minimal failing subset.
  obtain ⟨T, hTS, hT⟩ :=
    exists_minimal_le_of_wellFoundedLT (fun U => ¬ simultaneousSuccess s o w U) S hfail
  have hTsurv : T ⊆ s.survivor o w := hTS.trans hS
  have hminimal : MinimalFail s o w T :=
    ⟨hTsurv.trans (Finset.filter_subset _ _), hT.1,
      fun U hUT => not_not.mp fun hU => hT.not_lt hU hUT⟩
  -- Each member of the minimal failure would have been deleted.
  have hEmpty : T = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun j hj =>
    (Finset.mem_filter.mp (hTsurv hj)).2 ⟨T, hminimal, hj⟩
  have hm : ∀ j ∈ T, s.setup.InMiddle j o := by simp [hEmpty]
  -- With no active blocks the simultaneous trajectory is the original field.
  let M := scaleMove s o T hm false
  let : IsEmpty (T × (if false then Fin 1 else Fin 2)) :=
    ⟨fun a => by simpa [hEmpty] using a.1.property⟩
  have hw : M.Window s.normalized w.val :=
    ⟨fun a => isEmptyElim a, fun _ _ a => isEmptyElim a⟩
  apply hT.1
  refine ⟨hm, hw, fun u hu => ?_⟩
  change M.at s.normalized ⟨w.val, hw⟩ u hu ∈ _
  have hat : M.at s.normalized ⟨w.val, hw⟩ u hu = w.val := by
    funext x
    have hx : ¬ ∃ a, ∃ i : Fin (M.block a).length,
        s.cell.val.val.scoredSite ((M.block a).toBlock.index i) = x :=
      fun ⟨a, _⟩ => isEmptyElim a
    simp only [MoveFamily.at, dite_eq_right hx]
  rw [hat]
  exact w.property

private theorem good_card_le_survivor_card_add_minimalSize (s : FixedScales d J r cH κ L)
    (z : Fin (2^J) × Ωπ s.cell) :
    ((s.good z.1 z.2).card : ℝ) ≤ (s.survivor z.1 z.2).card + minimalSize s z := by
  let F : Finset (Finset (Fin s.K)) :=
    Finset.univ.filter (MinimalFail s z.1 z.2)
  let removed := (s.good z.1 z.2).filter fun j =>
    ∃ T : Finset (Fin s.K), MinimalFail s z.1 z.2 T ∧ j ∈ T
  have hcover : removed ⊆ F.biUnion id := by
    intro j hj
    obtain ⟨T, hT, hjT⟩ := (Finset.mem_filter.mp hj).2
    exact Finset.mem_biUnion.mpr ⟨T, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hT⟩, hjT⟩
  -- Charge each deleted scale to the sum of sizes of the minimal failures.
  have hcount : removed.card ≤ ∑ T ∈ F, T.card :=
    (Finset.card_le_card hcover).trans Finset.card_biUnion_le
  have hsplit :
      removed.card + (s.survivor z.1 z.2).card = (s.good z.1 z.2).card :=
    Finset.card_filter_add_card_filter_not _
  have hsize : (∑ T ∈ F, (T.card : ℝ)) = minimalSize s z := by
    simp only [F, minimalSize, Finset.sum_filter]
  rw [← hsize]
  exact_mod_cast (calc
    (s.good z.1 z.2).card = removed.card + (s.survivor z.1 z.2).card := hsplit.symm
    _ ≤ (∑ T ∈ F, T.card) + (s.survivor z.1 z.2).card := Nat.add_le_add_right hcount _
    _ = _ := Nat.add_comm _ _)

private theorem good_mem_measurableSet (s : FixedScales d J r cH κ L)
    (hProductive : ∀ G : PairGeometry (2^J),
      MeasurableSet (Productive s.normalized s.cell G s.params))
    (j : Fin s.K) : MeasurableSet {z : Fin (2^J) × Ωπ s.cell | j ∈ s.good z.1 z.2} := by
  have hfiber (o : Fin (2^J)) : MeasurableSet {w | j ∈ s.good o w} := by
    have hmem (w : Ωπ s.cell) :
        j ∈ s.good o w ↔ ∃ ho : s.setup.InMiddle j o,
          let G := scalePair s.setup j o ho
          RegularAt s.normalized.1 s.cell G cH s.params.xi ∧
            w ∈ Productive s.normalized s.cell G s.params := by
      simp only [FixedScales.good, Finset.mem_filter, Finset.mem_univ, true_and]
    by_cases ho : s.setup.InMiddle j o
    · let G := scalePair s.setup j o ho
      by_cases hreg : RegularAt s.normalized.1 s.cell G cH s.params.xi
      · convert hProductive G using 1
        ext w
        exact ⟨fun hw => ((hmem w).mp hw).choose_spec.2,
          fun hw => (hmem w).mpr ⟨ho, hreg, hw⟩⟩
      · have he : {w | j ∈ s.good o w} = ∅ := by
          apply Set.eq_empty_iff_forall_notMem.mpr
          intro w hw
          exact hreg ((hmem w).mp hw).choose_spec.1
        rw [he]
        exact MeasurableSet.empty
    · have he : {w | j ∈ s.good o w} = ∅ :=
        Set.eq_empty_iff_forall_notMem.mpr fun w hw => ho ((hmem w).mp hw).choose
      rw [he]
      exact MeasurableSet.empty
  -- Assemble the measurable fixed-level sections over the finite level space.
  have hUnion :
      {z : Fin (2^J) × Ωπ s.cell | j ∈ s.good z.1 z.2} =
        ⋃ o : Fin (2^J), ({o} : Set (Fin (2^J))) ×ˢ {w | j ∈ s.good o w} := by
    ext z
    simp
  rw [hUnion]
  exact MeasurableSet.iUnion fun o => (measurableSet_singleton o).prod (hfiber o)

private theorem survivor_card_measurable (s : FixedScales d J r cH κ L)
    (hProductive : ∀ G : PairGeometry (2^J),
      MeasurableSet (Productive s.normalized s.cell G s.params))
    (hMinimal : ∀ S : Finset (Fin s.K),
      MeasurableSet {z : Fin (2^J) × Ωπ s.cell | MinimalFail s z.1 z.2 S}) :
    Measurable fun z : Fin (2^J) × Ωπ s.cell => ((s.survivor z.1 z.2).card : ℝ) := by
  have hmem (j : Fin s.K) :
      MeasurableSet {z : Fin (2^J) × Ωπ s.cell | j ∈ s.survivor z.1 z.2} := by
    have hdeleted : MeasurableSet (⋃ T : {T : Finset (Fin s.K) // j ∈ T},
        {z : Fin (2^J) × Ωπ s.cell | MinimalFail s z.1 z.2 T.val}) :=
      MeasurableSet.iUnion fun T => hMinimal T.val
    convert (good_mem_measurableSet s hProductive j).inter hdeleted.compl using 1
    ext z
    simp only [Set.mem_ofPred_eq, FixedScales.survivor, Finset.mem_filter, Set.mem_inter_iff,
      Set.mem_compl_iff, Set.mem_iUnion, Subtype.exists]
    exact and_congr_right fun _ => not_congr ⟨fun ⟨T, hT, hj⟩ => ⟨T, hj, hT⟩,
      fun ⟨T, hj, hT⟩ => ⟨T, hT, hj⟩⟩
  -- Count the surviving indices by summing their measurable indicators.
  let indicator (j : Fin s.K) :=
    {z : Fin (2^J) × Ωπ s.cell | j ∈ s.survivor z.1 z.2}.indicator (fun _ => (1 : ℝ))
  have hcard (z : Fin (2^J) × Ωπ s.cell) :
      ((s.survivor z.1 z.2).card : ℝ) = ∑ j, indicator j z := by
    have he : Finset.univ.filter (· ∈ s.survivor z.1 z.2) = s.survivor z.1 z.2 := by
      ext j
      simp
    simpa only [he, indicator, Set.indicator_apply, Set.mem_ofPred_eq] using
      (Finset.natCast_card_filter (R := ℝ) (· ∈ s.survivor z.1 z.2) Finset.univ)
  simp only [hcard]
  exact Finset.measurable_sum _ fun j _ => measurable_const.indicator (hmem j)

end

/-- The survivor estimate in `sub:finish` combines the good-scale bound
of `lem:scales` and the failure-size bound of `lem:minimal`. The conditional
inputs are `productive_measurable` and `minimal_fail_measurable` and `minimal_size_integrable`. -/
theorem surviving_scales_of_deps
    (h_productive_measurable :
      ∀ {d n : ℕ} {b : Reward d n} {hn : 1 ≤ n} {f : ℝ → ℝ}
        (hf : Normalized f) (c : Cell f b hn) (G : PairGeometry n) (p : Params),
        MeasurableSet (Productive hf c G p))
    (h_minimal_fail_measurable :
      ∀ {d J r : ℕ} {cH : Ioo (0 : ℝ) 1} {κ : PairConstants} {L : ℝ}
        (s : FixedScales d J r cH κ L) (S : Finset (Fin s.K)),
        MeasurableSet {z : Fin (2^J) × Ωπ s.cell | MinimalFail s z.1 z.2 S})
    (h_minimal_size_integrable :
      ∀ {d J r : ℕ} {cH : Ioo (0 : ℝ) 1} {κ : PairConstants} {L : ℝ}
        (s : FixedScales d J r cH κ L),
        Integrable (minimalSize s) s.joint)
    {d J r : ℕ} {cH : Ioo (0 : ℝ) 1} {κ : PairConstants} {L : ℝ}
    (s : FixedScales d J r cH κ L) (hK : 0 < s.K)
    (hgoodInt : Integrable (fun z => ((s.good z.1 z.2).card : ℝ)) s.joint)
    (hgood : κ.pStar*s.K/4 ≤ ∫ z, ((s.good z.1 z.2).card : ℝ) ∂s.joint)
    (hmin : MinimalMass s ≤ κ.pStar*s.K/8) :
    letI : Fact (LogConcaveDensity s.f) := ⟨s.normalized.1.1⟩
    ∃ o : Fin (2^J),
      mass (Pπ s.cell) {w | κ.pStar/16*s.K ≤ (s.survivor o w).card} ≥ κ.pStar/16 ∧
      ∀ w S, S ⊆ s.survivor o w → simultaneousSuccess s o w S := by
  let : Fact (LogConcaveDensity s.f) := ⟨s.normalized.1.1⟩
  let X (z : Fin (2^J) × Ωπ s.cell) : ℝ := (s.survivor z.1 z.2).card
  let p₀ : ℝ := κ.pStar/16
  have hXmeas : Measurable X := survivor_card_measurable s
    (fun G => h_productive_measurable s.normalized s.cell G s.params) (h_minimal_fail_measurable s)
  have hXle (z) : X z ≤ s.K := by
    change ((s.survivor z.1 z.2).card : ℝ) ≤ s.K
    exact_mod_cast (s.survivor z.1 z.2).card_le_univ.trans_eq (Fintype.card_fin s.K)
  have hXint : Integrable X s.joint := by
    refine Integrable.of_bound hXmeas.aestronglyMeasurable s.K (ae_of_all _ fun z => ?_)
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _)]
    exact hXle z
  -- Subtract the expected deletion cost from the expected good-scale count.
  have hminInt := h_minimal_size_integrable s
  have hminBound : (∫ z, minimalSize s z ∂s.joint) ≤ κ.pStar*s.K/8 := by
    simpa only [MinimalMass, ite_eq_left hminInt] using hmin
  have hEX : κ.pStar*s.K/8 ≤ ∫ z, X z ∂s.joint := by
    have hcount := integral_mono hgoodInt (hXint.add hminInt)
      (good_card_le_survivor_card_add_minimalSize s)
    rw [Pi.add_def, integral_add hXint hminInt] at hcount
    linarith only [hgood, hminBound, hcount]
  -- Bound the expected survivor count by its threshold plus K times the tail probability.
  let H : Set (Fin (2^J) × Ωπ s.cell) := {z | p₀ * s.K ≤ X z}
  have hH : MeasurableSet H := measurableSet_le measurable_const hXmeas
  have hupper : (∫ z, X z ∂s.joint) ≤ mass s.joint H * s.K + p₀ * s.K := by
    have hbound (z) : X z ≤ H.indicator (fun _ => (s.K : ℝ)) z + p₀ * s.K := by
      by_cases hz : z ∈ H
      · rw [Set.indicator_of_mem hz]
        exact (hXle z).trans (le_add_of_nonneg_right (by dsimp [p₀]; positivity [κ.pStar_pos]))
      · rw [Set.indicator_of_notMem hz, zero_add]
        exact le_of_not_ge hz
    have hi : Integrable (H.indicator fun _ => (s.K : ℝ)) s.joint :=
      (integrable_const _).indicator hH
    have hle := integral_mono hXint (hi.add (integrable_const _)) hbound
    rw [Pi.add_def, integral_add hi (integrable_const _), integral_indicator_const _ hH,
      integral_const, probReal_univ, one_smul] at hle
    simpa only [smul_eq_mul, Measure.real, mass] using hle
  have hprob : p₀ ≤ mass s.joint H := by
    have hKreal : (0 : ℝ) < s.K := by exact_mod_cast hK
    apply (mul_le_mul_iff_right₀ hKreal).mp
    dsimp [p₀] at hupper ⊢
    linarith only [hEX, hupper]
  -- A level with maximal section probability attains at least the uniform average.
  let q (o : Fin (2^J)) : ℝ := mass (Pπ s.cell) (Prod.mk o ⁻¹' H)
  have hlevels : (Finset.univ : Finset (Fin (2^J))).Nonempty :=
    ⟨⟨0, by positivity⟩, Finset.mem_univ _⟩
  obtain ⟨o, _, hmax⟩ := Finset.exists_max_image _ q hlevels
  have havg : mass s.joint H ≤ q o := by
    rw [FailureAverage.joint_mass_eq_average s H hH]
    apply (div_le_iff₀ (by positivity)).mpr
    calc
      ∑ a, q a ≤ ∑ _a : Fin (2^J), q o :=
        Finset.sum_le_sum hmax
      _ = q o * ((2^J : ℕ) : ℝ) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_comm]
  exact ⟨o, hprob.trans havg, fun w S hS => survivor_subset_success s o w S hS⟩

variable {d J r : ℕ} {cH : Ioo (0 : ℝ) 1} {κ : PairConstants} {L : ℝ}

/-- In `sub:finish`, some level attains the survivor-count probability bound,
and every subset of its surviving scales succeeds simultaneously. -/
theorem surviving_scales (s : FixedScales d J r cH κ L) (hK : 0 < s.K)
    (hgoodInt : Integrable (fun z => ((s.good z.1 z.2).card : ℝ)) s.joint)
    (hgood : κ.pStar*s.K/4 ≤ ∫ z, ((s.good z.1 z.2).card : ℝ) ∂s.joint)
    (hmin : MinimalMass s ≤ κ.pStar*s.K/8) :
    letI : Fact (LogConcaveDensity s.f) := ⟨s.normalized.1.1⟩
    ∃ o : Fin (2^J),
      mass (Pπ s.cell) {w | κ.pStar/16*s.K ≤ (s.survivor o w).card} ≥ κ.pStar/16 ∧
      ∀ w S, S ⊆ s.survivor o w → simultaneousSuccess s o w S :=
  surviving_scales_of_deps productive_measurable minimal_fail_measurable minimal_size_integrable
    s hK hgoodInt hgood hmin

end

end VarianceBound.Fluctuation
