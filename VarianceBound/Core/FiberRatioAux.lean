module

public import VarianceBound.Core.QuantileChartLaw
public import VarianceBound.Common.PlanDefs
public import VarianceBound.Core.LocalKernel
import VarianceBound.Fluctuation.Model.ExcursionAux

@[expose] public section

open Function MeasureTheory Measure Set
open scoped BigOperators ENNReal

namespace VarianceBound.Fluctuation.FiberRatio

noncomputable section

variable {d n : ℕ} {b : Reward d n} {hn : 1 ≤ n} {π : Rep b hn} {f : ℝ → ℝ}
variable {D E : LocalBlock π} {h : Disjoint D.toBlock.levels E.toBlock.levels}

private theorem site_level_injective : Injective π.val.scoredSite :=
  fun i j hij => Fin.ext (by rw [← scoredSite_level π.val i, hij, scoredSite_level])

private theorem index_mem (B : LocalBlock π) (i : Fin B.length) : B.toBlock.index i ∈ B.levels :=
  (B.levels.orderIsoOfFin rfl i).property

private theorem index_surj (B : LocalBlock π) {i : Fin n} (hi : i ∈ B.levels) :
    ∃ j, B.toBlock.index j = i :=
  ⟨(B.levels.orderIsoOfFin rfl).symm ⟨i, hi⟩,
    congrArg Subtype.val ((B.levels.orderIsoOfFin rfl).apply_symm_apply ⟨i, hi⟩)⟩

private theorem index_injective (B : LocalBlock π) : Injective B.toBlock.index :=
  fun _ _ hij => (B.levels.orderIsoOfFin rfl).injective (Subtype.ext hij)

private def pairSite (D E : LocalBlock π) (h : Disjoint D.toBlock.levels E.toBlock.levels) :
    Fin D.length ⊕ (Fin E.length ⊕ Kept π (twoBlocks D.toBlock E.toBlock h)) → Site d n
  | .inl i => π.val.scoredSite (D.toBlock.index i)
  | .inr (.inl i) => π.val.scoredSite (E.toBlock.index i)
  | .inr (.inr x) => x.val

private def pairSites (D E : LocalBlock π) (h : Disjoint D.toBlock.levels E.toBlock.levels) :
    Fin D.length ⊕ (Fin E.length ⊕ Kept π (twoBlocks D.toBlock E.toBlock h)) ≃ Site d n := by
  refine Equiv.ofBijective (pairSite D E h) ⟨?_, ?_⟩
  · have hDE (i : Fin D.length) (j : Fin E.length) :
        π.val.scoredSite (D.toBlock.index i) ≠ π.val.scoredSite (E.toBlock.index j) :=
      fun he => Finset.disjoint_left.mp h (index_mem D i)
        ((site_level_injective he).symm ▸ index_mem E j)
    have hD (i : Fin D.length) (x : Kept π (twoBlocks D.toBlock E.toBlock h)) :
        π.val.scoredSite (D.toBlock.index i) ≠ x.val := x.property 0 _ (index_mem D i)
    have hE (j : Fin E.length) (x : Kept π (twoBlocks D.toBlock E.toBlock h)) :
        π.val.scoredSite (E.toBlock.index j) ≠ x.val := x.property 1 _ (index_mem E j)
    rintro (i | j | x) (i' | j' | x') he
    · exact congrArg Sum.inl (index_injective D (site_level_injective he))
    · exact (hDE i j' he).elim
    · exact (hD i x' he).elim
    · exact (hDE i' j he.symm).elim
    · exact congrArg (fun j => Sum.inr (Sum.inl j)) (index_injective E (site_level_injective he))
    · exact (hE j x' he).elim
    · exact (hD i' x he.symm).elim
    · exact (hE j' x he.symm).elim
    · exact congrArg (fun x => Sum.inr (Sum.inr x)) (Subtype.ext he)
  · intro x
    by_cases hx : ∃ j i, i ∈ ((twoBlocks D.toBlock E.toBlock h).val j).levels ∧ π.val.scoredSite i = x
    · obtain ⟨j, i, hi, he⟩ := hx
      fin_cases j
      · obtain ⟨a, rfl⟩ := index_surj D hi
        exact ⟨.inl a, he⟩
      · obtain ⟨a, rfl⟩ := index_surj E hi
        exact ⟨.inr (.inl a), he⟩
    · exact ⟨.inr (.inr ⟨x, fun j i hi he => hx ⟨j, i, hi, he⟩⟩), rfl⟩

/-- Assemble the field with the two active vectors and the retained sites of eq:ratio. -/
@[no_expose] def pairField (y : ResidualRecord π D.toBlock E.toBlock h)
    (w : V (Fin D.length)) (v : V (Fin E.length)) : W d n :=
  fun x => Sum.elim w (Sum.elim v y.2) ((pairSites D E h).symm x)

private theorem pairField_at (y : ResidualRecord π D.toBlock E.toBlock h)
    (w : V (Fin D.length)) (v : V (Fin E.length))
    (a : Fin D.length ⊕ (Fin E.length ⊕ Kept π (twoBlocks D.toBlock E.toBlock h))) :
    pairField y w v (pairSite D E h a) = Sum.elim w (Sum.elim v y.2) a := by
  exact congrArg (Sum.elim w (Sum.elim v y.2)) ((pairSites D E h).symm_apply_apply a)

/-- The two active vectors and the retained values are the coordinates assembled in eq:ratio. -/
theorem pairField_coordinates (y : ResidualRecord π D.toBlock E.toBlock h)
    (w : V (Fin D.length)) (v : V (Fin E.length)) :
    localWeights D (pairField y w v) = w ∧ localWeights E (pairField y w v) = v ∧
    ∀ x : Kept π (twoBlocks D.toBlock E.toBlock h), pairField y w v x.val = y.2 x :=
  ⟨funext fun i => pairField_at y w v (.inl i),
   funext fun j => pairField_at y w v (.inr (.inl j)),
   fun x => pairField_at y w v (.inr (.inr x))⟩

/-- The combined field in the product integral of eq:ratio is measurable in both active vectors. -/
theorem measurable_pairField (y : ResidualRecord π D.toBlock E.toBlock h) :
    Measurable (fun z : V (Fin D.length) × V (Fin E.length) => pairField y z.1 z.2) := by
  apply Measurable.of_eval
  intro x
  obtain ⟨a, rfl⟩ := (pairSites D E h).surjective x
  change Measurable (fun z : V (Fin D.length) × V (Fin E.length) => pairField y z.1 z.2 (pairSite D E h a))
  simp only [pairField_at]
  rcases a with i | j | k
  · exact (measurable_pi_apply i).comp measurable_fst
  · exact (measurable_pi_apply j).comp measurable_snd
  · exact measurable_const

/-- Reindex the product density in eq:ratio into its two active and its retained factors. -/
theorem pairField_density (y : ResidualRecord π D.toBlock E.toBlock h)
    (w : V (Fin D.length)) (v : V (Fin E.length)) :
    (∏ x, ENNReal.ofReal (f (pairField y w v x))) =
      (∏ i, ENNReal.ofReal (f (w i))) *
      ((∏ j, ENNReal.ofReal (f (v j))) * ∏ x, ENNReal.ofReal (f (y.2 x))) := by
  have hat (a : Fin D.length ⊕ (Fin E.length ⊕ Kept π (twoBlocks D.toBlock E.toBlock h))) :
      pairField y w v (pairSites D E h a) = Sum.elim w (Sum.elim v y.2) a :=
    pairField_at y w v a
  rw [← (pairSites D E h).prod_comp (fun x => ENNReal.ofReal (f (pairField y w v x)))]
  simp only [hat, Fintype.prod_sum_type, Sum.elim_inl, Sum.elim_inr]

/-- Vary the first active vector in eq:ratio with the entire exterior fixed, including the
second block's chosen weights, as required by exterior_gap_lift. -/
theorem pairField_assemble (y : ResidualRecord π D.toBlock E.toBlock h)
    (w v₀ : V (Fin D.length)) (v : V (Fin E.length)) :
    assemble (exterior D (pairField y v₀ v)) w = pairField y w v := by
  funext x
  by_cases hx : ∃ i : Fin D.length, π.val.scoredSite (D.toBlock.index i) = x
  · simp only [assemble, dite_eq_left hx]
    exact ((congrArg (pairField y w v) (Classical.choose_spec hx)).symm.trans
      (pairField_at y w v (.inl (Classical.choose hx)))).symm
  · rw [assemble, dite_eq_right hx]
    obtain ⟨a, ha⟩ := (pairSites D E h).surjective x
    change pairSite D E h a = x at ha
    change pairField y v₀ v x = pairField y w v x
    rw [← ha, pairField_at, pairField_at]
    cases a with
    | inl i => exact (hx ⟨i, ha⟩).elim
    | inr _ => rfl

private def tailIndex (B : LocalBlock π) (i : Fin (B.length - 1)) : Fin B.length :=
  i.succ.cast (by have := B.two; omega)

private theorem index_first (B : LocalBlock π) (j : Fin B.length)
    (hj : j.val = 0) : (B.toBlock.index j).val = B.lo := by
  let l : Fin n := ⟨B.lo, B.nonempty.trans_le B.upper⟩
  obtain ⟨i, hi⟩ := index_surj B (i := l) (by simp [l, Block.levels, B.nonempty])
  have hji : j ≤ i := by change j.val ≤ i.val; omega
  have hle : B.toBlock.index j ≤ B.toBlock.index i :=
    (B.levels.orderIsoOfFin rfl).monotone hji
  rw [hi] at hle
  exact le_antisymm hle (Finset.mem_filter.mp (index_mem B j)).2.1

private theorem index_tail (B : LocalBlock π) (i : Fin (B.length - 1)) :
    B.lo < (B.toBlock.index (tailIndex B i)).val := by
  let zero : Fin B.length := ⟨0, by have := B.two; omega⟩
  have hi : zero < tailIndex B i := Nat.zero_lt_succ _
  have hh : B.toBlock.index zero < B.toBlock.index (tailIndex B i) :=
    (B.levels.orderIsoOfFin rfl).strictMono hi
  change (B.toBlock.index zero).val < _ at hh
  rwa [index_first B zero rfl] at hh

private def pairFree (D E : LocalBlock π) (h : Disjoint D.toBlock.levels E.toBlock.levels) :
    Fin (D.length - 1) ⊕ Fin (E.length - 1) → Free (twoBlocks D.toBlock E.toBlock h)
  | .inl i => ⟨(0, D.toBlock.index (tailIndex D i)), index_mem D _, index_tail D i⟩
  | .inr i => ⟨(1, E.toBlock.index (tailIndex E i)), index_mem E _, index_tail E i⟩

private theorem tailIndex_injective (B : LocalBlock π) : Injective (tailIndex B) :=
  fun _ _ hij => Fin.ext (Nat.succ.inj (congrArg Fin.val hij))

private theorem tailIndex_surj (B : LocalBlock π) {i : Fin B.length} (hi : i.val ≠ 0) :
    ∃ j, tailIndex B j = i := by
  have hlen := i.isLt
  exact ⟨⟨i.val - 1, by omega⟩, Fin.ext (by change i.val - 1 + 1 = _; omega)⟩

private def pairFreeEquiv (D E : LocalBlock π) (h : Disjoint D.toBlock.levels E.toBlock.levels) :
    Fin (D.length - 1) ⊕ Fin (E.length - 1) ≃ Free (twoBlocks D.toBlock E.toBlock h) := by
  refine Equiv.ofBijective (pairFree D E h) ⟨?_, ?_⟩
  · rintro (i | i) (j | j) he
    · exact congrArg Sum.inl (tailIndex_injective D (index_injective D
        (congrArg (fun a : Free (twoBlocks D.toBlock E.toBlock h) => a.val.2) he)))
    · exact (zero_ne_one (congrArg (fun a : Free (twoBlocks D.toBlock E.toBlock h) => a.val.1) he)).elim
    · exact (one_ne_zero (congrArg (fun a : Free (twoBlocks D.toBlock E.toBlock h) => a.val.1) he)).elim
    · exact congrArg Sum.inr (tailIndex_injective E (index_injective E
        (congrArg (fun a : Free (twoBlocks D.toBlock E.toBlock h) => a.val.2) he)))
  · rintro ⟨⟨j, i⟩, hi, hlo⟩
    fin_cases j
    · obtain ⟨a, rfl⟩ := index_surj D hi
      obtain ⟨k, rfl⟩ := tailIndex_surj D (fun ha => (ne_of_lt hlo) (index_first D a ha).symm)
      exact ⟨.inl k, rfl⟩
    · obtain ⟨a, rfl⟩ := index_surj E hi
      obtain ⟨k, rfl⟩ := tailIndex_surj E (fun ha => (ne_of_lt hlo) (index_first E a ha).symm)
      exact ⟨.inr k, rfl⟩

private theorem fillSum_tail (B : LocalBlock π) (s : ℝ) (v : V (Fin (B.length - 1)))
    (i : Fin (B.length - 1)) : QuantileChart.fillSum B s v (tailIndex B i) = v i := by
  unfold QuantileChart.fillSum tailIndex
  rw [Function.comp_apply, Fin.cast_cast, Fin.cast_eq_self, Fin.cons_succ]

private theorem fillSum_first (B : LocalBlock π) (s : ℝ) (v : V (Fin (B.length - 1)))
    (i : Fin B.length) (hi : i.val = 0) :
    QuantileChart.fillSum B s v i = s - ∑ j, v j := by
  unfold QuantileChart.fillSum
  have he : i.cast (by have := B.two; omega : B.length = B.length - 1 + 1) = 0 :=
    Fin.ext hi
  rw [Function.comp_apply, he, Fin.cons_zero]

private theorem chosen_record_site (Ds : Blocks n 2) {x : Site d n}
    (hx : ∃ j i, i ∈ (Ds.val j).levels ∧ π.val.scoredSite i = x)
    (j : Fin 2) (i : Fin n) (hi : i ∈ (Ds.val j).levels) (he : π.val.scoredSite i = x) :
    Classical.choose hx = j ∧ Classical.choose (Classical.choose_spec hx) = i := by
  have hmem := Classical.choose_spec (Classical.choose_spec hx)
  have hi' := site_level_injective (hmem.2.trans he.symm)
  exact ⟨by
    by_contra hn
    exact Finset.disjoint_left.mp (Ds.property hn) (hi' ▸ hmem.1) hi,
    hi'⟩

/-- Split the omitted coordinates of the block record into the two local weight slices of eq:ratio.
Reordering these coordinates preserves Lebesgue measure and the actual record density. -/
theorem recordDensity_pair (p : PDF (W d n)) (s : ℝ)
    (y : ResidualRecord π D.toBlock E.toBlock h) :
    recordDensity p π (twoBlocks D.toBlock E.toBlock h) (insertPair s y) =
      ∫⁻ z : V (Fin (D.length - 1)) × V (Fin (E.length - 1)),
        p (pairField y (QuantileChart.fillSum D s z.1) (QuantileChart.fillSum E y.1 z.2)) := by
  classical
  let a := pairFreeEquiv D E h
  let e := (MeasurableEquiv.sumPiEquivProdPi
    (fun _ : Fin (D.length - 1) ⊕ Fin (E.length - 1) => ℝ)).symm.trans
      (MeasurableEquiv.piCongrLeft (fun _ => ℝ) a)
  have he : MeasurePreserving e volume volume :=
    (volume_measurePreserving_piCongrLeft (fun _ => ℝ) a).comp
      (volume_measurePreserving_sumPiEquivProdPi_symm (fun _ => ℝ))
  unfold recordDensity
  rw [← he.lintegral_comp_emb e.measurableEmbedding]
  apply lintegral_congr
  intro z
  have heval (j : Fin (D.length - 1) ⊕ Fin (E.length - 1)) :
      e z (pairFree D E h j) = Sum.elim z.1 z.2 j := by
    change (MeasurableEquiv.piCongrLeft (fun _ => ℝ) a) _ (a j) = _
    rw [MeasurableEquiv.piCongrLeft_apply_apply]
    rfl
  have ha (j : Fin (D.length - 1) ⊕ Fin (E.length - 1)) :
      a j = pairFree D E h j := rfl
  have htagD (i : Fin (D.length - 1)) : (pairFree D E h (.inl i)).val.1 = 0 := rfl
  have htagE (i : Fin (E.length - 1)) : (pairFree D E h (.inr i)).val.1 = 1 := rfl
  have hsumD : (∑ j, if j.val.1 = 0 then e z j else 0) = ∑ i, z.1 i := by
    rw [← a.sum_comp (fun j => if j.val.1 = 0 then e z j else 0), Fintype.sum_sum_type]
    simp only [ha, heval, htagD, htagE,
      Sum.elim_inl, ↓reduceIte, one_ne_zero, Finset.sum_const_zero, add_zero]
  have hsumE : (∑ j, if j.val.1 = 1 then e z j else 0) = ∑ i, z.2 i := by
    rw [← a.sum_comp (fun j => if j.val.1 = 1 then e z j else 0), Fintype.sum_sum_type]
    simp only [ha, heval, htagD, htagE,
      Sum.elim_inr, ↓reduceIte, zero_ne_one, Finset.sum_const_zero, zero_add]
  apply congrArg (fun w => p w)
  funext x
  obtain ⟨j, rfl⟩ := (pairSites D E h).surjective x
  change _ = pairField y (QuantileChart.fillSum D s z.1) (QuantileChart.fillSum E y.1 z.2)
    (pairSite D E h j)
  rw [pairField_at]
  rcases j with i | i | x
  · have hx : ∃ j a, a ∈ ((twoBlocks D.toBlock E.toBlock h).val j).levels ∧
        π.val.scoredSite a = π.val.scoredSite (D.toBlock.index i) :=
      ⟨0, _, index_mem D i, rfl⟩
    obtain ⟨hj, hi⟩ := chosen_record_site _ hx 0 _ (index_mem D i) rfl
    simp only [show pairSites D E h (.inl i) = π.val.scoredSite (D.toBlock.index i) from rfl,
      dite_eq_left hx, Sum.elim_inl]
    by_cases hz : i.val = 0
    · have hnlo : ¬ ((twoBlocks D.toBlock E.toBlock h).val (Classical.choose hx)).lo <
          (Classical.choose (Classical.choose_spec hx)).val := by
        rw [hi, hj]
        change ¬ D.lo < (D.toBlock.index i).val
        rw [index_first D i hz]
        exact lt_irrefl _
      rw [dite_eq_right hnlo]
      simp only [hj, insertPair, ↓reduceIte, hsumD, fillSum_first D s z.1 i hz]
    · obtain ⟨k, rfl⟩ := tailIndex_surj D hz
      have hlo : ((twoBlocks D.toBlock E.toBlock h).val (Classical.choose hx)).lo <
          (Classical.choose (Classical.choose_spec hx)).val := by
        rw [hi, hj]
        exact index_tail D k
      rw [dite_eq_left hlo, fillSum_tail]
      refine Eq.trans ?_ (heval (.inl k))
      exact congrArg (e z) (Subtype.ext (Prod.ext hj hi))
  · have hx : ∃ j a, a ∈ ((twoBlocks D.toBlock E.toBlock h).val j).levels ∧
        π.val.scoredSite a = π.val.scoredSite (E.toBlock.index i) :=
      ⟨1, _, index_mem E i, rfl⟩
    obtain ⟨hj, hi⟩ := chosen_record_site _ hx 1 _ (index_mem E i) rfl
    simp only [show pairSites D E h (.inr (.inl i)) = π.val.scoredSite (E.toBlock.index i) from rfl,
      dite_eq_left hx, Sum.elim_inr, Sum.elim_inl]
    by_cases hz : i.val = 0
    · have hnlo : ¬ ((twoBlocks D.toBlock E.toBlock h).val (Classical.choose hx)).lo <
          (Classical.choose (Classical.choose_spec hx)).val := by
        rw [hi, hj]
        change ¬ E.lo < (E.toBlock.index i).val
        rw [index_first E i hz]
        exact lt_irrefl _
      rw [dite_eq_right hnlo]
      simp only [hj, insertPair, one_ne_zero, ite_false, hsumE, fillSum_first E y.1 z.2 i hz]
    · obtain ⟨k, rfl⟩ := tailIndex_surj E hz
      have hlo : ((twoBlocks D.toBlock E.toBlock h).val (Classical.choose hx)).lo <
          (Classical.choose (Classical.choose_spec hx)).val := by
        rw [hi, hj]
        exact index_tail E k
      rw [dite_eq_left hlo, fillSum_tail]
      refine Eq.trans ?_ (heval (.inr k))
      exact congrArg (e z) (Subtype.ext (Prod.ext hj hi))
  · have hx : ¬ ∃ j a, a ∈ ((twoBlocks D.toBlock E.toBlock h).val j).levels ∧
        π.val.scoredSite a = x.val := fun ⟨j, a, ha, he'⟩ => x.property j a ha he'
    simp only [show pairSites D E h (.inr (.inr x)) = x.val from rfl,
      dite_eq_right hx, insertPair, Sum.elim_inr]

end

end VarianceBound.Fluctuation.FiberRatio
