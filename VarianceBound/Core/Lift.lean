module

public import VarianceBound.Common.PlanDefsAux
import Mathlib.Algebra.Order.Star.Int
import VarianceBound.Core.LocalKernelAux
import VarianceBound.Fluctuation.Model.ExcursionAux

@[expose] public section

open Set
open scoped BigOperators ENNReal

namespace VarianceBound.Fluctuation

noncomputable section

variable {d n : ℕ} {b : Reward d n} {hn : 1 ≤ n} {π : Rep b hn} {f : ℝ → ℝ}
  [Fact (LogConcaveDensity f)] {D : LocalBlock π}

private theorem prefix_increments {m : ℕ} (H : V (Fin (m + 1))) (j : Fin (m + 1)) :
    «prefix» (fun i => H i.succ - H i.castSucc) j = H j - H 0 := by
  let height (k : ℕ) := H ⟨min k m, Nat.lt_succ_of_le (min_le_right _ _)⟩
  calc
    _ = ∑ k ∈ Finset.range j.val, (height (k + 1) - height k) := by
      unfold «prefix»
      apply Finset.sum_nbij Fin.val
      · intro i hi
        exact Finset.mem_range.mpr (Finset.mem_filter.mp hi).2
      · intro i _ k _ hik
        exact Fin.ext hik
      · intro k hk
        have hkj := Finset.mem_range.mp hk
        let i : Fin m := ⟨k, hkj.trans_le (Nat.le_of_lt_succ j.isLt)⟩
        exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hkj⟩, rfl⟩
      · intro i _
        have hi := i.isLt
        simp only [height, Nat.min_eq_left hi.le, Nat.min_eq_left (Nat.succ_le_of_lt hi)]
        rfl
    _ = _ := by
      rw [Finset.sum_range_sub]
      simp only [height, Nat.min_eq_left (Nat.le_of_lt_succ j.isLt), Nat.zero_min]
      congr 1

private theorem prefix_last {m : ℕ} (w : V (Fin m)) :
    «prefix» w (Fin.last m) = ∑ i, w i := by
  unfold «prefix»
  rw [Finset.filter_true_of_mem fun i _ => i.isLt]

private theorem suffix_eq_total_sub_prefix {m : ℕ} (w : V (Fin m)) (j : Fin (m + 1)) :
    suffix w j = (∑ i, w i) - «prefix» w j := by
  apply eq_sub_of_add_eq'
  simpa only [«prefix», suffix, not_lt] using
    (Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin m => i.val < j.val) w)

private theorem zero_left_endpoint (τ : QuantileChart f D) (e : Ext D)
    (s : Sums f D e) (u : Quantiles D) :
    ∃ z : EndpointHeights f D e, z.val = (0, s.val) := by
  -- The inverse fiber supplies feasible increments with the prescribed sum.
  let w := (τ.fiber e).symm (s, u)
  have hfiber : τ.fiber e w = (s, u) := (τ.fiber e).apply_symm_apply _
  have hsum : ∑ i, w.val i = s.val := by
    have hfirst := congrArg Prod.fst (τ.fiber_eq e w)
    rw [hfiber] at hfirst
    exact (τ.sum_eq ⟨(e, w.val), w.property⟩).symm.trans hfirst.symm
  let H := «prefix» w.val
  have hzero : H 0 = 0 := by
    simp [H, «prefix»]
  have hsteps (i : Fin D.length) : H i.succ - H i.castSucc = w.val i := by
    have hfilter : Finset.univ.filter (fun k : Fin D.length => k.val < i.succ.val) =
        insert i (Finset.univ.filter (fun k : Fin D.length => k.val < i.castSucc.val)) := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Fin.val_succ, Fin.val_castSucc, ← Fin.val_inj]
      omega
    have hi : i ∉ Finset.univ.filter (fun k : Fin D.length => k.val < i.castSucc.val) := by
      simp
    simp only [H, «prefix», hfilter, Finset.sum_insert hi, add_sub_cancel_right]
  have hend : H (Fin.last D.length) = s.val := (prefix_last w.val).trans hsum
  have hpos : 0 < K f D e H := by
    rw [height_kernel_restrict, show (fun i : Fin D.length => H i.succ - H i.castSucc) =
      w.val from funext hsteps, indicator_of_mem w.property]
    exact bot_lt_iff_ne_bot.mpr (Finset.prod_ne_zero_iff.mpr
      fun i _ => (ENNReal.ofReal_pos.mpr (w.property.1 i)).ne')
  exact ⟨⟨(0, s.val), H, hzero, hend, hpos⟩, rfl⟩

/-- In `lem:lift`, raising the sum at fixed quantiles raises each prefix and suffix by
at most the sum increase and bounds the absolute change of each weight by the same amount. -/
theorem lift_bounds (τ : QuantileChart f D) (e : Ext D)
    (s s' : Sums f D e) (h : s ≤ s') (u : Quantiles D) :
    let w := τ.weights e s u
    let w' := τ.weights e s' u
    (∀ j, «prefix» w' j - «prefix» w j ∈ Icc 0 (s'.val-s.val)) ∧
    (∀ j, suffix w' j - suffix w j ∈ Icc 0 (s'.val-s.val)) ∧
    (∀ j, |w' j - w j| ≤ s'.val-s.val) := by
  obtain ⟨z, hz⟩ := zero_left_endpoint τ e s u
  obtain ⟨z', hz'⟩ := zero_left_endpoint τ e s' u
  have hs : s.val ≤ s'.val := h
  -- Raise the right endpoint with the quantiles held fixed.
  have hright : z.val ≤ z'.val := by rw [hz, hz']; exact ⟨le_rfl, hs⟩
  have hmono := τ.heights_mono e z z' hright u
  -- Raise the left endpoint to match the translation of the original sample.
  let t := s'.val - s.val
  have hleft : z'.val ≤ (translateEndpoints z t).val := by
    change z'.val ≤ (z.val.1 + t, z.val.2 + t)
    rw [hz, hz']
    exact ⟨by dsimp [t]; linarith only [hs], by dsimp [t]; linarith⟩
  have htranslated := τ.heights_mono e z' (translateEndpoints z t) hleft u
  have hchange (j : Fin (D.length + 1)) :
      τ.heights e z' u j - τ.heights e z u j ∈ Icc 0 t := by
    have hj := htranslated j
    rw [τ.heights_add] at hj
    exact ⟨sub_nonneg.mpr (hmono j), by linarith only [hj]⟩
  -- Adjacent increments telescope to the prefix heights and the total sum.
  have hprefix (a : Sums f D e) (v : EndpointHeights f D e) (hv : v.val = (0, a.val))
      (j : Fin (D.length + 1)) : «prefix» (τ.weights e a u) j = τ.heights e v u j := by
    have hw : τ.weights e a u = fun i => τ.heights e v u i.succ - τ.heights e v u i.castSucc :=
      funext (τ.weights_eq e a u v hv)
    have hzero := (τ.heights_ends e v u).1
    rw [hv] at hzero
    rw [hw, prefix_increments, hzero, sub_zero]
  have htotal (a : Sums f D e) (v : EndpointHeights f D e) (hv : v.val = (0, a.val)) :
      ∑ i, τ.weights e a u i = a.val :=
    (prefix_last _).symm.trans ((hprefix a v hv _).trans ((τ.heights_ends e v u).2.trans
      (congrArg Prod.snd hv)))
  -- A suffix is the terminal height minus its prefix. A weight is a consecutive difference.
  refine ⟨fun j => ?_, fun j => ?_, fun i => ?_⟩
  · rw [hprefix s' z' hz', hprefix s z hz]
    exact hchange j
  · rw [suffix_eq_total_sub_prefix, suffix_eq_total_sub_prefix, htotal s' z' hz',
      htotal s z hz, hprefix s' z' hz', hprefix s z hz]
    have hj := hchange j
    exact ⟨by linarith only [hj.2], by linarith only [hj.1]⟩
  · change |((τ.fiber e).symm (s', u)).val i - ((τ.fiber e).symm (s, u)).val i| ≤ t
    rw [τ.weights_eq e s' u z' hz', τ.weights_eq e s u z hz, abs_le]
    exact ⟨by linarith only [(hchange i.succ).1, (hchange i.castSucc).2],
      by linarith only [(hchange i.succ).2, (hchange i.castSucc).1]⟩

/-- The cancellation in `lift-exterior` repeats the argument of the private
`active_gap_sum`. This identity may be derived from that lemma if it is exported later. -/
private theorem gap_change_sum (e : Ext D) (g : Exc π) (w w' : V (Fin D.length)) :
    gap g (assemble e w') - gap g (assemble e w) =
      ∑ i ∈ Finset.univ.filter (fun i => D.toBlock.index i ∈ I g), (w' i - w i) := by
  classical
  let index := D.levels.orderIsoOfFin rfl
  have hsite {ρ : Rep b hn} {i j : Fin n}
      (h : π.val.scoredSite i = ρ.val.scoredSite j) : i = j :=
    Fin.ext (by rw [← scoredSite_level π.val i, h, scoredSite_level ρ.val j])
  -- The terminal reward cancels, and the competitor on the interval is exterior.
  have hcomp (j : Fin n) (hj : j ∈ I g) :
      assemble e w' (g.val.val.scoredSite j) = assemble e w (g.val.val.scoredSite j) := by
    have hext : ¬ ∃ i, π.val.scoredSite (D.toBlock.index i) = g.val.val.scoredSite j := by
      rintro ⟨i, hi⟩
      exact (mem_excursion_levels g j).mp hj (hsite hi ▸ hi)
    simp only [assemble, dite_eq_right hext]
  rw [excursion_gap_sum g (assemble e w'), excursion_gap_sum g (assemble e w),
    add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
  have hcancel (j : Fin n) (hj : j ∈ I g) :
      (assemble e w' (π.val.scoredSite j) - assemble e w' (g.val.val.scoredSite j)) -
        (assemble e w (π.val.scoredSite j) - assemble e w (g.val.val.scoredSite j)) =
      assemble e w' (π.val.scoredSite j) - assemble e w (π.val.scoredSite j) := by
    rw [hcomp j hj, sub_sub_sub_cancel_right]
  rw [Finset.sum_congr rfl hcancel]
  -- The original path changes only on the active block. Reindex the intersection by block indices.
  rw [← Finset.sum_filter_of_ne (p := fun j : Fin n => j ∈ D.levels)]
  · symm
    apply Finset.sum_nbij D.toBlock.index
    · intro i hi
      exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hi).2, (index i).property⟩
    · intro i _ k _ hik
      exact index.injective (Subtype.ext hik)
    · intro j hj
      obtain ⟨hjI, hjD⟩ := Finset.mem_filter.mp hj
      obtain ⟨i, hi⟩ := index.surjective ⟨j, hjD⟩
      have hij : D.toBlock.index i = j := congrArg Subtype.val hi
      exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij.symm ▸ hjI⟩, hij⟩
    · intro i _
      have hactive : ∃ k, π.val.scoredSite (D.toBlock.index k) =
          π.val.scoredSite (D.toBlock.index i) := ⟨i, rfl⟩
      have hi : Classical.choose hactive = i :=
        index.injective (Subtype.ext (hsite (Classical.choose_spec hactive)))
      simp only [assemble, dite_eq_left hactive, hi]
  · intro j _ hchange
    by_contra hj
    have hext : ¬ ∃ i, π.val.scoredSite (D.toBlock.index i) = π.val.scoredSite j := by
      rintro ⟨i, hi⟩
      exact hj (hsite hi ▸ (index i).property)
    exact hchange (by simp only [assemble, dite_eq_right hext, sub_self])

private theorem prefix_cut {m : ℕ} (p : Fin m → Prop)
    (hdown : ∀ i j, i ≤ j → p j → p i) :
    ∃ c : Fin (m + 1), ∀ i, p i ↔ i.val < c.val := by
  classical
  let excluded := Finset.univ.filter (fun i => ¬ p i)
  by_cases hne : excluded.Nonempty
  · let first := excluded.min' hne
    have hfirst := (Finset.mem_filter.mp (excluded.min'_mem hne)).2
    refine ⟨first.castSucc, fun i => ⟨fun hi => ?_, fun hi => ?_⟩⟩
    · exact lt_of_not_ge fun hfi => hfirst (hdown first i hfi hi)
    · by_contra hpi
      exact (not_le_of_gt hi) (excluded.min'_le i
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpi⟩))
  · refine ⟨Fin.last m, fun i => ⟨fun _ => i.isLt, fun _ => ?_⟩⟩
    by_contra hi
    exact hne ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩

/-- In `lift-exterior`, if an excursion reaches outside the buffer, raising the sum
at fixed quantiles raises its gap by at most the sum increase. -/
theorem exterior_gap_lift (τ : QuantileChart f D) (g : Exc π)
    (hI : ¬ I g ⊆ D.buffer.levels) (e : Ext D)
    (s s' : Sums f D e) (h : s ≤ s') (u : Quantiles D) :
    gap g (assemble e (τ.weights e s' u)) - gap g (assemble e (τ.weights e s u))
      ∈ Icc 0 (s'.val-s.val) := by
  classical
  -- An exterior level lies to one side of the active block.
  obtain ⟨B, hB⟩ := g.property
  have hinterval (j : Fin n) : j ∈ I g ↔ B.lo ≤ j.val ∧ j.val < B.hi := by
    simp only [I, Finset.mem_filter, Finset.mem_univ, true_and, hB, Block.levels]
  obtain ⟨j, hjI, hjbuf⟩ := Finset.not_subset.mp hI
  have hj := (hinterval j).mp hjI
  change j ∉ Finset.univ.filter (fun k : Fin n =>
    D.lo - (D.hi - D.lo) ≤ k.val ∧ k.val < D.hi + (D.hi - D.lo)) at hjbuf
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hjbuf
  have hside : j.val < D.lo ∨ D.hi ≤ j.val := by omega
  let index := D.levels.orderIsoOfFin rfl
  have hin (i : Fin D.length) : D.lo ≤ (D.toBlock.index i).val ∧
      (D.toBlock.index i).val < D.hi := by
    have hi : D.toBlock.index i ∈ D.levels := (index i).property
    exact (Finset.mem_filter.mp hi).2
  have hmono : Monotone (fun i => (D.toBlock.index i).val) :=
    fun _ _ hik => index.monotone hik
  -- A left exterior level leaves a prefix, and a right exterior level leaves a suffix.
  obtain ⟨hprefix, hsuffix, _⟩ := lift_bounds τ e s s' h u
  rw [gap_change_sum]
  rcases hside with hleft | hright
  · obtain ⟨cut, hcut⟩ := prefix_cut (fun i => D.toBlock.index i ∈ I g) (by
      intro i k hik hk
      exact (hinterval _).mpr ⟨by linarith only [hj.1, hleft, (hin i).1],
        (hmono hik).trans_lt ((hinterval _).mp hk).2⟩)
    simpa only [«prefix», ← Finset.sum_sub_distrib, hcut] using hprefix cut
  · obtain ⟨cut, hcut⟩ := prefix_cut (fun i => D.toBlock.index i ∉ I g) (by
      intro i k hik hk hi
      exact hk ((hinterval _).mpr ⟨((hinterval _).mp hi).1.trans (hmono hik),
        by linarith only [hj.2, hright, (hin k).2]⟩))
    have hcut' (i) : D.toBlock.index i ∈ I g ↔ cut.val ≤ i.val := by
      simpa only [not_not, not_lt] using not_congr (hcut i)
    simpa only [suffix, ← Finset.sum_sub_distrib, hcut'] using hsuffix cut

end

end VarianceBound.Fluctuation
