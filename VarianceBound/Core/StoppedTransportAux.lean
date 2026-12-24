module

public import VarianceBound.Common.PlanDefs2
import Mathlib.MeasureTheory.Measure.RegularityCompacts
import Mathlib.Topology.UniformSpace.Uniformizable
import VarianceBound.Core.Lift
import VarianceBound.Core.QuantileChartLaw
import VarianceBound.Fluctuation.Model.ExcursionAux

@[expose] public section

open MeasureTheory Measure Set
open scoped BigOperators Classical ENNReal Topology

namespace VarianceBound.Fluctuation

noncomputable section
variable {d n : ℕ} {b : Reward d n} {hn : 1 ≤ n} {π : Rep b hn}
  {f : ℝ → ℝ}

namespace MoveFamily

variable {Jx : Type*} (M : MoveFamily π Jx)

private theorem index_mem_buffer (D : LocalBlock π) (i : Fin D.length) :
    D.toBlock.index i ∈ D.buffer.levels := by
  have hi : D.toBlock.index i ∈ D.levels := (D.levels.orderIsoOfFin rfl i).property
  simp only [Block.levels, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
  change D.lo - (D.hi - D.lo) ≤ _ ∧ _ < D.hi + (D.hi - D.lo)
  omega

/-- The indexed active coordinates of the simultaneous chart in `eq:jac`. -/
abbrev Active := Σ j, Fin (M.block j).length

/-- The field site of a block coordinate in `eq:jac`. -/
def site (a : M.Active) : Site d n :=
  π.val.scoredSite ((M.block a.1).toBlock.index a.2)

private theorem site_injective : Function.Injective M.site := by
  rintro ⟨j, i⟩ ⟨k, l⟩ h
  have hlevel : (M.block j).toBlock.index i = (M.block k).toBlock.index l := by
    apply Fin.ext
    simpa only [site, scoredSite_level] using congrArg (fun x : Site d n => level x.val) h
  have hjk : j = k := by
    by_contra hne
    exact (Finset.disjoint_left.mp (M.disjoint_buffers hne)) (index_mem_buffer _ i)
      (hlevel ▸ index_mem_buffer _ l)
  subst k
  have hil : i = l := (Finset.orderIsoOfFin (M.block j).levels rfl).injective (Subtype.ext hlevel)
  subst l
  rfl

end MoveFamily

/-- At an active site, the update in `eq:jac` uses the original quantiles
at the shifted sum. The chart existence and uniqueness input is `quantile_chart`. -/
theorem move_at_active_of_deps
    (h_quantile_chart : ∀ {d n : ℕ} {b : Reward d n} {hn : 1 ≤ n} {π : Rep b hn}
        {f : ℝ → ℝ} (hf : Normalized f) (D : LocalBlock π),
      letI : Fact (LogConcaveDensity f) := ⟨hf.1.1⟩
      Nonempty (QuantileChart f D) ∧ Subsingleton (QuantileChart f D))
    {d n : ℕ} {b : Reward d n} {hn : 1 ≤ n} {π : Rep b hn} {f : ℝ → ℝ} {Jx : Type*}
    (hf : Normalized f) [Fintype Jx]
    (M : MoveFamily π Jx) (w : {w : W d n // M.Window hf w})
    (u : ℝ) (hu : u ∈ Icc (0 : ℝ) 1) (j : Jx) (i : Fin (M.block j).length)
    (x : Site d n) (_hx : π.val.scoredSite ((M.block j).toBlock.index i) = x) :
    letI : Fact (LogConcaveDensity f) := ⟨hf.1.1⟩
    ∀ τ : QuantileChart f (M.block j),
      let D := M.block j
      let e := exterior D w.val
      let a := (τ.fiber e ⟨localWeights D w.val, w.property.1 j⟩).2
      let s : Sums f D e := ⟨blockSum D w.val + u * M.shift j, w.property.2 u hu j⟩
      M.at hf w u hu x = τ.weights e s a i := by
  let : Fact (LogConcaveDensity f) := ⟨hf.1.1⟩
  intro τ
  have hx : ∃ j : Jx, ∃ i : Fin (M.block j).length,
      π.val.scoredSite ((M.block j).toBlock.index i) = x := ⟨j, i, _hx⟩
  -- Disjoint buffers identify the unique active coordinate selected by the guard.
  have ha : (⟨hx.choose, hx.choose_spec.choose⟩ : M.Active) = ⟨j, i⟩ :=
    M.site_injective (hx.choose_spec.choose_spec.trans _hx.symm)
  have hq := h_quantile_chart hf (M.block j)
  let update (a : M.Active) :=
    let D := M.block a.1
    let e := exterior D w.val
    if hQ : Nonempty (QuantileChart f D) then
      let Q := Classical.choice hQ
      Q.weights e ⟨blockSum D w.val + u * M.shift a.1, w.property.2 u hu a.1⟩
        (Q.fiber e ⟨localWeights D w.val, w.property.1 a.1⟩).2 a.2
    else w.val x
  rw [MoveFamily.at, dite_eq_left hx]
  change update ⟨hx.choose, hx.choose_spec.choose⟩ = _
  rw [ha]
  unfold update
  let : Subsingleton (QuantileChart f (M.block j)) := hq.2
  rw [dite_eq_left hq.1, Subsingleton.elim (Classical.choice hq.1) τ]

variable {Jx : Type*} in
/-- At an inactive site, the update in `eq:jac` leaves the weight unchanged. -/
theorem move_at_inactive (hf : Normalized f) [Fintype Jx]
    (M : MoveFamily π Jx) (w : {w : W d n // M.Window hf w})
    (u : ℝ) (hu : u ∈ Icc (0 : ℝ) 1) (x : Site d n)
    (_hx : ¬ ∃ j : Jx, ∃ i : Fin (M.block j).length,
      π.val.scoredSite ((M.block j).toBlock.index i) = x) :
    M.at hf w u hu x = w.val x := by
  simp only [MoveFamily.at, dite_eq_right _hx]

/-- Every active sum follows its prescribed linear shift in `eq:jac`, using `quantile_chart` for the inverse fiber. -/
theorem move_local_sum_of_deps
    (h_quantile_chart : ∀ {d n : ℕ} {b : Reward d n} {hn : 1 ≤ n} {π : Rep b hn}
        {f : ℝ → ℝ} (hf : Normalized f) (D : LocalBlock π),
      letI : Fact (LogConcaveDensity f) := ⟨hf.1.1⟩
      Nonempty (QuantileChart f D) ∧ Subsingleton (QuantileChart f D))
    {d n : ℕ} {b : Reward d n} {hn : 1 ≤ n} {π : Rep b hn} {f : ℝ → ℝ} {Jx : Type*}
    (hf : Normalized f) [Fintype Jx]
    (M : MoveFamily π Jx) (w : {w : W d n // M.Window hf w})
    (u : ℝ) (hu : u ∈ Icc (0 : ℝ) 1) (j : Jx) :
    blockSum (M.block j) (M.at hf w u hu) = blockSum (M.block j) w.val + u * M.shift j := by
  let : Fact (LogConcaveDensity f) := ⟨hf.1.1⟩
  let D := M.block j
  let τ := Classical.choice (h_quantile_chart hf D).1
  let e := exterior D w.val
  let a := (τ.fiber e ⟨localWeights D w.val, w.property.1 j⟩).2
  let s : Sums f D e := ⟨blockSum D w.val + u * M.shift j, w.property.2 u hu j⟩
  let v := (τ.fiber e).symm (s, a)
  -- The inverse fiber gives the active vector with sum equal to its first coordinate.
  have hweights : localWeights D (M.at hf w u hu) = v.val := by
    funext i
    exact move_at_active_of_deps h_quantile_chart hf M w u hu j i _ rfl τ
  have hsum := congrArg Prod.fst (τ.fiber_eq e v)
  rw [MeasurableEquiv.apply_symm_apply] at hsum
  change (s.val : ℝ) = (τ.equiv ⟨(e, v.val), v.property⟩).val.2.1 at hsum
  change (∑ i, localWeights D (M.at hf w u hu) i) = s.val
  rw [hweights, hsum, τ.sum_eq]

namespace MoveFamily

variable {Jx : Type*} (M : MoveFamily π Jx)

private theorem assemble_eq_at_buffer (j : Jx) (w z : W d n)
    (he : ∀ x, x ∉ range M.site → w x = z x)
    (v : V (Fin (M.block j).length)) (i : Fin n) (hi : i ∈ (M.block j).buffer.levels)
    (ρ : Rep b hn) :
    assemble (exterior (M.block j) w) v (ρ.val.scoredSite i) =
      assemble (exterior (M.block j) z) v (ρ.val.scoredSite i) := by
  let x := ρ.val.scoredSite i
  by_cases hj : ∃ k : Fin (M.block j).length,
    π.val.scoredSite ((M.block j).toBlock.index k) = ρ.val.scoredSite i
  · simp only [assemble, dite_eq_left hj]
  · simp only [assemble, dite_eq_right hj]
    refine he x ?_
    rintro ⟨⟨k, l⟩, hkl⟩
    have hlevel : (M.block k).toBlock.index l = i := by
      apply Fin.ext
      simpa only [site, x, scoredSite_level] using congrArg (fun y : Site d n => level y.val) hkl
    have hkj : k = j := by
      by_contra hne
      exact (Finset.disjoint_left.mp (M.disjoint_buffers hne)) (index_mem_buffer _ l)
        (hlevel.symm ▸ hi)
    subst k
    exact hj ⟨l, hkl⟩

private theorem local_gap_eq (j : Jx) (w z : W d n)
    (he : ∀ x, x ∉ range M.site → w x = z x)
    (v : V (Fin (M.block j).length)) (g : Exc π) (hg : g ∈ (M.block j).localExcursions) :
    gap g (assemble (exterior (M.block j) w) v) =
      gap g (assemble (exterior (M.block j) z) v) := by
  have heb : I g ⊆ (M.block j).buffer.levels := ((Finset.mem_filter.mp hg).2).1
  rw [excursion_gap_sum g (assemble (exterior (M.block j) w) v),
    excursion_gap_sum g (assemble (exterior (M.block j) z) v)]
  congr 1
  exact Finset.sum_congr rfl fun i hi => by
    rw [M.assemble_eq_at_buffer j w z he v i (heb hi) π,
      M.assemble_eq_at_buffer j w z he v i (heb hi) g.val]

private theorem feasible_eq (j : Jx) (w z : W d n)
    (he : ∀ x, x ∉ range M.site → w x = z x) :
    Feasible f (M.block j) (exterior (M.block j) w) =
      Feasible f (M.block j) (exterior (M.block j) z) := by
  ext v
  simp only [Feasible, mem_ofPred_eq]
  exact and_congr_right fun _ =>
    forall_congr' fun g => forall_congr' fun hg => by rw [M.local_gap_eq j w z he v g hg]

private theorem kernel_eq (j : Jx) (w z : W d n)
    (he : ∀ x, x ∉ range M.site → w x = z x) :
    K f (M.block j) (exterior (M.block j) w) =
      K f (M.block j) (exterior (M.block j) z) := by
  funext h
  rw [height_kernel_restrict, height_kernel_restrict, M.feasible_eq j w z he]

private theorem sum_density_eq (hf : Normalized f) (j : Jx) (w z : W d n)
    (he : ∀ x, x ∉ range M.site → w x = z x) :
    letI : Fact (LogConcaveDensity f) := ⟨hf.1.1⟩
    k f (M.block j) (exterior (M.block j) w) =
      k f (M.block j) (exterior (M.block j) z) := by
  let : Fact (LogConcaveDensity f) := ⟨hf.1.1⟩
  let D := M.block j
  funext s
  have hw := height_kernel_marginal D hf (exterior D w) 0 s
  have hz := height_kernel_marginal D hf (exterior D z) 0 s
  rw [M.kernel_eq j w z he] at hw
  have heq := congrArg ENNReal.toReal (hw.symm.trans hz)
  simpa only [sub_zero, ENNReal.toReal_ofReal (((local_kernel D hf).2 _).2.1 _).1] using heq

end MoveFamily

private theorem prefix_feasible {D : LocalBlock π} {e : Ext D}
    (v : Feasible f D e) :
    ∃ a : EndpointHeights f D e, a.val = (0, ∑ i, v.val i) := by
  let h := «prefix» v.val
  have hzero : h 0 = 0 := by simp [h, «prefix»]
  have hlast : h (Fin.last D.length) = ∑ i, v.val i := by
    unfold h «prefix»
    rw [Finset.filter_true_of_mem fun i _ => i.isLt]
  have hstep (i : Fin D.length) : h i.succ - h i.castSucc = v.val i := by
    have hinsert : Finset.univ.filter (fun k : Fin D.length => k.val < i.succ.val) =
        insert i (Finset.univ.filter (fun k : Fin D.length => k.val < i.castSucc.val)) := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Fin.val_succ, Fin.val_castSucc, ← Fin.val_inj]
      omega
    have hi : i ∉ Finset.univ.filter (fun k : Fin D.length => k.val < i.castSucc.val) := by
      simp
    simp only [h, «prefix», hinsert, Finset.sum_insert hi, add_sub_cancel_right]
  have hk : 0 < K f D e h := by
    rw [height_kernel_restrict, funext hstep, indicator_of_mem v.property]
    exact bot_lt_iff_ne_bot.mpr (Finset.prod_ne_zero_iff.mpr
      fun i _ => (ENNReal.ofReal_pos.mpr (v.property.1 i)).ne')
  exact ⟨⟨(0, _), h, hzero, hlast, hk⟩, rfl⟩

private theorem fiber_quantiles_eq [Fact (LogConcaveDensity f)] {D : LocalBlock π}
    (τ : QuantileChart f D) {e e' : Ext D} (hK : K f D e = K f D e')
    (v : V (Fin D.length)) (hv : v ∈ Feasible f D e) (hv' : v ∈ Feasible f D e') :
    (τ.fiber e ⟨v, hv⟩).2 = (τ.fiber e' ⟨v, hv'⟩).2 := by
  let y := τ.fiber e ⟨v, hv⟩
  let y' := τ.fiber e' ⟨v, hv'⟩
  have hs : y.1.val = ∑ i, v i :=
    (congrArg Prod.fst (τ.fiber_eq e ⟨v, hv⟩)).trans (τ.sum_eq _)
  have hs' : y'.1.val = ∑ i, v i :=
    (congrArg Prod.fst (τ.fiber_eq e' ⟨v, hv'⟩)).trans (τ.sum_eq _)
  obtain ⟨a, ha⟩ := prefix_feasible (⟨v, hv⟩ : Feasible f D e)
  obtain ⟨a', ha'⟩ := prefix_feasible (⟨v, hv'⟩ : Feasible f D e')
  let H := τ.heights e a y.2
  let H' := τ.heights e' a' y'.2
  have hinc (i : Fin D.length) : H i.succ - H i.castSucc = v i :=
    (τ.weights_eq e y.1 y.2 a (ha.trans (congrArg (0, ·) hs.symm)) i).symm.trans
      (congrArg (fun z : Feasible f D e => z.val i) ((τ.fiber e).symm_apply_apply _))
  have hinc' (i : Fin D.length) : H' i.succ - H' i.castSucc = v i :=
    (τ.weights_eq e' y'.1 y'.2 a' (ha'.trans (congrArg (0, ·) hs'.symm)) i).symm.trans
      (congrArg (fun z : Feasible f D e' => z.val i) ((τ.fiber e').symm_apply_apply _))
  -- With the same left endpoint and increments, the two sampled height vectors agree.
  have hHH : H = H' := by
    funext i
    induction i using Fin.induction with
    | zero =>
      exact (τ.heights_ends e a y.2).1.trans
        ((congrArg Prod.fst ha).trans
          (((τ.heights_ends e' a' y'.2).1.trans (congrArg Prod.fst ha')).symm))
    | succ i ih =>
      linarith only [hinc i, hinc' i, ih]
  -- The same height prefix and kernel give the same conditional CDF value.
  funext i
  let he := τ.heights_feasible e a y.2
  let he' := τ.heights_feasible e' a' y'.2
  let p : FeasiblePrefix f D e i := ⟨H, H, he, fun _ _ => rfl⟩
  let p' : FeasiblePrefix f D e' i := ⟨H', H', he', fun _ _ => rfl⟩
  have hnext : H (nextHeight D i) ∈ {a | ∃ u : NextSupport f D e i p, u.val = a} :=
    ⟨⟨_, H, he, rfl, fun _ _ => rfl⟩, rfl⟩
  have hnext' : H' (nextHeight D i) ∈ {a | ∃ u : NextSupport f D e' i p', u.val = a} :=
    ⟨⟨_, H', he', rfl, fun _ _ => rfl⟩, rfl⟩
  apply Subtype.ext
  rw [← τ.heights_step e a y.2 i hnext, ← τ.heights_step e' a' y'.2 i hnext',
    τ.cdf_eq, τ.cdf_eq, hnext.choose_spec, hnext'.choose_spec]
  change ((lmarginal _ _ (fun h => if h (nextHeight D i) ≤ H (nextHeight D i)
      then K f D e h else 0) H) / (lmarginal _ _ (K f D e) H)).toReal =
    ((lmarginal _ _ (fun h => if h (nextHeight D i) ≤ H' (nextHeight D i)
      then K f D e' h else 0) H') / (lmarginal _ _ (K f D e') H')).toReal
  rw [hHH, hK]

/-- The simultaneous update in `eq:jac` preserves each active kernel and its forward
quantiles, with `quantile_chart` giving the local inverse. -/
theorem move_local_quantiles_of_deps
    (h_quantile_chart : ∀ {d n : ℕ} {b : Reward d n} {hn : 1 ≤ n} {π : Rep b hn}
        {f : ℝ → ℝ} (hf : Normalized f) (D : LocalBlock π),
      letI : Fact (LogConcaveDensity f) := ⟨hf.1.1⟩
      Nonempty (QuantileChart f D) ∧ Subsingleton (QuantileChart f D))
    {d n : ℕ} {b : Reward d n} {hn : 1 ≤ n} {π : Rep b hn} {f : ℝ → ℝ} {Jx : Type*}
    (hf : Normalized f) [Fintype Jx]
    (M : MoveFamily π Jx) (w : {w : W d n // M.Window hf w})
    (u : ℝ) (hu : u ∈ Icc (0 : ℝ) 1) (j : Jx) :
    letI : Fact (LogConcaveDensity f) := ⟨hf.1.1⟩
    let D := M.block j
    let z := M.at hf w u hu
    let e := exterior D w.val
    let e' := exterior D z
    K f D e' = K f D e ∧
      ∃ hz : localWeights D z ∈ Feasible f D e',
        ∀ τ : QuantileChart f D,
          (τ.fiber e' ⟨localWeights D z, hz⟩).2 =
            (τ.fiber e ⟨localWeights D w.val, w.property.1 j⟩).2 := by
  let : Fact (LogConcaveDensity f) := ⟨hf.1.1⟩
  let D := M.block j
  let z := M.at hf w u hu
  have he (x : Site d n) (hx : x ∉ range M.site) : z x = w.val x :=
    move_at_inactive hf M w u hu x (fun ⟨j, i, hi⟩ => hx ⟨⟨j, i⟩, hi⟩)
  -- The disjoint buffers make the changed exterior immaterial to this local kernel.
  have hK := M.kernel_eq (f := f) j z w.val he
  let e := exterior D w.val
  let e' := exterior D z
  let s : Sums f D e := ⟨blockSum D w.val + u * M.shift j, w.property.2 u hu j⟩
  have hweights (τ : QuantileChart f D) :
      localWeights D z = τ.weights e s (τ.fiber e ⟨localWeights D w.val, w.property.1 j⟩).2 :=
    funext fun i => move_at_active_of_deps h_quantile_chart hf M w u hu j i _ rfl τ
  let τ := Classical.choice (h_quantile_chart hf D).1
  have hv : localWeights D z ∈ Feasible f D e :=
    hweights τ ▸ ((τ.fiber e).symm (s, _)).property
  have hz : localWeights D z ∈ Feasible f D e' := M.feasible_eq j z w.val he ▸ hv
  refine ⟨hK, hz, fun Q => ?_⟩
  rw [fiber_quantiles_eq Q hK _ hz hv]
  have hvec : (⟨localWeights D z, hv⟩ : Feasible f D e) =
      (Q.fiber e).symm (s, (Q.fiber e ⟨localWeights D w.val, w.property.1 j⟩).2) :=
    Subtype.ext (hweights Q)
  rw [hvec, MeasurableEquiv.apply_symm_apply]

variable {Jx : Type*}

/-- At an active site, the update in `eq:jac` uses the original quantiles at the shifted sum. -/
theorem move_at_active (hf : Normalized f) [Fintype Jx]
    (M : MoveFamily π Jx) (w : {w : W d n // M.Window hf w})
    (u : ℝ) (hu : u ∈ Icc (0 : ℝ) 1) (j : Jx) (i : Fin (M.block j).length)
    (x : Site d n) (_hx : π.val.scoredSite ((M.block j).toBlock.index i) = x) :
    letI : Fact (LogConcaveDensity f) := ⟨hf.1.1⟩
    ∀ τ : QuantileChart f (M.block j),
      let D := M.block j
      let e := exterior D w.val
      let a := (τ.fiber e ⟨localWeights D w.val, w.property.1 j⟩).2
      let s : Sums f D e := ⟨blockSum D w.val + u * M.shift j, w.property.2 u hu j⟩
      M.at hf w u hu x = τ.weights e s a i :=
  move_at_active_of_deps quantile_chart hf M w u hu j i x _hx

/-- Every active sum follows its prescribed linear shift in `eq:jac`. -/
theorem move_local_sum (hf : Normalized f) [Fintype Jx]
    (M : MoveFamily π Jx) (w : {w : W d n // M.Window hf w})
    (u : ℝ) (hu : u ∈ Icc (0 : ℝ) 1) (j : Jx) :
    blockSum (M.block j) (M.at hf w u hu) = blockSum (M.block j) w.val + u * M.shift j :=
  move_local_sum_of_deps quantile_chart hf M w u hu j

/-- The simultaneous update in `eq:jac` preserves each active kernel and its forward quantiles. -/
theorem move_local_quantiles (hf : Normalized f) [Fintype Jx]
    (M : MoveFamily π Jx) (w : {w : W d n // M.Window hf w})
    (u : ℝ) (hu : u ∈ Icc (0 : ℝ) 1) (j : Jx) :
    letI : Fact (LogConcaveDensity f) := ⟨hf.1.1⟩
    let D := M.block j
    let z := M.at hf w u hu
    let e := exterior D w.val
    let e' := exterior D z
    K f D e' = K f D e ∧
      ∃ hz : localWeights D z ∈ Feasible f D e',
        ∀ τ : QuantileChart f D,
          (τ.fiber e' ⟨localWeights D z, hz⟩).2 =
            (τ.fiber e ⟨localWeights D w.val, w.property.1 j⟩).2 :=
  move_local_quantiles_of_deps quantile_chart hf M w u hu j

namespace MoveFamily

variable (M : MoveFamily π Jx)

/-- The sites held fixed in the simultaneous change of variables of `eq:jac`. -/
abbrev Inactive := {x : Site d n // x ∉ range M.site}

/-- The partition into active and fixed sites for `eq:jac`. -/
def sitePartition : M.Inactive ⊕ M.Active ≃ Site d n :=
  Equiv.ofBijective (Sum.elim Subtype.val M.site) ⟨by
    intro a b hab
    cases a with
    | inl x =>
      cases b with
      | inl y => exact congrArg Sum.inl (Subtype.ext hab)
      | inr y => exact (x.property ⟨y, hab.symm⟩).elim
    | inr x =>
      cases b with
      | inl y => exact (y.property ⟨x, hab⟩).elim
      | inr y => exact congrArg Sum.inr (M.site_injective hab), by
    intro x
    by_cases hx : x ∈ range M.site
    · obtain ⟨a, ha⟩ := hx
      exact ⟨.inr a, ha⟩
    · exact ⟨.inl ⟨x, hx⟩, rfl⟩⟩

/-- Separate the common exterior and active weight vectors in the product chart of `eq:jac`. -/
def splitWeights : W d n ≃ᵐ V M.Inactive × (∀ j, V (Fin (M.block j).length)) :=
  (MeasurableEquiv.piCongrLeft (fun _ : Site d n => ℝ) M.sitePartition).symm.trans
    ((MeasurableEquiv.sumPiEquivProdPi (fun _ => ℝ)).trans
      (MeasurableEquiv.refl _ |>.prodCongr (MeasurableEquiv.piCurry (fun _ _ => ℝ))))

/-- The exterior for one kernel in `eq:jac`, with zero fill at other active sites.
The kernel is independent of that fill by disjointness of the padded buffers. -/
def commonExterior (e : V M.Inactive) (j : Jx) : Ext (M.block j) :=
  exterior (M.block j) (M.splitWeights.symm (e, 0))

private theorem split_active (w : W d n) (j : Jx) :
    (M.splitWeights w).2 j = localWeights (M.block j) w := rfl

private theorem split_inactive (w : W d n) (x : M.Inactive) :
    (M.splitWeights w).1 x = w x.val := rfl

private theorem common_inactive (w : W d n) (x : Site d n) (hx : x ∉ range M.site) :
    M.splitWeights.symm ((M.splitWeights w).1, 0) x = w x := by
  have h := congrArg (fun z => z.1 (⟨x, hx⟩ : M.Inactive))
    (M.splitWeights.apply_symm_apply ((M.splitWeights w).1, 0))
  exact h

/-- The local density in `eq:jac` is recovered from the common exterior. -/
theorem common_sum_density (hf : Normalized f) (w : W d n) (j : Jx) :
    letI : Fact (LogConcaveDensity f) := ⟨hf.1.1⟩
    k f (M.block j) (M.commonExterior (M.splitWeights w).1 j) =
      k f (M.block j) (exterior (M.block j) w) :=
  M.sum_density_eq hf j _ w (M.common_inactive w)

/-- The disjoint buffers in `eq:jac` let us test local feasibility in the common exterior. -/
theorem common_feasible (w : W d n) (j : Jx) :
    Feasible f (M.block j) (M.commonExterior (M.splitWeights w).1 j) =
      Feasible f (M.block j) (exterior (M.block j) w) :=
  M.feasible_eq j _ w (M.common_inactive w)

private theorem common_kernel (w : W d n) (j : Jx) :
    K f (M.block j) (M.commonExterior (M.splitWeights w).1 j) =
      K f (M.block j) (exterior (M.block j) w) :=
  M.kernel_eq j _ w (M.common_inactive w)

private theorem measurable_ext (j : Jx) : Measurable (exterior (M.block j)) :=
  measurable_pi_iff.mpr fun x => measurable_pi_apply x.val

/-- Reading the filled exterior in the joint chart for `eq:jac` is measurable. -/
theorem commonExterior_measurable (j : Jx) : Measurable (fun e => M.commonExterior e j) :=
  (M.measurable_ext j).comp (M.splitWeights.symm.measurable.comp
    (measurable_id.prodMk measurable_const))

/-- The locally feasible fields used for the simultaneous chart in `eq:jac`. -/
abbrev LocalDomain (f : ℝ → ℝ) :=
  {w : W d n // ∀ j, localWeights (M.block j) w ∈ Feasible f (M.block j) (exterior (M.block j) w)}

/-- Ambient coordinates for `eq:jac`, with one sum and quantile vector per active block. -/
abbrev Coordinates :=
  V M.Inactive × (∀ j, ℝ × Quantiles (M.block j))

/-- The joint positive kernel domain for the product chart of `eq:jac`. -/
abbrev PositiveCoordinates (f : ℝ → ℝ) [Fact (LogConcaveDensity f)] :=
  {z : M.Coordinates // ∀ j, 0 < k f (M.block j) (M.commonExterior z.1 j) (z.2 j).1}

variable [Fact (LogConcaveDensity f)]
variable (Q : ∀ j, QuantileChart f (M.block j))

/-- Read one feasible local input at the common exterior in `eq:jac`. -/
def localInput (w : M.LocalDomain f) (j : Jx) : Local f (M.block j) :=
  ⟨(M.commonExterior (M.splitWeights w.val).1 j, localWeights (M.block j) w.val),
    M.common_feasible w.val j ▸ w.property j⟩

/-- Read all sums and quantiles together in `eq:jac`. -/
def chartForward (w : M.LocalDomain f) : M.PositiveCoordinates f :=
  ⟨((M.splitWeights w.val).1, fun j => ((Q j).equiv (M.localInput w j)).val.2), fun j => by
    change 0 < k f (M.block j) (M.localInput w j).val.1
      ((Q j).equiv (M.localInput w j)).val.2.1
    rw [← (Q j).exterior_eq (M.localInput w j)]
    exact ((Q j).equiv (M.localInput w j)).property⟩

/-- Recover one block at its chart coordinates in `eq:jac`. -/
def chartWeights (z : M.PositiveCoordinates f) (j : Jx) : Local f (M.block j) :=
  (Q j).equiv.symm ⟨(M.commonExterior z.val.1 j, z.val.2 j), z.property j⟩

private theorem chartWeights_ext (z : M.PositiveCoordinates f) (j : Jx) :
    (M.chartWeights Q z j).val.1 = M.commonExterior z.val.1 j := by
  rw [← (Q j).exterior_eq, chartWeights, MeasurableEquiv.apply_symm_apply]

/-- Assemble the field from its common exterior and local inverses in `eq:jac`. -/
def chartBackward (z : M.PositiveCoordinates f) : M.LocalDomain f :=
  let w := M.splitWeights.symm (z.val.1, fun j => (M.chartWeights Q z j).val.2)
  ⟨w, fun j => by
    rw [← M.common_feasible w j, ← M.split_active, MeasurableEquiv.apply_symm_apply,
      ← M.chartWeights_ext Q z j]
    exact (M.chartWeights Q z j).property⟩

/-- The simultaneous measurable product chart in `eq:jac` from the local charts of
`lem:lift`. -/
def productChart : M.LocalDomain f ≃ᵐ M.PositiveCoordinates f where
  toFun := M.chartForward Q
  invFun := M.chartBackward Q
  left_inv w := by
    apply Subtype.ext
    change M.splitWeights.symm (_, _) = w.val
    apply M.splitWeights.injective
    rw [MeasurableEquiv.apply_symm_apply]
    congr 1
    funext j
    have hj : M.chartWeights Q (M.chartForward Q w) j = M.localInput w j := by
      rw [chartWeights, ← (Q j).equiv.symm_apply_apply (M.localInput w j)]
      apply congrArg (Q j).equiv.symm
      apply Subtype.ext
      exact Prod.ext ((Q j).exterior_eq (M.localInput w j)).symm rfl
    exact congrArg (fun x : Local f (M.block j) => x.val.2) hj
  right_inv z := by
    apply Subtype.ext
    have hsplit : M.splitWeights (M.chartBackward Q z).val =
        (z.val.1, fun j => (M.chartWeights Q z j).val.2) :=
      M.splitWeights.apply_symm_apply _
    apply Prod.ext
    · change (M.splitWeights (M.chartBackward Q z).val).1 = z.val.1
      exact congrArg Prod.fst hsplit
    · funext j
      change ((Q j).equiv (M.localInput (M.chartBackward Q z) j)).val.2 = z.val.2 j
      have hj : M.localInput (M.chartBackward Q z) j = M.chartWeights Q z j := by
        apply Subtype.ext
        have he := congrArg Prod.fst hsplit
        have hw := congrArg (fun x => x.2 j) hsplit
        refine Prod.ext ?_ hw
        change M.commonExterior (M.splitWeights (M.chartBackward Q z).val).1 j = _
        rw [he, M.chartWeights_ext Q z j]
      rw [hj, chartWeights, MeasurableEquiv.apply_symm_apply]
  measurable_toFun := by
    have hw : Measurable (fun w : M.LocalDomain f => M.splitWeights w.val) :=
      M.splitWeights.measurable.comp measurable_subtypeVal
    apply Measurable.subtype_mk
    refine hw.fst.prodMk (measurable_pi_iff.mpr fun j => ?_)
    have hj : Measurable (fun w => M.localInput w j) :=
      (((M.commonExterior_measurable j).comp hw.fst).prodMk
        ((measurable_pi_apply j).comp hw.snd)).subtype_mk
    exact (measurable_snd.comp (measurable_subtypeVal.comp (Q j).equiv.measurable)).comp hj
  measurable_invFun := by
    apply Measurable.subtype_mk
    have hz : Measurable (fun z : M.PositiveCoordinates f => z.val) := measurable_subtypeVal
    refine M.splitWeights.symm.measurable.comp (hz.fst.prodMk (measurable_pi_iff.mpr fun j => ?_))
    have hj : Measurable (fun z : M.PositiveCoordinates f =>
        (⟨(M.commonExterior z.val.1 j, z.val.2 j), z.property j⟩ : ChartTarget f (M.block j))) :=
      (((M.commonExterior_measurable j).comp hz.fst).prodMk
        ((measurable_pi_apply j).comp hz.snd)).subtype_mk
    exact (measurable_snd.comp (measurable_subtypeVal.comp (Q j).equiv.symm.measurable)).comp hj

/-- In the joint chart of `eq:jac`, each block sum and its forward quantiles
are read at the actual exterior, whose local kernel agrees with the common exterior. -/
theorem productChart_block (w : M.LocalDomain f) (j : Jx) :
    ((M.productChart Q w).val.2 j).1 = blockSum (M.block j) w.val ∧
    ((M.productChart Q w).val.2 j).2 =
      ((Q j).fiber (exterior (M.block j) w.val)
        ⟨localWeights (M.block j) w.val, w.property j⟩).2 := by
  let D := M.block j
  let Qj := Q j
  have h := Qj.fiber_eq (M.commonExterior (M.splitWeights w.val).1 j)
    ⟨localWeights D w.val, (M.common_feasible w.val j) ▸ w.property j⟩
  refine ⟨Qj.sum_eq (M.localInput w j), (congrArg Prod.snd h).symm.trans ?_⟩
  exact fiber_quantiles_eq Qj (M.common_kernel w.val j) _ _ _

/-- A simultaneous update of `eq:jac` translates every sum while keeping the common
exterior and quantiles. `quantile_chart` identifies the guarded local update. -/
theorem productChart_at
    (h_quantile_chart : ∀ {d n : ℕ} {b : Reward d n} {hn : 1 ≤ n} {π : Rep b hn}
        {f : ℝ → ℝ} (hf : Normalized f) (D : LocalBlock π),
      letI : Fact (LogConcaveDensity f) := ⟨hf.1.1⟩
      Nonempty (QuantileChart f D) ∧ Subsingleton (QuantileChart f D))
    (hf : Normalized f) [Fintype Jx]
    (w : {w : W d n // M.Window hf w}) (u : ℝ) (hu : u ∈ Icc (0 : ℝ) 1) :
    ∃ hz : ∀ j, localWeights (M.block j) (M.at hf w u hu) ∈
        Feasible f (M.block j) (exterior (M.block j) (M.at hf w u hu)),
      let y := M.productChart Q ⟨w.val, w.property.1⟩
      (M.productChart Q ⟨M.at hf w u hu, hz⟩).val =
        (y.val.1, fun j => ((y.val.2 j).1 + u * M.shift j, (y.val.2 j).2)) := by
  have hq j := (move_local_quantiles_of_deps h_quantile_chart hf M w u hu j).2
  choose hz hquant using hq
  refine ⟨hz, Prod.ext (funext fun x => ?_) (funext fun j => ?_)⟩
  · change (M.splitWeights (M.at hf w u hu)).1 x = (M.splitWeights w.val).1 x
    rw [M.split_inactive, M.split_inactive]
    exact move_at_inactive hf M w u hu _ (fun ⟨j, i, hi⟩ => x.property ⟨⟨j, i⟩, hi⟩)
  · have hy := M.productChart_block Q ⟨w.val, w.property.1⟩ j
    have hy' := M.productChart_block Q ⟨M.at hf w u hu, hz⟩ j
    exact Prod.ext (hy'.1.trans ((move_local_sum_of_deps h_quantile_chart hf M w u hu j).trans
      (congrArg (fun s => s + u * M.shift j) hy.1.symm)))
      (hy'.2.trans ((hquant j (Q j)).trans hy.2.symm))

/-- The common exterior and active coordinates of `eq:jac` are independent
under the product site law before imposing local feasibility. -/
theorem splitWeights_preserving [Fintype Jx] [Fintype M.Inactive] :
    MeasurePreserving M.splitWeights (μ f)
      ((Measure.pi fun _ : M.Inactive => μf f).prod
        (Measure.pi fun j : Jx => Measure.pi fun _ : Fin (M.block j).length => μf f)) := by
  let C := MeasurableEquiv.piCurry (fun (j : Jx) (_ : Fin (M.block j).length) => ℝ)
  let m := Measure.pi fun j : Jx => Measure.pi fun _ : Fin (M.block j).length => μf f
  have hc : MeasurePreserving C (Measure.pi fun _ : M.Active => μf f) m := by
    apply MeasurePreserving.symm C.symm
    refine ⟨C.symm.measurable, (Measure.pi_eq fun A hA => ?_).symm⟩
    rw [C.symm.map_apply (univ.pi A)]
    have he : C.symm ⁻¹' univ.pi A = univ.pi (fun j => univ.pi (fun i => A ⟨j, i⟩)) := by
      ext x
      simp only [C, mem_preimage, MeasurableEquiv.coe_piCurry_symm, Sigma.uncurry,
        mem_pi, mem_univ, forall_true_left, Sigma.forall]
    rw [he]
    simp only [m, Measure.pi_pi, Fintype.prod_sigma]
  exact ((MeasurePreserving.id _).prod hc).comp
    ((measurePreserving_sumPiEquivProdPi (fun _ => μf f)).comp
      (measurePreserving_piCongrLeft (fun _ => μf f) M.sitePartition).symm)

end MoveFamily

/-- The trajectory in `eq:jac` is continuous on its local window by `lift_bounds` and `quantile_chart`. -/
theorem move_continuous
    (h_quantile_chart : ∀ {d n : ℕ} {b : Reward d n} {hn : 1 ≤ n} {π : Rep b hn}
        {f : ℝ → ℝ} (hf : Normalized f) (D : LocalBlock π),
      letI : Fact (LogConcaveDensity f) := ⟨hf.1.1⟩
      Nonempty (QuantileChart f D) ∧ Subsingleton (QuantileChart f D))
    (hf : Normalized f) [Fintype Jx] (M : MoveFamily π Jx)
    (w : {w : W d n // M.Window hf w}) :
    Continuous fun u : Icc (0 : ℝ) 1 => M.at hf w u.val u.property := by
  let : Fact (LogConcaveDensity f) := ⟨hf.1.1⟩
  refine continuous_pi_iff.mpr fun x => ?_
  by_cases hx : ∃ j, ∃ i : Fin (M.block j).length, M.site ⟨j, i⟩ = x
  · obtain ⟨j, i, hi⟩ := hx
    let D := M.block j
    let Q := Classical.choice (h_quantile_chart hf D).1
    let e := exterior D w.val
    let a := (Q.fiber e ⟨localWeights D w.val, w.property.1 j⟩).2
    let s (u : Icc (0 : ℝ) 1) : Sums f D e :=
      ⟨blockSum D w.val + u.val * M.shift j, w.property.2 u.val u.property j⟩
    simp_rw [move_at_active_of_deps h_quantile_chart hf M w _ _ j i x hi Q]
    change Continuous fun u : Icc (0 : ℝ) 1 => Q.weights e (s u) a i
    apply LipschitzWith.continuous (K := ⟨|M.shift j|, abs_nonneg _⟩)
    refine LipschitzWith.of_dist_le_mul fun u v => ?_
    change dist _ _ ≤ |M.shift j| * dist u.val v.val
    rw [Real.dist_eq, Real.dist_eq, mul_comm]
    have hb (u v : Icc (0 : ℝ) 1) (h : s u ≤ s v) :
        |Q.weights e (s v) a i - Q.weights e (s u) a i| ≤ |(s v).val - (s u).val| :=
      ((lift_bounds Q e (s u) (s v) h a).2.2 i).trans (le_abs_self _)
    have hd : |(s u).val - (s v).val| = |u.val - v.val| * |M.shift j| := by
      change |blockSum D w.val + u.val * M.shift j - (blockSum D w.val + v.val * M.shift j)| = _
      rw [show blockSum D w.val + u.val * M.shift j - (blockSum D w.val + v.val * M.shift j) =
        (u.val - v.val) * M.shift j by ring, abs_mul]
    rcases le_total (s u) (s v) with h | h
    · rw [abs_sub_comm, ← hd, abs_sub_comm (s u).val]
      exact hb u v h
    · rw [← hd]
      exact hb v u h
  · simp_rw [move_at_inactive hf M w _ _ x hx]
    exact continuous_const

/-- The output record in `eq:jac` recovers the common exterior and both sums.
The individually retained sites of `record` are exactly the inactive sites of
the pair chart. -/
theorem pairRecord_coordinates (π : Rep b hn) (G : PairGeometry n) (t : ℝ) :
    let M := pairMove π G t
    ∃ e : PairRecord π G.D.toBlock G.E.toBlock G.disjoint → V M.Inactive,
      Measurable e ∧ ∀ w : W d n,
        e (pairRecord π G.D.toBlock G.E.toBlock G.disjoint w) = (M.splitWeights w).1 ∧
          ∀ j, pairRecord π G.D.toBlock G.E.toBlock G.disjoint w (.inl j) =
            blockSum (M.block j) w := by
  let M := pairMove π G t
  let Ds := twoBlocks G.D.toBlock G.E.toBlock G.disjoint
  have hblock (j : Fin 2) : Ds.val j = (M.block j).toBlock := by
    fin_cases j <;> rfl
  -- A site retained by the joint chart is individually retained by the record.
  let keep (x : M.Inactive) : Kept π Ds := ⟨x.val, fun j a ha hax => by
    let D := (M.block j).toBlock
    have ha' : a ∈ D.levels := by
      rw [hblock j] at ha
      exact ha
    let E := D.levels.orderIsoOfFin rfl
    let i := E.symm ⟨a, ha'⟩
    have hi : D.index i = a := congrArg Subtype.val (E.apply_symm_apply ⟨a, ha'⟩)
    apply x.property
    exact ⟨⟨j, i⟩, (congrArg π.val.scoredSite hi).trans hax⟩⟩
  refine ⟨fun y x => y (.inr (keep x)),
    measurable_pi_iff.mpr fun x => measurable_pi_apply (Sum.inr (keep x)), ?_⟩
  refine fun w => ⟨rfl, fun j => ?_⟩
  -- Enumerating the levels of a block gives its original sum coordinate.
  change (∑ a ∈ (Ds.val j).levels, w (π.val.scoredSite a)) = blockSum (M.block j) w
  rw [hblock j]
  let D := (M.block j).toBlock
  change (∑ a ∈ D.levels, w (π.val.scoredSite a)) =
    ∑ i : Fin D.length, w (π.val.scoredSite (D.index i))
  rw [← Finset.sum_attach, ← Finset.univ_eq_attach]
  exact (Fintype.sum_equiv (D.levels.orderIsoOfFin rfl).toEquiv
    (fun i => w (π.val.scoredSite (D.index i))) (fun a => w (π.val.scoredSite a.val))
    (fun _ => rfl)).symm

end

end VarianceBound.Fluctuation
