module

public import VarianceBound.Common.PlanDefs3
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import VarianceBound.Core.DyadicGeometryAux
import VarianceBound.Core.ProductivePair
import VarianceBound.Core.QuantileChartLaw
import VarianceBound.Core.StoppedTransport
import VarianceBound.Core.StoppedTransportAux
import VarianceBound.Core.TyingExcursion
import VarianceBound.Fluctuation.Model.Excursion
import VarianceBound.Fluctuation.Model.ExcursionAux

@[expose] public section

open MeasureTheory Measure Filter Set
open scoped BigOperators Classical ENNReal

namespace VarianceBound.Fluctuation

noncomputable section

universe u_1

variable {d n J r : ℕ} {b : Reward d n} {hn : 1 ≤ n} {π : Rep b hn} {f : ℝ → ℝ}
  {cH : Ioo (0 : ℝ) 1} {κ : PairConstants} {L : ℝ}
  {s : FixedScales d J r cH κ L} {o : Fin (2^J)} {S : Finset (Fin s.K)}

private theorem survivor_subset_good (w : Ωπ s.cell) (j : Fin s.K)
    (hj : j ∈ s.survivor o w) : j ∈ s.good o w :=
  (Finset.mem_filter.mp hj).1

private theorem empty_simultaneousSuccess (w : Ωπ s.cell) :
    simultaneousSuccess s o w ∅ := by
  let hm : ∀ j ∈ (∅ : Finset (Fin s.K)), s.setup.InMiddle j o :=
    fun _ hj => (Finset.notMem_empty _ hj).elim
  let M := scaleMove s o ∅ hm false
  have hw : M.Window s.normalized w.val :=
    ⟨fun j => (Finset.notMem_empty _ j.1.property).elim,
      fun _ _ j => (Finset.notMem_empty _ j.1.property).elim⟩
  refine ⟨hm, hw, fun u hu => ?_⟩
  have heq : M.at s.normalized ⟨w.val, hw⟩ u hu = w.val := by
    funext x
    have hx : ¬ ∃ j : (∅ : Finset (Fin s.K)) × Fin 2, ∃ i : Fin (M.block j).length,
        s.cell.val.val.scoredSite ((M.block j).toBlock.index i) = x :=
      fun ⟨j, _⟩ => (Finset.notMem_empty _ j.1.property).elim
    unfold MoveFamily.at
    split
    · rename_i h
      exact (hx h).elim
    · rfl
  change M.at s.normalized ⟨w.val, hw⟩ u hu ∈ Strict s.f s.b s.cell.val
  exact heq.symm ▸ w.property

private theorem survivor_success (w : Ωπ s.cell) (hS : S ⊆ s.survivor o w) :
    simultaneousSuccess s o w S := by
  by_contra hfail
  -- A smallest failing subset of the survivors would have been removed.
  let F := {T : Finset (Fin s.K) | T ⊆ S ∧ ¬ simultaneousSuccess s o w T}
  obtain ⟨T, hT, hmin⟩ := Set.exists_min_image F Finset.card (Set.toFinite F)
    ⟨S, Finset.Subset.rfl, hfail⟩
  have hgood : T ⊆ s.good o w := fun j hj =>
    survivor_subset_good w j (hS (hT.1 hj))
  have hminimal : MinimalFail s o w T := by
    refine ⟨hgood, hT.2, ?_⟩
    intro U hU
    by_contra hfailU
    exact (Finset.card_lt_card hU).not_ge (hmin U ⟨hU.subset.trans hT.1, hfailU⟩)
  obtain ⟨j, hj⟩ : T.Nonempty := by
    by_contra hnT
    have hT₀ := Finset.not_nonempty_iff_eq_empty.mp hnT
    exact hT.2 (hT₀ ▸ empty_simultaneousSuccess (o := o) w)
  exact (Finset.mem_filter.mp (hS (hT.1 hj))).2 ⟨T, hminimal, hj⟩

private theorem survivor_fiber_measurable
    (h_productive_measurable : ∀ (G : PairGeometry (2^J)),
      MeasurableSet (Productive s.normalized s.cell G s.params))
    (h_minimal_fail_measurable : ∀ T : Finset (Fin s.K),
      MeasurableSet {z : Fin (2^J) × Ωπ s.cell | MinimalFail s z.1 z.2 T})
    (o : Fin (2^J)) (S : Finset (Fin s.K)) :
    MeasurableSet {w : Ωπ s.cell | s.survivor o w = S} := by
  -- Each scale's membership is the productive test minus the failures containing it.
  have hgood (j : Fin s.K) : MeasurableSet {w : Ωπ s.cell | j ∈ s.good o w} := by
    have heq : {w : Ωπ s.cell | j ∈ s.good o w} =
        ⋃ ho : s.setup.InMiddle j o,
          {w | RegularAt s.normalized.1 s.cell (scalePair s.setup j o ho) cH s.params.xi ∧
            w ∈ Productive s.normalized s.cell (scalePair s.setup j o ho) s.params} := by
      ext w
      simp [FixedScales.good]
    rw [heq]
    refine MeasurableSet.iUnion fun ho => ?_
    exact (MeasurableSet.const _).inter (h_productive_measurable _)
  have hremoved (j : Fin s.K) : MeasurableSet
      {w : Ωπ s.cell | ∃ T : Finset (Fin s.K), MinimalFail s o w T ∧ j ∈ T} := by
    have heq : {w : Ωπ s.cell | ∃ T : Finset (Fin s.K), MinimalFail s o w T ∧ j ∈ T} =
        ⋃ T : Finset (Fin s.K), {w : Ωπ s.cell | MinimalFail s o w T ∧ j ∈ T} := by
      ext w
      simp
    rw [heq]
    refine MeasurableSet.iUnion fun T => ?_
    exact ((h_minimal_fail_measurable T).preimage
      (measurable_const.prodMk measurable_id)).inter (MeasurableSet.const _)
  have hmem (j : Fin s.K) : MeasurableSet {w : Ωπ s.cell | j ∈ s.survivor o w} := by
    convert (hgood j).diff (hremoved j) using 1
    ext w
    simp only [FixedScales.survivor, Finset.mem_filter, mem_ofPred_eq, Set.mem_sdiff]
  have heq : {w : Ωπ s.cell | s.survivor o w = S} =
      ⋂ j : Fin s.K, {w : Ωπ s.cell | j ∈ s.survivor o w ↔ j ∈ S} := by
    ext w
    simp [Finset.ext_iff]
  rw [heq]
  refine MeasurableSet.iInter fun j => ?_
  by_cases hj : j ∈ S
  · simpa only [hj, iff_true] using hmem j
  · simp only [hj, iff_false]
    exact (hmem j).compl

private theorem right_kernel_gain (hf : Normalized f) (D : LocalBlock π)
    (e : Ext D) (p t B : ℝ) (ht : 0 ≤ t) :
    letI : Fact (LogConcaveDensity f) := ⟨hf.1.1⟩
    ∀ (hpos : ∀ y ∈ Icc (p - t) p, 0 < k f D e y),
      (∀ y (hy : y ∈ Icc (p - t) p), B ≤ ψ hf D e ⟨y, hpos y hy⟩) →
      Real.exp (B * t) ≤ k f D e (p - t) / k f D e p := by
  let : Fact (LogConcaveDensity f) := ⟨hf.1.1⟩
  intro hpos hpressure
  let F := Real.log ∘ k f D e
  have hpt : p - t ≤ p := sub_le_self _ ht
  have hleft := hpos (p - t) ⟨le_rfl, hpt⟩
  have hright := hpos p ⟨hpt, le_rfl⟩
  -- The log derivative is the negative pressure on the compact positive interval.
  obtain ⟨hac, hderiv⟩ := (pressure_ac hf D).2 e ⟨p - t, hleft⟩ ⟨p, hright⟩ hpt
  have hae : ∀ᵐ y ∂volume.restrict (Icc (p - t) p), deriv F y ≤ -B := by
    filter_upwards [hderiv, ae_restrict_mem measurableSet_Icc] with y hd hy
    obtain ⟨hypos, hd⟩ := hd
    have hpressure' : B ≤ ψ hf D e ⟨y, hypos⟩ := hpressure y hy
    exact hd.deriv.trans_le (neg_le_neg hpressure')
  -- Integrating gives the log gain when the sum decreases by t.
  have hIntegral := intervalIntegral.integral_mono_ae_restrict hpt
    hac.intervalIntegrable_deriv (intervalIntegrable_const (c := -B)) hae
  rw [hac.integral_deriv_eq_sub, intervalIntegral.integral_const, smul_eq_mul] at hIntegral
  have hlog : B * t ≤ Real.log (k f D e (p - t)) - Real.log (k f D e p) := by
    change F p - F (p - t) ≤ (p - (p - t)) * -B at hIntegral
    change B * t ≤ F (p - t) - F p
    nlinarith only [hIntegral]
  have hg := Real.exp_le_exp.mpr hlog
  rwa [Real.exp_sub, Real.exp_log hleft, Real.exp_log hright] at hg

-- The single right-side index is implicit, and ULift matches the transport universe.
private def rightMove (hm : ∀ j ∈ S, s.setup.InMiddle j o) :
    MoveFamily s.cell.val (ULift.{u_1} S) where
  block j := (scaleMove s o S hm true).block (j.down, (0 : Fin 1))
  shift j := (scaleMove s o S hm true).shift (j.down, (0 : Fin 1))
  disjoint_buffers := fun {_ _} hne =>
    (scaleMove s o S hm true).disjoint_buffers fun he =>
      hne (ULift.ext (congrArg Prod.fst he))

private theorem right_window (hm : ∀ j ∈ S, s.setup.InMiddle j o)
    {w : W d (2^J)} (hw : (scaleMove s o S hm false).Window s.normalized w) :
    (rightMove hm).Window s.normalized w :=
  ⟨fun j => hw.1 (j.down, (0 : Fin 2)), fun u hu j => hw.2 u hu (j.down, (0 : Fin 2))⟩

open DyadicGeometry in
private theorem scale_pair_sides (j : Fin s.K) (hm : s.setup.InMiddle j o) :
    let G := scalePair s.setup j o hm
    (∀ i ∈ G.D.toBlock.levels, o < i) ∧ (∀ i ∈ G.E.toBlock.levels, i < o) := by
  let G := scalePair s.setup j o hm
  have hG : G.input = scale_pair_input s.setup j o hm :=
    (Classical.choose_spec (pair_geometry (scale_pair_input s.setup j o hm))).1
  have ho : G.o = o := congrArg PairInput.o hG
  have hm₀ : 0 < G.m := Nat.zero_lt_of_lt G.input.a_min
  have hmod : (↑(G.o.val % G.m) : ℤ) < G.m := by
    exact_mod_cast Nat.mod_lt G.o.val hm₀
  have hbase : (↑(G.o.val % G.m) : ℤ) + ↑(G.o.val / G.m) * ↑G.m = ↑G.o.val := by
    rw [mul_comm]
    exact_mod_cast Nat.mod_add_div G.o.val G.m
  have hD := G.D_lo
  have hE := G.E_lo
  rw [add_mul] at hD
  rw [sub_mul] at hE
  have hEhi : (G.E.hi : ℤ) = (G.E.lo : ℤ) + G.m := by
    exact_mod_cast (show G.E.hi = G.E.lo + G.input.m by
      rw [← G.E_length, Nat.add_sub_of_le G.E.nonempty.le])
  change (G.D.lo : ℤ) = ↑(G.o.val / G.m) * ↑G.m + 3 * ↑G.m at hD
  change (G.E.lo : ℤ) = ↑(G.o.val / G.m) * ↑G.m - 3 * ↑G.m at hE
  refine ⟨fun i hi => ?_, fun i hi => ?_⟩
  · have hlo := (mem_levels.mp hi).1
    change G.D.lo ≤ i.val at hlo
    change o.val < i.val
    rw [← ho]
    omega
  · have hhi := (mem_levels.mp hi).2
    change i.val < G.E.hi at hhi
    change i.val < o.val
    rw [← ho]
    omega

private theorem excursion_side {g : Exc π} {o : Fin n} (ho : o ∉ I g) :
    (∀ i ∈ I g, i < o) ∨ (∀ i ∈ I g, o < i) := by
  obtain ⟨D, hD⟩ := g.property
  have hI (i : Fin n) : i ∈ I g ↔ D.lo ≤ i.val ∧ i.val < D.hi := by
    simpa only [I, Finset.mem_filter, Finset.mem_univ, true_and] using
      (hD i).trans DyadicGeometry.mem_levels
  by_cases h : o.val < D.lo
  · exact Or.inr fun i hi => h.trans_le ((hI i).mp hi).1
  · have hr : D.hi ≤ o.val := by
      exact le_of_not_gt fun hb => ho ((hI o).mpr ⟨le_of_not_gt h, hb⟩)
    exact Or.inl fun i hi => ((hI i).mp hi).2.trans_le hr

private theorem gap_eq_of_sites (g : Exc π) {w z : W d n}
    (h : ∀ i ∈ I g, w (π.val.scoredSite i) = z (π.val.scoredSite i) ∧
      w (g.val.val.scoredSite i) = z (g.val.val.scoredSite i)) :
    gap g w = gap g z := by
  rw [excursion_gap_sum g w, excursion_gap_sum g z]
  exact congrArg (gap g 0 + ·) (Finset.sum_congr rfl fun i hi => by rw [(h i hi).1, (h i hi).2])

private theorem right_output_left (hm : ∀ j ∈ S, s.setup.InMiddle j o)
    (w : {w : W d (2^J) // (rightMove.{u_1} hm).Window s.normalized w})
    (x : Site d (2^J)) (hx : level x.val < o.val) :
    (rightMove hm).at s.normalized w 1 (by simp) x = w.val x := by
  let M := rightMove.{u_1} hm
  have hinactive : ¬ ∃ j : ULift.{u_1} S, ∃ i : Fin (M.block j).length,
      s.cell.val.val.scoredSite ((M.block j).toBlock.index i) = x := by
    rintro ⟨j, i, hi⟩
    let G := scalePair s.setup j.down.val o (hm _ j.down.property)
    have hDi : G.D.toBlock.index i ∈ G.D.toBlock.levels :=
      (G.D.toBlock.levels.orderIsoOfFin rfl i).property
    have hright := (scale_pair_sides j.down.val (hm _ j.down.property)).1 _ hDi
    rw [← hi, scoredSite_level] at hx
    exact hright.not_gt hx
  unfold MoveFamily.at
  split
  · rename_i h
    exact (hinactive h).elim
  · rfl

section MoveInputs

variable (h_move_at_active : ∀ {d n : ℕ} {b : Reward d n} {hn : 1 ≤ n} {π : Rep b hn}
    {f : ℝ → ℝ} {Jx : Type u_1} (hf : Normalized f) [Fintype Jx]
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
variable (h_quantile_chart : ∀ {d n : ℕ} {b : Reward d n} {hn : 1 ≤ n} {π : Rep b hn}
    {f : ℝ → ℝ} (hf : Normalized f) (D : LocalBlock π),
    letI : Fact (LogConcaveDensity f) := ⟨hf.1.1⟩
    Nonempty (QuantileChart f D) ∧ Subsingleton (QuantileChart f D))

include h_move_at_active h_quantile_chart in
private theorem right_output_right (hm : ∀ j ∈ S, s.setup.InMiddle j o)
    (w : {w : W d (2^J) // (scaleMove s o S hm false).Window s.normalized w})
    (x : Site d (2^J)) (hx : o.val < level x.val) :
    (rightMove.{u_1} hm).at s.normalized ⟨w.val, right_window hm w.property⟩ 1 (by simp) x =
      (scaleMove s o S hm false).at s.normalized w 1 (by simp) x := by
  let : Fact (LogConcaveDensity s.f) := ⟨s.normalized.1.1⟩
  let M := scaleMove s o S hm false
  let R := rightMove.{u_1} hm
  let wR : {w : W d (2^J) // R.Window s.normalized w} := ⟨w.val, right_window hm w.property⟩
  have hmatch (a : S × Fin 2) (i : Fin (M.block a).length)
      (hi : s.cell.val.val.scoredSite ((M.block a).toBlock.index i) = x) :
      let D := M.block a
      let τ := Classical.choice (h_quantile_chart s.normalized D).1
      let e := exterior D w.val
      R.at s.normalized wR 1 (by simp) x =
        τ.weights e ⟨blockSum D w.val + 1 * M.shift a, w.property.2 1 (by simp) a⟩
          (τ.fiber e ⟨localWeights D w.val, w.property.1 a⟩).2 i := by
    rcases a with ⟨j, side⟩
    fin_cases side
    · exact h_move_at_active s.normalized R wR 1 (by simp) (ULift.up j) i x hi
        (Classical.choice (h_quantile_chart s.normalized (M.block (j, (0 : Fin 2)))).1)
    · exfalso
      let G := scalePair s.setup j.val o (hm _ j.property)
      have hEi : G.E.toBlock.index i ∈ G.E.toBlock.levels :=
        (G.E.toBlock.levels.orderIsoOfFin rfl i).property
      have hleft := (scale_pair_sides j.val (hm _ j.property)).2 _ hEi
      rw [← hi, scoredSite_level] at hx
      exact hleft.not_gt hx
  -- The full move's active block on the right is the same block of the right-only move.
  change R.at s.normalized wR 1 (by simp) x = M.at s.normalized w 1 (by simp) x
  conv_rhs => unfold MoveFamily.at
  split
  · rename_i ha
    dsimp only
    rw [dite_eq_left (h_quantile_chart s.normalized (M.block ha.choose)).1]
    exact hmatch ha.choose ha.choose_spec.choose ha.choose_spec.choose_spec
  · rename_i ha
    have hR : ¬ ∃ j : ULift.{u_1} S, ∃ i : Fin (R.block j).length,
        s.cell.val.val.scoredSite ((R.block j).toBlock.index i) = x :=
      fun ⟨j, i, hi⟩ => ha ⟨(j.down, (0 : Fin 2)), i, hi⟩
    simp only [MoveFamily.at, dite_eq_right hR]
    rfl

include h_move_at_active h_quantile_chart in
private theorem right_output_strictThrough (hm : ∀ j ∈ S, s.setup.InMiddle j o)
    (w : {w : W d (2^J) // (scaleMove s o S hm false).Window s.normalized w})
    (hw : w.val ∈ Strict s.f s.b s.cell.val)
    (hfull : (scaleMove s o S hm false).at s.normalized w 1 (by simp) ∈
      Strict s.f s.b s.cell.val) :
    strictThrough s.b s.cell.val (s.cell.val.val.vertex o.castSucc)
      ((rightMove.{u_1} hm).at s.normalized ⟨w.val, right_window hm w.property⟩ 1 (by simp)) := by
  apply (excursion_rule_through _ _ _).mpr
  intro g hg
  -- Excursions omitting the marked level lie entirely on one side.
  rcases excursion_side hg with hleft | hright
  · have hgap := gap_eq_of_sites g (fun i hi => ⟨
      right_output_left hm ⟨w.val, right_window hm w.property⟩ _
        (by rw [scoredSite_level]; exact hleft i hi),
      right_output_left hm ⟨w.val, right_window hm w.property⟩ _
        (by rw [scoredSite_level]; exact hleft i hi)⟩)
    rw [hgap]
    exact (excursion_rule _ _).mp hw.2 g
  · have hgap := gap_eq_of_sites g (fun i hi => ⟨
      right_output_right h_move_at_active h_quantile_chart hm w _
        (by rw [scoredSite_level]; exact hright i hi),
      right_output_right h_move_at_active h_quantile_chart hm w _
        (by rw [scoredSite_level]; exact hright i hi)⟩)
    rw [hgap]
    exact (excursion_rule _ _).mp hfull.2 g

end MoveInputs

section PressureInput

variable (h_productive_iff_all_time : ∀ {d n : ℕ} {b : Reward d n} {hn : 1 ≤ n}
    {f : ℝ → ℝ} (hf : Normalized f) (c : Cell f b hn)
    (G : PairGeometry n) (p : Params) (w : Ωπ c),
    letI : Fact (LogConcaveDensity f) := ⟨hf.1.1⟩
    let rate := A_D hf.1 c G.P
    let t := transferTime hf.1 c G p
    let M := pairMove c.val G t
    w ∈ Productive hf c G p ↔
      ∃ hw : w ∈ U_success hf c G t,
        ∀ u (hu : u ∈ Icc (0 : ℝ) 1),
          let pressure := fun j : Fin 2 =>
            let D := M.block j
            ψ hf D (exterior D w.val)
              ⟨blockSum D w.val + u * M.shift j, hw.choose.2 u hu j⟩
          p.constants.aStar * rate ≤ pressure 0 ∧
          p.constants.aStar * rate ≤ pressure 1 ∧
          |pressure 0 - pressure 1| ≤ p.eps * rate)

include h_productive_iff_all_time in
private theorem right_ratio_gain (hm : ∀ j ∈ S, s.setup.InMiddle j o)
    (w : Ωπ s.cell) (hw : (rightMove.{u_1} hm).Window s.normalized w.val)
    (hProd : ∀ j : S, w ∈ Productive s.normalized s.cell
      (scalePair s.setup j.val o (hm _ j.property)) s.params) :
    ENNReal.ofReal (Real.exp (κ.aStar * L * S.card)) ≤
      (rightMove hm).ratio s.normalized ⟨w.val, hw⟩ := by
  let : Fact (LogConcaveDensity s.f) := ⟨s.normalized.1.1⟩
  let R := rightMove.{u_1} hm
  have hfactor (j : ULift.{u_1} S) :
      ENNReal.ofReal (Real.exp (κ.aStar * L)) ≤
        let D := R.block j
        let e := exterior D w.val
        let p := blockSum D w.val
        ENNReal.ofReal (k s.f D e (p + R.shift j) / k s.f D e p) := by
    let G := scalePair s.setup j.down.val o (hm _ j.down.property)
    let D := onPath s.cell.val G.D
    let e := exterior D w.val
    let p := blockSum D w.val
    let rate := A_D s.normalized.1 s.cell G.P
    let t := s.time o j.down.val (hm _ j.down.property)
    have hrate : 0 < rate := A_D_pos s.normalized.1 s.cell G.P
    have ht : 0 < t := div_pos (zero_lt_one.trans_le s.one_le_L) hrate
    obtain ⟨hU, hP⟩ := (h_productive_iff_all_time s.normalized s.cell G s.params w).mp
      (hProd j.down)
    -- Evaluate the productive bound at the time that gives the specified right sum.
    have htime (y : ℝ) (hy : y ∈ Icc (p - t) p) : (p - y) / t ∈ Icc (0 : ℝ) 1 :=
      ⟨div_nonneg (sub_nonneg.mpr hy.2) ht.le, (div_le_iff₀ ht).2 (by linarith [hy.1])⟩
    have hsum (y : ℝ) : p + (p - y) / t * (-t) = y := by
      rw [mul_neg, div_mul_cancel₀ _ ht.ne']
      ring
    have hpos (y : ℝ) (hy : y ∈ Icc (p - t) p) : 0 < k s.f D e y := by
      have h := hU.choose.2 ((p - y) / t) (htime y hy) 0
      change 0 < k s.f D e (p + (p - y) / t * (-t)) at h
      rwa [hsum] at h
    have hpressure (y : ℝ) (hy : y ∈ Icc (p - t) p) : κ.aStar * rate ≤
        ψ s.normalized D e ⟨y, hpos y hy⟩ := by
      have h := (hP ((p - y) / t) (htime y hy)).1
      exact h.trans_eq (congrArg (ψ s.normalized D e) (Subtype.ext (hsum y)))
    have hcost : κ.aStar * rate * t = κ.aStar * L := by
      change κ.aStar * rate * (L / rate) = κ.aStar * L
      field_simp
    have hg := right_kernel_gain s.normalized D e p t (κ.aStar * rate) ht.le hpos hpressure
    rw [hcost] at hg
    change ENNReal.ofReal (Real.exp (κ.aStar * L)) ≤
      ENNReal.ofReal (k s.f D e (p + (-t)) / k s.f D e p)
    rw [← sub_eq_add_neg]
    exact ENNReal.ofReal_le_ofReal hg
  -- Multiply the single-block bounds on this same set of surviving scales.
  calc
    _ = ∏ _j : ULift.{u_1} S, ENNReal.ofReal (Real.exp (κ.aStar * L)) := by
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_ulift, Fintype.card_coe,
        ← ENNReal.ofReal_pow (Real.exp_nonneg _), ← Real.exp_natCast_mul, mul_comm (S.card : ℝ)]
    _ ≤ _ := Finset.prod_le_prod fun j _ => hfactor j

end PressureInput

private theorem product_mass_of_ratio (hf : Normalized f) {Jx : Type*} [Fintype Jx]
    (M : MoveFamily π Jx) (H B : Set (W d n)) (τ : ProductTransport hf M H)
    (hwindow : ∀ w ∈ H, M.Window hf w) (himage : ∀ z : M.source hf H, M.output hf z ∈ B)
    (A : ℝ) (hratio : ∀ z : M.source hf H,
      ENNReal.ofReal (Real.exp A) ≤ M.ratio hf ⟨z.val, z.property.2⟩) :
    letI : Fact (LogConcaveDensity f) := ⟨hf.1.1⟩
    mass (μ f) H ≤ Real.exp (-A) * mass (μ f) B := by
  let : Fact (LogConcaveDensity f) := ⟨hf.1.1⟩
  have hsource : (Subtype.val : M.source hf H → W d n) '' univ = H := by
    ext w
    simp only [mem_image, mem_univ, true_and]
    exact ⟨fun ⟨z, hz⟩ => hz ▸ z.property.1, fun hw => ⟨⟨w, hw, hwindow w hw⟩, rfl⟩⟩
  have hemb : MeasurableEmbedding (Subtype.val : M.source hf H → W d n) :=
    MeasurableEmbedding.subtypeVal τ.measurable_source
  have hB : Subtype.val '' (τ.equiv '' univ) ⊆ B := by
    rintro w ⟨_, ⟨z, _, rfl⟩, rfl⟩
    rw [τ.map_eq]
    exact himage z
  -- Integrate the pointwise product gain with the input product law.
  have hmass : ENNReal.ofReal (Real.exp A) * μ f H ≤ μ f B := by
    calc
      _ = ∫⁻ _ in (univ : Set (M.source hf H)), ENNReal.ofReal (Real.exp A)
          ∂M.sourceMeasure hf H := by
        rw [lintegral_const, Measure.restrict_apply_univ, MoveFamily.sourceMeasure,
          hemb.comap_apply (μ f) univ, hsource]
      _ ≤ ∫⁻ z in (univ : Set (M.source hf H)), M.ratio hf ⟨z.val, z.property.2⟩
          ∂M.sourceMeasure hf H := lintegral_mono hratio
      _ = μ f (Subtype.val '' (τ.equiv '' univ)) := (τ.image_law univ MeasurableSet.univ).symm
      _ ≤ _ := measure_mono hB
  have hreal := ENNReal.toReal_mono (measure_ne_top (μ f) B) hmass
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_nonneg _)] at hreal
  rw [Real.exp_neg]
  exact (le_inv_mul_iff₀ (Real.exp_pos A)).2 hreal

/-- The half-transfer in `eq:gain` compares the original strict-cell mass
with the strict mass through the vertex at the same marked level.
Uses `minimal_fail_measurable`, `productive_measurable` and
`productive_iff_all_time`, `product_transport` and
`move_at_active`, and `quantile_chart`. -/
theorem compulsory_mass_gain_of_deps
    (h_minimal_fail_measurable : ∀ {d J r : ℕ} {cH : Ioo (0 : ℝ) 1} {κ : PairConstants} {L : ℝ}
      (s : FixedScales d J r cH κ L)
      (S : Finset (Fin s.K)),
      MeasurableSet {z : Fin (2^J) × Ωπ s.cell | MinimalFail s z.1 z.2 S})
    (h_productive_measurable : ∀ {d n : ℕ} {b : Reward d n} {hn : 1 ≤ n} {f : ℝ → ℝ}
      (hf : Normalized f) (c : Cell f b hn)
      (G : PairGeometry n) (p : Params),
      MeasurableSet (Productive hf c G p))
    (h_productive_iff_all_time : ∀ {d n : ℕ} {b : Reward d n} {hn : 1 ≤ n} {f : ℝ → ℝ}
      (hf : Normalized f) (c : Cell f b hn)
      (G : PairGeometry n) (p : Params) (w : Ωπ c),
      letI : Fact (LogConcaveDensity f) := ⟨hf.1.1⟩
      let rate := A_D hf.1 c G.P
      let t := transferTime hf.1 c G p
      let M := pairMove c.val G t
      w ∈ Productive hf c G p ↔
        ∃ hw : w ∈ U_success hf c G t,
          ∀ u (hu : u ∈ Icc (0 : ℝ) 1),
            let pressure := fun j : Fin 2 =>
              let D := M.block j
              ψ hf D (exterior D w.val)
                ⟨blockSum D w.val + u * M.shift j, hw.choose.2 u hu j⟩
            p.constants.aStar * rate ≤ pressure 0 ∧
            p.constants.aStar * rate ≤ pressure 1 ∧
            |pressure 0 - pressure 1| ≤ p.eps * rate)
    (h_product_transport : ∀ {d n : ℕ} {b : Reward d n} {hn : 1 ≤ n} {π : Rep b hn} {f : ℝ → ℝ} {Jx : Type u_1}
      (hf : Normalized f) [Fintype Jx]
      (M : MoveFamily π Jx) (H : Set (W d n)) (_hH : MeasurableSet H),
      Nonempty (ProductTransport hf M H))
    (h_move_at_active : ∀ {d n : ℕ} {b : Reward d n} {hn : 1 ≤ n} {π : Rep b hn} {f : ℝ → ℝ} {Jx : Type u_1}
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
    {d J r : ℕ} {cH : Ioo (0 : ℝ) 1} {κ : PairConstants} {L : ℝ}
    (s : FixedScales d J r cH κ L) (_hK : 0 < s.K)
    (o : Fin (2^J))
    (ho : letI : Fact (LogConcaveDensity s.f) := ⟨s.normalized.1.1⟩
      κ.pStar/16 ≤ mass (Pπ s.cell) {w | κ.pStar/16*s.K ≤ (s.survivor o w).card}) :
    letI : Fact (LogConcaveDensity s.f) := ⟨s.normalized.1.1⟩
    let p₀ := κ.pStar/16
    let x := s.cell.val.val.vertex o.castSucc
    p₀ * mass (μ s.f) (Strict s.f s.b s.cell.val) ≤
      (2 : ℝ)^s.K * Real.exp (-κ.aStar*p₀*L*s.K) *
        mass (μ s.f) {w | strictThrough s.b s.cell.val x w} := by
  let : Fact (LogConcaveDensity s.f) := ⟨s.normalized.1.1⟩
  let p₀ := κ.pStar / 16
  let x := s.cell.val.val.vertex o.castSucc
  let B := {w : W d (2^J) | strictThrough s.b s.cell.val x w}
  let A := {w : Ωπ s.cell | p₀ * s.K ≤ (s.survivor o w).card}
  let E (S : Finset (Fin s.K)) : Set (Ωπ s.cell) :=
    {w | p₀ * s.K ≤ (S.card : ℝ) ∧ s.survivor o w = S}
  let H (S : Finset (Fin s.K)) := incl s.cell '' E S
  let a := κ.aStar * p₀ * L * s.K
  have hstrict := (cell_law (hb := ⟨s.cell.val.val.endpoint, s.cell.val.property.1⟩)
    s.normalized.1 s.cell).1
  have hc := MeasurableEmbedding.subtypeVal hstrict
  -- Partition the large survivor event by the exact set of selected scales.
  have hA : A = ⋃ S : Finset (Fin s.K), E S := by
    ext w
    simp only [A, E, mem_ofPred_eq, mem_iUnion]
    exact ⟨fun hw => ⟨s.survivor o w, hw, rfl⟩, fun ⟨_, hcard, heq⟩ => heq ▸ hcard⟩
  have hH (S : Finset (Fin s.K)) : MeasurableSet (H S) := by
    change MeasurableSet (Subtype.val '' E S)
    apply hc.measurableSet_image.mpr
    exact (MeasurableSet.const _).inter (survivor_fiber_measurable
      (fun G => h_productive_measurable s.normalized s.cell G s.params)
      (h_minimal_fail_measurable s) o S)
  have hpiece (S : Finset (Fin s.K)) :
      mass (μ s.f) (H S) ≤ Real.exp (-a) * mass (μ s.f) B := by
    rcases (E S).eq_empty_or_nonempty with hEmpty | ⟨w₀, hw₀⟩
    · change mass (μ s.f) (incl s.cell '' E S) ≤ _
      simp only [hEmpty, image_empty, mass, measure_empty, ENNReal.toReal_zero]
      exact mul_nonneg (Real.exp_nonneg _) ENNReal.toReal_nonneg
    have hw₀S : s.survivor o w₀ = S := hw₀.2
    obtain ⟨hm, _, _⟩ := survivor_success w₀ hw₀S.ge
    let R := rightMove.{u_1} hm
    obtain ⟨τ⟩ := h_product_transport s.normalized R (H S) (hH S)
    have hsuccess (w : Ωπ s.cell) (hw : w ∈ E S) :
        ∃ h : (scaleMove s o S hm false).Window s.normalized w.val,
          (scaleMove s o S hm false).at s.normalized ⟨w.val, h⟩ 1 (by simp) ∈
            Strict s.f s.b s.cell.val := by
      have hS : s.survivor o w = S := hw.2
      obtain ⟨_, h, hfull⟩ := survivor_success w hS.ge
      exact ⟨h, hfull 1 (by simp)⟩
    have hwindow (w : W d (2^J)) (hw : w ∈ H S) : R.Window s.normalized w := by
      obtain ⟨z, hz, rfl⟩ := hw
      obtain ⟨h, _⟩ := hsuccess z hz
      exact right_window hm h
    -- The right-only output uses the original left field and the successful right field.
    have himage (z : R.source s.normalized (H S)) : R.output s.normalized z ∈ B := by
      obtain ⟨w, hw, heq⟩ := z.property.1
      change w.val = z.val at heq
      obtain ⟨h, hfull⟩ := hsuccess w hw
      have hs : z = ⟨w.val, ⟨⟨w, hw, rfl⟩, right_window hm h⟩⟩ := Subtype.ext heq.symm
      rw [hs]
      exact right_output_strictThrough h_move_at_active h_quantile_chart hm ⟨w.val, h⟩
        w.property hfull
    -- Every scale in the same survivor set supplies its own productive right pressure.
    have hratio (z : R.source s.normalized (H S)) :
        ENNReal.ofReal (Real.exp a) ≤ R.ratio s.normalized ⟨z.val, z.property.2⟩ := by
      obtain ⟨w, hw, heq⟩ := z.property.1
      change w.val = z.val at heq
      have hProd (j : S) : w ∈ Productive s.normalized s.cell
          (scalePair s.setup j.val o (hm _ j.property)) s.params := by
        have hS : s.survivor o w = S := hw.2
        have hj : j.val ∈ s.survivor o w := by rw [hS]; exact j.property
        have hgood := survivor_subset_good w j.val hj
        obtain ⟨_, _, hp⟩ := (Finset.mem_filter.mp hgood).2
        exact hp
      have hratioS := right_ratio_gain h_productive_iff_all_time hm w (heq.symm ▸ z.property.2) hProd
      have hcard : p₀ * s.K ≤ (S.card : ℝ) := hw.1
      have hgain : a ≤ κ.aStar * L * S.card := by
        change κ.aStar * p₀ * L * s.K ≤ κ.aStar * L * S.card
        have hnonneg : 0 ≤ κ.aStar * L :=
          mul_nonneg κ.aStar_pos.le (zero_le_one.trans s.one_le_L)
        calc
          _ = (κ.aStar * L) * (p₀ * s.K) := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_left hcard hnonneg
      have hz : (⟨w.val, heq.symm ▸ z.property.2⟩ : {w // R.Window s.normalized w}) =
          ⟨z.val, z.property.2⟩ := Subtype.ext heq
      rw [hz] at hratioS
      exact (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr hgain)).trans hratioS
    exact product_mass_of_ratio s.normalized R (H S) B τ hwindow himage a hratio
  -- Undo the conditioning on the input cell, then count the possible survivor sets.
  have hcell : mass (μ s.f) (Strict s.f s.b s.cell.val) * mass (Pπ s.cell) A =
      mass (μ s.f) (incl s.cell '' A) := by
    have hpos : 0 < mass (μ s.f) (Strict s.f s.b s.cell.val) :=
      ENNReal.toReal_pos s.cell.property.ne' (measure_ne_top _ _)
    change mass (μ s.f) (Strict s.f s.b s.cell.val) *
      (((μ s.f (Strict s.f s.b s.cell.val))⁻¹ • (μ s.f).comap Subtype.val) A).toReal = _
    rw [smul_apply, smul_eq_mul, hc.comap_apply, ENNReal.toReal_mul, ENNReal.toReal_inv]
    rw [← mul_assoc, mul_inv_cancel₀ hpos.ne', one_mul]
    rfl
  calc
    p₀ * mass (μ s.f) (Strict s.f s.b s.cell.val) =
        mass (μ s.f) (Strict s.f s.b s.cell.val) * p₀ := mul_comm _ _
    _ ≤ mass (μ s.f) (Strict s.f s.b s.cell.val) * mass (Pπ s.cell) A :=
      mul_le_mul_of_nonneg_left ho ENNReal.toReal_nonneg
    _ = mass (μ s.f) (incl s.cell '' A) := hcell
    _ = mass (μ s.f) (⋃ S, H S) := by rw [hA, image_iUnion]
    _ ≤ ∑ S, mass (μ s.f) (H S) := measureReal_iUnion_fintype_le H
    _ ≤ ∑ _S : Finset (Fin s.K), Real.exp (-a) * mass (μ s.f) B :=
      Finset.sum_le_sum fun S _ => hpiece S
    _ = (2 : ℝ)^s.K * Real.exp (-a) * mass (μ s.f) B := by
      simp [Fintype.card_finset, Nat.cast_pow, mul_assoc]
    _ = (2 : ℝ)^s.K * Real.exp (-κ.aStar*p₀*L*s.K) * mass (μ s.f) B := by
      simp only [a, neg_mul]

/-- The half-transfer in `eq:gain` bounds the original strict-cell mass by the
mass of strict maximizers through the vertex at the marked level, with the survivor-set factor. -/
theorem compulsory_mass_gain (s : FixedScales d J r cH κ L) (_hK : 0 < s.K)
    (o : Fin (2^J))
    (ho : letI : Fact (LogConcaveDensity s.f) := ⟨s.normalized.1.1⟩
      κ.pStar/16 ≤ mass (Pπ s.cell) {w | κ.pStar/16*s.K ≤ (s.survivor o w).card}) :
    letI : Fact (LogConcaveDensity s.f) := ⟨s.normalized.1.1⟩
    let p₀ := κ.pStar/16
    let x := s.cell.val.val.vertex o.castSucc
    p₀ * mass (μ s.f) (Strict s.f s.b s.cell.val) ≤
      (2 : ℝ)^s.K * Real.exp (-κ.aStar*p₀*L*s.K) *
        mass (μ s.f) {w | strictThrough s.b s.cell.val x w} :=
  compulsory_mass_gain_of_deps.{0} minimal_fail_measurable productive_measurable
    productive_iff_all_time product_transport move_at_active quantile_chart s _hK o ho

end

end VarianceBound.Fluctuation
