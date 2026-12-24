module

public import VarianceBound.Common.PlanDefs3
import VarianceBound.Core.Lift
import VarianceBound.Core.ProductivePair
import VarianceBound.Core.QuantileChartLaw
import VarianceBound.Core.StoppedTransport
import VarianceBound.Core.StoppedTransportAux
import VarianceBound.Core.TyingExcursionAux
import VarianceBound.Fluctuation.Model.Excursion
import VarianceBound.Fluctuation.Model.ExcursionAux

@[expose] public section

open MeasureTheory Set
open scoped BigOperators Classical Topology

namespace VarianceBound.Fluctuation

noncomputable section

-- The stopped-transport statements elaborate their move index universe as `u_1`.
universe u_1

variable (h_quantile_chart :
  ∀ {d n : ℕ} {b : Reward d n} {hn : 1 ≤ n} {π : Rep b hn} {f : ℝ → ℝ}
    (hf : Normalized f) (D : LocalBlock π),
    letI : Fact (LogConcaveDensity f) := ⟨hf.1.1⟩
    Nonempty (QuantileChart f D) ∧ Subsingleton (QuantileChart f D))

variable (h_move_at_active :
  ∀ {d n : ℕ} {b : Reward d n} {hn : 1 ≤ n} {π : Rep b hn} {f : ℝ → ℝ} {Jx : Type u_1}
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

variable (h_move_at_inactive :
  ∀ {d n : ℕ} {b : Reward d n} {hn : 1 ≤ n} {π : Rep b hn} {f : ℝ → ℝ} {Jx : Type u_1}
    (hf : Normalized f) [Fintype Jx]
    (M : MoveFamily π Jx) (w : {w : W d n // M.Window hf w})
    (u : ℝ) (hu : u ∈ Icc (0 : ℝ) 1) (x : Site d n)
    (_hx : ¬ ∃ j : Jx, ∃ i : Fin (M.block j).length,
      π.val.scoredSite ((M.block j).toBlock.index i) = x),
    M.at hf w u hu x = w.val x)

variable (h_move_local_sum :
  ∀ {d n : ℕ} {b : Reward d n} {hn : 1 ≤ n} {π : Rep b hn} {f : ℝ → ℝ} {Jx : Type u_1}
    (hf : Normalized f) [Fintype Jx]
    (M : MoveFamily π Jx) (w : {w : W d n // M.Window hf w})
    (u : ℝ) (hu : u ∈ Icc (0 : ℝ) 1) (j : Jx),
    blockSum (M.block j) (M.at hf w u hu) = blockSum (M.block j) w.val + u * M.shift j)

variable (h_product_transport :
  ∀ {d n : ℕ} {b : Reward d n} {hn : 1 ≤ n} {π : Rep b hn} {f : ℝ → ℝ} {Jx : Type u_1}
    (hf : Normalized f) [Fintype Jx]
    (M : MoveFamily π Jx) (H : Set (W d n)) (_hH : MeasurableSet H),
    Nonempty (ProductTransport hf M H))

variable (h_productive_measurable :
  ∀ {d n : ℕ} {b : Reward d n} {hn : 1 ≤ n} {f : ℝ → ℝ}
    (hf : Normalized f) (c : Cell f b hn)
    (G : PairGeometry n) (p : Params),
    MeasurableSet (Productive hf c G p))

namespace TyingExcursion

section Moves

variable {d n : ℕ} {b : Reward d n} {hn : 1 ≤ n} {π : Rep b hn}
  {f : ℝ → ℝ} {A : Type} [Fintype A]

include h_quantile_chart in
private def chart (hf : Normalized f) (D : LocalBlock π) :
    letI : Fact (LogConcaveDensity f) := ⟨hf.1.1⟩
    QuantileChart f D :=
  Classical.choice (h_quantile_chart hf D).1

include h_move_at_inactive in
private theorem at_inactive (hf : Normalized f) (M : MoveFamily π A)
    (w : {w : W d n // M.Window hf w}) (v : Icc (0 : ℝ) 1) (x : Site d n)
    (hx : ¬ ∃ j, ∃ i : Fin (M.block j).length,
      π.val.scoredSite ((M.block j).toBlock.index i) = x) :
    M.at hf w v.val v.property x = w.val x := by
  rw [← liftMove_at.{u_1} hf M w v.val v.property]
  exact h_move_at_inactive hf (liftMove.{u_1} M) ⟨w.val, (liftMove_window hf M _).2 w.property⟩
    v.val v.property x (fun ⟨j, i, hi⟩ => hx ⟨j.down, i, hi⟩)

include h_move_at_active in
private theorem at_active (hf : Normalized f) (M : MoveFamily π A)
    (w : {w : W d n // M.Window hf w}) (v : Icc (0 : ℝ) 1)
    (j : A) (i : Fin (M.block j).length) (x : Site d n)
    (hx : π.val.scoredSite ((M.block j).toBlock.index i) = x) :
    letI : Fact (LogConcaveDensity f) := ⟨hf.1.1⟩
    ∀ τ : QuantileChart f (M.block j),
      let D := M.block j
      let e := exterior D w.val
      let a := (τ.fiber e ⟨localWeights D w.val, w.property.1 j⟩).2
      let s : Sums f D e := ⟨blockSum D w.val + v.val * M.shift j, w.property.2 v.val v.property j⟩
      M.at hf w v.val v.property x = τ.weights e s a i := by
  let M' := liftMove.{u_1} M
  let w' : {w : W d n // M'.Window hf w} :=
    ⟨w.val, (liftMove_window hf M _).2 w.property⟩
  rw [← liftMove_at.{u_1} hf M w v.val v.property]
  exact h_move_at_active hf M' w' v.val v.property (ULift.up j) i x hx

include h_move_local_sum in
private theorem at_sum (hf : Normalized f) (M : MoveFamily π A)
    (w : {w : W d n // M.Window hf w}) (v : Icc (0 : ℝ) 1) (j : A) :
    blockSum (M.block j) (M.at hf w v.val v.property) =
      blockSum (M.block j) w.val + v.val * M.shift j := by
  rw [← liftMove_at.{u_1} hf M w v.val v.property]
  exact h_move_local_sum hf (liftMove.{u_1} M) ⟨w.val, (liftMove_window hf M _).2 w.property⟩
    v.val v.property (ULift.up j)

include h_quantile_chart h_move_at_active h_move_at_inactive in
private theorem at_zero (hf : Normalized f) (M : MoveFamily π A)
    (w : {w : W d n // M.Window hf w}) : M.at hf w 0 (by simp) = w.val := by
  let : Fact (LogConcaveDensity f) := ⟨hf.1.1⟩
  funext x
  by_cases hx : ∃ j, ∃ i : Fin (M.block j).length,
      π.val.scoredSite ((M.block j).toBlock.index i) = x
  · obtain ⟨j, i, rfl⟩ := hx
    let D := M.block j
    let τ := chart h_quantile_chart hf D
    rw [at_active h_move_at_active hf M w ⟨0, by simp⟩ j i _ rfl τ]
    have hs : 0 < k f D (exterior D w.val) (blockSum D w.val) := by
      simpa only [zero_mul, add_zero] using w.property.2 0 (by simp) j
    have he := congrFun (weights_at_start τ w.val (w.property.1 j) hs) i
    convert he using 2 <;> simp [D, localWeights]
  · exact at_inactive h_move_at_inactive hf M w ⟨0, by simp⟩ x hx

include h_quantile_chart h_move_at_active h_move_at_inactive in
private theorem at_support (hf : Normalized f) (M : MoveFamily π A)
    (w : {w : W d n // M.Window hf w}) (hw : ∀ x, 0 < f (w.val x))
    (v : Icc (0 : ℝ) 1) (x : Site d n) : 0 < f (M.at hf w v.val v.property x) := by
  let : Fact (LogConcaveDensity f) := ⟨hf.1.1⟩
  by_cases hx : ∃ j, ∃ i : Fin (M.block j).length,
      π.val.scoredSite ((M.block j).toBlock.index i) = x
  · obtain ⟨j, i, rfl⟩ := hx
    let τ := chart h_quantile_chart hf (M.block j)
    rw [at_active h_move_at_active hf M w v j i _ rfl τ]
    exact ((τ.fiber _).symm (_, _)).property.1 i
  · rw [at_inactive h_move_at_inactive hf M w v x hx]
    exact hw x

include h_quantile_chart h_move_at_active h_move_at_inactive in
private theorem at_continuous (hf : Normalized f) (M : MoveFamily π A)
    (w : {w : W d n // M.Window hf w}) :
    Continuous (fun v : Icc (0 : ℝ) 1 => M.at hf w v.val v.property) := by
  let : Fact (LogConcaveDensity f) := ⟨hf.1.1⟩
  rw [continuous_pi_iff]
  intro x
  by_cases hx : ∃ j, ∃ i : Fin (M.block j).length,
      π.val.scoredSite ((M.block j).toBlock.index i) = x
  · obtain ⟨j, i, hx⟩ := hx
    let D := M.block j
    let τ := chart h_quantile_chart hf D
    let e := exterior D w.val
    let a := (τ.fiber e ⟨localWeights D w.val, w.property.1 j⟩).2
    let S (v : Icc (0 : ℝ) 1) : Sums f D e :=
      ⟨blockSum D w.val + v.val * M.shift j, w.property.2 v.val v.property j⟩
    have hcoord (v : Icc (0 : ℝ) 1) : M.at hf w v.val v.property x = τ.weights e (S v) a i :=
      at_active h_move_at_active hf M w v j i x hx τ
    -- The one-coordinate lift bound gives continuity in time for either shift direction.
    refine (LipschitzWith.of_dist_le_mul (K := ⟨|M.shift j|, abs_nonneg _⟩) ?_).continuous
    intro v t
    rw [Real.dist_eq, hcoord, hcoord, Subtype.dist_eq, Real.dist_eq]
    have hsum (v t : Icc (0 : ℝ) 1) :
        (S v).val - (S t).val = (v.val - t.val) * M.shift j := by dsimp [S]; ring
    change _ ≤ |M.shift j| * |v.val - t.val|
    rcases le_total (S t) (S v) with h | h
    · have hb := (lift_bounds τ e (S t) (S v) h a).2.2 i
      rw [hsum] at hb
      exact hb.trans (by rw [mul_comm, ← abs_mul]; exact le_abs_self _)
    · have hb := (lift_bounds τ e (S v) (S t) h a).2.2 i
      rw [hsum] at hb
      rw [abs_sub_comm]
      refine hb.trans ?_
      rw [abs_sub_comm v.val t.val, mul_comm, ← abs_mul]
      exact le_abs_self _
  · simpa only [at_inactive h_move_at_inactive hf M w _ x hx] using
      (continuous_const : Continuous fun _ : Icc (0 : ℝ) 1 => w.val x)

end Moves

end TyingExcursion

open TyingExcursion

section Scales

variable {d J r : ℕ} {cH : Ioo (0 : ℝ) 1} {κ : PairConstants} {L : ℝ}
  {s : FixedScales d J r cH κ L} {o : Fin (2^J)} {w : Ωπ s.cell}
  {S : Finset (Fin s.K)}

private theorem good_pair (hS : S ⊆ s.good o w) (j : S) :
    ∃ ho : s.setup.InMiddle j.val o,
      w ∈ U_success s.normalized s.cell (scalePair s.setup j.val o ho) (s.time o j.val ho) := by
  obtain ⟨ho, _, hw, _⟩ := (Finset.mem_filter.mp (hS j.property)).2
  exact ⟨ho, hw⟩

private theorem scale_window (hS : S ⊆ s.good o w) :
    ∃ hm : ∀ j ∈ S, s.setup.InMiddle j o,
      (scaleMove s o S hm false).Window s.normalized w.val := by
  choose ho hw using fun j : S => good_pair hS j
  let hm : ∀ j ∈ S, s.setup.InMiddle j o := fun j hj => ho ⟨j, hj⟩
  have hW (j : S) :
      (pairMove s.cell.val (scalePair s.setup j.val o (ho j)) (s.time o j.val (ho j))).Window
        s.normalized w.val := (hw j).choose
  refine ⟨hm, ⟨?_, ?_⟩⟩
  · rintro ⟨j, a⟩
    have h := (hW j).1 a
    fin_cases a <;> exact h
  · rintro u hu ⟨j, a⟩
    have h := (hW j).2 u hu a
    fin_cases a <;> exact h

include h_move_at_inactive in
private theorem empty_success (s : FixedScales d J r cH κ L) (o : Fin (2^J)) (w : Ωπ s.cell) :
    simultaneousSuccess s o w ∅ := by
  obtain ⟨hm, hw⟩ := scale_window (s := s) (o := o) (w := w) (S := ∅) (Finset.empty_subset _)
  refine ⟨hm, hw, fun v hv => ?_⟩
  have he : (scaleMove s o ∅ hm false).at s.normalized ⟨w.val, hw⟩ v hv = w.val := by
    funext x
    apply at_inactive h_move_at_inactive s.normalized _ _ ⟨v, hv⟩ x
    rintro ⟨⟨j, _⟩, _⟩
    exact Finset.notMem_empty _ j.property
  exact he.symm ▸ w.property

include h_quantile_chart h_move_at_active h_move_at_inactive in
private theorem singleton_success (j : Fin s.K) (hj : j ∈ s.good o w) :
    simultaneousSuccess s o w {j} := by
  have hgood : ({j} : Finset (Fin s.K)) ⊆ s.good o w := Finset.singleton_subset_iff.mpr hj
  obtain ⟨ho, hp, hs⟩ := good_pair hgood ⟨j, Finset.mem_singleton_self j⟩
  let hm : ∀ k ∈ ({j} : Finset (Fin s.K)), s.setup.InMiddle k o :=
    fun k hk => (Finset.mem_singleton.mp hk).symm ▸ ho
  obtain ⟨_, hw⟩ := scale_window hgood
  let M := scaleMove s o {j} hm false
  let P := pairMove s.cell.val (scalePair s.setup j o ho) (s.time o j ho)
  refine ⟨hm, hw, fun v hv => ?_⟩
  have he : M.at s.normalized ⟨w.val, hw⟩ v hv = P.at s.normalized ⟨w.val, hp⟩ v hv := by
    funext x
    by_cases hx : ∃ a, ∃ i : Fin (P.block a).length,
        s.cell.val.val.scoredSite ((P.block a).toBlock.index i) = x
    · obtain ⟨a, i, hi⟩ := hx
      let j' : ({j} : Finset (Fin s.K)) := ⟨j, Finset.mem_singleton_self j⟩
      let : Fact (LogConcaveDensity s.f) := ⟨s.normalized.1.1⟩
      fin_cases a
      · let τ := chart h_quantile_chart s.normalized (P.block 0)
        exact (at_active h_move_at_active s.normalized M ⟨w.val, hw⟩ ⟨v, hv⟩ (j', (0 : Fin 2)) i x hi τ).trans
          (at_active h_move_at_active s.normalized P ⟨w.val, hp⟩ ⟨v, hv⟩ 0 i x hi τ).symm
      · let τ := chart h_quantile_chart s.normalized (P.block 1)
        exact (at_active h_move_at_active s.normalized M ⟨w.val, hw⟩ ⟨v, hv⟩ (j', (1 : Fin 2)) i x hi τ).trans
          (at_active h_move_at_active s.normalized P ⟨w.val, hp⟩ ⟨v, hv⟩ 1 i x hi τ).symm
    · rw [at_inactive h_move_at_inactive s.normalized P _ ⟨v, hv⟩ x hx]
      apply at_inactive h_move_at_inactive s.normalized M _ ⟨v, hv⟩ x
      rintro ⟨⟨⟨k, hk⟩, a⟩, i, hi⟩
      obtain rfl := Finset.mem_singleton.mp hk
      fin_cases a
      · exact hx ⟨0, i, hi⟩
      · exact hx ⟨1, i, hi⟩
  exact he.symm ▸ hs v hv

include h_quantile_chart h_move_at_active h_move_at_inactive in
private theorem pair_contribution_neg (hS : MinimalFail s o w S)
    (hm : ∀ j ∈ S, s.setup.InMiddle j o)
    (hw : (scaleMove s o S hm false).Window s.normalized w.val)
    (v : Icc (0 : ℝ) 1) (g : Exc s.cell.val) (j : S)
    (hzero : gap g ((scaleMove s o S hm false).at s.normalized ⟨w.val, hw⟩ v.val v.property) = 0) :
    let M := scaleMove s o S hm false
    let z := M.at s.normalized ⟨w.val, hw⟩ v.val v.property
    blockChange g (M.block (j, (0 : Fin 2))) w.val z + blockChange g (M.block (j, (1 : Fin 2))) w.val z < 0 := by
  let M := scaleMove s o S hm false
  let z := M.at s.normalized ⟨w.val, hw⟩ v.val v.property
  let D := M.block (j, (0 : Fin 2))
  let E := M.block (j, (1 : Fin 2))
  let S' := S.erase j.val
  obtain ⟨hm', hw', hsuccess⟩ := hS.2.2 S' (Finset.erase_ssubset j.property)
  let M' := scaleMove s o S' hm' false
  let z' := M'.at s.normalized ⟨w.val, hw'⟩ v.val v.property
  let toFull (k : S' × Fin 2) : S × Fin 2 := (⟨k.1.val, Finset.mem_of_mem_erase k.1.property⟩, k.2)
  have hretain (k : S' × Fin 2) (i : Fin (M'.block k).length) (x : Site d (2^J))
      (hx : s.cell.val.val.scoredSite ((M'.block k).toBlock.index i) = x) :
      z x = z' x := by
    let τ := chart h_quantile_chart s.normalized (M'.block k)
    exact (at_active h_move_at_active s.normalized M ⟨w.val, hw⟩ v (toFull k) i x hx τ).trans
      (at_active h_move_at_active s.normalized M' ⟨w.val, hw'⟩ v k i x hx τ).symm
  have hcomp (a : Fin (2^J)) (ha : a ∈ I g) :
      z (g.val.val.scoredSite a) = z' (g.val.val.scoredSite a) := by
    exact (at_inactive h_move_at_inactive s.normalized M ⟨w.val, hw⟩ v _ (fun ⟨k, i, hi⟩ =>
      competitor_avoids_active g ha (M.block k) i hi)).trans
      (at_inactive h_move_at_inactive s.normalized M' ⟨w.val, hw'⟩ v _ (fun ⟨k, i, hi⟩ =>
        competitor_avoids_active g ha (M'.block k) i hi)).symm
  have hinside (a : Fin (2^J)) (ha : a ∈ D.levels ∨ a ∈ E.levels) :
      z' (s.cell.val.val.scoredSite a) = w.val (s.cell.val.val.scoredSite a) := by
    obtain ⟨side, ha'⟩ : ∃ side : Fin 2, a ∈ (M.block (j, side)).levels :=
      ha.elim (fun h => ⟨0, h⟩) (fun h => ⟨1, h⟩)
    obtain ⟨i, hi⟩ := exists_block_index (M.block (j, side)) ha'
    apply at_inactive h_move_at_inactive s.normalized M' _ v
    rintro ⟨k, l, hl⟩
    have he : toFull k = (j, side) := active_index_eq M
      (hl.trans (congrArg s.cell.val.val.scoredSite hi).symm)
    exact (Finset.mem_erase.mp k.1.property).1 (congrArg (fun a : S × Fin 2 => a.1.val) he)
  have houtside (a : Fin (2^J)) (hD : a ∉ D.levels) (hE : a ∉ E.levels) :
      z (s.cell.val.val.scoredSite a) = z' (s.cell.val.val.scoredSite a) := by
    by_cases h : ∃ k, ∃ i : Fin (M.block k).length,
        s.cell.val.val.scoredSite ((M.block k).toBlock.index i) = s.cell.val.val.scoredSite a
    · obtain ⟨⟨k, side⟩, i, hi⟩ := h
      have ha : (M.block (k, side)).toBlock.index i = a := Fin.ext
        (by rw [← scoredSite_level s.cell.val.val, hi, scoredSite_level])
      have hk : k.val ≠ j.val := by
        intro hk
        have he : k = j := Subtype.ext hk
        subst k
        have ha' : a ∈ (M.block (j, side)).levels :=
          ha ▸ ((M.block (j, side)).levels.orderIsoOfFin rfl i).property
        fin_cases side
        · exact hD ha'
        · exact hE ha'
      let k' : S' := ⟨k.val, Finset.mem_erase.mpr ⟨hk, k.property⟩⟩
      exact hretain (k', side) i _ hi
    · exact (at_inactive h_move_at_inactive s.normalized M ⟨w.val, hw⟩ v _ h).trans
        (at_inactive h_move_at_inactive s.normalized M' ⟨w.val, hw'⟩ v _ (fun ⟨k, i, hi⟩ =>
          h ⟨toFull k, i, hi⟩)).symm
  have hDE : Disjoint D.levels E.levels := (scalePair s.setup j.val o (hm j.val j.property)).disjoint
  have hchange := gap_remove_pair g D E w.val z z' hDE hcomp houtside hinside
  have hpos := (excursion_rule s.cell.val z').mp (hsuccess v.val v.property).2 g
  change gap g z = 0 at hzero
  change blockChange g D w.val z + blockChange g E w.val z < 0
  linarith only [hchange, hpos, hzero]

include h_quantile_chart h_move_at_active in
private theorem up_block_nonneg
    (hm : ∀ j ∈ S, s.setup.InMiddle j o)
    (hw : (scaleMove s o S hm false).Window s.normalized w.val)
    (v : Icc (0 : ℝ) 1) (g : Exc s.cell.val) (j : S)
    (hI : ¬ I g ⊆ ((scaleMove s o S hm false).block (j, (1 : Fin 2))).buffer.levels) :
    let M := scaleMove s o S hm false
    0 ≤ blockChange g (M.block (j, (1 : Fin 2))) w.val (M.at s.normalized ⟨w.val, hw⟩ v.val v.property) := by
  let : Fact (LogConcaveDensity s.f) := ⟨s.normalized.1.1⟩
  let M := scaleMove s o S hm false
  let D := M.block (j, (1 : Fin 2))
  let e := exterior D w.val
  let τ := chart h_quantile_chart s.normalized D
  let a := (τ.fiber e ⟨localWeights D w.val, hw.1 (j, (1 : Fin 2))⟩).2
  have hp : 0 < k s.f D e (blockSum D w.val) := by
    simpa only [zero_mul, add_zero] using hw.2 0 (by simp) (j, (1 : Fin 2))
  let t : Sums s.f D e := ⟨blockSum D w.val, hp⟩
  let t' : Sums s.f D e := ⟨blockSum D w.val + v.val * M.shift (j, (1 : Fin 2)), hw.2 v.val v.property (j, (1 : Fin 2))⟩
  have hshift : 0 ≤ M.shift (j, (1 : Fin 2)) := by
    change 0 ≤ s.time o j.val (hm j.val j.property)
    exact div_nonneg (zero_le_one.trans s.one_le_L)
      (A_D_pos s.normalized.1 s.cell _).le
  have ht : t ≤ t' := le_add_of_nonneg_right (mul_nonneg v.property.1 hshift)
  have h₀ := weights_at_start τ w.val (hw.1 (j, (1 : Fin 2))) hp
  have h₁ : localWeights D (M.at s.normalized ⟨w.val, hw⟩ v.val v.property) = τ.weights e t' a := by
    funext i
    exact at_active h_move_at_active s.normalized M ⟨w.val, hw⟩ v (j, (1 : Fin 2)) i _ rfl τ
  have h := (exterior_gap_lift τ g hI e t t' ht a).1
  change 0 ≤ gap g (assemble e (τ.weights e t' a)) - gap g (assemble e (τ.weights e t a)) at h
  rw [← h₁, show τ.weights e t a = localWeights D w.val from h₀, reassemble_original] at h
  change 0 ≤ blockChange g D w.val (M.at s.normalized ⟨w.val, hw⟩ v.val v.property)
  rwa [blockChange_eq_assembled]

include h_quantile_chart h_move_at_active h_move_at_inactive h_move_local_sum in
/-- A minimal failure supplies the endpoint indices and a first tying excursion
of `eq:ends`. This uses `quantile_chart` and `move_at_active`, `move_at_inactive` and `move_local_sum`. -/
theorem tying_excursion_of_deps (hS : MinimalFail s o w S) :
    ∃ i k : Fin s.K, IsLeast (↑S : Set (Fin s.K)) i ∧
      IsGreatest (↑S : Set (Fin s.K)) k ∧ i < k ∧
      ∃ g ∈ tyingFamily s o i k, ∃ u : Ioc (0 : ℝ) 1, FirstTie s o w S u g := by
  -- A good pair and the empty subset succeed, so the extreme scales are distinct.
  have hne : S.Nonempty := by
    by_contra! h
    subst S
    exact hS.2.1 (empty_success h_move_at_inactive s o w)
  let i := S.min' hne
  let k := S.max' hne
  have hi := S.isLeast_min' hne
  have hk := S.isGreatest_max' hne
  have hik : i < k := by
    refine lt_of_le_of_ne (hi.2 hk.1) fun he => ?_
    have hsingleton : S = {i} := Finset.eq_singleton_iff_unique_mem.mpr
      ⟨hi.1, fun j hj => le_antisymm (he ▸ hk.2 hj) (hi.2 hj)⟩
    exact hS.2.1 (hsingleton.symm ▸ singleton_success h_quantile_chart h_move_at_active h_move_at_inactive i (hS.1 hi.1))
  obtain ⟨hm, hw⟩ := scale_window hS.1
  let M := scaleMove s o S hm false
  let z (v : Icc (0 : ℝ) 1) := M.at s.normalized ⟨w.val, hw⟩ v.val v.property
  have hstrict (v : Icc (0 : ℝ) 1) :
      z v ∈ Strict s.f s.b s.cell.val ↔ ∀ g : Exc s.cell.val, 0 < gap g (z v) :=
    ⟨fun h => (excursion_rule _ _).mp h.2, fun h =>
      ⟨at_support h_quantile_chart h_move_at_active h_move_at_inactive _ M _ w.property.1 v, (excursion_rule _ _).mpr h⟩⟩
  -- Continuity of the common trajectory gives a first zero, while support stays strict.
  have hfail : ∃ (v : Icc (0 : ℝ) 1) (g : Exc s.cell.val), gap g (z v) ≤ 0 := by
    by_contra! h
    exact hS.2.1 ⟨hm, hw, fun v hv => (hstrict ⟨v, hv⟩).2 (h ⟨v, hv⟩)⟩
  have hstart (g : Exc s.cell.val) : 0 < gap g (z ⟨0, by simp⟩) := by
    rw [show z ⟨0, by simp⟩ = w.val from at_zero h_quantile_chart h_move_at_active h_move_at_inactive _ M _]
    exact (excursion_rule _ _).mp w.property.2 g
  obtain ⟨u₀, g, hearly, hzero⟩ := first_zero (fun g v => gap g (z v))
    (fun g => (gap_continuous g).comp (at_continuous h_quantile_chart h_move_at_active h_move_at_inactive _ M _)) hstart hfail
  let v : Icc (0 : ℝ) 1 := ⟨u₀.val, u₀.property.1.le, u₀.property.2⟩
  refine ⟨i, k, hi, hk, hik, g, ?_, u₀, hm, hw, ?_, hzero⟩
  · -- Deleting any pair leaves a strictly positive gap, so its contribution was negative.
    have hneg (j : S) :=
      pair_contribution_neg h_quantile_chart h_move_at_active h_move_at_inactive hS hm hw v g j hzero
    have hmeet (j : S) : ∃ a : Fin 2, ((I g) ∩ (M.block (j, a)).levels).Nonempty := by
      by_contra h
      have hD := blockChange_of_missed g (M.block (j, (0 : Fin 2))) w.val (z v) (fun hh => h ⟨0, hh⟩)
      have hE := blockChange_of_missed g (M.block (j, (1 : Fin 2))) w.val (z v) (fun hh => h ⟨1, hh⟩)
      exact (hneg j).not_ge (by change 0 ≤ blockChange g _ _ (z v) + blockChange g _ _ (z v); rw [hD, hE, add_zero])
    let i' : S := ⟨i, hi.1⟩
    let k' : S := ⟨k, hk.1⟩
    have hD (j : S) : ((I g) ∩ (M.block (j, (0 : Fin 2))).levels).Nonempty := by
      -- There is a level in a different pair, hence outside the current up block's buffer.
      obtain ⟨l, hlj⟩ : ∃ l : S, l ≠ j := by
        by_cases h : i' = j
        · exact ⟨k', fun he => hik.ne (congrArg Subtype.val (h.trans he.symm))⟩
        · exact ⟨i', h⟩
      obtain ⟨a, x, hx⟩ := hmeet l
      obtain ⟨ix, hix⟩ := exists_block_index (M.block (l, a)) (Finset.mem_inter.mp hx).2
      have hout : ¬ I g ⊆ (M.block (j, (1 : Fin 2))).buffer.levels := by
        intro hsub
        exact Finset.disjoint_left.mp (M.disjoint_buffers (fun he => hlj (congrArg Prod.fst he)))
          (hix ▸ index_mem_buffer _ ix) (hsub (Finset.mem_inter.mp hx).1)
      have hE := up_block_nonneg h_quantile_chart h_move_at_active hm hw v g j hout
      by_contra hmiss
      have hz := blockChange_of_missed g (M.block (j, (0 : Fin 2))) w.val (z v) hmiss
      linarith only [hneg j, hE, hz]
    have hcover : ¬ (M.block (i', (0 : Fin 2))).levels ∪ (M.block (i', (1 : Fin 2))).levels ⊆ I g := by
      -- Containment of both active blocks would cancel the equal and opposite sum shifts.
      intro h
      have hD := blockChange_of_subset g (M.block (i', (0 : Fin 2))) w.val (z v) (Finset.union_subset_left h)
      have hE := blockChange_of_subset g (M.block (i', (1 : Fin 2))) w.val (z v) (Finset.union_subset_right h)
      rw [at_sum h_move_local_sum s.normalized M _ v (i', (0 : Fin 2))] at hD
      rw [at_sum h_move_local_sum s.normalized M _ v (i', (1 : Fin 2))] at hE
      have hbal : M.shift (i', (0 : Fin 2)) = -M.shift (i', (1 : Fin 2)) := rfl
      rw [hbal, mul_neg] at hD
      linarith only [hneg i', hD, hE]
    exact mem_tyingFamily hik (hm i hi.1) (hm k hk.1) g (hD i') (hD k') hcover
  · exact fun t ht htu => (hstrict ⟨t, ht⟩).2 (hearly ⟨t, ht⟩ htu)

/-- A minimal failure supplies the endpoint indices and a first tying excursion of `eq:ends`. -/
theorem tying_excursion (hS : MinimalFail s o w S) :
    ∃ i k : Fin s.K, IsLeast (↑S : Set (Fin s.K)) i ∧
      IsGreatest (↑S : Set (Fin s.K)) k ∧ i < k ∧
      ∃ g ∈ tyingFamily s o i k, ∃ u : Ioc (0 : ℝ) 1, FirstTie s o w S u g :=
  tying_excursion_of_deps.{0} quantile_chart move_at_active move_at_inactive move_local_sum hS

end Scales

section Measurable
variable {d n : ℕ} {b : Reward d n} {hn : 1 ≤ n} {f : ℝ → ℝ}
  {A : Type} [Fintype A] {c : Cell f b hn}

include h_product_transport in
private theorem window_measurable (hf : Normalized f) (M : MoveFamily c.val A) :
    MeasurableSet {w : Ωπ c | M.Window hf w.val} := by
  obtain ⟨τ⟩ := h_product_transport hf (liftMove.{u_1} M) univ MeasurableSet.univ
  have hm : MeasurableSet {w | (liftMove.{u_1} M).Window hf w} := by
    simpa only [mem_univ, true_and] using τ.measurable_source
  have hpre := measurable_subtypeVal (p := fun w => w ∈ Strict f b c.val) hm
  simpa only [preimage_ofPred_eq, liftMove_window] using hpre

include h_product_transport in
private theorem at_time_measurable (hf : Normalized f) (M : MoveFamily c.val A)
    (v : Icc (0 : ℝ) 1) :
    Measurable (fun w : {w : Ωπ c // M.Window hf w.val} =>
      M.at hf ⟨w.val.val, w.property⟩ v.val v.property) := by
  -- Use the endpoint map of the same move with each shift multiplied by v.
  let N : MoveFamily c.val A := { M with shift := fun j => v.val * M.shift j }
  let N' := liftMove.{u_1} N
  obtain ⟨τ⟩ := h_product_transport hf N' univ MeasurableSet.univ
  have hw (w : {w : Ωπ c // M.Window hf w.val}) : N.Window hf w.val.val := by
    refine ⟨w.property.1, fun t ht j => ?_⟩
    have ht' : t * v.val ∈ Icc (0 : ℝ) 1 :=
      ⟨mul_nonneg ht.1 v.property.1, (mul_le_mul_of_nonneg_right ht.2 v.property.1).trans (by simpa only [one_mul] using v.property.2)⟩
    simpa only [N, mul_assoc] using w.property.2 (t * v.val) ht' j
  let incl (w : {w : Ωπ c // M.Window hf w.val}) : N'.source hf univ :=
    ⟨w.val.val, mem_univ _, (liftMove_window hf N _).2 (hw w)⟩
  have hmeas : Measurable incl := (measurable_subtypeVal.comp measurable_subtypeVal).subtype_mk
  have hmap (w : {w : Ωπ c // M.Window hf w.val}) :
      (τ.equiv (incl w)).val = M.at hf ⟨w.val.val, w.property⟩ v.val v.property := by
    rw [τ.map_eq]
    change N'.at hf ⟨w.val.val, (liftMove_window hf N _).2 (hw w)⟩ 1 (by simp) = _
    rw [liftMove_at.{u_1} hf N ⟨w.val.val, hw w⟩ 1 (by simp)]
    funext x
    by_cases hx : ∃ j, ∃ i : Fin (M.block j).length,
        c.val.val.scoredSite ((M.block j).toBlock.index i) = x
    · simp only [MoveFamily.at, N, dite_eq_left hx, one_mul]
    · simp only [MoveFamily.at, N, dite_eq_right hx]
  simp_rw [← hmap]
  exact measurable_subtypeVal.comp (τ.equiv.measurable.comp hmeas)

variable {J r : ℕ} {cH : Ioo (0 : ℝ) 1} {κ : PairConstants} {L : ℝ}

include h_quantile_chart h_move_at_active h_move_at_inactive h_product_transport in
private theorem success_measurable (s : FixedScales d J r cH κ L)
    (o : Fin (2^J)) (S : Finset (Fin s.K)) :
    MeasurableSet {w : Ωπ s.cell | simultaneousSuccess s o w S} := by
  by_cases hm : ∀ j ∈ S, s.setup.InMiddle j o
  · let M := scaleMove s o S hm false
    let W₀ := {w : Ωπ s.cell | M.Window s.normalized w.val}
    let F (w : W₀) (v : Icc (0 : ℝ) 1) := M.at s.normalized ⟨w.val.val, w.property⟩ v.val v.property
    let A : Set W₀ := ⋂ g : Exc s.cell.val, ⋃ a : {a : ℚ // 0 < a}, ⋂ q : Icc (0 : ℚ) 1,
      {w | (a.val : ℝ) ≤ gap g (F w ⟨q.val, ⟨by exact_mod_cast q.property.1, by exact_mod_cast q.property.2⟩⟩)}
    have hA : MeasurableSet A := MeasurableSet.iInter fun g => MeasurableSet.iUnion fun a =>
      MeasurableSet.iInter fun q => measurableSet_le measurable_const
        ((gap_continuous g).measurable.comp (at_time_measurable h_product_transport s.normalized M _))
    have hset : {w : Ωπ s.cell | simultaneousSuccess s o w S} = Subtype.val '' A := by
      ext w
      simp only [mem_ofPred_eq, mem_image, A, mem_iUnion, mem_iInter]
      constructor
      · rintro ⟨_, hw, hs⟩
        refine ⟨⟨w, hw⟩, fun g => ?_, rfl⟩
        apply (all_time_pos_iff _ ((gap_continuous g).comp
          (at_continuous h_quantile_chart h_move_at_active h_move_at_inactive _ M _))).mp
        exact fun v => (excursion_rule _ _).mp (hs v.val v.property).2 g
      · rintro ⟨⟨w, hw⟩, ha, rfl⟩
        refine ⟨hm, hw, fun v hv => ⟨?_, (excursion_rule _ _).mpr fun g => ?_⟩⟩
        · exact at_support h_quantile_chart h_move_at_active h_move_at_inactive _ M _ w.property.1 ⟨v, hv⟩
        · exact (all_time_pos_iff _ ((gap_continuous g).comp
            (at_continuous h_quantile_chart h_move_at_active h_move_at_inactive _ M _))).mpr (ha g) ⟨v, hv⟩
    rw [hset]
    exact (MeasurableEmbedding.subtypeVal (window_measurable h_product_transport s.normalized M)).measurableSet_image.mpr hA
  · have he : {w : Ωπ s.cell | simultaneousSuccess s o w S} = ∅ := by
      ext w
      exact ⟨fun h => (hm h.choose).elim, False.elim⟩
    rw [he]
    exact MeasurableSet.empty

include h_productive_measurable in
private theorem good_measurable (s : FixedScales d J r cH κ L) (o : Fin (2^J)) (j : Fin s.K) :
    MeasurableSet {w : Ωπ s.cell | j ∈ s.good o w} := by
  by_cases ho : s.setup.InMiddle j o
  · let G := scalePair s.setup j o ho
    by_cases hr : RegularAt s.normalized.1 s.cell G cH s.params.xi
    · convert h_productive_measurable s.normalized s.cell G s.params using 1
      ext w
      change j ∈ s.good o w ↔ w ∈ Productive s.normalized s.cell G s.params
      exact ⟨fun hw => (Finset.mem_filter.mp hw).2.choose_spec.2,
        fun hw => Finset.mem_filter.mpr ⟨Finset.mem_univ _, ho, hr, hw⟩⟩
    · have he : {w : Ωπ s.cell | j ∈ s.good o w} = ∅ := by
        ext w
        change j ∈ s.good o w ↔ False
        exact ⟨fun hw => (hr (Finset.mem_filter.mp hw).2.choose_spec.1).elim, False.elim⟩
      rw [he]
      exact MeasurableSet.empty
  · have he : {w : Ωπ s.cell | j ∈ s.good o w} = ∅ := by
      ext w
      change j ∈ s.good o w ↔ False
      exact ⟨fun hw => (ho (Finset.mem_filter.mp hw).2.choose).elim, False.elim⟩
    rw [he]
    exact MeasurableSet.empty

include h_quantile_chart h_move_at_active h_move_at_inactive h_product_transport h_productive_measurable in
/-- For each subset the minimal-failure event of `lem:minimal` is jointly measurable.
This uses `quantile_chart`, `move_at_active`,
`move_at_inactive` and `product_transport`, and `productive_measurable`. -/
theorem minimal_fail_measurable_of_deps (s : FixedScales d J r cH κ L)
    (S : Finset (Fin s.K)) :
    MeasurableSet {z : Fin (2^J) × Ωπ s.cell | MinimalFail s z.1 z.2 S} := by
  let A (o : Fin (2^J)) :=
    (⋂ j : S, {w : Ωπ s.cell | j.val ∈ s.good o w}) ∩
      ({w | simultaneousSuccess s o w S}ᶜ ∩
        ⋂ T : {T : Finset (Fin s.K) // T ⊂ S}, {w | simultaneousSuccess s o w T.val})
  have hA (o) : MeasurableSet (A o) := (MeasurableSet.iInter
    fun (j : S) => good_measurable h_productive_measurable s o j.val).inter
      ((success_measurable h_quantile_chart h_move_at_active h_move_at_inactive h_product_transport s o S).compl.inter
        (MeasurableSet.iInter fun (T : {T : Finset (Fin s.K) // T ⊂ S}) =>
          success_measurable h_quantile_chart h_move_at_active h_move_at_inactive h_product_transport s o T.val))
  have heq : {z : Fin (2^J) × Ωπ s.cell | MinimalFail s z.1 z.2 S} =
      ⋃ o : Fin (2^J), {o} ×ˢ A o := by
    ext ⟨o, w⟩
    simp only [A, mem_iUnion, mem_prod, mem_singleton_iff, exists_eq_left', mem_inter_iff,
      mem_iInter, mem_compl_iff, mem_ofPred_eq, MinimalFail, Subtype.forall, Finset.subset_iff]
  rw [heq]
  exact MeasurableSet.iUnion fun o => (measurableSet_singleton o).prod (hA o)

/-- For each subset the minimal-failure event of `lem:minimal` is jointly measurable. -/
theorem minimal_fail_measurable (s : FixedScales d J r cH κ L)
    (S : Finset (Fin s.K)) :
    MeasurableSet {z : Fin (2^J) × Ωπ s.cell | MinimalFail s z.1 z.2 S} :=
  minimal_fail_measurable_of_deps.{0} quantile_chart move_at_active move_at_inactive product_transport
    productive_measurable s S

include h_quantile_chart h_move_at_active h_move_at_inactive h_product_transport h_productive_measurable in
/-- In `lem:minimal`, integrability certifies the joint integral in `MinimalMass`.
This uses `quantile_chart`, `move_at_active`, `move_at_inactive` and
`product_transport`, and `productive_measurable`. -/
theorem minimal_mass_certificate (s : FixedScales d J r cH κ L) :
    Integrable (minimalSize s) s.joint ∧ MinimalMass s = ∫ z, minimalSize s z ∂s.joint := by
  have h : Integrable (minimalSize s) s.joint := by
    unfold minimalSize
    refine integrable_finsetSum Finset.univ fun S _ => ?_
    exact (integrable_const (S.card : ℝ)).indicator
      (minimal_fail_measurable_of_deps h_quantile_chart h_move_at_active h_move_at_inactive h_product_transport
        h_productive_measurable s S)
  exact ⟨h, ite_eq_left h⟩

include h_quantile_chart h_move_at_active h_move_at_inactive h_product_transport h_productive_measurable in
/-- The sum of the sizes of minimal failures in `lem:minimal` is integrable, by
`quantile_chart`, `move_at_active`, `move_at_inactive` and
`product_transport`, and `productive_measurable`. -/
theorem minimal_size_integrable_of_deps (s : FixedScales d J r cH κ L) :
    Integrable (minimalSize s) s.joint :=
  (minimal_mass_certificate h_quantile_chart h_move_at_active h_move_at_inactive h_product_transport h_productive_measurable s).1

/-- The sum of the sizes of minimal failures in `lem:minimal` is integrable. -/
theorem minimal_size_integrable (s : FixedScales d J r cH κ L) :
    Integrable (minimalSize s) s.joint :=
  minimal_size_integrable_of_deps.{0} quantile_chart move_at_active move_at_inactive product_transport
    productive_measurable s

end Measurable

end

end VarianceBound.Fluctuation
