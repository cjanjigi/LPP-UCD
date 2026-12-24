module

public import VarianceBound.Common.PlanDefs2
import VarianceBound.Core.DyadicGeometry
import VarianceBound.Core.Lift
import VarianceBound.Core.PressureAux
import VarianceBound.Fluctuation.Model.Excursion
import VarianceBound.Fluctuation.Model.ExcursionAux

@[expose] public section

open MeasureTheory Filter Set
open scoped BigOperators Classical ENNReal Topology

namespace VarianceBound.Fluctuation

noncomputable section

universe u

variable {d n : ℕ} {b : Reward d n} {hn : 1 ≤ n} {π : Rep b hn} {f : ℝ → ℝ} {Jx : Type u}

/-- The blocks and shifts of `MoveFamily` in `eq:jac` with universe-lifted indices. -/
def MoveFamily.liftIndex.{v} (M : MoveFamily π Jx) : MoveFamily π (ULift.{v} Jx) where
  block j := M.block j.down
  shift j := M.shift j.down
  disjoint_buffers := fun _ _ hij => M.disjoint_buffers (fun h => hij (ULift.ext h))

/-- A `MoveFamily.Window` witness in `eq:jac` with universe-lifted block indices. -/
def MoveFamily.liftInput.{v} (hf : Normalized f) (M : MoveFamily π Jx)
    (w : {w : W d n // M.Window hf w}) :
    {w : W d n // (MoveFamily.liftIndex.{u, v} M).Window hf w} :=
  ⟨w.val, ⟨fun j => w.property.1 j.down, fun u hu j => w.property.2 u hu j.down⟩⟩

private theorem move_site_injective (M : MoveFamily π Jx) :
    Function.Injective (fun p : Σ j, Fin (M.block j).length =>
      π.val.scoredSite ((M.block p.1).toBlock.index p.2)) := by
  rintro ⟨j, i⟩ ⟨l, k⟩ h
  have hlevel : (M.block j).toBlock.index i = (M.block l).toBlock.index k := by
    apply Fin.ext
    simpa only [scoredSite_level] using congrArg (fun x : Site d n => level x.val) h
  have hmem (a : Jx) (p : Fin (M.block a).length) :
      (M.block a).toBlock.index p ∈ (M.block a).toBlock.levels :=
    (((M.block a).toBlock.levels.orderIsoOfFin rfl) p).property
  have hj : j = l := by
    by_contra hne
    exact Finset.disjoint_left.mp (local_disjoint (M.disjoint_buffers hne)) (hmem j i) (hlevel.symm ▸ hmem l k)
  subst l
  have hik : i = k := ((M.block j).toBlock.levels.orderIsoOfFin rfl).injective (Subtype.ext hlevel)
  subst k
  rfl

/-- Universe lifting leaves the update in `MoveFamily.at` unchanged at each site in `eq:jac`. -/
theorem MoveFamily.at_liftIndex.{v} (hf : Normalized f) [Fintype Jx]
    (M : MoveFamily π Jx) (w : {w : W d n // M.Window hf w})
    (u : ℝ) (hu : u ∈ Icc (0 : ℝ) 1) :
    MoveFamily.at hf (MoveFamily.liftIndex.{u, v} M) (MoveFamily.liftInput.{u, v} hf M w) u hu =
      M.at hf w u hu := by
  let : Fact (LogConcaveDensity f) := ⟨hf.1.1⟩
  funext x
  have hab :
      (∃ j : Jx, ∃ i : Fin (M.block j).length, π.val.scoredSite ((M.block j).toBlock.index i) = x) ↔
      (∃ j : ULift.{v} Jx, ∃ i : Fin ((MoveFamily.liftIndex.{u, v} M).block j).length,
        π.val.scoredSite (((MoveFamily.liftIndex.{u, v} M).block j).toBlock.index i) = x) :=
    ⟨fun ⟨j, i, h⟩ => ⟨⟨j⟩, i, h⟩, fun ⟨j, i, h⟩ => ⟨j.down, i, h⟩⟩
  unfold MoveFamily.at
  by_cases ha : ∃ j : Jx, ∃ i : Fin (M.block j).length, π.val.scoredSite ((M.block j).toBlock.index i) = x
  · have hb := hab.mp ha
    rw [dite_eq_left hb, dite_eq_left ha]
    let p : Σ j, Fin (M.block j).length := ⟨ha.choose, ha.choose_spec.choose⟩
    let q : Σ j, Fin (M.block j).length := ⟨hb.choose.down, hb.choose_spec.choose⟩
    have hpq : q = p := move_site_injective M
      (hb.choose_spec.choose_spec.trans ha.choose_spec.choose_spec.symm)
    let value (a : Σ j, Fin (M.block j).length) : ℝ :=
      let D := M.block a.1
      let e := exterior D w.val
      if hQ : Nonempty (QuantileChart f D) then
        let Q := Classical.choice hQ
        let y := (Q.fiber e ⟨localWeights D w.val, w.property.1 a.1⟩).2
        let s : Sums f D e := ⟨blockSum D w.val + u * M.shift a.1, w.property.2 u hu a.1⟩
        Q.weights e s y a.2
      else w.val x
    exact congrArg value hpq
  · rw [dite_eq_right (fun hb => ha (hab.mpr hb)), dite_eq_right ha]
    rfl

private theorem strict_isOpen (hf : OpenDensity f) (π : Rep b hn) :
    IsOpen (Strict f b π) := by
  have hStrict : Strict f b π =
      (⋂ x : Site d n, {w : W d n | 0 < f (w x)}) ∩
      (⋂ g : Exc π, {w : W d n | 0 < gap g w}) := by
    ext w
    exact (and_congr_right fun _ => excursion_rule π w).trans (by
      simp only [mem_inter_iff, mem_iInter, mem_ofPred_eq])
  rw [hStrict]
  have hgap (g : Exc π) : Continuous (gap g) := by
    rw [show gap g = (fun w => gap g 0 + ∑ x, GapCoeff g x * w x) from
      funext (excursion_affine g).1]
    exact continuous_const.add (continuous_finsetSum _ fun x _ =>
      continuous_const.mul (continuous_apply x))
  exact (isOpen_iInter_of_finite fun x => hf.2.preimage (continuous_apply x)).inter
    (isOpen_iInter_of_finite fun g => isOpen_lt continuous_const (hgap g))

private theorem local_feasible_of_strict (hf : Normalized f) (c : Cell f b hn)
    (D : LocalBlock c.val) (w : Ωπ c) :
    letI : Fact (LogConcaveDensity f) := ⟨hf.1.1⟩
    localWeights D w.val ∈ Feasible f D (exterior D w.val) := by
  let : Fact (LogConcaveDensity f) := ⟨hf.1.1⟩
  have hreassemble : assemble (exterior D w.val) (localWeights D w.val) = w.val := by
    ext x
    by_cases hx : ∃ i : Fin D.length, c.val.val.scoredSite (D.toBlock.index i) = x
    · simp only [assemble, dite_eq_left hx, localWeights, Classical.choose_spec hx]
    · simp only [assemble, dite_eq_right hx, exterior]
  exact ⟨fun i => w.property.1 _, fun g _ =>
    hreassemble.symm ▸ (excursion_rule c.val w.val).mp w.property.2 g⟩

/-- Short positive transfers succeed at strict inputs in `eq:gdiff`. The proof uses
`quantile_chart`, `move_at_active` and `move_at_inactive`,
and the fixed-quantile displacement estimate `lift_bounds` from `lem:lift`. -/
theorem eventually_success
    (h_quantile_chart : ∀ {d n : ℕ} {b : Reward d n} {hn : 1 ≤ n} {f : ℝ → ℝ} {π : Rep b hn}
      (hf : Normalized f) (D : LocalBlock π),
      letI : Fact (LogConcaveDensity f) := ⟨hf.1.1⟩
      Nonempty (QuantileChart f D) ∧ Subsingleton (QuantileChart f D))
    (h_move_at_active : ∀ {d n : ℕ} {b : Reward d n} {hn : 1 ≤ n} {f : ℝ → ℝ} {π : Rep b hn} {Jx : Type*}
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
    (h_move_at_inactive : ∀ {d n : ℕ} {b : Reward d n} {hn : 1 ≤ n} {f : ℝ → ℝ} {π : Rep b hn} {Jx : Type*}
      (hf : Normalized f) [Fintype Jx]
      (M : MoveFamily π Jx) (w : {w : W d n // M.Window hf w})
      (u : ℝ) (hu : u ∈ Icc (0 : ℝ) 1) (x : Site d n)
      (_hx : ¬ ∃ j : Jx, ∃ i : Fin (M.block j).length,
        π.val.scoredSite ((M.block j).toBlock.index i) = x),
      M.at hf w u hu x = w.val x)
    (hf : Normalized f) (c : Cell f b hn)
    (G : PairGeometry n) (w : Ωπ c) :
    ∀ᶠ h in 𝓝[>] (0 : ℝ), w ∈ U_success hf c G h := by
  let : Fact (LogConcaveDensity f) := ⟨hf.1.1⟩
  let D := (pairMove c.val G 0).block
  let e := fun j => exterior (D j) w.val
  let s := fun j => blockSum (D j) w.val
  have hBallSum (j : Fin 2) : ∃ δ > 0,
      Metric.ball (s j) δ ⊆ {a | 0 < k f (D j) (e j) a} :=
    Metric.isOpen_iff.mp (isOpen_positive_local_sum hf (D j) (e j)) _
      (strict_local_sum_pos hf c (D j) w)
  choose δ hδ hBallSum using hBallSum
  obtain ⟨ε, hε, hBallStrict⟩ :=
    Metric.isOpen_iff.mp (strict_isOpen hf.1 c.val) _ w.property
  have hsmall : ∀ᶠ h in 𝓝[>] (0 : ℝ), ∀ j, h < δ j :=
    Filter.eventually_all.mpr fun j => nhdsWithin_le_nhds (Iio_mem_nhds (hδ j))
  filter_upwards [self_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0),
    nhdsWithin_le_nhds (Iio_mem_nhds hε), hsmall] with h hh he hd
  let M := pairMove c.val G h
  have hstep (u : ℝ) (hu : u ∈ Icc (0 : ℝ) 1) (j : Fin 2) :
      |u * M.shift j| ≤ h := by
    have hshift : |M.shift j| = h := by
      fin_cases j <;> simp [M, pairMove, abs_of_nonneg (le_of_lt hh)]
    rw [abs_mul, abs_of_nonneg hu.1, hshift]
    exact mul_le_of_le_one_left (le_of_lt hh) hu.2
  -- The initial weights are feasible and all the moved sums stay in their open windows.
  have hwin : M.Window hf w.val := by
    refine ⟨fun j => local_feasible_of_strict hf c (D j) w, fun u hu j => ?_⟩
    apply hBallSum j
    rw [Metric.mem_ball, Real.dist_eq]
    change |s j + u * M.shift j - s j| < δ j
    rw [add_sub_cancel_left]
    exact (hstep u hu j).trans_lt (hd j)
  refine ⟨hwin, fun u hu => hBallStrict ?_⟩
  -- The fixed-quantile displacement bound keeps the full trajectory in the strict cell.
  apply (dist_pi_lt_iff hε).mpr
  intro x
  by_cases hx : ∃ j : Fin 2, ∃ i : Fin (M.block j).length,
      c.val.val.scoredSite ((M.block j).toBlock.index i) = x
  · obtain ⟨j, i, hi⟩ := hx
    obtain ⟨⟨Q⟩, _⟩ := h_quantile_chart hf (M.block j)
    let w₀ : {x : W d n // M.Window hf x} := ⟨w.val, hwin⟩
    have hAt := h_move_at_active hf M.liftIndex
      (MoveFamily.liftInput hf M w₀) u hu ⟨j⟩ i x hi Q
    rw [M.at_liftIndex hf w₀ u hu] at hAt
    rw [hAt]
    let e₀ := exterior (M.block j) w.val
    let y : Feasible f (M.block j) e₀ := ⟨localWeights (M.block j) w.val, hwin.1 j⟩
    let a := Q.fiber e₀ y
    let z : Sums f (M.block j) e₀ := ⟨s j + u * M.shift j, hwin.2 u hu j⟩
    have ha : a.1.val = s j :=
      (congrArg Prod.fst (Q.fiber_eq e₀ y)).trans (Q.sum_eq ⟨(e₀, y.val), y.property⟩)
    have hback : Q.weights e₀ a.1 a.2 i = w.val x := by
      change ((Q.fiber e₀).symm (Q.fiber e₀ y)).val i = w.val x
      rw [(Q.fiber e₀).symm_apply_apply y]
      exact congrArg w.val hi
    change dist (Q.weights e₀ z a.2 i) (w.val x) < ε
    rw [← hback, Real.dist_eq]
    have hdist : |Q.weights e₀ z a.2 i - Q.weights e₀ a.1 a.2 i| ≤
        |z.val - a.1.val| := by
      rcases le_total a.1 z with hle | hle
      · exact ((lift_bounds Q e₀ a.1 z hle a.2).2.2 i).trans (le_abs_self _)
      · rw [abs_sub_comm (Q.weights e₀ z a.2 i), abs_sub_comm z.val]
        exact ((lift_bounds Q e₀ z a.1 hle a.2).2.2 i).trans (le_abs_self _)
    dsimp only [z] at hdist
    rw [ha, add_sub_cancel_left] at hdist
    exact (hdist.trans (hstep u hu j)).trans_lt he
  · have hAt := h_move_at_inactive hf M.liftIndex
      (MoveFamily.liftInput hf M ⟨w.val, hwin⟩) u hu x
      (fun ⟨a, i, hi⟩ => hx ⟨a.down, i, hi⟩)
    rw [M.at_liftIndex hf ⟨w.val, hwin⟩ u hu] at hAt
    rw [hAt]
    change dist (w.val x) (w.val x) < ε
    rwa [dist_self]

end

end VarianceBound.Fluctuation
