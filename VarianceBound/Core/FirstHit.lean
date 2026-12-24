module

public import VarianceBound.Common.PlanDefs3
public import VarianceBound.Core.NearTie
import VarianceBound.Core.FirstHitAux
import VarianceBound.Core.Lift
import VarianceBound.Core.ProductivePair
import VarianceBound.Core.QuantileChartLaw
import VarianceBound.Core.StoppedTransport
import VarianceBound.Core.StoppedTransportAux
import VarianceBound.Core.TyingExcursion
import VarianceBound.Fluctuation.Model.Excursion
import VarianceBound.Fluctuation.Model.ExcursionAux

@[expose] public section

open MeasureTheory Measure ProbabilityTheory Filter Set
open scoped BigOperators Classical ENNReal NNReal Topology

namespace VarianceBound.Fluctuation

noncomputable section
universe u_1

variable {d n : ℕ} {b : Reward d n} {hn : 1 ≤ n} {π : Rep b hn} {f : ℝ → ℝ}
  {Jx : Type*}

/-- Restrict the simultaneous translation to the chosen fraction of its shifts. -/
private def meshMove (M : MoveFamily π Jx) (v : ℝ) : MoveFamily π Jx :=
  { M with shift := fun a => v * M.shift a }

private theorem meshWindow (hf : Normalized f) (M : MoveFamily π Jx)
    {w : W d n} (hw : M.Window hf w) {v : ℝ} (hv : v ∈ Icc (0 : ℝ) 1) :
    (meshMove M v).Window hf w := by
  let : Fact (LogConcaveDensity f) := ⟨hf.1.1⟩
  refine ⟨hw.1, fun z hz a => ?_⟩
  have hzv : z * v ∈ Icc (0 : ℝ) 1 :=
    ⟨mul_nonneg hz.1 hv.1, ((mul_le_mul_of_nonneg_right hz.2 hv.1).trans (by simpa using hv.2))⟩
  change 0 < k f (M.block a) (exterior (M.block a) w)
    (blockSum (M.block a) w + z * (v * M.shift a))
  rw [← mul_assoc]
  exact hw.2 _ hzv a

/-- Use the same blocks and shifts in the universe of the product transport. -/
private def liftMove {Jx : Type} (M : MoveFamily π Jx) : MoveFamily π (ULift.{u_1} Jx) where
  block a := M.block a.down
  shift a := M.shift a.down
  disjoint_buffers := fun {_ _} h => M.disjoint_buffers (fun eq => h (congrArg ULift.up eq))

private theorem liftWindow {Jx : Type} (hf : Normalized f) (M : MoveFamily π Jx)
    (w : W d n) : (liftMove M).Window hf w ↔ M.Window hf w :=
  ⟨fun h => ⟨fun a => h.1 (ULift.up a), fun v hv a => h.2 v hv (ULift.up a)⟩,
    fun h => ⟨fun a => h.1 a.down, fun v hv a => h.2 v hv a.down⟩⟩

private theorem lift_ratio {Jx : Type} (hf : Normalized f) [Fintype Jx] (M : MoveFamily π Jx)
    (w : {w : W d n // (liftMove.{u_1} M).Window hf w}) :
    (liftMove M).ratio hf w = M.ratio hf ⟨w.val, (liftWindow hf M w.val).mp w.property⟩ := by
  unfold MoveFamily.ratio
  exact Fintype.prod_equiv Equiv.ulift _ _ (fun _ => rfl)

private theorem site_index_eq {ρ : Rep b hn} {i j : Fin n}
    (h : π.val.scoredSite i = ρ.val.scoredSite j) : i = j :=
  Fin.ext (by rw [← scoredSite_level π.val i, h, scoredSite_level ρ.val j])

private theorem active_site_unique (M : MoveFamily π Jx)
    {a c : Jx} {i : Fin (M.block a).length} {j : Fin (M.block c).length}
    (h : π.val.scoredSite ((M.block a).toBlock.index i) =
      π.val.scoredSite ((M.block c).toBlock.index j)) : a = c := by
  by_contra hne
  have hi : (M.block a).toBlock.index i ∈ (M.block a).toBlock.levels :=
    ((M.block a).toBlock.levels.orderIsoOfFin rfl i).property
  have hj : (M.block c).toBlock.index j ∈ (M.block c).toBlock.levels :=
    ((M.block c).toBlock.levels.orderIsoOfFin rfl j).property
  exact Finset.disjoint_left.mp (local_disjoint (M.disjoint_buffers hne))
    hi (site_index_eq h ▸ hj)

private theorem gap_sub_sum {A : Type*} [Fintype A] (g : Exc π)
    (z z' : W d n) (V V' : A → W d n)
    (h : ∀ x, z' x - z x = ∑ a, (V' a x - V a x)) :
    gap g z' - gap g z = ∑ a, (gap g (V' a) - gap g (V a)) := by
  have hscore (ρ : Rep b hn) : score b ρ z' - score b ρ z =
      ∑ a, (score b ρ (V' a) - score b ρ (V a)) := by
    simp only [score, add_sub_add_right_eq_sub, ← Finset.sum_sub_distrib, h]
    exact Finset.sum_comm
  unfold gap
  rw [sub_sub_sub_comm, hscore, hscore, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl (fun a _ => sub_sub_sub_comm ..)

section Scales

variable {J r : ℕ} {cH : Ioo (0 : ℝ) 1} {κ : PairConstants} {L : ℝ}
  {s : FixedScales d J r cH κ L} {o : Fin (2^J)} {S : Finset (Fin s.K)}

private theorem scale_time_pos (j : Fin s.K) (h : s.setup.InMiddle j o) :
    0 < s.time o j h := by
  exact div_pos (lt_of_lt_of_le zero_lt_one s.one_le_L)
    (A_D_pos s.normalized.1 s.cell (scalePair s.setup j o h).P)

private theorem firstHit_near_measurable (F : Finset (Exc s.cell.val)) (δ : ℝ) :
    MeasurableSet (nearTie s.cell F δ) := by
  have hh (g : Exc s.cell.val) : Measurable (fun w : Ωπ s.cell => gap g w.val) := by
    have hs (ρ : Rep s.b (Nat.one_le_pow' J 1)) : Measurable (score s.b ρ) :=
      (Finset.measurable_sum _ fun i _ => measurable_pi_apply (ρ.val.scoredSite i)).add_const _
    exact ((hs s.cell.val).sub (hs g.val)).comp measurable_subtypeVal
  have heq : nearTie s.cell F δ = ⋃ g : F, {w | 0 < gap g.val w.val ∧ gap g.val w.val ≤ δ} := by
    ext w
    simp only [nearTie, mem_ofPred_eq, mem_iUnion]
    exact ⟨fun ⟨g, hg, hp⟩ => ⟨⟨g, hg⟩, hp⟩, fun ⟨g, hp⟩ => ⟨g.val, g.property, hp⟩⟩
  rw [heq]
  exact MeasurableSet.iUnion fun g =>
    (measurableSet_lt measurable_const (hh g.val)).inter (measurableSet_le (hh g.val) measurable_const)

section ParallelHelpers

variable (h_productive_iff_all_time : ∀ {d n : ℕ} {b : Reward d n} {hn : 1 ≤ n} {f : ℝ → ℝ} (hf : Normalized f) (c : Cell f b hn)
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
variable (h_move_at_inactive : ∀ {d n : ℕ} {b : Reward d n} {hn : 1 ≤ n} {π : Rep b hn}
      {f : ℝ → ℝ} {Jx : Type u_1} (hf : Normalized f) [Fintype Jx]
  (M : MoveFamily π Jx) (w : {w : W d n // M.Window hf w})
  (u : ℝ) (hu : u ∈ Icc (0 : ℝ) 1) (x : Site d n)
  (_hx : ¬ ∃ j : Jx, ∃ i : Fin (M.block j).length,
      π.val.scoredSite ((M.block j).toBlock.index i) = x),
  M.at hf w u hu x = w.val x)
variable (h_quantile_chart : ∀ {d n : ℕ} {b : Reward d n} {hn : 1 ≤ n} {π : Rep b hn} {f : ℝ → ℝ} (hf : Normalized f) (D : LocalBlock π),
  letI : Fact (LogConcaveDensity f) := ⟨hf.1.1⟩
  Nonempty (QuantileChart f D) ∧ Subsingleton (QuantileChart f D))

include h_move_at_active h_move_at_inactive h_quantile_chart in
private theorem lift_at {Jx : Type} [Fintype Jx] (hf : Normalized f) (M : MoveFamily π Jx)
    (w : {w : W d n // M.Window hf w}) (v : ℝ) (hv : v ∈ Icc (0 : ℝ) 1)
    (x : Site d n) :
    (liftMove.{u_1} M).at hf ⟨w.val, (liftWindow hf M w.val).mpr w.property⟩ v hv x =
      M.at hf w v hv x := by
  let : Fact (LogConcaveDensity f) := ⟨hf.1.1⟩
  let M' := liftMove.{u_1} M
  let w' : {w : W d n // M'.Window hf w} := ⟨w.val, (liftWindow hf M w.val).mpr w.property⟩
  change M'.at hf w' v hv x = M.at hf w v hv x
  by_cases hx : ∃ a : Jx, ∃ i : Fin (M.block a).length,
    π.val.scoredSite ((M.block a).toBlock.index i) = x
  · let a := hx.choose
    let i := hx.choose_spec.choose
    have hi : π.val.scoredSite ((M.block a).toBlock.index i) = x := hx.choose_spec.choose_spec
    have hQ := (h_quantile_chart hf (M.block a)).1
    have hleft := h_move_at_active hf M' w' v hv (ULift.up a) i x hi (Classical.choice hQ)
    rw [hleft]
    simp only [MoveFamily.at, dite_eq_left hx, dite_eq_left hQ, a, i]
    rfl
  · have hx' : ¬ ∃ a : ULift.{u_1} Jx, ∃ i : Fin (M'.block a).length,
        π.val.scoredSite ((M'.block a).toBlock.index i) = x := by
      rintro ⟨a, i, ha⟩
      exact hx ⟨a.down, i, ha⟩
    rw [h_move_at_inactive hf M' w' v hv x hx']
    simp only [MoveFamily.at, dite_eq_right hx]
    rfl

include h_move_at_active h_move_at_inactive h_quantile_chart in
private theorem meshOutput {Jx : Type u_1} (hf : Normalized f) [Fintype Jx] (M : MoveFamily π Jx)
    (w : {w : W d n // M.Window hf w}) {v : ℝ} (hv : v ∈ Icc (0 : ℝ) 1) :
    (meshMove M v).output hf (H := univ) ⟨w.val, trivial, meshWindow hf M w.property hv⟩ =
      M.at hf w v hv := by
  let : Fact (LogConcaveDensity f) := ⟨hf.1.1⟩
  let M' := meshMove M v
  let w' : {w : W d n // M'.Window hf w} := ⟨w.val, meshWindow hf M w.property hv⟩
  funext x
  change M'.at hf w' 1 (by simp) x = M.at hf w v hv x
  by_cases hx : ∃ a : Jx, ∃ i : Fin (M.block a).length,
      π.val.scoredSite ((M.block a).toBlock.index i) = x
  · obtain ⟨a, i, hi⟩ := hx
    let τ := Classical.choice (h_quantile_chart hf (M.block a)).1
    have hleft := h_move_at_active hf M' w' 1 (by simp) a i x hi τ
    have hright := h_move_at_active hf M w v hv a i x hi τ
    rw [hleft, hright]
    let e := exterior (M.block a) w.val
    let q := (τ.fiber e ⟨localWeights (M.block a) w.val, w.property.1 a⟩).2
    have hs : blockSum (M.block a) w.val + 1 * M'.shift a =
        blockSum (M.block a) w.val + v * M.shift a := by simp [M', meshMove]
    exact congrArg (fun z : Sums f (M.block a) e => τ.weights e z q i) (Subtype.ext hs)
  · exact (h_move_at_inactive hf M' w' 1 (by simp) x hx).trans
      (h_move_at_inactive hf M w v hv x hx).symm

include h_productive_iff_all_time in
private theorem mesh_ratio_bound (hm : ∀ j ∈ S, s.setup.InMiddle j o)
    (v : ℝ) (hv : v ∈ Icc (0 : ℝ) 1)
    (w : (meshMove (scaleMove s o S hm false) v).source s.normalized univ)
    (w₀ : Ωπ s.cell) (hw_eq : w₀.val = w.val)
    (hProd : ∀ j : S, w₀ ∈ Productive s.normalized s.cell
      (scalePair s.setup j.val o (hm _ j.property)) s.params) :
    ENNReal.ofReal (Real.exp (-(s.params.eps * L * S.card))) ≤
      (meshMove (scaleMove s o S hm false) v).ratio s.normalized ⟨w.val, w.property.2⟩ := by
  let : Fact (LogConcaveDensity s.f) := ⟨s.normalized.1.1⟩
  let M := scaleMove s o S hm false
  let t : S → ℝ := fun j => s.time o j.val (hm _ j.property)
  let E := s.params.eps * L * S.card
  have ht (j : S) : 0 < t j := scale_time_pos _ _
  have hEps : 0 ≤ s.params.eps := by
    change 0 ≤ 1 / (32 * L)
    have := s.one_le_L
    positivity
  let logs (a : S × Fin 2) :=
    let D := M.block a
    let e := exterior D w.val
    let p := blockSum D w.val
    Real.log (VarianceBound.Fluctuation.k s.f D e (p + v * M.shift a)) - Real.log (VarianceBound.Fluctuation.k s.f D e p)
  have hfactor (a : S × Fin 2) :
      VarianceBound.Fluctuation.k s.f (M.block a) (exterior (M.block a) w.val)
          (blockSum (M.block a) w.val + v * M.shift a) /
        VarianceBound.Fluctuation.k s.f (M.block a) (exterior (M.block a) w.val) (blockSum (M.block a) w.val) =
        Real.exp (logs a) := by
    have h0 := w.property.2.2 0 (by simp) a
    have h1 := w.property.2.2 1 (by simp) a
    simp only [meshMove, zero_mul, one_mul, add_zero] at h0 h1
    dsimp [logs]
    rw [Real.exp_sub, Real.exp_log h1, Real.exp_log h0]
  have hpair (j : S) : -(s.params.eps * L) ≤ logs (j,0) + logs (j,1) := by
    let G := scalePair s.setup j.val o (hm _ j.property)
    let P := pairMove s.cell.val G (t j)
    let rate := A_D s.normalized.1 s.cell G.P
    have hRate : 0 < rate := A_D_pos s.normalized.1 s.cell G.P
    have ht_eq : t j = L / rate := rfl
    have hcost : (s.params.eps * rate) * t j = s.params.eps * L := by
      rw [ht_eq, mul_assoc, ← mul_div_assoc, mul_comm rate, mul_div_cancel_right₀ _ hRate.ne']
    obtain ⟨hwP, hp⟩ := (h_productive_iff_all_time s.normalized s.cell G s.params w₀).mp
      (hProd j)
    let D := P.block 0
    let B := P.block 1
    let pD := blockSum D w₀.val
    let pB := blockSum B w₀.val
    have hclock (z : ℝ) (hz : z ∈ Icc 0 (v * t j)) : z / t j ∈ Icc (0 : ℝ) 1 :=
      ⟨div_nonneg hz.1 (ht j).le, (div_le_iff₀ (ht j)).2 (hz.2.trans
        (by simpa using mul_le_mul_of_nonneg_right hv.2 (ht j).le))⟩
    have hD (z : ℝ) (hz : z ∈ Icc 0 (v * t j)) :
        0 < VarianceBound.Fluctuation.k s.f D (exterior D w₀.val) (pD - z) := by
      have h := hwP.choose.2 (z / t j) (hclock z hz) 0
      change 0 < VarianceBound.Fluctuation.k s.f D (exterior D w₀.val) (pD + (z / t j) * (-t j)) at h
      rwa [mul_neg, div_mul_cancel₀ _ (ht j).ne', ← sub_eq_add_neg] at h
    have hB (z : ℝ) (hz : z ∈ Icc 0 (v * t j)) :
        0 < VarianceBound.Fluctuation.k s.f B (exterior B w₀.val) (pB + z) := by
      have h := hwP.choose.2 (z / t j) (hclock z hz) 1
      change 0 < VarianceBound.Fluctuation.k s.f B (exterior B w₀.val) (pB + (z / t j) * t j) at h
      rwa [div_mul_cancel₀ _ (ht j).ne'] at h
    have hPressure (z : ℝ) (hz : z ∈ Icc 0 (v * t j)) :
        -(s.params.eps * rate) ≤ ψ s.normalized D (exterior D w₀.val) ⟨pD - z, hD z hz⟩ -
          ψ s.normalized B (exterior B w₀.val) ⟨pB + z, hB z hz⟩ := by
      have heD : pD + z / t j * (-t j) = pD - z := by
        rw [mul_neg, div_mul_cancel₀ _ (ht j).ne', sub_eq_add_neg]
      have heB : pB + z / t j * t j = pB + z := by rw [div_mul_cancel₀ _ (ht j).ne']
      have hb := (abs_le.mp (hp (z / t j) (hclock z hz)).2.2).1
      exact hb.trans_eq (congrArg₂ (· - ·)
        (congrArg (ψ s.normalized D (exterior D w₀.val)) (Subtype.ext heD))
        (congrArg (ψ s.normalized B (exterior B w₀.val)) (Subtype.ext heB)))
    have hlog := firstHit_pair_log_bound s.normalized D B (exterior D w₀.val)
      (exterior B w₀.val) pD pB (v * t j) (s.params.eps * rate)
      (mul_nonneg hv.1 (ht j).le) hD hB hPressure
    have hlog' : -(s.params.eps * rate) * (v * t j) ≤ logs (j,0) + logs (j,1) := by
      change _ ≤
        (Real.log (VarianceBound.Fluctuation.k s.f D (exterior D w.val)
          (blockSum D w.val + v * (-t j))) - Real.log (VarianceBound.Fluctuation.k s.f D
            (exterior D w.val) (blockSum D w.val))) +
        (Real.log (VarianceBound.Fluctuation.k s.f B (exterior B w.val)
          (blockSum B w.val + v * t j)) - Real.log (VarianceBound.Fluctuation.k s.f B
            (exterior B w.val) (blockSum B w.val)))
      rw [← hw_eq, mul_neg, ← sub_eq_add_neg]
      exact hlog
    calc
      _ ≤ -(s.params.eps * rate) * (v * t j) := by
        rw [neg_mul, mul_left_comm (s.params.eps * rate), hcost]
        have hL : 0 ≤ L := (zero_le_one.trans s.one_le_L)
        nlinarith only [mul_le_mul_of_nonneg_right hv.2 (mul_nonneg hEps hL)]
      _ ≤ _ := hlog'
  -- Pair the two factors at each scale and sum the log bounds.
  have hSum : -E ≤ ∑ a, logs a := by
    rw [Fintype.sum_prod_type]
    simp only [Fin.sum_univ_two]
    calc
      -E = ∑ _ : S, -(s.params.eps * L) := by simp [E, mul_comm]
      _ ≤ _ := Finset.sum_le_sum fun j _ => hpair j
  change _ ≤ ∏ a : S × Fin 2, ENNReal.ofReal
    (VarianceBound.Fluctuation.k s.f (M.block a) (exterior (M.block a) w.val)
      (blockSum (M.block a) w.val + v * M.shift a) /
      VarianceBound.Fluctuation.k s.f (M.block a) (exterior (M.block a) w.val)
        (blockSum (M.block a) w.val))
  simp_rw [hfactor]
  rw [← ENNReal.ofReal_prod_of_nonneg (fun a (_ : a ∈ Finset.univ) =>
    (Real.exp_pos (logs a)).le), ← Real.exp_sum]
  exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr hSum)

include h_move_at_active h_move_at_inactive h_quantile_chart in
private theorem mesh_gap_bound (hm : ∀ j ∈ S, s.setup.InMiddle j o)
    {i k : Fin s.K} (hi : IsLeast (↑S : Set (Fin s.K)) i) (hik : i < k)
    {g : Exc s.cell.val} (hg : g ∈ tyingFamily s o i k)
    (w : {w : W d (2^J) // (scaleMove s o S hm false).Window s.normalized w})
    (u v : ℝ) (hu : u ∈ Icc 0 1) (hv : v ∈ Icc 0 1) (hvu : v ≤ u) :
    let M := scaleMove s o S hm false
    |gap g (M.at s.normalized w u hu) - gap g (M.at s.normalized w v hv)| ≤
      (u - v) * (2 * ∑ j : S, s.time o j.val (hm _ j.property)) := by
  let : Fact (LogConcaveDensity s.f) := ⟨s.normalized.1.1⟩
  let M := scaleMove s o S hm false
  let t : S → ℝ := fun j => s.time o j.val (hm _ j.property)
  let T := 2 * ∑ j, t j
  have ht (j : S) : 0 < t j := scale_time_pos _ _
  change |gap g (M.at s.normalized w u hu) - gap g (M.at s.normalized w v hv)| ≤ (u - v) * T
  let M' := liftMove.{u_1} M
  let w' : {w : W d (2^J) // M'.Window s.normalized w} :=
    ⟨w.val, (liftWindow s.normalized M w.val).mpr w.property⟩
  let chart (a : S × Fin 2) : QuantileChart s.f (M.block a) :=
    Classical.choice (h_quantile_chart s.normalized (M.block a)).1
  let e (a : S × Fin 2) := exterior (M.block a) w.val
  let q (a : S × Fin 2) := ((chart a).fiber (e a)
    ⟨localWeights (M.block a) w.val, w.property.1 a⟩).2
  let p (z : ℝ) (hz : z ∈ Icc 0 1) (a : S × Fin 2) : Sums s.f (M.block a) (e a) :=
    ⟨blockSum (M.block a) w.val + z * M.shift a, w.property.2 z hz a⟩
  let V (z : ℝ) (hz : z ∈ Icc 0 1) (a : S × Fin 2) :=
    assemble (e a) ((chart a).weights (e a) (p z hz a) (q a))
  have hAt (z : ℝ) (hz : z ∈ Icc 0 1) (a : S × Fin 2) (x : Site d (2^J))
      (i' : Fin (M.block a).length)
      (hx : s.cell.val.val.scoredSite ((M.block a).toBlock.index i') = x) :
      M.at s.normalized w z hz x = V z hz a x := by
    have hAt' := lift_at h_move_at_active h_move_at_inactive h_quantile_chart s.normalized M w z hz x
    change M'.at s.normalized w' z hz x = _ at hAt'
    rw [← hAt', h_move_at_active s.normalized M' w' z hz (ULift.up a) i' x hx (chart a)]
    have h : ∃ i' : Fin (M.block a).length,
        s.cell.val.val.scoredSite ((M.block a).toBlock.index i') = x := ⟨i', hx⟩
    have he : Classical.choose h = i' := by
      apply ((M.block a).toBlock.levels.orderIsoOfFin rfl).injective
      exact Subtype.ext (site_index_eq (h.choose_spec.trans hx.symm))
    simp only [V, assemble, dite_eq_left h, he, e, p, q, M', liftMove, w']
    rfl
  have hFixed (a : S × Fin 2) (x : Site d (2^J))
      (hx : ¬ ∃ i' : Fin (M.block a).length,
        s.cell.val.val.scoredSite ((M.block a).toBlock.index i') = x) :
      V u hu a x - V v hv a x = 0 := by
    simp [V, assemble, hx]
  -- Disjoint buffers give at most one active contribution at each site.
  have hSplit (x : Site d (2^J)) :
      M.at s.normalized w u hu x - M.at s.normalized w v hv x =
        ∑ a, (V u hu a x - V v hv a x) := by
    by_cases hx : ∃ a : S × Fin 2, ∃ i' : Fin (M.block a).length,
      s.cell.val.val.scoredSite ((M.block a).toBlock.index i') = x
    · obtain ⟨a, i', hi'⟩ := hx
      rw [hAt _ _ _ _ _ hi', hAt _ _ _ _ _ hi', Finset.sum_eq_single a]
      · intro c _ hc
        exact hFixed c x (fun ⟨j', hj'⟩ => hc (active_site_unique M (hj'.trans hi'.symm)))
      · simp
    · have hx' : ¬ ∃ a : ULift.{u_1} (S × Fin 2), ∃ i' : Fin (M'.block a).length,
        s.cell.val.val.scoredSite ((M'.block a).toBlock.index i') = x :=
        fun ⟨a, i', he⟩ => hx ⟨a.down, i', he⟩
      have hu' := lift_at h_move_at_active h_move_at_inactive h_quantile_chart s.normalized M w u hu x
      have hv' := lift_at h_move_at_active h_move_at_inactive h_quantile_chart s.normalized M w v hv x
      change M'.at s.normalized w' u hu x = _ at hu'
      change M'.at s.normalized w' v hv x = _ at hv'
      rw [← hu', ← hv', h_move_at_inactive s.normalized M' w' u hu x hx',
        h_move_at_inactive s.normalized M' w' v hv x hx', sub_self]
      exact (Finset.sum_eq_zero fun a _ => hFixed a x fun ha => hx ⟨a, ha⟩).symm
  have hOutside (a : S × Fin 2) : ¬ I g ⊆ (M.block a).buffer.levels := by
    rcases a with ⟨j, a⟩
    have hj := hm j.val j.property
    have h := firstHit_outside_buffers hik (hi.2 j.property) hj hg
    intro hsub
    apply h
    rw [← scalePair_activeBuffers]
    fin_cases a
    · exact hsub.trans Finset.subset_union_left
    · exact hsub.trans Finset.subset_union_right
  -- Read the decreasing and increasing blocks in their respective sum order.
  have hBlock (a : S × Fin 2) :
      |gap g (V u hu a) - gap g (V v hv a)| ≤ (u - v) * t a.1 := by
    rcases a with ⟨j, a⟩
    fin_cases a
    · change |gap g (V u hu (j, 0)) - gap g (V v hv (j, 0))| ≤ (u - v) * t j
      have hs : p u hu (j, 0) ≤ p v hv (j, 0) := by
        change _ + u * (-t j) ≤ _ + v * (-t j)
        exact add_le_add_right (mul_le_mul_of_nonpos_right hvu (neg_nonpos.mpr (ht j).le)) _
      have h := exterior_gap_lift (chart (j,0)) g (hOutside (j,0)) (e (j,0))
        (p u hu (j,0)) (p v hv (j,0)) hs (q (j,0))
      change gap g (V v hv (j,0)) - gap g (V u hu (j,0)) ∈ _ at h
      rw [← abs_sub_comm, abs_of_nonneg h.1]
      exact h.2.trans_eq (by change _ + v * (-t j) - (_ + u * (-t j)) = _; ring)
    · change |gap g (V u hu (j, 1)) - gap g (V v hv (j, 1))| ≤ (u - v) * t j
      have hs : p v hv (j, 1) ≤ p u hu (j, 1) := by
        change _ + v * t j ≤ _ + u * t j
        exact add_le_add_right (mul_le_mul_of_nonneg_right hvu (ht j).le) _
      have h := exterior_gap_lift (chart (j,1)) g (hOutside (j,1)) (e (j,1))
        (p v hv (j,1)) (p u hu (j,1)) hs (q (j,1))
      change gap g (V u hu (j,1)) - gap g (V v hv (j,1)) ∈ _ at h
      rw [abs_of_nonneg h.1]
      exact h.2.trans_eq (by change _ + u * t j - (_ + v * t j) = _; ring)
  rw [gap_sub_sum g _ _ _ _ hSplit]
  calc
    _ ≤ ∑ a, |gap g (V u hu a) - gap g (V v hv a)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ a : S × Fin 2, (u - v) * t a.1 := Finset.sum_le_sum fun a _ => hBlock a
    _ = _ := by rw [Fintype.sum_prod_type]; simp [T, ← Finset.mul_sum]; ring

end ParallelHelpers

set_option linter.unusedVariables false in
/-- The fixed-level bound of `eq:firsthit`. The parallel inputs
are `tying_excursion` and `minimal_fail_measurable`,
`productive_iff_all_time`, `product_transport`,
`move_at_active` and `move_at_inactive`, and
`quantile_chart`. -/
theorem first_hit_bound_of_deps
    (h_tying_excursion : ∀ {d J r : ℕ} {cH : Ioo (0 : ℝ) 1} {κ : PairConstants} {L : ℝ}
      {s : FixedScales d J r cH κ L} {o : Fin (2^J)} {w : Ωπ s.cell}
      {S : Finset (Fin s.K)} (hS : MinimalFail s o w S),
    ∃ i k : Fin s.K, IsLeast (↑S : Set (Fin s.K)) i ∧
      IsGreatest (↑S : Set (Fin s.K)) k ∧ i < k ∧
      ∃ g ∈ tyingFamily s o i k, ∃ u : Ioc (0 : ℝ) 1, FirstTie s o w S u g)
    (h_minimal_fail_measurable : ∀ {d J r : ℕ} {cH : Ioo (0 : ℝ) 1} {κ : PairConstants} {L : ℝ}
      (s : FixedScales d J r cH κ L)
    (S : Finset (Fin s.K)),
    MeasurableSet {z : Fin (2^J) × Ωπ s.cell | MinimalFail s z.1 z.2 S})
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
    (h_product_transport : ∀ {d n : ℕ} {b : Reward d n} {hn : 1 ≤ n} {π : Rep b hn}
      {f : ℝ → ℝ} {Jx : Type u_1} (hf : Normalized f) [Fintype Jx]
    (M : MoveFamily π Jx) (H : Set (W d n)) (_hH : MeasurableSet H),
    Nonempty (ProductTransport hf M H))
    (h_move_at_active : ∀ {d n : ℕ} {b : Reward d n} {hn : 1 ≤ n} {π : Rep b hn}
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
    (h_move_at_inactive : ∀ {d n : ℕ} {b : Reward d n} {hn : 1 ≤ n} {π : Rep b hn}
      {f : ℝ → ℝ} {Jx : Type u_1} (hf : Normalized f) [Fintype Jx]
    (M : MoveFamily π Jx) (w : {w : W d n // M.Window hf w})
    (u : ℝ) (hu : u ∈ Icc (0 : ℝ) 1) (x : Site d n)
    (_hx : ¬ ∃ j : Jx, ∃ i : Fin (M.block j).length,
      π.val.scoredSite ((M.block j).toBlock.index i) = x),
    M.at hf w u hu x = w.val x)
    (h_quantile_chart : ∀ {d n : ℕ} {b : Reward d n} {hn : 1 ≤ n} {π : Rep b hn} {f : ℝ → ℝ}
      (hf : Normalized f) (D : LocalBlock π),
    letI : Fact (LogConcaveDensity f) := ⟨hf.1.1⟩
    Nonempty (QuantileChart f D) ∧ Subsingleton (QuantileChart f D))
    {d J r : ℕ} {cH : Ioo (0 : ℝ) 1} {κ : PairConstants} {L : ℝ}
    {s : FixedScales d J r cH κ L} {o : Fin (2^J)} {S : Finset (Fin s.K)}
    (hS : RegularSubset s o S)
    (i k : Fin s.K) (hi : IsLeast (↑S : Set (Fin s.K)) i)
    (hk : IsGreatest (↑S : Set (Fin s.K)) k) (hik : i < k) :
    letI : Fact (LogConcaveDensity s.f) := ⟨s.normalized.1.1⟩
    mass (Pπ s.cell) {w | MinimalFail s o w S} ≤
      2 * Real.exp (s.params.eps*L*S.card) *
      (∑ j : S, s.time o j.val (Classical.choose (hS j.val j.property))) *
      ∑ g ∈ tyingFamily s o i k, ν s.normalized s.cell g := by
  let : Fact (LogConcaveDensity s.f) := ⟨s.normalized.1.1⟩
  let hm : ∀ j ∈ S, s.setup.InMiddle j o := fun j hj => (hS j hj).choose
  let M := scaleMove s o S hm false
  let t : S → ℝ := fun j => s.time o j.val (hm _ j.property)
  let T := 2 * ∑ j, t j
  let F := tyingFamily s o i k
  let H : Set (Ωπ s.cell) := {w | MinimalFail s o w S}
  let E := s.params.eps * L * S.card
  have hH : MeasurableSet H := (h_minimal_fail_measurable s S).preimage
    (measurable_const.prodMk measurable_id)
  have ht (j : S) : 0 < t j := scale_time_pos _ _
  have hT : 0 < T := by
    have : Nonempty S := ⟨⟨i, hi.1⟩⟩
    exact mul_pos (by norm_num) (Finset.sum_pos (fun j _ => ht j) Finset.univ_nonempty)
  -- The endpoint indices of the first tie are the endpoints at this fixed level.
  have hTie {w : Ωπ s.cell} (hw : w ∈ H) :
      ∃ g ∈ F, ∃ u : Ioc (0 : ℝ) 1, FirstTie s o w S u g := by
    obtain ⟨i', k', hi', hk', _, hg⟩ := h_tying_excursion hw
    rwa [hi'.unique hi, hk'.unique hk] at hg
  have hProd {w : Ωπ s.cell} (hw : w ∈ H) (j : S) :
      w ∈ Productive s.normalized s.cell (scalePair s.setup j.val o (hm _ j.property))
        s.params := by
    obtain ⟨_, _, hp⟩ := (Finset.mem_filter.mp (hw.1 j.property)).2
    exact hp
  -- At each mesh point pull back the near-tie event under one common product move.
  have hMesh (N : ℕ) (hN : 0 < N) :
      mass (Pπ s.cell) H ≤ (N : ℝ) * (Real.exp E * mass (Pπ s.cell) (nearTie s.cell F (T / N))) := by
    let v (l : Fin N) : ℝ := l.val / (N : ℝ)
    have hNp : (0 : ℝ) < N := by exact_mod_cast hN
    have hv (l : Fin N) : v l ∈ Icc (0 : ℝ) 1 :=
      ⟨by dsimp [v]; positivity, (div_le_one hNp).2 (by exact_mod_cast l.isLt.le)⟩
    let B := nearTie s.cell F (T / N)
    let M' := liftMove.{u_1} M
    let A (l : Fin N) : Set (Ωπ s.cell) := {w |
      ∃ z : (meshMove M' (v l)).source s.normalized univ,
        z.val = w.val ∧ w ∈ H ∧ (meshMove M' (v l)).output s.normalized z ∈ incl s.cell '' B}
    have hcover : H ⊆ ⋃ l, A l := by
      intro w hw
      obtain ⟨g, hg, u, hm', huw, hstrict, hzero⟩ := hTie hw
      have hu : u.val ∈ Icc (0 : ℝ) 1 := ⟨u.property.1.le, u.property.2⟩
      obtain ⟨l, hlt, hdist⟩ := firstHit_mesh hN u
      have hme : hm' = hm := Subsingleton.elim _ _
      subst hm'
      let z : (meshMove M' (v l)).source s.normalized univ :=
        ⟨w.val, trivial, meshWindow s.normalized M'
          ((liftWindow s.normalized M w.val).mpr huw) (hv l)⟩
      have hOut : (meshMove M' (v l)).output s.normalized z =
          M.at s.normalized ⟨w.val, huw⟩ (v l) (hv l) := by
        calc
          _ = M'.at s.normalized ⟨w.val, (liftWindow s.normalized M w.val).mpr huw⟩
              (v l) (hv l) := meshOutput h_move_at_active h_move_at_inactive h_quantile_chart
                s.normalized M' _ (hv l)
          _ = _ := funext (lift_at h_move_at_active h_move_at_inactive h_quantile_chart
            s.normalized M ⟨w.val, huw⟩ (v l) (hv l))
      have hz : (meshMove M' (v l)).output s.normalized z ∈ Strict s.f s.b s.cell.val :=
        hOut.symm ▸ hstrict (v l) (hv l) hlt
      have hgap := mesh_gap_bound h_move_at_active h_move_at_inactive h_quantile_chart hm hi hik hg ⟨w.val, huw⟩ u.val (v l) hu (hv l) hlt.le
      change gap g (M.at s.normalized ⟨w.val, huw⟩ u.val hu) = 0 at hzero
      change |gap g (M.at s.normalized ⟨w.val, huw⟩ u.val hu) -
        gap g (M.at s.normalized ⟨w.val, huw⟩ (v l) (hv l))| ≤ (u.val - v l) * T at hgap
      rw [hzero, zero_sub, abs_neg] at hgap
      have hsmall : gap g ((meshMove M' (v l)).output s.normalized z) ≤ T / N := by
        rw [show (meshMove M' (v l)).output s.normalized z = _ from hOut]
        exact (le_abs_self _).trans (hgap.trans ((mul_le_mul_of_nonneg_right hdist hT.le).trans_eq
          (by ring)))
      exact mem_iUnion.mpr ⟨l, z, rfl, hw, ⟨⟨_, hz⟩,
        ⟨g, hg, (excursion_rule _ _).1 hz.2 g, hsmall⟩, rfl⟩⟩
    have hbound (l : Fin N) : mass (Pπ s.cell) (A l) ≤ Real.exp E * mass (Pπ s.cell) B := by
      obtain ⟨τ⟩ := h_product_transport s.normalized (meshMove M' (v l)) univ MeasurableSet.univ
      exact firstHit_transfer s.normalized s.cell _ τ H B hH (firstHit_near_measurable _ _) E
        (fun z ⟨w, hw, he⟩ => by
          let Mv := meshMove M (v l)
          let zw : {w : W d (2^J) // (liftMove.{u_1} Mv).Window s.normalized w} :=
            ⟨z.val, z.property.2⟩
          change _ ≤ (liftMove.{u_1} Mv).ratio s.normalized zw
          rw [lift_ratio]
          exact mesh_ratio_bound h_productive_iff_all_time hm (v l) (hv l)
            ⟨z.val, trivial, (liftWindow s.normalized Mv z.val).mp zw.property⟩ w he (hProd hw))
    calc
      _ ≤ mass (Pπ s.cell) (⋃ l, A l) := measureReal_mono hcover
      _ ≤ ∑ l, mass (Pπ s.cell) (A l) := measureReal_iUnion_fintype_le A
      _ ≤ ∑ _ : Fin N, Real.exp E * mass (Pπ s.cell) B := Finset.sum_le_sum fun l _ => hbound l
      _ = _ := by simp [B]
  -- Take the near-tie union's right derivative along mesh widths tending to zero.
  let width (N : ℕ) : PosTime := ⟨T / (↑(N + 1) : ℝ), div_pos hT (by positivity)⟩
  have hwidth : Tendsto width atTop rightTime := by
    apply tendsto_comap_iff.mpr
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, Eventually.of_forall fun N => (width N).property⟩
    change Tendsto (fun n : ℕ => T / (↑(n + 1) : ℝ)) atTop (𝓝 0)
    exact (tendsto_const_div_atTop_nhds_zero_nat T).comp
      (tendsto_add_atTop_nat 1)
  have hlimit := ((near_tie_union s.normalized s.cell F).comp hwidth).const_mul (Real.exp E * T)
  have hEventually : ∀ᶠ N : ℕ in atTop,
      mass (Pπ s.cell) H ≤
        (Real.exp E * T) * ((mass (Pπ s.cell) (nearTie s.cell F (width N).val)) / (width N).val) := by
    apply Eventually.of_forall
    intro N
    have hb := hMesh (N + 1) (Nat.succ_pos N)
    push_cast at hb
    convert hb using 1
    simp only [width, Nat.cast_add, Nat.cast_one]
    have hN : (0 : ℝ) < (N : ℝ) + 1 := by positivity
    field_simp
  have hfinal := ge_of_tendsto hlimit hEventually
  change mass (Pπ s.cell) H ≤ 2 * Real.exp E * (∑ j, t j) * ∑ g ∈ F, ν s.normalized s.cell g
  have hMul : 2 * Real.exp E * (∑ j, t j) = Real.exp E * T := by unfold T; ring
  rw [hMul]
  exact hfinal

/-- For a fixed marked level and regular subset, `eq:firsthit` bounds the minimal-failure probability. -/
theorem first_hit_bound (hS : RegularSubset s o S)
    (i k : Fin s.K) (hi : IsLeast (↑S : Set (Fin s.K)) i)
    (hk : IsGreatest (↑S : Set (Fin s.K)) k) (hik : i < k) :
    letI : Fact (LogConcaveDensity s.f) := ⟨s.normalized.1.1⟩
    mass (Pπ s.cell) {w | MinimalFail s o w S} ≤
      2 * Real.exp (s.params.eps*L*S.card) *
      (∑ j : S, s.time o j.val (Classical.choose (hS j.val j.property))) *
      ∑ g ∈ tyingFamily s o i k, ν s.normalized s.cell g :=
  first_hit_bound_of_deps.{0} tying_excursion minimal_fail_measurable productive_iff_all_time
    product_transport move_at_active move_at_inactive quantile_chart hS i k hi hk hik

end Scales

end

end VarianceBound.Fluctuation
