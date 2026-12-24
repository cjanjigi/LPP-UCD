module

public import VarianceBound.Common.PlanDefs2
public import VarianceBound.Core.DyadicGeometry
import VarianceBound.Core.DyadicGeometryAux
import VarianceBound.Fluctuation.Model.Excursion
import VarianceBound.Fluctuation.Model.ExcursionAux

@[expose] public section

open Set
open scoped BigOperators Classical Topology

namespace VarianceBound.Fluctuation

noncomputable section

namespace TyingExcursion

/-- In the first-tie step of `eq:ends`, continuous gaps positive at zero attain
a first zero whenever some gap becomes nonpositive on the common time interval. -/
theorem first_zero {G : Type*} [Finite G]
    (F : G → Icc (0 : ℝ) 1 → ℝ) (hF : ∀ g, Continuous (F g))
    (h₀ : ∀ g, 0 < F g ⟨0, by simp⟩)
    (hfail : ∃ v g, F g v ≤ 0) :
    ∃ (u : Ioc (0 : ℝ) 1) (g : G),
      (∀ v : Icc (0 : ℝ) 1, v.val < u.val → ∀ k, 0 < F k v) ∧
      F g ⟨u.val, u.property.1.le, u.property.2⟩ = 0 := by
  let bad := {v : Icc (0 : ℝ) 1 | ∃ g, F g v ≤ 0}
  have hclosed : IsClosed bad := by
    have heq : bad = ⋃ g, {v | F g v ≤ 0} := by ext v; simp [bad]
    rw [heq]
    exact isClosed_iUnion_of_finite fun g => isClosed_le (hF g) continuous_const
  obtain ⟨u, hu, hmin⟩ := hclosed.isCompact.exists_isMinOn hfail
    (continuous_subtypeVal.continuousOn (s := bad))
  have hu₀ : 0 < u.val := by
    obtain ⟨g, hg⟩ := hu
    by_contra! h
    have he : u = ⟨0, by simp⟩ := Subtype.ext (le_antisymm h u.property.1)
    exact (h₀ g).not_ge (he ▸ hg)
  have hearly (v : Icc (0 : ℝ) 1) (hv : v.val < u.val) (g : G) : 0 < F g v :=
    lt_of_not_ge fun h => hv.not_ge (hmin (show v ∈ bad from ⟨g, h⟩))
  obtain ⟨g, hg⟩ := hu
  refine ⟨⟨u.val, hu₀, u.property.2⟩, g, hearly, le_antisymm hg ?_⟩
  -- A negative value at the minimum would give an earlier zero by continuity.
  by_contra! hneg
  let H := F g ∘ (projIcc 0 1 zero_le_one)
  have hH : Continuous H := (hF g).comp continuous_projIcc
  have H₀ : H 0 = F g ⟨0, by simp⟩ := by simp [H]
  have Hu : H u.val = F g u := by simp [H, projIcc_of_mem zero_le_one u.property]
  obtain ⟨v, hv, hv₀⟩ := intermediate_value_Icc' hu₀.le hH.continuousOn
    (show 0 ∈ Icc (H u.val) (H 0) from ⟨Hu ▸ hneg.le, H₀ ▸ (h₀ g).le⟩)
  have hv' : v ∈ Icc (0 : ℝ) 1 := ⟨hv.1, hv.2.trans u.property.2⟩
  have hzero : F g ⟨v, hv'⟩ = 0 := by simpa only [H, Function.comp_apply, projIcc_of_mem zero_le_one hv'] using hv₀
  have hlt : v < u.val := lt_of_le_of_ne hv.2 fun h => hneg.ne (by simpa only [h] using hzero)
  exact (hearly ⟨v, hv'⟩ hlt g).ne' hzero

/-- The compact-time test in the proof of `lem:minimal` detects isolated
ties by requiring a uniform positive margin at the rational times. -/
theorem all_time_pos_iff (F : Icc (0 : ℝ) 1 → ℝ) (hF : Continuous F) :
    (∀ v, 0 < F v) ↔
      ∃ a : {a : ℚ // 0 < a}, ∀ q : Icc (0 : ℚ) 1,
        (a.val : ℝ) ≤ F ⟨q.val, by exact ⟨by exact_mod_cast q.property.1, by exact_mod_cast q.property.2⟩⟩ := by
  constructor
  · intro h
    obtain ⟨v, -, hv⟩ := (isCompact_univ : IsCompact (univ : Set (Icc (0 : ℝ) 1))).exists_isMinOn
      ⟨⟨0, by simp⟩, mem_univ _⟩ hF.continuousOn
    obtain ⟨a, ha, hav⟩ := exists_rat_btwn (h v)
    exact ⟨⟨a, by exact_mod_cast ha⟩, fun q => hav.le.trans (hv (mem_univ _))⟩
  · rintro ⟨a, ha⟩ v
    let H := F ∘ (projIcc 0 1 zero_le_one)
    have hclosed : IsClosed {x : ℝ | (a.val : ℝ) ≤ H x} :=
      isClosed_le continuous_const (hF.comp continuous_projIcc)
    have hsub : ((↑) : ℚ → ℝ) '' Icc (0 : ℚ) 1 ⊆ {x : ℝ | (a.val : ℝ) ≤ H x} := by
      rintro _ ⟨q, hq, rfl⟩
      have hq' : (q : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨by exact_mod_cast hq.1, by exact_mod_cast hq.2⟩
      simpa only [mem_ofPred_eq, H, Function.comp_apply, projIcc_of_mem zero_le_one hq'] using ha ⟨q, hq⟩
    have hv : v.val ∈ closure (((↑) : ℚ → ℝ) '' Icc (0 : ℚ) 1) := by
      have heq : ((↑) : ℚ → ℝ) '' Icc (0 : ℚ) 1 = Icc (0 : ℝ) 1 ∩ range Rat.cast := by
        ext x
        simp only [mem_image, mem_inter_iff, mem_range]
        constructor
        · rintro ⟨q, hq, rfl⟩
          exact ⟨⟨by exact_mod_cast hq.1, by exact_mod_cast hq.2⟩, q, rfl⟩
        · rintro ⟨hx, q, rfl⟩
          exact ⟨q, ⟨by exact_mod_cast hx.1, by exact_mod_cast hx.2⟩, rfl⟩
      rw [heq, closure_ordConnected_inter_rat (ordConnected_Icc)
        ⟨0, by simp, 1, by simp, zero_ne_one⟩, isClosed_Icc.closure_eq]
      exact v.property
    have hle := closure_minimal hsub hclosed hv
    change (a.val : ℝ) ≤ H v.val at hle
    rw [show H v.val = F v by simp [H, projIcc_of_mem zero_le_one v.property]] at hle
    exact (show (0 : ℝ) < a.val by exact_mod_cast a.property).trans_le hle

section Geometry

open DyadicGeometry

variable {d J r : ℕ} {cH : Ioo (0 : ℝ) 1} {κ : PairConstants} {L : ℝ}
  {s : FixedScales d J r cH κ L} {o : Fin (2^J)}

private theorem pair_bounds (j : Fin s.K) (hj : s.setup.InMiddle j o) :
    let G := scalePair s.setup j o hj
    o.val + 2 * s.setup.m j ≤ G.D.lo ∧
      G.D.hi ≤ o.val + 4 * s.setup.m j ∧
      (o.val : ℤ) - 4 * s.setup.m j ≤ G.E.lo ∧ G.E.hi ≤ G.D.hi := by
  let G := scalePair s.setup j o hj
  have hG : G.input = scale_pair_input s.setup j o hj :=
    (Classical.choose_spec (pair_geometry (scale_pair_input s.setup j o hj))).1
  have hGo : G.o = o := congrArg PairInput.o hG
  have hGm : G.m = s.setup.m j := (congrArg PairInput.m hG).trans
    (by change 2 ^ (r * (j.val + 1)) = (2 ^ r) ^ (j.val + 1); rw [pow_mul])
  have hpos : 0 < s.setup.m j := by unfold ScaleSetup.m; positivity
  obtain ⟨hl, hr⟩ := grid_bounds o.val (s.setup.m j) hpos
  have hl' : (((o.val / s.setup.m j) * s.setup.m j : ℕ) : ℤ) ≤ o.val := by exact_mod_cast hl
  have hr' : (o.val : ℤ) < (((o.val / s.setup.m j) * s.setup.m j : ℕ) : ℤ) + s.setup.m j := by
    exact_mod_cast hr
  have hD := G.D_lo
  have hE := G.E_lo
  have hd := G.D_length
  have he := G.E_length
  change G.D.hi - G.D.lo = G.m at hd
  change G.E.hi - G.E.lo = G.m at he
  change (G.D.lo : ℤ) = ((G.o.val / G.m : ℕ) + 3 : ℤ) * G.m at hD
  change (G.E.lo : ℤ) = ((G.o.val / G.m : ℕ) - 3 : ℤ) * G.m at hE
  rw [hGo, hGm, add_mul] at hD
  rw [hGo, hGm, sub_mul] at hE
  rw [hGm] at hd he
  have hd' := G.D.nonempty
  have he' := G.E.nonempty
  push_cast at hl' hr'
  change o.val + 2 * s.setup.m j ≤ G.D.lo ∧ G.D.hi ≤ o.val + 4 * s.setup.m j ∧
    (o.val : ℤ) - 4 * s.setup.m j ≤ G.E.lo ∧ G.E.hi ≤ G.D.hi
  omega

/-- The scale separation used in `eq:ends` is the inequality proved locally as
`hsep` in `scale_geometry` (VarianceBound/Core/DyadicGeometry.lean:479–485). -/
private theorem scale_separation {i k : Fin s.K} (hik : i < k) :
    5 * s.setup.m i < s.setup.m k := by
  have hR : 8 ≤ (2 : ℕ) ^ r := Nat.le_trans (by decide : 8 ≤ (2 : ℕ)^10)
    (Nat.pow_le_pow_right Nat.zero_lt_two s.setup.ten_le)
  have hpos : 0 < s.setup.m i := by unfold ScaleSetup.m; positivity
  have hnext : s.setup.m i * 2 ^ r ≤ s.setup.m k := by
    simp only [ScaleSetup.m, ← pow_succ]
    exact Nat.pow_le_pow_right (by positivity) (Nat.succ_le_succ hik)
  have hmul := Nat.mul_le_mul_left (s.setup.m i) hR
  omega

/-- For `eq:ends`, the tying interval meets the right block at both extreme
scales and cannot contain the two smallest-scale blocks together. -/
theorem mem_tyingFamily {i k : Fin s.K} (hik : i < k)
    (hi : s.setup.InMiddle i o) (hk : s.setup.InMiddle k o) (g : Exc s.cell.val)
    (hDi : ((I g) ∩ (scalePair s.setup i o hi).D.toBlock.levels).Nonempty)
    (hDk : ((I g) ∩ (scalePair s.setup k o hk).D.toBlock.levels).Nonempty)
    (hcover : ¬ (scalePair s.setup i o hi).D.toBlock.levels ∪
      (scalePair s.setup i o hi).E.toBlock.levels ⊆ I g) :
    g ∈ tyingFamily s o i k := by
  obtain ⟨B, hB⟩ := g.property
  have hI : I g = B.levels := by ext v; simp [I, hB]
  let a : Fin (2^J) := ⟨B.lo, B.nonempty.trans_le B.upper⟩
  let b : Fin (2^J) := ⟨B.hi - 1, by have := B.upper; have := B.nonempty; omega⟩
  have ha : IsLeast (↑(I g) : Set (Fin (2^J))) a := by
    rw [hI]
    exact ⟨mem_levels.mpr ⟨le_rfl, B.nonempty⟩, fun _ hv => (mem_levels.mp hv).1⟩
  have hb : IsGreatest (↑(I g) : Set (Fin (2^J))) b := by
    rw [hI]
    refine ⟨mem_levels.mpr ?_, fun v hv => ?_⟩
    · change B.lo ≤ B.hi - 1 ∧ B.hi - 1 < B.hi
      have := B.nonempty
      omega
    · exact Nat.le_pred_of_lt (mem_levels.mp hv).2
  obtain ⟨x, hx⟩ := hDi
  obtain ⟨y, hy⟩ := hDk
  have hxI := mem_levels.mp (hI ▸ (Finset.mem_inter.mp hx).1)
  have hyI := mem_levels.mp (hI ▸ (Finset.mem_inter.mp hy).1)
  have hxD := mem_levels.mp (Finset.mem_inter.mp hx).2
  have hyD := mem_levels.mp (Finset.mem_inter.mp hy).2
  obtain ⟨hiDr, hiDh, hiEl, hiEh⟩ := pair_bounds i hi
  have hkDr := (pair_bounds k hk).1
  have hsep := scale_separation (s := s) hik
  -- The larger right block puts the right end past both smaller blocks.
  have hright : (scalePair s.setup i o hi).D.hi ≤ B.hi := by omega
  have hEla : (scalePair s.setup i o hi).E.lo < B.lo := by
    by_contra! h
    apply hcover
    rw [hI]
    refine Finset.union_subset (levels_subset ?_ hright) (levels_subset h (hiEh.trans hright))
    have hE := (scalePair s.setup i o hi).E_lo
    have hD := (scalePair s.setup i o hi).D_lo
    rw [sub_mul] at hE
    rw [add_mul] at hD
    have hn : (0 : ℤ) ≤ (scalePair s.setup i o hi).m := by positivity
    omega
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, a, b, ha, hb, ?_, ?_⟩
  · change |(B.lo : ℤ) - o.val| ≤ 5 * s.setup.m i
    rw [abs_le]
    omega
  · change o.val + 2 * s.setup.m k ≤ B.hi - 1
    omega

end Geometry

section Moves

universe u
variable {d n : ℕ} {b : Reward d n} {hn : 1 ≤ n} {π : Rep b hn}
  {f : ℝ → ℝ} {A : Type}

/-- The same disjoint blocks of `eq:jac` with an index type in the
universe of the parallel transport interface. -/
def liftMove (M : MoveFamily π A) : MoveFamily π (ULift.{u} A) where
  block a := M.block a.down
  shift a := M.shift a.down
  disjoint_buffers := fun _ _ h => M.disjoint_buffers (fun he => h (ULift.ext he))

/-- The window for the relabelled move in `eq:jac` agrees with the original window. -/
theorem liftMove_window (hf : Normalized f) (M : MoveFamily π A) (w : W d n) :
    (liftMove.{u} M).Window hf w ↔ M.Window hf w := by
  constructor
  · exact fun h => ⟨fun j => h.1 ⟨j⟩, fun v hv j => h.2 v hv ⟨j⟩⟩
  · exact fun h => ⟨fun j => h.1 j.down, fun v hv j => h.2 v hv j.down⟩

/-- An active level of `sec:many` lies in the padded buffer. -/
theorem index_mem_buffer (D : LocalBlock π) (i : Fin D.length) :
    D.toBlock.index i ∈ D.buffer.levels := by
  apply DyadicGeometry.levels_subset (U := D.toBlock)
  · change D.lo - (D.hi - D.lo) ≤ D.lo
    exact Nat.sub_le _ _
  · change D.hi ≤ D.hi + (D.hi - D.lo)
    exact Nat.le_add_right _ _
  · exact (D.levels.orderIsoOfFin rfl i).property

/-- Different moved buffers in `sec:many` cannot contain the same active site. -/
theorem active_index_eq (M : MoveFamily π A) {j k : A}
    {i : Fin (M.block j).length} {l : Fin (M.block k).length}
    (h : π.val.scoredSite ((M.block j).toBlock.index i) =
        π.val.scoredSite ((M.block k).toBlock.index l)) :
    j = k := by
  have hlevel : (M.block j).toBlock.index i = (M.block k).toBlock.index l :=
    Fin.ext (by rw [← scoredSite_level π.val, h, scoredSite_level])
  by_contra hne
  exact Finset.disjoint_left.mp (M.disjoint_buffers hne)
    (index_mem_buffer _ i) (hlevel.symm ▸ index_mem_buffer _ l)

/-- Relabelling the index leaves every coordinate of the update `eq:jac` unchanged. -/
theorem liftMove_at (hf : Normalized f) [Fintype A] (M : MoveFamily π A)
    (w : {w : W d n // M.Window hf w}) (u₀ : ℝ) (hu : u₀ ∈ Icc (0 : ℝ) 1) :
    (liftMove.{u} M).at hf ⟨w.val, (liftMove_window hf M _).2 w.property⟩ u₀ hu =
      M.at hf w u₀ hu := by
  funext x
  by_cases hx : ∃ j, ∃ i : Fin (M.block j).length,
      π.val.scoredSite ((M.block j).toBlock.index i) = x
  · have hxl : ∃ j, ∃ i : Fin ((liftMove.{u} M).block j).length,
        π.val.scoredSite (((liftMove.{u} M).block j).toBlock.index i) = x := by
      obtain ⟨j, i, hi⟩ := hx
      exact ⟨ULift.up j, i, hi⟩
    let a := Classical.choose hxl
    let j := Classical.choose hx
    let i := (Classical.choose (Classical.choose_spec hxl))
    let k := (Classical.choose (Classical.choose_spec hx))
    have hi : π.val.scoredSite ((M.block a.down).toBlock.index i) = x :=
      Classical.choose_spec (Classical.choose_spec hxl)
    have hk : π.val.scoredSite ((M.block j).toBlock.index k) = x :=
      Classical.choose_spec (Classical.choose_spec hx)
    have hinj : Function.Injective (fun p : Σ j : A, Fin (M.block j).length =>
          π.val.scoredSite ((M.block p.1).toBlock.index p.2)) := by
      rintro ⟨a, i⟩ ⟨j, k⟩ h
      have ha : a = j := active_index_eq M h
      subst j
      have he : i = k := ((M.block a).levels.orderIsoOfFin rfl).injective
        (Subtype.ext (Fin.ext (by
          change π.val.scoredSite ((M.block a).toBlock.index i) =
            π.val.scoredSite ((M.block a).toBlock.index k) at h
          exact (scoredSite_level π.val _).symm.trans
            ((congrArg (fun x : Site d n => level x.val) h).trans (scoredSite_level π.val _)))))
      subst k
      rfl
    let value (p : Σ j : A, Fin (M.block j).length) : ℝ :=
      letI : Fact (LogConcaveDensity f) := ⟨hf.1.1⟩
      let D := M.block p.1
      let e := exterior D w.val
      if hQ : Nonempty (QuantileChart f D) then
        let τ := Classical.choice hQ
        let q := (τ.fiber e ⟨localWeights D w.val, w.property.1 p.1⟩).2
        τ.weights e ⟨blockSum D w.val + u₀ * M.shift p.1, w.property.2 u₀ hu p.1⟩ q p.2
      else w.val x
    simp only [MoveFamily.at, dite_eq_left hxl, dite_eq_left hx]
    exact congrArg value (hinj (a₁ := ⟨a.down, i⟩) (a₂ := ⟨j, k⟩) (hi.trans hk.symm))
  · have hxl : ¬ ∃ j, ∃ i : Fin ((liftMove.{u} M).block j).length,
        π.val.scoredSite (((liftMove.{u} M).block j).toBlock.index i) = x := by
      rintro ⟨j, i, hi⟩
      exact hx ⟨j.down, i, hi⟩
    simp only [MoveFamily.at, dite_eq_right hxl, dite_eq_right hx]

/-- At the starting sum in `eq:jac`, the inverse quantile chart recovers the
original local weights from their sum and quantiles. -/
theorem weights_at_start [Fact (LogConcaveDensity f)] {D : LocalBlock π}
    (τ : QuantileChart f D) (w : W d n) (hw : localWeights D w ∈ Feasible f D (exterior D w))
    (hs : 0 < k f D (exterior D w) (blockSum D w)) :
    τ.weights (exterior D w) ⟨blockSum D w, hs⟩
        (τ.fiber _ ⟨localWeights D w, hw⟩).2 = localWeights D w := by
  let a : Feasible f D (exterior D w) := ⟨localWeights D w, hw⟩
  have he := congrArg Prod.fst (τ.fiber_eq (exterior D w) a)
  have hs' : (τ.fiber _ a).1 = ⟨blockSum D w, hs⟩ :=
    Subtype.ext (he.trans (τ.sum_eq ⟨(_, a.val), a.property⟩))
  change (((τ.fiber _).symm (⟨blockSum D w, hs⟩, (τ.fiber _ a).2)).val) = a.val
  rw [← hs', Prod.eta, (τ.fiber _).symm_apply_apply]

end Moves

section Contributions

variable {d n : ℕ} {b : Reward d n} {hn : 1 ≤ n} {π : Rep b hn}

/-- A level in a block has an active index, as used in the sums in `eq:ends`. -/
theorem exists_block_index (D : LocalBlock π) {v : Fin n} (hv : v ∈ D.levels) :
    ∃ i : Fin D.length, D.toBlock.index i = v := by
  obtain ⟨i, hi⟩ := (D.levels.orderIsoOfFin rfl).surjective ⟨v, hv⟩
  exact ⟨i, congrArg Subtype.val hi⟩

/-- The competitor in `sec:condition` avoids all active sites on its differing interval. -/
theorem competitor_avoids_active (g : Exc π) {v : Fin n} (hv : v ∈ I g)
    (D : LocalBlock π) (i : Fin D.length) :
    π.val.scoredSite (D.toBlock.index i) ≠ g.val.val.scoredSite v := by
  intro he
  have hh : D.toBlock.index i = v := Fin.ext
    (by rw [← scoredSite_level π.val, he, scoredSite_level])
  exact (mem_excursion_levels g v).mp hv (hh ▸ he)

/-- Excursion gaps are continuous by the affine formula of `sec:condition`. -/
theorem gap_continuous (g : Exc π) : Continuous (gap g) := by
  have heq : gap g = fun w => gap g 0 + ∑ x, GapCoeff g x * w x := funext (excursion_affine g).1
  rw [heq]
  exact continuous_const.add (continuous_finsetSum _ fun x _ => continuous_const.mul (continuous_apply x))

/-- The contribution of a moved block to the tying gap in `eq:ends`. -/
def blockChange (g : Exc π) (D : LocalBlock π) (w z : W d n) : ℝ :=
  ∑ v ∈ (I g).filter (· ∈ D.levels), (z (π.val.scoredSite v) - w (π.val.scoredSite v))

/-- The changed gap in `eq:ends` is a sum on the original path when the
competing sites are unchanged. -/
theorem gap_difference (g : Exc π) (w z : W d n)
    (hcomp : ∀ v ∈ I g, z (g.val.val.scoredSite v) = w (g.val.val.scoredSite v)) :
    gap g z - gap g w = ∑ v ∈ I g, (z (π.val.scoredSite v) - w (π.val.scoredSite v)) := by
  rw [excursion_gap_sum g z, excursion_gap_sum g w, add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun v hv => by rw [hcomp v hv, sub_sub_sub_cancel_right]

/-- The two contributions of the deleted pair in `eq:ends` account for the
gap difference. The two fields agree away from that pair and on the competitor. -/
theorem gap_remove_pair (g : Exc π) (D E : LocalBlock π) (w z y : W d n)
    (hDE : Disjoint D.levels E.levels)
    (hcomp : ∀ v ∈ I g, z (g.val.val.scoredSite v) = y (g.val.val.scoredSite v))
    (houtside : ∀ v, v ∉ D.levels → v ∉ E.levels → z (π.val.scoredSite v) = y (π.val.scoredSite v))
    (hinside : ∀ v, v ∈ D.levels ∨ v ∈ E.levels → y (π.val.scoredSite v) = w (π.val.scoredSite v)) :
    gap g z - gap g y = blockChange g D w z + blockChange g E w z := by
  rw [gap_difference g y z hcomp, blockChange, blockChange, Finset.sum_filter,
    Finset.sum_filter, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun v _ => ?_
  by_cases hD : v ∈ D.levels
  · have hE : v ∉ E.levels := fun he => Finset.disjoint_left.mp hDE hD he
    simp [hD, hE, hinside v (Or.inl hD)]
  · by_cases hE : v ∈ E.levels
    · simp [hD, hE, hinside v (Or.inr hE)]
    · simp [hD, hE, houtside v hD hE]

/-- A block missed by the tying excursion contributes zero in `eq:ends`. -/
theorem blockChange_of_missed (g : Exc π) (D : LocalBlock π) (w z : W d n)
    (h : ¬ ((I g) ∩ D.levels).Nonempty) : blockChange g D w z = 0 := by
  unfold blockChange
  apply Finset.sum_eq_zero
  intro v hv
  exact (h ⟨v, Finset.mem_inter.mpr (Finset.mem_filter.mp hv)⟩).elim

/-- A block fully contained in the tying excursion contributes its full sum
shift in `eq:ends`. -/
theorem blockChange_of_subset (g : Exc π) (D : LocalBlock π) (w z : W d n)
    (h : D.levels ⊆ I g) : blockChange g D w z = blockSum D z - blockSum D w := by
  have hs : (I g).filter (· ∈ D.levels) = D.levels := by
    ext v
    exact Finset.mem_filter.trans ⟨And.right, fun hv => ⟨h hv, hv⟩⟩
  rw [blockChange, hs, Finset.sum_sub_distrib]
  have hsum (y : W d n) : ∑ v ∈ D.levels, y (π.val.scoredSite v) = blockSum D y := by
    rw [← Finset.sum_attach]
    exact ((D.levels.orderIsoOfFin rfl).toEquiv.sum_comp
      (fun v => y (π.val.scoredSite v.val))).symm
  rw [hsum, hsum]

/-- Reassembling the original active weights with their exterior in `sec:lift`
recovers the original field. -/
theorem reassemble_original (D : LocalBlock π) (w : W d n) :
    assemble (exterior D w) (localWeights D w) = w := by
  funext x
  by_cases hx : ∃ i : Fin D.length, π.val.scoredSite (D.toBlock.index i) = x
  · simp only [assemble, dite_eq_left hx, localWeights, Classical.choose_spec hx]
  · simp only [assemble, dite_eq_right hx, exterior]

/-- Replacing one active block in the original exterior gives its contribution
to the gap, the comparison used with `lift-exterior` in `eq:ends`. -/
theorem blockChange_eq_assembled (g : Exc π) (D : LocalBlock π)
    (w z : W d n) :
    blockChange g D w z = gap g (assemble (exterior D w) (localWeights D z)) - gap g w := by
  let y := assemble (exterior D w) (localWeights D z)
  have hcomp (v : Fin n) (hv : v ∈ I g) : y (g.val.val.scoredSite v) = w (g.val.val.scoredSite v) := by
    have hn : ¬ ∃ i, π.val.scoredSite (D.toBlock.index i) = g.val.val.scoredSite v :=
      fun ⟨i, hi⟩ => competitor_avoids_active g hv D i hi
    simp only [y, assemble, dite_eq_right hn, exterior]
  rw [gap_difference g w y hcomp, blockChange, Finset.sum_filter]
  refine Finset.sum_congr rfl fun v _ => ?_
  by_cases hv : v ∈ D.levels
  · obtain ⟨i, hi⟩ := exists_block_index D hv
    have ha : ∃ i, π.val.scoredSite (D.toBlock.index i) = π.val.scoredSite v :=
      ⟨i, congrArg π.val.scoredSite hi⟩
    simp only [ite_eq_left hv, y, assemble, dite_eq_left ha, localWeights, Classical.choose_spec ha]
  · have ha : ¬ ∃ i, π.val.scoredSite (D.toBlock.index i) = π.val.scoredSite v := by
      rintro ⟨i, hi⟩
      have he : D.toBlock.index i = v := Fin.ext (by rw [← scoredSite_level π.val, hi, scoredSite_level])
      exact hv (he ▸ (D.levels.orderIsoOfFin rfl i).property)
    simp only [ite_eq_right hv, y, assemble, dite_eq_right ha, exterior, sub_self]

end Contributions

end TyingExcursion
end

end VarianceBound.Fluctuation
