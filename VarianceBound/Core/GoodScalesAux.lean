module


import VarianceBound.Comparison.Overlap
public import VarianceBound.Core.Apriori
public import VarianceBound.Core.DyadicGeometry
import VarianceBound.Core.DyadicGeometryAux

@[expose] public section

open MeasureTheory Set
open scoped BigOperators Classical ENNReal

namespace VarianceBound.Fluctuation.GoodScales

open DyadicGeometry

noncomputable section

variable {d J r : ℕ} {cH : Ioo (0 : ℝ) 1} {κ : PairConstants} {L C₀ : ℝ}

private theorem scale_exponent (ss : ScaleSetup J r) (j : Scale ss) :
    10 ≤ r * (j.val + 1) ∧ 6 + r * (j.val + 1) ≤ J := by
  have hr : 0 < r := by have := ss.ten_le; omega
  have hj : j.val + 1 ≤ (J - 6) / r := j.isLt
  have hupper := (Nat.le_div_iff_mul_le hr).mp hj
  have hlower := Nat.mul_le_mul_left r (show 1 ≤ j.val + 1 by omega)
  rw [Nat.mul_one] at hlower
  rw [Nat.mul_comm _ r] at hupper
  have := ss.ten_le
  have := ss.six_le
  omega

/-- The marked child width in `lem:scales` is a power of two with exponent three below the scale. -/
theorem child_width_eq (ss : ScaleSetup J r) (j : Scale ss) :
    ss.m j / 8 = 2 ^ (r * (j.val + 1) - 3) := by
  have h := (scale_exponent ss j).1
  have hexp : r * (j.val + 1) = (r * (j.val + 1) - 3) + 3 := by omega
  rw [ScaleSetup.m, ← pow_mul]
  conv_lhs => rw [hexp, pow_add]
  exact Nat.mul_div_cancel _ (by decide)

private theorem parent_width_eq (ss : ScaleSetup J r) (j : Scale ss) :
    64 * ss.m j = 512 * (ss.m j / 8) := by
  rw [child_width_eq, ScaleSetup.m, ← pow_mul, ← show (2 : ℕ)^6 = 64 by decide,
    ← show (2 : ℕ)^9 = 512 by decide, ← pow_add, ← pow_add]
  congr 1
  have := (scale_exponent ss j).1
  omega

private theorem parent_width_dvd (ss : ScaleSetup J r) (j : Scale ss) :
    64 * ss.m j ∣ 2 ^ J := by
  rw [ScaleSetup.m, ← pow_mul, ← show (2 : ℕ)^6 = 64 by decide, ← pow_add]
  exact Nat.pow_dvd_pow 2 (scale_exponent ss j).2

private theorem child_width_pos (ss : ScaleSetup J r) (j : Scale ss) :
    0 < ss.m j / 8 := by rw [child_width_eq]; positivity

private theorem child_width_dvd (ss : ScaleSetup J r) (j : Scale ss) :
    ss.m j / 8 ∣ 2 ^ J := by
  have h := parent_width_dvd ss j
  rw [parent_width_eq] at h
  exact (dvd_mul_left _ _).trans h

private def childBlock (ss : ScaleSetup J r) (j : Scale ss) (o : Fin (2^J)) :
    Block (2^J) := by
  let k := ss.m j / 8
  have hk : 0 < k := child_width_pos ss j
  have heq : 2^J / k * k = 2^J := Nat.div_mul_cancel (child_width_dvd ss j)
  have hq : o.val / k < 2^J / k :=
    (Nat.div_lt_iff_lt_mul hk).2 (by simpa only [heq] using o.isLt)
  refine ⟨o.val / k * k, o.val / k * k + k, Nat.lt_add_of_pos_right hk, ?_⟩
  rw [← Nat.succ_mul]
  exact (Nat.mul_le_mul_right k (Nat.succ_le_of_lt hq)).trans heq.le

private theorem childBlock_levels (ss : ScaleSetup J r) (j : Scale ss) (o : Fin (2^J)) :
    (childBlock ss j o).levels = ss.child j o := by
  ext v
  simp only [mem_levels, childBlock, ScaleSetup.child, Finset.mem_filter, Finset.mem_univ,
    true_and]
  exact (div_eq_iff_bounds (child_width_pos ss j)).symm

private theorem childBlock_mem (ss : ScaleSetup J r) (j : Scale ss) (o : Fin (2^J)) :
    childBlock ss j o ∈ ChildrenAt (parentBlock ss j o) (ss.m j) := by
  have hwidth := parent_width_eq ss j
  simp only [ChildrenAt, Finset.mem_filter, Finset.mem_univ, true_and, childBlock_levels,
    parentBlock_levels]
  refine ⟨by simp [childBlock], by simp [childBlock], ?_⟩
  intro v hv
  simp only [ScaleSetup.child, ScaleSetup.parent, Finset.mem_filter, Finset.mem_univ,
    true_and] at hv ⊢
  rw [hwidth, Nat.mul_comm 512, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul, hv]

private theorem childBlock_eq_of_mem (ss : ScaleSetup J r) (j : Scale ss)
    {U : Block (2^J)} {v : Fin (2^J)} (hlen : U.hi - U.lo = ss.m j / 8)
    (halign : U.lo % (ss.m j / 8) = 0) (hv : v ∈ U.levels) :
    childBlock ss j v = U := by
  let k := ss.m j / 8
  have hlo : U.lo / k * k = U.lo := Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero halign)
  have hhi : U.hi = U.lo + k := by have := U.nonempty; omega
  have hq : v.val / k = U.lo / k := by
    apply (div_eq_iff_bounds (child_width_pos ss j)).2
    rw [hlo, ← hhi]
    exact mem_levels.mp hv
  cases U
  simpa [childBlock, hq, hlo, k] using hhi.symm

private def parentCount (ss : ScaleSetup J r) (j : Scale ss) : ℕ :=
  2^J / (64 * ss.m j)

private theorem grid_length (ss : ScaleSetup J r) (j : Scale ss) :
    parentCount ss j * (512 * (ss.m j / 8)) = 2 ^ J := by
  rw [← parent_width_eq]
  exact Nat.div_mul_cancel (parent_width_dvd ss j)

-- The three indices are the parent, its child, and the offset within that child.
private def levelGrid (ss : ScaleSetup J r) (j : Scale ss) :
    Fin (parentCount ss j) × (Fin 512 × Fin (ss.m j / 8)) ≃ Fin (2^J) :=
  (Equiv.prodCongr (Equiv.refl _) finProdFinEquiv).trans
    (finProdFinEquiv.trans (finCongr (grid_length ss j)))

private theorem levelGrid_parent (ss : ScaleSetup J r) (j : Scale ss)
    (q : Fin (parentCount ss j)) (i : Fin 512) (v : Fin (ss.m j / 8)) :
    (levelGrid ss j (q, i, v)).val / (64 * ss.m j) = q.val := by
  let u := finProdFinEquiv (m := 512) (n := ss.m j / 8) (i, v)
  have hp : 0 < 512 * (ss.m j / 8) := Nat.mul_pos (by decide) (child_width_pos ss j)
  change (u.val + (512 * (ss.m j / 8)) * q.val) / (64 * ss.m j) = _
  rw [parent_width_eq, Nat.add_mul_div_left _ _ hp, Nat.div_eq_of_lt u.isLt, zero_add]

private theorem levelGrid_child (ss : ScaleSetup J r) (j : Scale ss)
    (q : Fin (parentCount ss j)) (i : Fin 512) (v : Fin (ss.m j / 8)) :
    (levelGrid ss j (q, i, v)).val / (ss.m j / 8) = i.val + 512 * q.val := by
  let k := ss.m j / 8
  change (v.val + k * i.val + 512 * k * q.val) / k = _
  rw [show v.val + k * i.val + 512 * k * q.val =
    v.val + k * (i.val + 512 * q.val) by ring]
  rw [Nat.add_mul_div_left _ _ (child_width_pos ss j), Nat.div_eq_of_lt v.isLt, zero_add]

private theorem levelGrid_middle (ss : ScaleSetup J r) (j : Scale ss)
    (q : Fin (parentCount ss j)) (i : Fin 512) (v : Fin (ss.m j / 8)) :
    ss.InMiddle j (levelGrid ss j (q, i, v)) ↔ 128 ≤ i.val ∧ i.val < 384 := by
  let k := ss.m j / 8
  let u := finProdFinEquiv (m := 512) (n := k) (i, v)
  have hu := u.isLt
  change 16 * ss.m j ≤ (u.val + 512*k*q.val) % (64*ss.m j) ∧
    (u.val + 512*k*q.val) % (64*ss.m j) < 48 * ss.m j ↔ _
  rw [parent_width_eq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hu]
  have hm := parent_width_eq ss j
  have hq : u.val / k = i.val := by
    change (v.val + k * i.val) / k = _
    rw [Nat.add_mul_div_left _ _ (child_width_pos ss j), Nat.div_eq_of_lt v.isLt, zero_add]
  have hlo : 16 * ss.m j = 128 * k := by omega
  have hhi : 48 * ss.m j = 384 * k := by omega
  rw [hlo, hhi, ← Nat.le_div_iff_mul_le (child_width_pos ss j),
    ← Nat.div_lt_iff_lt_mul (child_width_pos ss j), hq]

private theorem sum_grid (ss : ScaleSetup J r) (j : Scale ss) (a : Fin (2^J) → ℝ) :
    ∑ o, a o = ∑ q : Fin (parentCount ss j), ∑ i : Fin 512,
      ∑ v : Fin (ss.m j / 8), a (levelGrid ss j (q, i, v)) := by
  calc
    ∑ o, a o = ∑ x : Fin (parentCount ss j) × (Fin 512 × Fin (ss.m j / 8)),
        a (levelGrid ss j x) := (Fintype.sum_equiv (levelGrid ss j) _ a (fun _ => rfl)).symm
    _ = _ := by rw [Fintype.sum_prod_type]; simp_rw [Fintype.sum_prod_type]

/-- The middle half at a fixed scale in `lem:scales` contains half the levels. -/
theorem sum_middle (ss : ScaleSetup J r) (j : Scale ss) :
    (∑ o : Fin (2^J), if ss.InMiddle j o then (1 : ℝ) else 0) = (2^J : ℕ) / (2 : ℝ) := by
  have hcount : (∑ i : Fin 512, if 128 ≤ i.val ∧ i.val < 384 then (1 : ℝ) else 0) = 256 := by
    have hfilter : (Finset.univ.filter fun i : Fin 512 => 128 ≤ i.val ∧ i.val < 384) =
        Finset.Ico (128 : Fin 512) 384 := by ext i; simp [Finset.mem_Ico, Fin.le_def, Fin.lt_def]
    rw [← Finset.sum_filter, hfilter, Finset.sum_const, Fin.card_Ico]
    norm_num
  rw [sum_grid ss j]
  simp only [levelGrid_middle, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  simp_rw [← Finset.mul_sum, hcount]
  have h : (parentCount ss j : ℝ) * (512 * ((ss.m j / 8 : ℕ) : ℝ)) = (2^J : ℕ) := by
    exact_mod_cast grid_length ss j
  linarith only [h]

private theorem block_eq {n : ℕ} {D P : Block n} (hl : D.lo = P.lo) (hh : D.hi = P.hi) :
    D = P := by
  cases D
  cases P
  congr

/-- The parent test in `eq:regular` uses the selected pair's own parent and scale length. -/
theorem regular_scalePair (s : FixedScales d J r cH κ L) (j : Fin s.K) (o : Fin (2^J))
    (ho : s.setup.InMiddle j o)
    (hreg : RegularParent s.normalized.1 s.cell (parentBlock s.setup j o) (s.setup.m j)
      s.params.gamma) :
    Regular s.normalized.1 s.cell (scalePair s.setup j o ho) s.params.gamma := by
  have hin := (Classical.choose_spec (pair_geometry (scale_pair_input s.setup j o ho))).1
  change (scalePair s.setup j o ho).input = scale_pair_input s.setup j o ho at hin
  unfold Regular
  change RegularParent s.normalized.1 s.cell (scalePair s.setup j o ho).input.P
    (scalePair s.setup j o ho).input.m s.params.gamma
  rw [hin]
  change RegularParent s.normalized.1 s.cell (parentBlock s.setup j o)
    (2 ^ (r * (j.val + 1))) s.params.gamma
  simpa only [ScaleSetup.m, pow_mul] using hreg

section Rates

variable {n : ℕ} {b : Reward d n} {hn : 1 ≤ n} {f : ℝ → ℝ}
  (hf : OpenDensity f) (c : Cell f b hn)

private theorem rate_mono {D P : Block n} (h : D.levels ⊆ P.levels) :
    A_D hf c P ≤ A_D hf c D ∧ B_D hf c P ≤ B_D hf c D := by
  -- The finer single-sum direction projects to the same positive unit shift.
  let ref := oneBlock_refinement c.val h
  have hvec : ref.pushVec (blockDir c.val D).vec = sumVec c.val (oneBlock P) 0 := by
    simpa only [blockDir, directionFor_vec] using
      ref.push_sumVec (j := (0 : Fin 1)) (a := (0 : Fin 1)) h
  have hne : ref.pushVec (blockDir c.val D).vec ≠ 0 :=
    hvec ▸ sumVec_ne_zero _ _ _
  have hdir : ref.push (blockDir c.val D) hne = blockDir c.val P := by
    let x : {v : Rec c.val (oneBlock P) // v ≠ 0} := ⟨_, hne⟩
    let y : {v : Rec c.val (oneBlock P) // v ≠ 0} := ⟨sumVec c.val (oneBlock P) 0, sumVec_ne_zero _ _ _⟩
    exact congrArg (fun z : {v : Rec c.val (oneBlock P) // v ≠ 0} =>
      directionFor z.val z.property) (Subtype.ext (show x.val = y.val from hvec))
  have hcontract := (record_contract (cellPDF hf c) (cell_pdf_lc hf c) ref).2.2.2
    (blockDir c.val D) hne
  rw [hdir] at hcontract
  exact hcontract

private theorem rate_comparison (D : Block n) :
    ENNReal.ofReal (hellingerLowerConst * Real.sqrt (A_D hf c D)) ≤ B_D hf c D ∧
    B_D hf c D ≤ ENNReal.ofReal (4 * Real.sqrt (A_D hf c D)) :=
  hellinger_rate_explicit (recordPDF (cellPDF hf c) c.val (oneBlock D))
    (record_pdf (cellPDF hf c) (cell_pdf_lc hf c) c.val (oneBlock D)).2.1 (blockDir c.val D)

private theorem B_finite (D : Block n) : B_D hf c D ≠ ⊤ :=
  ne_top_of_le_ne_top ENNReal.ofReal_ne_top (rate_comparison hf c D).2

private theorem B_positive (D : Block n) : 0 < (B_D hf c D).toReal := by
  have hpos := mul_pos hellingerLowerConst_pos (Real.sqrt_pos.2 (A_D_pos hf c D))
  have hlower := ENNReal.toReal_mono (B_finite hf c D) (rate_comparison hf c D).1
  rw [ENNReal.toReal_ofReal hpos.le] at hlower
  exact hpos.trans_le hlower

-- The log is evaluated on the positive finite rate, as shown in B_positive and B_finite.
private def logB (D : Block n) : ℝ := Real.log (B_D hf c D).toReal

private theorem logB_mono {D P : Block n} (h : D.levels ⊆ P.levels) :
    logB hf c P ≤ logB hf c D :=
  Real.log_le_log (B_positive hf c P)
    (ENNReal.toReal_mono (B_finite hf c D) (rate_mono hf c h).2)

private theorem logB_gap_of_large_child {D P : Block n} {γ : ℝ} (hγ : 0 < γ)
    (h : ENNReal.ofReal (1 + γ) * B_D hf c P < B_D hf c D) :
    Real.log (1 + γ) ≤ logB hf c D - logB hf c P := by
  have hg : 0 < 1 + γ := by positivity
  have hreal := ENNReal.toReal_mono (B_finite hf c D) h.le
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hg.le] at hreal
  have hlog := Real.log_le_log (mul_pos hg (B_positive hf c P)) hreal
  rw [Real.log_mul hg.ne' (B_positive hf c P).ne'] at hlog
  exact le_sub_iff_add_le.mpr hlog

end Rates

private theorem log_one_add_ge_half {γ : ℝ} (hγ : 0 < γ) (hγ₁ : γ ≤ 1) :
    γ / 2 ≤ Real.log (1 + γ) := by
  have hg : 0 < 1 + γ := by positivity
  calc
    γ / 2 ≤ γ / (1 + γ) := div_le_div_of_nonneg_left hγ.le hg (by linarith)
    _ = 1 - (1 + γ)⁻¹ := by field_simp; ring
    _ ≤ Real.log (1 + γ) := Real.one_sub_inv_le_log_of_pos hg

private theorem sum_irregular_le (s : FixedScales d J r cH κ L)
    (j : Fin s.K) {γ : ℝ} (hγ : 0 < γ) (hγ₁ : γ ≤ 1) :
    (γ / 1024) * (∑ o : Fin (2^J),
      if RegularParent s.normalized.1 s.cell (parentBlock s.setup j o) (s.setup.m j) γ
      then (0 : ℝ) else 1) ≤
    ∑ o : Fin (2^J), (logB s.normalized.1 s.cell (childBlock s.setup j o) -
      logB s.normalized.1 s.cell (parentBlock s.setup j o)) := by
  let ss := s.setup
  let k := ss.m j / 8
  let v₀ : Fin k := ⟨0, child_width_pos ss j⟩
  let G := levelGrid ss j
  let P := parentBlock ss j
  let U := childBlock ss j
  let reg := fun Q => RegularParent s.normalized.1 s.cell Q (ss.m j) γ
  let b := logB s.normalized.1 s.cell
  change (γ / 1024) * (∑ o, if reg (P o) then (0 : ℝ) else 1) ≤ ∑ o, (b (U o) - b (P o))
  -- Each parent fiber has 512 child fibers, with k levels in each child.
  conv_lhs => rw [sum_grid ss j, Finset.mul_sum]
  conv_rhs => rw [sum_grid ss j]
  refine Finset.sum_le_sum fun q _ => ?_
  let vQ := G (q, 0, v₀)
  have hP (i : Fin 512) (v : Fin k) : P (G (q, i, v)) = P vQ := by
    have he := (levelGrid_parent ss j q i v).trans (levelGrid_parent ss j q 0 v₀).symm
    apply block_eq <;> simp only [P, vQ, parentBlock, G, he]
  have hU (i : Fin 512) (v : Fin k) : U (G (q, i, v)) = U (G (q, i, v₀)) := by
    have he := (levelGrid_child ss j q i v).trans (levelGrid_child ss j q i v₀).symm
    apply block_eq <;> simp only [U, childBlock, G, he]
  change (γ / 1024) * (∑ i : Fin 512, ∑ v : Fin k,
    if reg (P (G (q, i, v))) then (0 : ℝ) else 1) ≤
    ∑ i : Fin 512, ∑ v : Fin k, (b (U (G (q, i, v))) - b (P (G (q, i, v))))
  simp only [hP, hU, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  conv_rhs => rw [← Finset.mul_sum]
  have hnonneg (i : Fin 512) : 0 ≤ b (U (G (q, i, v₀))) - b (P vQ) := by
    apply sub_nonneg.mpr (logB_mono s.normalized.1 s.cell ?_)
    rw [← hP i v₀]
    exact (Finset.mem_filter.mp (childBlock_mem ss j (G (q, i, v₀)))).2.2.2
  by_cases hreg : reg (P vQ)
  · simp only [hreg, ite_true, mul_zero]
    exact mul_nonneg (Nat.cast_nonneg _) (Finset.sum_nonneg fun i _ => hnonneg i)
  · -- A failed parent test singles out one child whose log increment pays for the failure.
    change ¬ ∀ D ∈ ChildrenAt (P vQ) (ss.m j),
      B_D s.normalized.1 s.cell D ≤ ENNReal.ofReal (1 + γ) * B_D s.normalized.1 s.cell (P vQ)
      at hreg
    push Not at hreg
    obtain ⟨D, hD, hlarge⟩ := hreg
    obtain ⟨hlen, halign, hsub⟩ := (Finset.mem_filter.mp hD).2
    let o : Fin (2^J) := ⟨D.lo, D.nonempty.trans_le D.upper⟩
    have ho : o ∈ D.levels := mem_levels.mpr ⟨le_rfl, D.nonempty⟩
    have hquo : o.val / (64 * ss.m j) = q.val := by
      have hmem : o ∈ ss.parent j vQ := parentBlock_levels ss j vQ ▸ hsub ho
      have hdiv := (Finset.mem_filter.mp hmem).2
      exact hdiv.trans (levelGrid_parent ss j q 0 v₀)
    obtain ⟨⟨q', i, v⟩, hoGrid⟩ := G.surjective o
    have hqq : q' = q := Fin.ext ((levelGrid_parent ss j q' i v).symm.trans
      ((congrArg (fun z : Fin (2^J) => z.val / (64 * ss.m j)) hoGrid).trans hquo))
    subst q'
    have hDu : U (G (q, i, v₀)) = D :=
      (hU i v).symm.trans ((congrArg U hoGrid).trans (childBlock_eq_of_mem ss j hlen halign ho))
    have hgap : γ / 2 ≤ b (U (G (q, i, v₀))) - b (P vQ) := by
      rw [hDu]
      exact (log_one_add_ge_half hγ hγ₁).trans
        (logB_gap_of_large_child s.normalized.1 s.cell hγ hlarge)
    have hsum := hgap.trans (Finset.single_le_sum (f := fun i =>
      b (U (G (q, i, v₀))) - b (P vQ)) (fun x _ => hnonneg x) (Finset.mem_univ i))
    have hnot : ¬ reg (P vQ) := by
      intro hall
      exact hlarge.not_ge (hall D hD)
    simp only [hnot, ite_false, mul_one]
    calc
      (γ / 1024) * ((512 : ℝ) * (k : ℝ)) = (k : ℝ) * (γ / 2) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hsum (Nat.cast_nonneg k)

private theorem sum_log_gaps_le {ι : Type*} [LinearOrder ι] (T : Finset ι)
    (u p : ι → ℝ) {hi lo : ℝ} (hlohi : lo ≤ hi) (hu : ∀ j ∈ T, u j ≤ hi)
    (hp : ∀ j ∈ T, lo ≤ p j) (hchain : ∀ i ∈ T, ∀ j ∈ T, i < j → u j ≤ p i) :
    ∑ j ∈ T, (u j - p j) ≤ hi - lo := by
  induction T using Finset.induction_on_max generalizing lo with
  | empty => simpa only [Finset.sum_empty, sub_nonneg] using hlohi
  | insert j T hj ih =>
    have hjT : j ∉ T := fun hjT => (hj _ hjT).false
    have hmem (i : ι) (hi : i ∈ T) : i ∈ insert j T := Finset.mem_insert_of_mem hi
    have huj := hu j (Finset.mem_insert_self _ _)
    have hpj := hp j (Finset.mem_insert_self _ _)
    have hsum := ih huj (fun i hi => hu i (hmem i hi))
      (fun i hi => hchain i (hmem i hi) j (Finset.mem_insert_self _ _) (hj i hi))
      (fun i hi k hk hik => hchain i (hmem i hi) k (hmem k hk) hik)
    rw [Finset.sum_insert hjT]
    linarith only [hsum, hpj]

private theorem logB_le_of_rate (s : FixedScales d J r cH κ L) (D : Block (2^J))
    {δ : ℝ} (hA : A_D s.normalized.1 s.cell D ≤ ((2^J : ℕ) : ℝ)^δ) :
    logB s.normalized.1 s.cell D ≤ Real.log 4 + δ / 2 * Real.log (2^J : ℕ) := by
  have hn : 0 < ((2^J : ℕ) : ℝ) := by positivity
  have hupper := (rate_comparison s.normalized.1 s.cell D).2
  have hreal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hupper
  rw [ENNReal.toReal_ofReal (by positivity)] at hreal
  have hlog := Real.log_le_log (B_positive s.normalized.1 s.cell D)
    (hreal.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hA) (by norm_num)))
  rw [Real.log_mul (by norm_num) (Real.sqrt_pos.2 (Real.rpow_pos_of_pos hn _)).ne',
    Real.log_sqrt (Real.rpow_nonneg hn.le _), Real.log_rpow hn] at hlog
  calc
    _ ≤ Real.log 4 + (δ * Real.log (2^J : ℕ)) / 2 := hlog
    _ = _ := by ring

private theorem logB_ge_of_rate (s : FixedScales d J r cH κ L) (D : Block (2^J))
    {δ : ℝ} (hA : ((2^J : ℕ) : ℝ)^(-δ) ≤ A_D s.normalized.1 s.cell D) :
    Real.log hellingerLowerConst - δ / 2 * Real.log (2^J : ℕ) ≤
      logB s.normalized.1 s.cell D := by
  have hn : 0 < ((2^J : ℕ) : ℝ) := by positivity
  have hlower := (rate_comparison s.normalized.1 s.cell D).1
  have hreal := ENNReal.toReal_mono (B_finite s.normalized.1 s.cell D) hlower
  rw [ENNReal.toReal_ofReal (mul_nonneg hellingerLowerConst_pos.le (Real.sqrt_nonneg _))]
    at hreal
  have hlog := Real.log_le_log (mul_pos hellingerLowerConst_pos
    (Real.sqrt_pos.2 (Real.rpow_pos_of_pos hn _)))
    ((mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hA) hellingerLowerConst_pos.le).trans hreal)
  rw [Real.log_mul hellingerLowerConst_pos.ne' (Real.sqrt_pos.2 (Real.rpow_pos_of_pos hn _)).ne',
    Real.log_sqrt (Real.rpow_nonneg hn.le _), Real.log_rpow hn] at hlog
  calc
    _ = Real.log hellingerLowerConst + (-δ * Real.log (2^J : ℕ)) / 2 := by ring
    _ ≤ _ := hlog

/-- The uniform child test and the log-rate telescope of `lem:scales` bound
the total number of irregular retained scales over all levels. -/
theorem sum_bad_retained :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ {d J r : ℕ} {cH : Ioo (0 : ℝ) 1} {κ : PairConstants} {L C₀ : ℝ}
        (s : FixedScales d J r cH κ L) (he : EligibleLengths C₀ (2^J))
        {γ δ : ℝ} (_hγ : 0 < γ) (_hγ₁ : γ ≤ 1) (_hδ : 0 ≤ δ)
        (_hbad : badCell s.normalized.1 s.cell C₀ he δ) (T : Finset (Fin s.K))
        (_hT : ∀ j ∈ T, C₀ * Real.log (2^J : ℕ) ≤ (s.setup.m j / 8 : ℕ)),
        (γ / 1024) * (∑ j ∈ T, ∑ o : Fin (2^J),
          if RegularParent s.normalized.1 s.cell (parentBlock s.setup j o) (s.setup.m j) γ
          then (0 : ℝ) else 1) ≤ (2^J : ℕ) * (C + δ * Real.log (2^J : ℕ)) := by
  let C := |Real.log 4 - Real.log hellingerLowerConst|
  refine ⟨C, abs_nonneg _, ?_⟩
  intro d J r cH κ L C₀ s he γ δ hγ hγ₁ hδ hbad T hT
  let U := childBlock s.setup
  let P := parentBlock s.setup
  let b := logB s.normalized.1 s.cell
  let lo := Real.log hellingerLowerConst - δ / 2 * Real.log (2^J : ℕ)
  let hi := Real.log 4 + δ / 2 * Real.log (2^J : ℕ)
  have hdiff : hi - lo ≤ C + δ * Real.log (2^J : ℕ) := by
    have h := le_abs_self (Real.log 4 - Real.log hellingerLowerConst)
    dsimp [hi, lo, C]
    linarith only [h]
  -- Bound the two endpoints by the rate assumptions in `eq:bad`.
  have hu (o : Fin (2^J)) (j : Fin s.K) (hj : j ∈ T) : b (U j o) ≤ hi := by
    have helig : U j o ∈ eligibleBlocks C₀ (2^J) := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      rw [DyadicGeometry.length_eq]
      simpa [U, childBlock] using hT j hj
    have hA : A_D s.normalized.1 s.cell (U j o) ≤ Amax s.normalized.1 s.cell C₀ he :=
      Finset.le_max' _ _ (Finset.mem_image_of_mem _ helig)
    exact logB_le_of_rate s _ (hA.trans hbad.2)
  have hp (o : Fin (2^J)) (j : Fin s.K) : lo ≤ b (P j o) := by
    have hsub : (P j o).levels ⊆ (fullBlock (Nat.one_le_pow' J 1)).levels :=
      levels_subset (Nat.zero_le _) (P j o).upper
    exact logB_ge_of_rate s _ (hbad.1.trans (rate_mono s.normalized.1 s.cell hsub).1)
  have hnonneg : 0 ≤ C + δ * Real.log (2^J : ℕ) :=
    add_nonneg (abs_nonneg _) (mul_nonneg hδ (Real.log_nonneg (by exact_mod_cast Nat.one_le_pow' J 1)))
  -- A marked child at the next retained scale contains the previous parent.
  have htelescope (o : Fin (2^J)) : ∑ j ∈ T, (b (U j o) - b (P j o)) ≤
      C + δ * Real.log (2^J : ℕ) := by
    rcases T.eq_empty_or_nonempty with rfl | ⟨j, hj⟩
    · simpa only [Finset.sum_empty] using hnonneg
    have hsub : (U j o).levels ⊆ (P j o).levels :=
      (Finset.mem_filter.mp (childBlock_mem s.setup j o)).2.2.2
    have horder := (hp o j).trans ((logB_mono s.normalized.1 s.cell hsub).trans (hu o j hj))
    refine (sum_log_gaps_le T (fun j => b (U j o)) (fun j => b (P j o))
      horder (hu o) (fun j _ => hp o j) ?_).trans hdiff
    intro i _ j _ hij
    apply logB_mono s.normalized.1 s.cell
    rw [show P i o = parentBlock s.setup i o from rfl, parentBlock_levels,
      show U j o = childBlock s.setup j o from rfl, childBlock_levels]
    exact (scale_geometry s.setup).2.2.1 o i j hij
  -- Sum the uniform conditional estimate, then exchange the two finite sums.
  rw [Finset.mul_sum]
  calc
    _ ≤ ∑ j ∈ T, ∑ o, (b (U j o) - b (P j o)) :=
      Finset.sum_le_sum fun j _ => sum_irregular_le s j hγ hγ₁
    _ = ∑ o : Fin (2^J), ∑ j ∈ T, (b (U j o) - b (P j o)) := Finset.sum_comm
    _ ≤ _ := by
      simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] using
        Finset.sum_le_sum (s := (Finset.univ : Finset (Fin (2^J)))) fun o _ => htelescope o

end

end VarianceBound.Fluctuation.GoodScales
