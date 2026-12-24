module

public import VarianceBound.Common.PlanDefs3
import VarianceBound.Core.DyadicGeometryAux

@[expose] public section

open MeasureTheory Measure ProbabilityTheory Set
open scoped BigOperators Classical ENNReal

namespace VarianceBound.Fluctuation

noncomputable section

namespace FailureAverage

open DyadicGeometry

variable {d J r : ℕ} {cH : Ioo (0 : ℝ) 1} {κ : PairConstants} {L : ℝ}

/-- In the averaging step of `lem:minimal`, the joint probability is the
uniform average of the strict-cell section probabilities. -/
theorem joint_mass_eq_average (s : FixedScales d J r cH κ L)
    (H : Set (Fin (2^J) × Ωπ s.cell)) (hH : MeasurableSet H) :
    letI : Fact (LogConcaveDensity s.f) := ⟨s.normalized.1.1⟩
    mass s.joint H = (∑ o, mass (Pπ s.cell) (Prod.mk o ⁻¹' H)) / (2^J : ℕ) := by
  let : Fact (LogConcaveDensity s.f) := ⟨s.normalized.1.1⟩
  have hu : uniformOn (univ : Set (Fin (2^J))) =
      ((2^J : ℕ) : ℝ≥0∞)⁻¹ • (count : Measure (Fin (2^J))) := by
    ext A hA
    rw [uniformOn_univ, Fintype.card_fin, smul_apply, smul_eq_mul, ENNReal.div_eq_inv_mul]
  change ((uniformOn (univ : Set (Fin (2^J)))).prod (Pπ s.cell) H).toReal = _
  rw [Measure.prod_apply hH, hu, lintegral_smul_measure, lintegral_fintype]
  simp only [count_singleton, mul_one, smul_eq_mul]
  rw [ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast, ENNReal.toReal_sum]
  · simp only [mass]
    rw [div_eq_inv_mul]
  · intro o _
    exact measure_ne_top _ _

private theorem scale_m_pos (ss : ScaleSetup J r) (i : Scale ss) : 0 < ss.m i := by
  unfold ScaleSetup.m
  positivity

private theorem scale_m_eq_mul (ss : ScaleSetup J r) {i k : Scale ss} (hik : i ≤ k) :
    ss.m k = ss.m i * (2^r)^(k.val-i.val) := by
  change i.val ≤ k.val at hik
  unfold ScaleSetup.m
  rw [← pow_add]
  congr 1
  omega

/-- The endpoint estimate `eq:ends` uses the spacing between distinct scales. -/
theorem five_mul_scale_m_le (ss : ScaleSetup J r) {i k : Scale ss} (hik : i < k) :
    5 * ss.m i ≤ ss.m k := by
  rw [scale_m_eq_mul ss hik.le, mul_comm 5]
  apply Nat.mul_le_mul_left
  have hbase : 5 ≤ 2^r := (by decide : 5 ≤ 2^3).trans
    (Nat.pow_le_pow_right Nat.zero_lt_two (by have := ss.ten_le; omega))
  have hspan : 1 ≤ k.val - i.val := by
    change i.val < k.val at hik
    omega
  exact hbase.trans (by simpa only [pow_one] using
    Nat.pow_le_pow_right (show 0 < 2^r by positivity) hspan)

/-- The ratio of the two block lengths gives the span decay in `lem:minimal`. -/
theorem scale_m_ratio (ss : ScaleSetup J r) {i k : Scale ss} (hik : i ≤ k) :
    (ss.m i : ℝ) / (ss.m k : ℝ) = ((2 : ℝ)^r) ^ (-((k.val-i.val : ℕ) : ℝ)) := by
  rw [Real.rpow_neg (show 0 ≤ (2 : ℝ)^r by positivity), Real.rpow_natCast,
    scale_m_eq_mul ss hik]
  push_cast
  have hi : 0 < (ss.m i : ℝ) := by exact_mod_cast scale_m_pos ss i
  field_simp

private theorem scalePair_input (ss : ScaleSetup J r) (k : Scale ss)
    (o : Fin (2^J)) (ho : ss.InMiddle k o) :
    (scalePair ss k o ho).input = scale_pair_input ss k o ho :=
  (Classical.choose_spec (pair_geometry (scale_pair_input ss k o ho))).1

/-- The pair at a marked level in `sec:many` uses the same parent block
as the conditioning in the averaging step of `lem:minimal`. -/
theorem scalePair_parentBlock (ss : ScaleSetup J r) (k : Scale ss)
    (o : Fin (2^J)) (ho : ss.InMiddle k o) :
    (scalePair ss k o ho).P = parentBlock ss k o :=
  congrArg PairInput.P (scalePair_input ss k o ho)

private theorem scalePair_m (ss : ScaleSetup J r) (k : Scale ss)
    (o : Fin (2^J)) (ho : ss.InMiddle k o) :
    (scalePair ss k o ho).m = ss.m k := by
  have h := congrArg PairInput.m (scalePair_input ss k o ho)
  change (scalePair ss k o ho).m = 2 ^ (r * (k.val + 1)) at h
  simpa only [ScaleSetup.m, pow_mul] using h

/-- All marked middle-half levels in the same parent use the same child
grid of `eq:regular` in the averaging step of `lem:minimal`. -/
theorem scalePair_children_eq (ss : ScaleSetup J r) (k : Scale ss)
    {o o' : Fin (2^J)} (ho : ss.InMiddle k o) (ho' : ss.InMiddle k o')
    (hP : parentBlock ss k o = parentBlock ss k o') :
    Children (scalePair ss k o ho) = Children (scalePair ss k o' ho') := by
  simp only [children_eq_childrenAt, scalePair_parentBlock, scalePair_m, hP]

private theorem block_rate_le_of_subset {n : ℕ} {b : Reward d n} {hn : 1 ≤ n}
    {f : ℝ → ℝ} (hf : OpenDensity f) (c : Cell f b hn) {D P : Block n}
    (h : D.levels ⊆ P.levels) : A_D hf c P ≤ A_D hf c D := by
  -- The fine record projects to the parent with the same positive unit sum shift.
  let ref := oneBlock_refinement c.val h
  have hvec : ref.pushVec (blockDir c.val D).vec = (blockDir c.val P).vec := by
    simpa only [blockDir, directionFor_vec] using
      ref.push_sumVec (j := (0 : Fin 1)) (a := (0 : Fin 1)) h
  have hne : ref.pushVec (blockDir c.val D).vec ≠ 0 := by
    rw [hvec, blockDir, directionFor_vec]
    exact sumVec_ne_zero _ _ _
  have hdir : ref.push (blockDir c.val D) hne = blockDir c.val P := by
    have hv : ref.pushVec (blockDir c.val D).vec = sumVec c.val (oneBlock P) 0 :=
      hvec.trans (directionFor_vec _ _)
    let u : {v : Rec c.val (oneBlock P) // v ≠ 0} := ⟨_, hne⟩
    let v : {v : Rec c.val (oneBlock P) // v ≠ 0} :=
      ⟨sumVec c.val (oneBlock P) 0, sumVec_ne_zero _ _ _⟩
    have heq : u = v := by
      apply Subtype.ext
      exact hv
    exact congrArg (fun v : {v : Rec c.val (oneBlock P) // v ≠ 0} =>
      directionFor v.val v.property) heq
  -- Apply rate contraction for this nonzero projected direction.
  have hrate := (record_contract (cellPDF hf c) (cell_pdf_lc hf c) ref).2.2.2
    (blockDir c.val D) hne
  rw [hdir] at hrate
  exact hrate.1

/-- Parent nesting and `eq:monotone` bound every time in `eq:firsthit` by
the time computed at the common largest parent of `lem:minimal`. -/
theorem time_le_largest_parent (s : FixedScales d J r cH κ L) {j k : Fin s.K}
    (hjk : j ≤ k) (o : Fin (2^J)) (hj : s.setup.InMiddle j o) :
    s.time o j hj ≤ L / A_D s.normalized.1 s.cell (parentBlock s.setup k o) := by
  have hsub : (scalePair s.setup j o hj).P.levels ⊆ (parentBlock s.setup k o).levels := by
    rw [scalePair_parent, parentBlock_levels]
    rcases hjk.lt_or_eq with hjk | rfl
    · exact (scale_geometry s.setup).2.1 o j k hjk
    · exact Finset.Subset.rfl
  exact div_le_div_of_nonneg_left (zero_le_one.trans s.one_le_L)
    (A_D_pos s.normalized.1 s.cell _) (block_rate_le_of_subset _ _ hsub)

/-- By `eq:ends`, a tying excursion has length at least one block
at the largest scale. Its left endpoint falls within the range where
`exceptional_blocks` gives a covered child and a missed child. -/
theorem tyingFamily_exceptional (s : FixedScales d J r cH κ L)
    {i k : Fin s.K} (hik : i < k) (o : Fin (2^J)) (ho : s.setup.InMiddle k o)
    {g : Exc s.cell.val} (hg : g ∈ tyingFamily s o i k) :
    Exceptional (scalePair s.setup k o ho) g := by
  obtain ⟨a, b, ha, hb, hdist, hright⟩ := (Finset.mem_filter.mp hg).2
  have hsep := five_mul_scale_m_le s.setup hik
  have hscale := scalePair_m s.setup k o ho
  have hmark : (scalePair s.setup k o ho).o = o :=
    congrArg PairInput.o (scalePair_input s.setup k o ho)
  refine ⟨?_, a, ha.1, Or.inl ha, ?_⟩
  · -- The two endpoint inequalities leave at least m_k levels.
    obtain ⟨Q, hQ⟩ := g.property
    have hI : I g = Q.levels := by
      ext v
      simp only [I, Finset.mem_filter, Finset.mem_univ, true_and, hQ v]
    have haQ : a ∈ Q.levels := hI ▸ ha.1
    have hbQ : b ∈ Q.levels := hI ▸ hb.1
    have hal := (mem_levels.mp haQ).1
    have hbr := (mem_levels.mp hbQ).2
    have har := (abs_le.mp hdist).2
    rw [hscale, hI, ← Block.length, length_eq]
    omega
  · rw [hscale, hmark]
    exact hdist.trans (by exact_mod_cast (show 5 * s.setup.m i ≤ 5 * s.setup.m k by omega))

/-- The middle half used in the averaging step of `lem:minimal` has
exactly 32 active block lengths of scored levels. -/
theorem middle_parent_card (ss : ScaleSetup J r) (k : Scale ss) (o₀ : Fin (2^J)) :
    ((Finset.univ.filter fun o : Fin (2^J) => ss.InMiddle k o).filter
      (fun o => parentBlock ss k o = parentBlock ss k o₀)).card = 32 * ss.m k := by
  let P := parentBlock ss k o₀
  let m := ss.m k
  let M := (Finset.univ.filter fun o : Fin (2^J) => ss.InMiddle k o).filter
    (fun o => parentBlock ss k o = P)
  have hm : 0 < m := scale_m_pos ss k
  have hP : P.hi = P.lo + 64 * m := rfl
  have hPu := P.upper
  have hM (o : Fin (2^J)) : o ∈ M ↔ P.lo + 16*m ≤ o.val ∧ o.val < P.lo + 48*m := by
    have hparent : parentBlock ss k o = P ↔ o.val / (64*m) = o₀.val / (64*m) := by
      constructor
      · intro h
        have hlo := congrArg Block.lo h
        change o.val / (64*m) * (64*m) = o₀.val / (64*m) * (64*m) at hlo
        exact Nat.eq_of_mul_eq_mul_right (by omega) hlo
      · intro h
        change o.val / (64*ss.m k) = o₀.val / (64*ss.m k) at h
        simp only [P, parentBlock, h]
    have hdiv := div_eq_iff_bounds (i := o.val) (q := o₀.val / (64*m))
      (show 0 < 64*m by omega)
    have hdecomp := Nat.mod_add_div o.val (64*m)
    rw [Nat.mul_comm (64*m)] at hdecomp
    have hlo : P.lo = o₀.val / (64*m) * (64*m) := rfl
    simp only [M, Finset.mem_filter, Finset.mem_univ, true_and, hparent]
    change (16*m ≤ o.val % (64*m) ∧ o.val % (64*m) < 48*m) ∧ _ ↔ _
    constructor
    · rintro ⟨⟨hl, hr⟩, hq⟩
      rw [hq, ← hlo] at hdecomp
      omega
    · intro ho
      have hq := hdiv.mpr (by rw [← hlo]; omega)
      rw [hq, ← hlo] at hdecomp
      exact ⟨⟨by omega, by omega⟩, hq⟩
  have hmap : M.map Fin.valEmbedding = Finset.Ico (P.lo + 16*m) (P.lo + 48*m) := by
    ext a
    simp only [Finset.mem_map, Finset.mem_Ico]
    constructor
    · rintro ⟨o, ho, rfl⟩
      exact (hM o).mp ho
    · intro ha
      exact ⟨⟨a, by omega⟩, (hM _).mpr ha, rfl⟩
  change M.card = 32*m
  rw [← Finset.card_map Fin.valEmbedding, hmap, Nat.card_Ico]
  omega

/-- For a fixed excursion, `eq:ends` restricts the marked levels to the
integer interval of radius `5 * m_i` about its unique left endpoint. -/
theorem tyingFamily_level_count (s : FixedScales d J r cH κ L)
    (i k : Fin s.K) (g : Exc s.cell.val) (M : Finset (Fin (2^J))) :
    (M.filter fun o => g ∈ tyingFamily s o i k).card ≤ 11 * s.setup.m i := by
  let T := M.filter fun o => g ∈ tyingFamily s o i k
  change T.card ≤ _
  rcases T.eq_empty_or_nonempty with hT | ⟨o₀, ho₀⟩
  · simp [hT]
  obtain ⟨a, _, ha, _, _, _⟩ := (Finset.mem_filter.mp (Finset.mem_filter.mp ho₀).2).2
  let h : ℤ := 5 * s.setup.m i
  have hcard : T.card ≤ (Finset.Icc ((a.val : ℤ)-h) (a.val+h)).card := by
    apply Finset.card_le_card_of_injOn (fun o : Fin (2^J) => (o.val : ℤ))
    · intro o ho
      obtain ⟨a', _, ha', _, hd, _⟩ := (Finset.mem_filter.mp (Finset.mem_filter.mp ho).2).2
      rw [ha'.unique ha] at hd
      have hd' := abs_le.mp hd
      exact Finset.mem_Icc.mpr ⟨by dsimp [h]; omega, by dsimp [h]; omega⟩
    · intro o _ o' _ heq
      exact Fin.ext (Int.ofNat.inj heq)
  have hm := scale_m_pos s.setup i
  rw [Int.card_Icc] at hcard
  dsimp [h] at hcard
  omega

end FailureAverage

end

end VarianceBound.Fluctuation
