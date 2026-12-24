module

public import VarianceBound.Common.PlanDefs3

import VarianceBound.Core.GoodScalesAux
import VarianceBound.Core.FailureAverageAux
import VarianceBound.Core.ProductivePair
import Mathlib.Analysis.SpecialFunctions.Exp

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped BigOperators Classical ENNReal

namespace VarianceBound.Fluctuation

open GoodScales

noncomputable section

section

variable {d J r : ℕ} {cH : Ioo (0 : ℝ) 1} {κ : PairConstants} {L C₀ : ℝ}

private theorem scale_count_lower (ss : ScaleSetup J r) (hJ : 2 * (6 + r) ≤ J) :
    J ≤ 2 * r * ss.K := by
  have hr : 0 < r := by have := ss.ten_le; omega
  have hrem := Nat.mod_lt (J - 6) hr
  have hdiv := Nat.mod_add_div (J - 6) r
  change (J - 6) % r + r * ss.K = J - 6 at hdiv
  rw [Nat.mul_assoc]
  omega

private theorem eventually_cutoff_le_pow (C₀ : ℝ) :
    ∃ J₁ : ℕ, ∀ J : ℕ, J₁ ≤ J →
      C₀ * Real.log (2^J : ℕ) ≤ (2 : ℝ) ^ ((J : ℝ) / 32) := by
  let a := Real.log 2 / 32
  have ha : 0 < a := div_pos (Real.log_pos (by norm_num)) (by norm_num)
  have hlinear : Tendsto (fun J : ℕ => a * (J : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.const_mul_atTop ha
  have hlim := (Real.tendsto_exp_div_pow_atTop 1).comp hlinear
  obtain ⟨J₁, hJ₁⟩ := eventually_atTop.1 (hlim.eventually_ge_atTop (32 * C₀))
  refine ⟨J₁, fun J hJ => ?_⟩
  have h := hJ₁ J hJ
  have hpos : 0 < a * (J : ℝ) ∨ J = 0 := by
    rcases Nat.eq_zero_or_pos J with h | h
    · exact Or.inr h
    · exact Or.inl (mul_pos ha (by exact_mod_cast h))
  rcases hpos with hpos | rfl
  · simp only [Function.comp_apply, pow_one] at h
    have h := (le_div_iff₀ hpos).mp h
    rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow, Real.rpow_def_of_pos (by norm_num)]
    have he : Real.log 2 * ((J : ℝ) / 32) = a * J := by dsimp [a]; ring
    rw [he]
    calc
      C₀ * ((J : ℝ) * Real.log 2) = (32 * C₀) * (a * J) := by dsimp [a]; ring
      _ ≤ _ := h
  · simp

private theorem discarded_card_le (ss : ScaleSetup J r) (hJ : 96 ≤ J)
    (hK : J ≤ 2 * r * ss.K)
    (hcut : C₀ * Real.log (2^J : ℕ) ≤ (2 : ℝ) ^ ((J : ℝ) / 32)) :
    (((Finset.univ : Finset (Scale ss)).filter fun j =>
      (ss.m j / 8 : ℕ) < C₀ * Real.log (2^J : ℕ)).card : ℝ) ≤ ss.K / (8 : ℝ) := by
  let D := (Finset.univ : Finset (Scale ss)).filter fun j =>
    (ss.m j / 8 : ℕ) < C₀ * Real.log (2^J : ℕ)
  have hj (j : D) : j.val.val < ss.K / 8 := by
    have hshort := (Finset.mem_filter.mp j.property).2.trans_le hcut
    rw [child_width_eq, Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast] at hshort
    have hexp := (Real.rpow_lt_rpow_left_iff (by norm_num : (1 : ℝ) < 2)).mp hshort
    have hr : 0 < (r : ℝ) := by exact_mod_cast (show 0 < r from by have := ss.ten_le; omega)
    have ha : 3 ≤ r * (j.val.val + 1) := by
      have := ss.ten_le
      rw [Nat.mul_add, Nat.mul_one]
      omega
    rw [Nat.cast_sub ha, Nat.cast_mul, Nat.cast_add, Nat.cast_one] at hexp
    have hJ' : (96 : ℝ) ≤ J := by exact_mod_cast hJ
    have hKr : (J : ℝ) ≤ 2 * r * ss.K := by exact_mod_cast hK
    have hmul : (8 * (j.val.val + 1) : ℝ) * r ≤ ss.K * r := by
      nlinarith only [hexp, hJ', hKr]
    have h := le_of_mul_le_mul_right hmul hr
    have hh : (j.val.val + 1) * 8 ≤ ss.K := by
      rw [Nat.mul_comm]
      exact_mod_cast h
    exact (Nat.le_div_iff_mul_le (by decide)).2 hh
  let e : D → Fin (ss.K / 8) := fun j => ⟨j.val.val, hj j⟩
  have hcard := Fintype.card_le_of_injective e (fun _ _ h =>
    Subtype.ext (Fin.ext (congrArg (fun i : Fin (ss.K / 8) => i.val) h)))
  rw [Fintype.card_coe, Fintype.card_fin] at hcard
  change (D.card : ℝ) ≤ (ss.K : ℝ) / 8
  exact (Nat.cast_le.mpr hcard).trans (by
    apply (le_div_iff₀ (by norm_num : (0 : ℝ) < 8)).2
    exact_mod_cast Nat.div_mul_le_self ss.K 8)

private theorem params_bounds (p : Params) :
    0 < p.xi ∧ p.xi ≤ 1 ∧ 0 < p.gamma ∧ p.gamma ≤ 1 := by
  have hL : 0 < p.L := zero_lt_one.trans_le p.one_le_L
  have hxi : 0 < p.xi := div_pos p.constants.cStar_pos hL
  have hxi₁ : p.xi ≤ 1 := (div_le_one hL).2 (p.constants.cStar_le.trans p.one_le_L)
  have hsq : p.xi^2 ≤ 1 := by
    rw [pow_two]
    exact (mul_le_mul_of_nonneg_right hxi₁ hxi.le).trans (by simpa only [one_mul] using hxi₁)
  refine ⟨hxi, hxi₁, mul_pos p.cH.property.1 (sq_pos_of_pos hxi), ?_⟩
  exact (mul_le_mul_of_nonneg_right p.cH.property.2.le (sq_nonneg _)).trans
    (by simpa only [one_mul] using hsq)

private theorem mem_good_iff (s : FixedScales d J r cH κ L) (j : Fin s.K)
    (o : Fin (2^J)) (w : Ωπ s.cell) :
    j ∈ s.good o w ↔ ∃ ho : s.setup.InMiddle j o,
      RegularAt s.normalized.1 s.cell (scalePair s.setup j o ho) cH s.params.xi ∧
        w ∈ Productive s.normalized s.cell (scalePair s.setup j o ho) s.params := by
  simp only [FixedScales.good, Finset.mem_filter, Finset.mem_univ, true_and]

private theorem good_section_measurable (s : FixedScales d J r cH κ L) (j : Fin s.K)
    (o : Fin (2^J)) (hMeas : ∀ ho : s.setup.InMiddle j o,
      MeasurableSet (Productive s.normalized s.cell (scalePair s.setup j o ho) s.params)) :
    MeasurableSet {w : Ωπ s.cell | j ∈ s.good o w} := by
  by_cases h : ∃ ho : s.setup.InMiddle j o,
      RegularAt s.normalized.1 s.cell (scalePair s.setup j o ho) cH s.params.xi
  · obtain ⟨ho, hreg⟩ := h
    convert hMeas ho using 1
    ext w
    exact (mem_good_iff s j o w).trans
      ⟨fun ⟨_, _, hw⟩ => hw, fun hw => ⟨ho, hreg, hw⟩⟩
  · have hempty : {w : Ωπ s.cell | j ∈ s.good o w} = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      intro w hw
      obtain ⟨ho, hreg, _⟩ := (mem_good_iff s j o w).1 hw
      exact h ⟨ho, hreg⟩
    rw [hempty]
    exact MeasurableSet.empty

private theorem good_count_integral (s : FixedScales d J r cH κ L)
    (hSections : ∀ j : Fin s.K, ∀ o : Fin (2^J),
      MeasurableSet {w : Ωπ s.cell | j ∈ s.good o w}) :
    let : Fact (LogConcaveDensity s.f) := ⟨s.normalized.1.1⟩
    Integrable (fun z => ((s.good z.1 z.2).card : ℝ)) s.joint ∧
      (∫ z, ((s.good z.1 z.2).card : ℝ) ∂s.joint) =
        (∑ j : Fin s.K, ∑ o : Fin (2^J), mass (Pπ s.cell) {w | j ∈ s.good o w}) / (2^J : ℕ) := by
  let : Fact (LogConcaveDensity s.f) := ⟨s.normalized.1.1⟩
  let H (j : Fin s.K) : Set (Fin (2^J) × Ωπ s.cell) := {z | j ∈ s.good z.1 z.2}
  let f (j : Fin s.K) := (H j).indicator (fun _ => (1 : ℝ))
  have hH (j : Fin s.K) : MeasurableSet (H j) := by
    have heq : H j = ⋃ o : Fin (2^J), ({o} : Set (Fin (2^J))) ×ˢ {w | j ∈ s.good o w} := by
      ext z
      simp only [H, mem_ofPred_eq, mem_iUnion, mem_prod, mem_singleton_iff]
      exact ⟨fun h => ⟨z.1, rfl, h⟩, fun ⟨o, ho, h⟩ => ho.symm ▸ h⟩
    rw [heq]
    exact MeasurableSet.iUnion fun o => (measurableSet_singleton o).prod (hSections j o)
  have hint (j : Fin s.K) : Integrable (f j) s.joint :=
    (integrable_const (1 : ℝ)).indicator (hH j)
  have hcount : (fun z => ((s.good z.1 z.2).card : ℝ)) = fun z => ∑ j, f j z := by
    funext z
    simp only [f, Set.indicator_apply, H, mem_ofPred_eq]
    rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul, mul_one]
  rw [hcount]
  refine ⟨integrable_finsetSum _ fun j _ => hint j, ?_⟩
  rw [integral_finsetSum _ (fun j _ => hint j), Finset.sum_div]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [show f j = (H j).indicator (fun _ => (1 : ℝ)) from rfl,
    integral_indicator_const _ (hH j), smul_eq_mul, mul_one]
  exact FailureAverage.joint_mass_eq_average s (H j) (hH j)

private theorem qualifying_levels (s : FixedScales d J r cH κ L) (T : Finset (Fin s.K))
    (hshort : ((Finset.univ \ T).card : ℝ) ≤ s.K / 8)
    (hbad : (∑ j ∈ T, ∑ o : Fin (2^J),
        if RegularParent s.normalized.1 s.cell (parentBlock s.setup j o) (s.setup.m j)
          s.params.gamma then (0 : ℝ) else 1) ≤ (2^J : ℕ) * (s.K / 8 : ℝ)) :
    (2^J : ℕ) * (s.K / 4 : ℝ) ≤ ∑ j : Fin s.K, ∑ o : Fin (2^J),
      if j ∈ T ∧ s.setup.InMiddle j o ∧
        RegularParent s.normalized.1 s.cell (parentBlock s.setup j o) (s.setup.m j) s.params.gamma
      then (1 : ℝ) else 0 := by
  let reg := fun j o =>
    RegularParent s.normalized.1 s.cell (parentBlock s.setup j o) (s.setup.m j) s.params.gamma
  let M := fun j o => if s.setup.InMiddle j o then (1 : ℝ) else 0
  let Q := fun j o => if j ∈ T ∧ s.setup.InMiddle j o ∧ reg j o then (1 : ℝ) else 0
  let S := fun j => if j ∈ Finset.univ \ T then (1 : ℝ) else 0
  let R := fun j o => if j ∈ T then (if reg j o then (0 : ℝ) else 1) else 0
  change _ ≤ ∑ j, ∑ o, Q j o
  -- Charge a missing middle level to either a discarded scale or a failed parent test.
  have hpoint (j : Fin s.K) (o : Fin (2^J)) : M j o ≤ Q j o + S j + R j o := by
    by_cases ht : j ∈ T <;> by_cases hm : s.setup.InMiddle j o <;> by_cases hr : reg j o <;>
      simp [M, Q, S, R, ht, hm, hr]
  have htotal := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin s.K))) fun j _ =>
    Finset.sum_le_sum (s := (Finset.univ : Finset (Fin (2^J)))) fun o _ => hpoint j o
  simp only [Finset.sum_add_distrib] at htotal
  have hmid : (∑ j : Fin s.K, ∑ o, M j o) = (s.K : ℝ) * ((2^J : ℕ) / (2 : ℝ)) := by
    simp only [M, sum_middle, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hdiscarded : (∑ j : Fin s.K, ∑ _o : Fin (2^J), S j) =
      (2^J : ℕ) * ((Finset.univ \ T).card : ℝ) := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum, S]
    congr 1
    rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul, mul_one]
  have hfailed : (∑ j : Fin s.K, ∑ o, R j o) = ∑ j ∈ T, ∑ o,
      if reg j o then (0 : ℝ) else 1 := by
    calc
      _ = ∑ j, if j ∈ T then ∑ o, (if reg j o then (0 : ℝ) else 1) else 0 := by
        refine Finset.sum_congr rfl fun j _ => ?_
        by_cases hj : j ∈ T <;> simp [R, hj]
      _ = _ := by rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
  rw [hmid, hdiscarded, hfailed] at htotal
  have h1 := mul_le_mul_of_nonneg_left hshort (show 0 ≤ ((2^J : ℕ) : ℝ) by positivity)
  change (∑ j ∈ T, ∑ o, if reg j o then (0 : ℝ) else 1) ≤ _ at hbad
  linarith only [htotal, h1, hbad]

end

set_option linter.unusedVariables false in
/-- The good-scale count in `lem:scales` is integrable and has the claimed
expectation. The core assumes `productive_measurable`. -/
theorem good_scale_count_of_deps
    (h_productive_measurable : ∀ {d n : ℕ} {b : Reward d n} {hn : 1 ≤ n} {f : ℝ → ℝ}
      (hf : Normalized f) (c : Cell f b hn) (G : PairGeometry n) (p : Params),
      MeasurableSet (Productive hf c G p))
    {cH : Ioo (0 : ℝ) 1} {κ : PairConstants}
    (hB : Balance cH) (hprod : ProductiveBound cH κ) :
    ∃ c₀ : ℝ, 0 < c₀ ∧
    ∀ d : ℕ, 2 ≤ d → ∀ C₀ : ℝ, 0 < C₀ →
    ∀ r : ℕ, 10 ≤ r → ∀ L : ℝ, 1 ≤ L →
    ∃ J₀ : ℕ, 6 ≤ J₀ ∧ ∀ J ≥ J₀,
      ∀ (s : FixedScales d J r cH κ L) (he : EligibleLengths C₀ (2^J)),
        badCell s.normalized.1 s.cell C₀ he (c₀*s.params.gamma/r) →
        Integrable (fun z => ((s.good z.1 z.2).card : ℝ)) s.joint ∧
        κ.pStar * s.K / 4 ≤ ∫ z, ((s.good z.1 z.2).card : ℝ) ∂s.joint := by
  obtain ⟨C, _, hlogs⟩ := sum_bad_retained
  let c₀ : ℝ := 1 / 32768
  have hc₀ : 0 < c₀ := by norm_num [c₀]
  refine ⟨c₀, hc₀, ?_⟩
  intro d _ C₀ _ r hr L hL
  let γ := (params cH κ L hL).gamma
  obtain ⟨hxi, hxi₁, hγ, hγ₁⟩ := params_bounds (params cH κ L hL)
  obtain ⟨J₁, hJ₁⟩ := eventually_cutoff_le_pow C₀
  obtain ⟨J₂, hJ₂⟩ := exists_nat_ge (32768 * (r : ℝ) * C / γ)
  let J₀ := max J₁ (max J₂ (max 96 (2 * (6 + r))))
  have hJ₀ (J : ℕ) (hJ : J₀ ≤ J) :
      J₁ ≤ J ∧ J₂ ≤ J ∧ 96 ≤ J ∧ 2 * (6 + r) ≤ J := by dsimp [J₀] at hJ; omega
  refine ⟨J₀, by dsimp [J₀]; omega, ?_⟩
  intro J hJ s he hbad
  let : Fact (LogConcaveDensity s.f) := ⟨s.normalized.1.1⟩
  have hK := scale_count_lower s.setup (hJ₀ J hJ).2.2.2
  have hr₀ : 0 < (r : ℝ) := by exact_mod_cast (show 0 < r by omega)
  have hn : 0 < ((2^J : ℕ) : ℝ) := by positivity
  let δ := c₀ * γ / (r : ℝ)
  have hδ : 0 ≤ δ := div_nonneg (mul_nonneg hc₀.le hγ.le) hr₀.le
  let T := (Finset.univ : Finset (Fin s.K)).filter fun j =>
    C₀ * Real.log (2^J : ℕ) ≤ (s.setup.m j / 8 : ℕ)
  -- Discard precisely the scales with children below the logarithmic cutoff.
  have hshort : ((Finset.univ \ T).card : ℝ) ≤ s.K / 8 := by
    have hset : Finset.univ \ T = (Finset.univ : Finset (Fin s.K)).filter fun j =>
      (s.setup.m j / 8 : ℕ) < C₀ * Real.log (2^J : ℕ) := by ext j; simp [T, not_le]
    rw [hset]
    exact discarded_card_le s.setup (hJ₀ J hJ).2.2.1 hK (hJ₁ J (hJ₀ J hJ).1)
  -- Use the log telescope to charge at most one eighth of K to failed retained tests.
  let R := fun j o => RegularParent s.normalized.1 s.cell (parentBlock s.setup j o)
    (s.setup.m j) γ
  have hbadLog := hlogs s he (γ := γ) hγ hγ₁ hδ (show badCell _ _ _ _ δ from hbad)
    T (fun j hj => (Finset.mem_filter.mp hj).2)
  have hK' : (J : ℝ) ≤ 2 * r * s.K := by exact_mod_cast hK
  have hJ₂' : 32768 * (r : ℝ) * C / γ ≤ J :=
    hJ₂.trans (Nat.cast_le.mpr (hJ₀ J hJ).2.1)
  have hconstant : 1024 * C / γ ≤ (s.K : ℝ) / 16 := by
    have hm : 32768 * (r : ℝ) * C ≤ (2 * r * s.K) * γ :=
      ((div_le_iff₀ hγ).1 hJ₂').trans (mul_le_mul_of_nonneg_right hK' hγ.le)
    apply (div_le_iff₀ hγ).2
    apply le_of_mul_le_mul_left _ hr₀
    nlinarith only [hm]
  have hlinear : 1024 * c₀ * ((J : ℝ) / r) * Real.log 2 ≤ (s.K : ℝ) / 16 := by
    have hlog : Real.log 2 ≤ 1 := by
      simpa only [show (2 : ℝ) - 1 = 1 by norm_num] using
        Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    have hJr : (J : ℝ) / r ≤ 2 * s.K := (div_le_iff₀ hr₀).2 (by linarith only [hK'])
    calc
      _ ≤ 1024 * c₀ * ((J : ℝ) / r) * 1 :=
        mul_le_mul_of_nonneg_left hlog (by positivity)
      _ ≤ _ := by dsimp [c₀]; linarith only [hJr]
  have hcost : C + δ * Real.log (2^J : ℕ) ≤ (γ / 1024) * (s.K / 8) := by
    have hcancel : 1024 * C / γ * (γ / 1024) = C := by
      calc
        _ = (1024 * C / γ * γ) / 1024 := by ring
        _ = C := by rw [div_mul_cancel₀ _ (show γ ≠ 0 from hγ.ne')]; ring
    rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]
    calc
      _ = (1024 * C / γ + 1024 * c₀ * ((J : ℝ) / r) * Real.log 2) * (γ / 1024) := by
        rw [add_mul, hcancel]
        dsimp [δ]
        ring
      _ ≤ ((s.K : ℝ) / 16 + s.K / 16) * (γ / 1024) :=
        mul_le_mul_of_nonneg_right (add_le_add hconstant hlinear)
          (div_nonneg hγ.le (by norm_num))
      _ = _ := by ring
  have hirreg : (∑ j ∈ T, ∑ o : Fin (2^J), if R j o then (0 : ℝ) else 1) ≤
      (2^J : ℕ) * (s.K / 8 : ℝ) := by
    apply le_of_mul_le_mul_left _ (div_pos hγ (by norm_num : (0 : ℝ) < 1024))
    exact hbadLog.trans ((mul_le_mul_of_nonneg_left hcost hn.le).trans_eq (by ring))
  have hlevels := qualifying_levels s T hshort hirreg
  -- Fix the level and regular scale before applying the single-pair probability bound.
  have hsection (j : Fin s.K) (o : Fin (2^J)) :
      κ.pStar * (if j ∈ T ∧ s.setup.InMiddle j o ∧ R j o then (1 : ℝ) else 0) ≤
        mass (Pπ s.cell) {w | j ∈ s.good o w} := by
    split_ifs with h
    · obtain ⟨_, ho, hreg⟩ := h
      let G := scalePair s.setup j o ho
      have hregular : RegularAt s.normalized.1 s.cell G cH s.params.xi :=
        ⟨hxi, hxi₁, regular_scalePair s j o ho hreg⟩
      have hsub : Productive s.normalized s.cell G s.params ⊆ {w | j ∈ s.good o w} :=
        fun w hw => (mem_good_iff s j o w).2 ⟨ho, hregular, hw⟩
      rw [mul_one]
      exact (hprod s.normalized s.cell G L s.one_le_L hregular).trans
        (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono hsub))
    · rw [mul_zero]
      exact ENNReal.toReal_nonneg
  obtain ⟨hint, hIntegral⟩ := good_count_integral s fun j o =>
    good_section_measurable s j o fun ho =>
      h_productive_measurable s.normalized s.cell (scalePair s.setup j o ho) s.params
  refine ⟨hint, ?_⟩
  rw [hIntegral]
  apply (le_div_iff₀ hn).2
  have hsum := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin s.K))) fun j _ =>
    Finset.sum_le_sum (s := (Finset.univ : Finset (Fin (2^J)))) fun o _ => hsection j o
  simp_rw [← Finset.mul_sum] at hsum
  exact (show κ.pStar * s.K / 4 * (2^J : ℕ) = κ.pStar * ((2^J : ℕ) * (s.K / 4 : ℝ)) by
    ring).le.trans ((mul_le_mul_of_nonneg_left hlevels κ.pStar_pos.le).trans hsum)

section

variable {cH : Ioo (0 : ℝ) 1} {κ : PairConstants}

/-- The good-scale count is integrable and has the expectation lower bound of `lem:scales`. -/
theorem good_scale_count (hB : Balance cH) (hprod : ProductiveBound cH κ) :
    ∃ c₀ : ℝ, 0 < c₀ ∧
    ∀ d : ℕ, 2 ≤ d → ∀ C₀ : ℝ, 0 < C₀ →
    ∀ r : ℕ, 10 ≤ r → ∀ L : ℝ, 1 ≤ L →
    ∃ J₀ : ℕ, 6 ≤ J₀ ∧ ∀ J ≥ J₀,
      ∀ (s : FixedScales d J r cH κ L) (he : EligibleLengths C₀ (2^J)),
        badCell s.normalized.1 s.cell C₀ he (c₀*s.params.gamma/r) →
        Integrable (fun z => ((s.good z.1 z.2).card : ℝ)) s.joint ∧
        κ.pStar * s.K / 4 ≤ ∫ z, ((s.good z.1 z.2).card : ℝ) ∂s.joint :=
  good_scale_count_of_deps productive_measurable hB hprod

end

end

end VarianceBound.Fluctuation
