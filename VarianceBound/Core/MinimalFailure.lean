module

public import VarianceBound.Common.PlanDefs3

import VarianceBound.Core.FailureAverage
import VarianceBound.Core.ScaleSubsets
import VarianceBound.Core.TyingExcursion
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.MeasureTheory.Integral.Bochner.Set

@[expose] public section

open Filter MeasureTheory Set
open scoped BigOperators Classical Topology

namespace VarianceBound.Fluctuation

private noncomputable def spanRatio (r : ℕ) : ℝ :=
  2 * Real.exp (1 / 32) * (1 / 2 : ℝ) ^ r

-- Index the positive spans by l = n + 1.
private noncomputable def spanWeight (C cStar : ℝ) (r n : ℕ) : ℝ :=
  C * cStar * Real.exp (1 / 32) * ((n : ℝ) + 2)^2 * spanRatio r^(n + 1)

private theorem spanWeight_eq (C cStar : ℝ) (r n : ℕ) :
    spanWeight C cStar r n =
      C * cStar * ((n : ℝ) + 2)^2 * (2 : ℝ)^(n + 1) *
        Real.exp (((n : ℝ) + 2) / 32) * ((2 : ℝ)^r) ^ (-((n + 1 : ℕ) : ℝ)) := by
  have hexp : ((n : ℝ) + 2) / 32 = 1 / 32 + (n + 1 : ℕ) * (1 / 32 : ℝ) := by
    push_cast
    ring
  rw [spanWeight, spanRatio, hexp, Real.exp_add, Real.exp_natCast_mul,
    Real.rpow_neg (by positivity), Real.rpow_natCast, ← inv_pow, ← inv_pow, ← one_div,
    mul_pow, mul_pow]
  ring

private theorem span_sum_small (C cStar pStar : ℝ)
    (hC : 0 < C) (hcStar : 0 < cStar) (hpStar : 0 < pStar) :
    ∃ r₀ : ℕ, 10 ≤ r₀ ∧ ∀ r ≥ r₀, ∀ K : ℕ,
      (∑ n ∈ Finset.range K, spanWeight C cStar r n) ≤ pStar / 8 := by
  -- The geometric ratio at the smallest admissible spacing is below one.
  have hratio (r : ℕ) : 0 ≤ spanRatio r := by unfold spanRatio; positivity
  have hratio10 : spanRatio 10 < 1 := by
    have hexp : Real.exp (1 / 32 : ℝ) < 3 :=
      (Real.exp_lt_exp.mpr (by norm_num : (1 / 32 : ℝ) < 1)).trans
        (Real.exp_one_lt_d9.trans (by norm_num))
    unfold spanRatio
    norm_num
    linarith
  have hmono {r : ℕ} (hr : 10 ≤ r) : spanRatio r ≤ spanRatio 10 := by
    unfold spanRatio
    exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (by norm_num) (by norm_num) hr)
      (by positivity)
  -- Dominate the remaining powers by the summable series at spacing ten.
  let a (n : ℕ) : ℝ := ((n : ℝ) + 2)^2 * spanRatio 10^n
  have hnorm : ‖spanRatio 10‖ < 1 := by rwa [Real.norm_eq_abs, abs_of_nonneg (hratio 10)]
  have ha : Summable a := by
    have hquad := summable_pow_mul_geometric_of_norm_lt_one 2 hnorm
    have hlin := (summable_pow_mul_geometric_of_norm_lt_one 1 hnorm).mul_left (4 : ℝ)
    have hconst := (summable_pow_mul_geometric_of_norm_lt_one 0 hnorm).mul_left (4 : ℝ)
    convert (hquad.add hlin).add hconst using 1
    ext n
    dsimp [a]
    ring
  have ha_nonneg (n : ℕ) : 0 ≤ a n := mul_nonneg (sq_nonneg _) (pow_nonneg (hratio 10) _)
  -- The extracted first power of the ratio tends to zero as r increases.
  let B (r : ℕ) : ℝ := C * cStar * Real.exp (1 / 32) * spanRatio r
  have hB_nonneg (r : ℕ) : 0 ≤ B r := by
    dsimp [B]
    positivity [hratio r]
  have hlim : Tendsto (fun r => B r * ∑' n, a n) atTop (𝓝 0) := by
    have hpow : Tendsto (fun r : ℕ => (1 / 2 : ℝ)^r) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    simpa only [B, spanRatio, mul_zero, zero_mul] using
      ((hpow.const_mul (2 * Real.exp (1 / 32))).const_mul
        (C * cStar * Real.exp (1 / 32))).mul_const (∑' n, a n)
  obtain ⟨r₁, hr₁⟩ := eventually_atTop.mp (hlim.eventually_lt_const (by positivity : 0 < pStar / 8))
  refine ⟨max 10 r₁, le_max_left _ _, fun r hr K => ?_⟩
  have hr10 : 10 ≤ r := (le_max_left _ _).trans hr
  calc
    _ ≤ ∑ n ∈ Finset.range K, B r * a n := by
      apply Finset.sum_le_sum
      intro n _
      have hpow := pow_le_pow_left₀ (hratio r) (hmono hr10) n
      rw [spanWeight, pow_succ (spanRatio r), show
        C * cStar * Real.exp (1 / 32) * ((n : ℝ) + 2)^2 *
          (spanRatio r^n * spanRatio r) =
        B r * (((n : ℝ) + 2)^2 * spanRatio r^n) by dsimp [B]; ring]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hpow (sq_nonneg _))
        (hB_nonneg r)
    _ ≤ B r * ∑' n, a n := by
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (ha.sum_le_tsum _ fun n _ => ha_nonneg n) (hB_nonneg r)
    _ ≤ pStar / 8 := (hr₁ r ((le_max_right _ _).trans hr)).le

section

variable {d J r : ℕ} {cH : Ioo (0 : ℝ) 1} {κ : PairConstants} {L : ℝ}

private theorem minimalMass_eq_sum (s : FixedScales d J r cH κ L)
    (hmeas : ∀ S : Finset (Fin s.K),
      MeasurableSet {z : Fin (2^J) × Ωπ s.cell | MinimalFail s z.1 z.2 S})
    (hint : Integrable (minimalSize s) s.joint) :
    MinimalMass s =
      ∑ S : Finset (Fin s.K), (S.card : ℝ) * mass s.joint {z | MinimalFail s z.1 z.2 S} := by
  -- Integrate the finite sum of constant-weight indicators under the joint law.
  rw [MinimalMass, ite_eq_left hint]
  let E (S : Finset (Fin s.K)) : Set (Fin (2^J) × Ωπ s.cell) :=
    {z | MinimalFail s z.1 z.2 S}
  change (∫ z, ∑ S : Finset (Fin s.K), (E S).indicator (fun _ => (S.card : ℝ)) z ∂s.joint) = _
  rw [integral_finsetSum _ (fun S _ => (integrable_const (S.card : ℝ)).indicator (hmeas S))]
  apply Finset.sum_congr rfl
  intro S _
  rw [integral_indicator_const _ (hmeas S), smul_eq_mul, mul_comm]
  rfl

private theorem minimalSize_sum_le_span_sum (s : FixedScales d J r cH κ L) {C : ℝ} (hC : 0 < C)
    (hend : ∀ (o : Fin (2^J)) (w : Ωπ s.cell) (S : Finset (Fin s.K)), MinimalFail s o w S →
      ∃ i k : Fin s.K, IsLeast (↑S : Set (Fin s.K)) i ∧
        IsGreatest (↑S : Set (Fin s.K)) k ∧ i < k)
    (havg : ∀ (S : Finset (Fin s.K)) (i k : Fin s.K),
      IsLeast (↑S : Set (Fin s.K)) i → IsGreatest (↑S : Set (Fin s.K)) k → i < k →
      mass s.joint {z | MinimalFail s z.1 z.2 S} ≤
        C * L * s.params.xi * S.card * Real.exp (s.params.eps*L*S.card) *
          ((2 : ℝ)^r) ^ (-((k.val-i.val : ℕ) : ℝ))) :
    (∑ S : Finset (Fin s.K), (S.card : ℝ) * mass s.joint {z | MinimalFail s z.1 z.2 S}) ≤
      s.K * ∑ n ∈ Finset.range s.K, spanWeight C κ.cStar r n := by
  let w (S : Finset (Fin s.K)) : ℝ :=
    (S.card : ℝ) * mass s.joint {z | MinimalFail s z.1 z.2 S}
  let bySpan (n : ℕ) : Finset (Finset (Fin s.K)) := Finset.univ.filter fun S =>
    ∃ i k : Fin s.K, IsLeast (↑S : Set (Fin s.K)) i ∧
      IsGreatest (↑S : Set (Fin s.K)) k ∧ k.val - i.val = n + 1
  -- Every subset contributing to the expectation belongs to one positive span.
  have hspan : ∑ S ∈ (Finset.range s.K).biUnion bySpan, w S = ∑ S, w S := by
    apply Finset.sum_subset (Finset.subset_univ _)
    intro S _ hS
    have hE : {z : Fin (2^J) × Ωπ s.cell | MinimalFail s z.1 z.2 S} = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      intro z hz
      obtain ⟨i, k, hi, hk, hik⟩ := hend z.1 z.2 S hz
      have hlt : i.val < k.val := hik
      have hkK := k.isLt
      exact hS (Finset.mem_biUnion.mpr ⟨k.val - i.val - 1,
        Finset.mem_range.mpr (by omega),
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, i, k, hi, hk, by omega⟩⟩)
    simp only [w, mass, hE, measure_empty, ENNReal.toReal_zero, mul_zero]
  have hdisjoint : (↑(Finset.range s.K) : Set ℕ).PairwiseDisjoint bySpan := by
    intro m _ n _ hmn
    refine Finset.disjoint_left.mpr fun S hm hn => hmn ?_
    obtain ⟨i, k, hi, hk, hspanm⟩ := (Finset.mem_filter.mp hm).2
    obtain ⟨i', k', hi', hk', hspann⟩ := (Finset.mem_filter.mp hn).2
    rw [← hi.unique hi', ← hk.unique hk'] at hspann
    omega
  -- The transfer identities remove L from both coefficients of the probability bound.
  have hL : L ≠ 0 := ne_of_gt (lt_of_lt_of_le zero_lt_one s.one_le_L)
  have hxi : L * s.params.xi = κ.cStar := by
    change L * (κ.cStar / L) = κ.cStar
    field_simp
  have heps : s.params.eps * L = 1 / 32 := by
    change (1 / (32 * L)) * L = 1 / 32
    field_simp
  -- Bound a subset by the size of the interval between its endpoints.
  have hw (n : ℕ) (S : Finset (Fin s.K)) (hS : S ∈ bySpan n) :
      w S ≤ C * κ.cStar * ((n : ℝ) + 2)^2 *
        Real.exp (((n : ℝ) + 2) / 32) * ((2 : ℝ)^r)^(-((n + 1 : ℕ) : ℝ)) := by
    obtain ⟨i, k, hi, hk, hik⟩ := (Finset.mem_filter.mp hS).2
    have hlt : i < k := by
      change i.val < k.val
      omega
    have hcardNat : S.card ≤ n + 2 := by
      have hsub : S ⊆ Finset.Icc i k := fun _ hx => Finset.mem_Icc.mpr ⟨hi.2 hx, hk.2 hx⟩
      have hcard := Finset.card_le_card hsub
      rw [Fin.card_Icc] at hcard
      omega
    have hcard : (S.card : ℝ) ≤ (n : ℝ) + 2 := by exact_mod_cast hcardNat
    have hp := havg S i k hi hk hlt
    rw [mul_assoc C L s.params.xi, hxi, heps, hik] at hp
    calc
      w S ≤ (S.card : ℝ) * (C * κ.cStar * S.card *
          Real.exp ((1 / 32 : ℝ) * S.card) * ((2 : ℝ)^r)^(-((n + 1 : ℕ) : ℝ))) :=
        mul_le_mul_of_nonneg_left hp (Nat.cast_nonneg _)
      _ = C * κ.cStar * (S.card : ℝ)^2 *
          Real.exp ((1 / 32 : ℝ) * S.card) * ((2 : ℝ)^r)^(-((n + 1 : ℕ) : ℝ)) := by ring
      _ ≤ _ := by
        have hexp : (1 / 32 : ℝ) * S.card ≤ ((n : ℝ) + 2) / 32 := by linarith
        have hcoef : 0 ≤ C * κ.cStar := mul_nonneg hC.le κ.cStar_pos.le
        have hpow := pow_le_pow_left₀ (Nat.cast_nonneg (α := ℝ) _) hcard 2
        gcongr
  -- Multiply the uniform per-subset estimate by the number of sets of each span.
  rw [← hspan, Finset.sum_biUnion hdisjoint, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro n _
  let b : ℝ := C * κ.cStar * ((n : ℝ) + 2)^2 *
    Real.exp (((n : ℝ) + 2) / 32) * ((2 : ℝ)^r)^(-((n + 1 : ℕ) : ℝ))
  have hb : 0 ≤ b := by
    dsimp [b]
    positivity [κ.cStar_pos]
  have hcount : ((bySpan n).card : ℝ) ≤ (s.K : ℝ) * (2 : ℝ)^(n + 1) := by
    have hn := scale_subset_count s.K (n + 1) (Nat.succ_pos n)
    have hcast : ((bySpan n).card : ℝ) ≤ (s.K : ℝ) * (2 : ℝ)^n := by
      exact_mod_cast hn
    exact hcast.trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ (by norm_num) (Nat.le_succ n)) (Nat.cast_nonneg _))
  calc
    _ ≤ ∑ _S ∈ bySpan n, b := Finset.sum_le_sum (hw n)
    _ = ((bySpan n).card : ℝ) * b := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ((s.K : ℝ) * (2 : ℝ)^(n + 1)) * b := mul_le_mul_of_nonneg_right hcount hb
    _ = _ := by rw [spanWeight_eq]; dsimp [b]; ring

end

set_option linter.unusedVariables false in
/-- For sufficiently large spacing, the expected total size of minimal failing
sets is at most one eighth of the scale count times the productive-pair
probability bound (`lem:minimal`). This core uses
`tying_excursion`, `minimal_fail_measurable`, and `minimal_size_integrable`, and `minimal_set_probability`. -/
theorem minimal_failure_count_of_deps
    (h_tying_excursion :
      ∀ {d J r : ℕ} {cH : Ioo (0 : ℝ) 1} {κ : PairConstants} {L : ℝ}
        {s : FixedScales d J r cH κ L} {o : Fin (2^J)} {w : Ωπ s.cell}
        {S : Finset (Fin s.K)} (hS : MinimalFail s o w S),
        ∃ i k : Fin s.K, IsLeast (↑S : Set (Fin s.K)) i ∧
          IsGreatest (↑S : Set (Fin s.K)) k ∧ i < k ∧
          ∃ g ∈ tyingFamily s o i k, ∃ u : Ioc (0 : ℝ) 1, FirstTie s o w S u g)
    (h_minimal_fail_measurable :
      ∀ {d J r : ℕ} {cH : Ioo (0 : ℝ) 1} {κ : PairConstants} {L : ℝ}
        (s : FixedScales d J r cH κ L) (S : Finset (Fin s.K)),
        MeasurableSet {z : Fin (2^J) × Ωπ s.cell | MinimalFail s z.1 z.2 S})
    (h_minimal_size_integrable :
      ∀ {d J r : ℕ} {cH : Ioo (0 : ℝ) 1} {κ : PairConstants} {L : ℝ}
        (s : FixedScales d J r cH κ L),
        Integrable (minimalSize s) s.joint)
    (h_minimal_set_probability :
      ∀ {cH : Ioo (0 : ℝ) 1} (hB : Balance cH),
        ∃ C : ℝ, 0 < C ∧ ∀ {d J r : ℕ} {κ : PairConstants} {L : ℝ} (s : FixedScales d J r cH κ L)
          (S : Finset (Fin s.K)) (i k : Fin s.K),
          IsLeast (↑S : Set (Fin s.K)) i → IsGreatest (↑S : Set (Fin s.K)) k → i < k →
          mass s.joint {z | MinimalFail s z.1 z.2 S} ≤
            C * L * s.params.xi * S.card * Real.exp (s.params.eps*L*S.card) *
              ((2 : ℝ)^r) ^ (-((k.val-i.val : ℕ) : ℝ)))
    {cH : Ioo (0 : ℝ) 1} {κ : PairConstants}
    (hB : Balance cH) :
    ∃ r₀ : ℕ, 10 ≤ r₀ ∧ ∀ r ≥ r₀, ∀ d J L (s : FixedScales d J r cH κ L),
      MinimalMass s ≤ κ.pStar*s.K/8 := by
  -- Choose the spacing using the uniform averaging constant before fixing L or a cell.
  obtain ⟨C, hC, havg⟩ := h_minimal_set_probability hB
  obtain ⟨r₀, hr₀, hsmall⟩ := span_sum_small C κ.cStar κ.pStar hC κ.cStar_pos κ.pStar_pos
  refine ⟨r₀, hr₀, fun r hr d J L s => ?_⟩
  have hmass := minimalMass_eq_sum s (h_minimal_fail_measurable s) (h_minimal_size_integrable s)
  have hend (o : Fin (2^J)) (w : Ωπ s.cell) (S : Finset (Fin s.K)) (hS : MinimalFail s o w S) :
      ∃ i k : Fin s.K, IsLeast (↑S : Set (Fin s.K)) i ∧
        IsGreatest (↑S : Set (Fin s.K)) k ∧ i < k := by
    obtain ⟨i, k, hi, hk, hik, _⟩ := h_tying_excursion hS
    exact ⟨i, k, hi, hk, hik⟩
  have hsum := hmass.le.trans (minimalSize_sum_le_span_sum s hC hend (havg s))
  -- Separate the zero-scale case before normalization by K.
  by_cases hK : s.K = 0
  · simpa only [hK, Nat.cast_zero, zero_mul, mul_zero, zero_div] using hsum
  have hKpos : 0 < (s.K : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hK)
  have hnormalized : MinimalMass s / s.K ≤ ∑ n ∈ Finset.range s.K, spanWeight C κ.cStar r n :=
    (div_le_iff₀ hKpos).mpr (by rwa [mul_comm])
  have hbound := (div_le_iff₀ hKpos).mp (hnormalized.trans (hsmall r hr s.K))
  calc
    MinimalMass s ≤ κ.pStar / 8 * s.K := hbound
    _ = κ.pStar * s.K / 8 := by ring

/-- For all sufficiently large spacings, the expected minimal-failure size has the upper bound of `lem:minimal`. -/
theorem minimal_failure_count {cH : Ioo (0 : ℝ) 1} {κ : PairConstants} (hB : Balance cH) :
    ∃ r₀ : ℕ, 10 ≤ r₀ ∧ ∀ r ≥ r₀, ∀ d J L (s : FixedScales d J r cH κ L),
      MinimalMass s ≤ κ.pStar*s.K/8 :=
  minimal_failure_count_of_deps tying_excursion minimal_fail_measurable minimal_size_integrable
    minimal_set_probability hB

end VarianceBound.Fluctuation
