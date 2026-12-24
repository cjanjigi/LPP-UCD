module

public import VarianceBound.Common.PlanDefs3
public import VarianceBound.Comparison.Balance

import VarianceBound.Core.BadPaths
import VarianceBound.Core.ProductivePair

@[expose] public section

open Set

namespace VarianceBound.Fluctuation

noncomputable section

/-- The dyadic length increases with the index when imposing the cutoff from `eq:Apriori`. -/
theorem pow_two_mono {J₀ J : ℕ} (hJ : J₀ ≤ J) :
    (2^J₀ : ℕ) ≤ 2^J :=
  Nat.pow_le_pow_right Nat.zero_lt_two hJ

/-- The scale count of `sec:many` satisfies the floor bound used after `eq:finalcount`. -/
private theorem scale_count_lower {J r : ℕ} (s : ScaleSetup J r) :
    (J : ℝ) / r - 2 ≤ (s.K : ℝ) := by
  have hr : 0 < r := by have := s.ten_le; omega
  have hmod := Nat.mod_lt (J - 6) hr
  have hquot := Nat.mod_add_div (J - 6) r
  have hnat : J ≤ r * s.K + 2 * r := by
    unfold ScaleSetup.K
    have := s.six_le
    have := s.ten_le
    omega
  have hreal : (J : ℝ) ≤ (r : ℝ) * (s.K : ℝ) + 2 * (r : ℝ) := by
    exact_mod_cast hnat
  have hr' : (0 : ℝ) < r := by exact_mod_cast hr
  apply sub_le_iff_le_add.mpr
  apply (div_le_iff₀ hr').2
  nlinarith only [hreal]

/-- The logarithmic estimate after `eq:finalcount` gives the inverse-square
bound once the coefficient of the dyadic index is at most minus three log two
and the index absorbs the constant term. -/
private theorem finalcount_rhs_le {d J r K : ℕ} {p₀ A : ℝ}
    (hp₀ : 0 < p₀) (hr : 0 < r) (hdJ : d ≤ J)
    (hK : (J : ℝ) / r - 2 ≤ (K : ℝ))
    (hA : ((d : ℝ) + 4) * r * Real.log 2 + Real.log 2 ≤ A)
    (hconstant : Real.log p₀⁻¹ + 2 * A ≤ (J : ℝ) * Real.log 2) :
    p₀⁻¹ * ((2 : ℝ)^J + 1)^d * (2 : ℝ)^K * Real.exp (-A * K) ≤
      ((2 : ℝ)^J)^(-2 : ℝ) := by
  let ℓ := Real.log 2
  let n := (2 : ℝ)^J
  let B := p₀⁻¹ * (n + 1)^d * (2 : ℝ)^K * Real.exp (-A * K)
  have hℓ : 0 < ℓ := Real.log_pos (by norm_num)
  have hn : 0 < n := by dsimp [n]; positivity
  have hB : 0 < B := by dsimp [B]; positivity
  have hr' : (0 : ℝ) < r := by exact_mod_cast hr
  -- Bound the vertex factor by d times the logarithm of 2^(J+1).
  have hn₁ : 1 ≤ n := one_le_pow₀ (by norm_num)
  have hvertex : Real.log (n + 1) ≤ ((J : ℝ) + 1) * ℓ := by
    calc
      Real.log (n + 1) ≤ Real.log ((2 : ℝ)^(J + 1)) := by
        apply Real.log_le_log (by positivity)
        rw [pow_succ]
        change n + 1 ≤ n * 2
        linarith
      _ = ((J : ℝ) + 1) * ℓ := by rw [Real.log_pow, Nat.cast_add, Nat.cast_one]
  have hvertex' : (d : ℝ) * Real.log (n + 1) ≤ ((d : ℝ) + 1) * J * ℓ := by
    have hdJ' : (d : ℝ) ≤ J := by exact_mod_cast hdJ
    calc
      _ ≤ (d : ℝ) * ((J : ℝ) + 1) * ℓ := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left hvertex (Nat.cast_nonneg d)
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_right _ hℓ.le
        nlinarith only [hdJ']
  -- Since the scale factor has nonpositive logarithm, use the lower bound on K.
  have hA' : ℓ - A ≤ 0 := by
    have hnonneg : 0 ≤ ((d : ℝ) + 4) * r * ℓ := by positivity
    change ((d : ℝ) + 4) * r * ℓ + ℓ ≤ A at hA
    linarith only [hnonneg, hA]
  have hscales := mul_le_mul_of_nonpos_right hK hA'
  have hcoeff : (ℓ - A) / (r : ℝ) ≤ -((d : ℝ) + 4) * ℓ := by
    apply (div_le_iff₀ hr').2
    change ((d : ℝ) + 4) * r * ℓ + ℓ ≤ A at hA
    nlinarith only [hA]
  -- Collect the coefficient of J and absorb the constant term in J log 2.
  have hlog : Real.log B ≤ -2 * (J : ℝ) * ℓ := calc
    Real.log B =
        Real.log p₀⁻¹ + (d : ℝ) * Real.log (n + 1) + (K : ℝ) * (ℓ - A) := by
      dsimp only [B]
      rw [Real.log_mul (by positivity : p₀⁻¹ * (n + 1)^d * (2 : ℝ)^K ≠ 0)
          (Real.exp_pos _).ne',
        Real.log_mul (by positivity : p₀⁻¹ * (n + 1)^d ≠ 0)
          (by positivity : (2 : ℝ)^K ≠ 0),
        Real.log_mul (inv_pos.mpr hp₀).ne' (by positivity : (n + 1)^d ≠ 0),
        Real.log_pow, Real.log_pow,
        Real.log_exp]
      ring
    _ ≤ Real.log p₀⁻¹ + ((d : ℝ) + 1) * J * ℓ + ((J : ℝ) / r - 2) * (ℓ - A) :=
      add_le_add (add_le_add_right hvertex' _) hscales
    _ = Real.log p₀⁻¹ +
          (J : ℝ) * (((d : ℝ) + 1) * ℓ + (ℓ - A) / r) + 2 * A - 2 * ℓ := by ring
    _ ≤ Real.log p₀⁻¹ + (J : ℝ) * (-3 * ℓ) + 2 * A := by
      have h := mul_le_mul_of_nonneg_left hcoeff (Nat.cast_nonneg J : (0 : ℝ) ≤ J)
      nlinarith only [h, hℓ]
    _ ≤ -2 * (J : ℝ) * ℓ := by
      change Real.log p₀⁻¹ + 2 * A ≤ (J : ℝ) * ℓ at hconstant
      linarith only [hconstant]
  change B ≤ n^(-2 : ℝ)
  rw [Real.rpow_def_of_pos hn, show Real.log n = (J : ℝ) * ℓ from Real.log_pow 2 J]
  exact (Real.log_le_iff_le_exp hB).1 (by linarith only [hlog])

set_option linter.unusedVariables false in
/-- The parameter choices in `eq:bad` and `eq:finalcount` give the polynomial
bad-cell mass bound. This core uses `productive_pairs` and
`bad_path_mass`, which supplies the spacing of `lem:minimal`. -/
theorem polynomial_bad_mass_of_deps
    (h_productive_pairs : ∀ (cH : Ioo (0 : ℝ) 1) (hB : Balance cH),
      ∃ κ : PairConstants, κ.aStar = 1/16 ∧ κ.pStar = 1/4 ∧ ProductiveBound cH κ)
    (h_bad_path_mass : ∀ {cH : Ioo (0 : ℝ) 1} {κ : PairConstants}
      (hB : Balance cH) (hprod : ProductiveBound cH κ),
      ∃ (c₀ : ℝ) (r₀ : ℕ), 0 < c₀ ∧ 10 ≤ r₀ ∧
      ∀ (d : ℕ), 2 ≤ d → ∀ C₀ : ℝ, 0 < C₀ →
      ∀ r : ℕ, r₀ ≤ r → ∀ L : ℝ, 1 ≤ L →
      ∃ J₀ : ℕ, 6 ≤ J₀ ∧ ∀ J ≥ J₀, ∀ s : GlobalScales d J r cH κ L C₀,
        0 < s.K →
        BadMass s c₀ ≤
          (κ.pStar/16)⁻¹ * ((2^J+1 : ℕ) : ℝ)^d * (2 : ℝ)^s.K *
            Real.exp (-κ.aStar*(κ.pStar/16)*L*s.K)) :
    ∃ c : ℝ, 0 < c ∧ ∀ d : ℕ, 2 ≤ d →
      ∃ C₀ C₂ : ℝ, 0 < C₀ ∧ 0 < C₂ ∧ ∃ J₀ : ℕ,
        ∃ hA : Apriori d C₀ (2^J₀) C₂, c/(d:ℝ)^2 < 1 ∧
          ∀ (J : ℕ) (hJ : J₀ ≤ J) f (hf : Normalized f) (b : Reward d (2^J))
            (_hb : ∃ z, b z ≠ ⊥),
            badMass hf b C₀ ((hA (2^J) (Nat.pow_le_pow_right Nat.zero_lt_two hJ)).choose)
              (c/(d:ℝ)^2) ≤ ((2^J : ℕ) : ℝ)^(-2 : ℝ) := by
  -- Fix the balance and productive constants, then the spacing from the final count.
  obtain ⟨cH, hB⟩ := balance
  obtain ⟨κ, _, _, hprod⟩ := h_productive_pairs cH hB
  obtain ⟨c₀, r, hc₀, hr, hcount⟩ := h_bad_path_mass hB hprod
  have hr' : (1 : ℝ) ≤ r := by exact_mod_cast (show 1 ≤ r by omega)
  have hrpos : (0 : ℝ) < r := by linarith only [hr']
  have hcH := cH.property.1
  let p₀ := κ.pStar / 16
  have hp₀ : 0 < p₀ := div_pos κ.pStar_pos (by norm_num)
  have hgain : 0 < κ.aStar * p₀ := mul_pos κ.aStar_pos hp₀
  have hℓ : 0 < Real.log 2 := Real.log_pos (by norm_num)
  -- Choose C₁ absolutely so its gain dominates the dimension factor.
  let C₁ := 1 + c₀ + ((3 * (r : ℝ) + 1) * Real.log 2) / (κ.aStar * p₀)
  have hC₁extra : 0 ≤ ((3 * (r : ℝ) + 1) * Real.log 2) / (κ.aStar * p₀) := by
    positivity
  have hC₁ : 1 ≤ C₁ := by dsimp [C₁]; linarith only [hc₀, hC₁extra]
  have hC₁pos : 0 < C₁ := by linarith only [hC₁]
  have hgainC₁ : (3 * (r : ℝ) + 1) * Real.log 2 ≤ κ.aStar * p₀ * C₁ := by
    rw [mul_comm (κ.aStar * p₀) C₁, ← div_le_iff₀ hgain]
    dsimp [C₁]
    linarith only [hc₀]
  -- The absolute numerator c gives δ=c/d², with δ below one in every dimension.
  let c := c₀ * cH.val * κ.cStar^2 / ((r : ℝ) * C₁^2)
  have hc : 0 < c := by
    dsimp [c]
    exact div_pos (mul_pos (mul_pos hc₀ hcH) (pow_pos κ.cStar_pos _)) (by positivity)
  have hc_lt : c < 1 := by
    have hnum : c₀ * cH.val * κ.cStar^2 ≤ c₀ * 1 * 1^2 := by
      have hcStar := κ.cStar_pos
      gcongr
      · exact cH.property.2.le
      · exact κ.cStar_le
    have hden : C₁ ≤ (r : ℝ) * C₁^2 := calc
      C₁ = 1 * (C₁ * 1) := by ring
      _ ≤ (r : ℝ) * (C₁ * C₁) := by gcongr
      _ = _ := by ring
    have hc₀C₁ : c₀ < C₁ := by dsimp [C₁]; linarith only [hC₁extra]
    exact (div_lt_one (by positivity)).2 (hnum.trans_lt (by
      simpa only [one_pow, mul_one] using hc₀C₁.trans_le hden))
  refine ⟨c, hc, fun d hd => ?_⟩
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hd₁ : (1 : ℝ) ≤ d := by linarith only [hd']
  have hdpos : (0 : ℝ) < d := by linarith only [hd']
  let L := C₁ * (d : ℝ)
  have hL : 1 ≤ L := by
    simpa only [one_mul] using mul_le_mul hC₁ hd₁ (by norm_num) hC₁pos.le
  let A := κ.aStar * p₀ * L
  have hA : ((d : ℝ) + 4) * r * Real.log 2 + Real.log 2 ≤ A := calc
    _ = (((d : ℝ) + 4) * r + 1) * Real.log 2 := by ring
    _ ≤ (3 * (d : ℝ) * r + d) * Real.log 2 := by
      have hdim : (d : ℝ) + 4 ≤ 3 * d := by linarith only [hd']
      gcongr
    _ = ((3 * (r : ℝ) + 1) * Real.log 2) * d := by ring
    _ ≤ (κ.aStar * p₀ * C₁) * d := mul_le_mul_of_nonneg_right hgainC₁ hdpos.le
    _ = A := by dsimp [A, L]; ring
  -- Keep the cutoff C₀ from eq:Apriori and enlarge only the length threshold.
  obtain ⟨C₀, C₂, hC₀, hC₂, N, hApriori⟩ := apriori_rates d hd
  obtain ⟨Jcount, _, hfinalcount⟩ := hcount d hd C₀ hC₀ r le_rfl L hL
  obtain ⟨Jlog, hJlog⟩ := exists_nat_ge ((Real.log p₀⁻¹ + 2 * A) / Real.log 2)
  have hconstant := (div_le_iff₀ hℓ).1 hJlog
  let J₀ := N + Jcount + (6 + r) + d + Jlog
  have hNJ₀ : N ≤ J₀ := by dsimp [J₀]; omega
  have hApriori' : Apriori d C₀ (2^J₀) C₂ := fun n hn =>
    hApriori n (hNJ₀.trans ((Nat.lt_two_pow_self (n := J₀)).le.trans hn))
  have hδlt : c / (d : ℝ)^2 < 1 :=
    (div_lt_one (by positivity)).2 (hc_lt.trans_le (one_le_pow₀ hd₁))
  refine ⟨C₀, C₂, hC₀, hC₂, J₀, hApriori', hδlt, ?_⟩
  intro J hJ f hf b hb
  have hJlarge : N + Jcount + (6 + r) + d + Jlog ≤ J := hJ
  have he := (hApriori' (2^J) (Nat.pow_le_pow_right Nat.zero_lt_two hJ)).choose
  let s : GlobalScales d J r cH κ L C₀ := ⟨⟨by omega, hr⟩, hL, f, hf, b, hb, he⟩
  have hK : 0 < s.K := by
    change 1 ≤ (J - 6) / r
    apply (Nat.le_div_iff_mul_le (by omega)).2
    omega
  -- Use exactly the same eligibility witness and identify the exponent from eq:choices.
  have hδ : s.δ c₀ = c / (d : ℝ)^2 := by
    change c₀ * (cH.val * (κ.cStar / (C₁ * (d : ℝ)))^2) / r =
      (c₀ * cH.val * κ.cStar^2 / ((r : ℝ) * C₁^2)) / (d : ℝ)^2
    field_simp [hrpos.ne', hC₁pos.ne', hdpos.ne']
  have hmass : BadMass s c₀ = badMass hf b C₀ he (c / (d : ℝ)^2) := by
    unfold BadMass
    rw [hδ]
  have hbad := hfinalcount J (by omega) s hK
  have hconstantJ : Real.log p₀⁻¹ + 2 * A ≤ (J : ℝ) * Real.log 2 := by
    have hle : (Jlog : ℝ) ≤ J := by exact_mod_cast (show Jlog ≤ J by omega)
    exact hconstant.trans (mul_le_mul_of_nonneg_right hle hℓ.le)
  have hrnat : 0 < r := by omega
  have hdecay := finalcount_rhs_le hp₀ hrnat (show d ≤ J by omega)
    (scale_count_lower s.setup) hA hconstantJ
  rw [← hmass]
  apply hbad.trans
  simpa only [Nat.cast_add, Nat.cast_one, Nat.cast_pow, Nat.cast_ofNat, neg_mul] using hdecay

/-- The parameter choices in `eq:bad` and `eq:finalcount` give the polynomial bad-cell mass bound. -/
theorem polynomial_bad_mass :
    ∃ c : ℝ, 0 < c ∧ ∀ d : ℕ, 2 ≤ d →
      ∃ C₀ C₂ : ℝ, 0 < C₀ ∧ 0 < C₂ ∧ ∃ J₀ : ℕ,
        ∃ hA : Apriori d C₀ (2^J₀) C₂, c/(d:ℝ)^2 < 1 ∧
          ∀ (J : ℕ) (hJ : J₀ ≤ J) f (hf : Normalized f) (b : Reward d (2^J))
            (_hb : ∃ z, b z ≠ ⊥),
            badMass hf b C₀ ((hA (2^J) (Nat.pow_le_pow_right Nat.zero_lt_two hJ)).choose)
              (c/(d:ℝ)^2) ≤ ((2^J : ℕ) : ℝ)^(-2 : ℝ) :=
  polynomial_bad_mass_of_deps productive_pairs bad_path_mass

end

end VarianceBound.Fluctuation
