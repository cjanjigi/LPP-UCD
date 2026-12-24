module

public import VarianceBound.Common.PlanDefs3

import VarianceBound.Core.CompulsoryVertex
import VarianceBound.Core.GoodScales
import VarianceBound.Core.MinimalFailure
import VarianceBound.Core.SurvivingScales
import VarianceBound.Fluctuation.Model.PathFacts

@[expose] public section

open MeasureTheory Measure ProbabilityTheory Set
open scoped BigOperators Classical

namespace VarianceBound.Fluctuation

noncomputable section

private theorem measurableSet_strictThrough {d n : ℕ} {b : Reward d n} {hn : 1 ≤ n}
    (π : Rep b hn) (x : Vertex d) : MeasurableSet {w | strictThrough b π x w} := by
  by_cases hπ : ∃ i : Fin n, π.val.vertex i.castSucc = x
  · let R := {ρ : Rep b hn // ρ ≠ π ∧ ∃ i : Fin n, ρ.val.vertex i.castSucc = x}
    have hscore (ρ : Rep b hn) : Measurable (score b ρ) :=
      (Finset.measurable_sum _ fun i _ => measurable_pi_apply (ρ.val.scoredSite i)).add_const _
    have heq : {w | strictThrough b π x w} = ⋂ ρ : R, {w | score b ρ.val w < score b π w} := by
      ext w
      simp only [mem_ofPred_eq, strictThrough, hπ, true_and, mem_iInter]
      exact ⟨fun h ρ => h ρ.val ρ.property.1 ρ.property.2,
        fun h ρ hne hvisit => h ⟨ρ, hne, hvisit⟩⟩
    rw [heq]
    exact MeasurableSet.iInter fun ρ => measurableSet_lt (hscore ρ.val) (hscore π)
  · have heq : {w | strictThrough b π x w} = ∅ := by
      ext w
      simp only [mem_ofPred_eq, strictThrough, hπ, false_and, mem_empty_iff_false]
    rw [heq]
    exact MeasurableSet.empty

set_option linter.unusedVariables false in
/-- The count in `eq:finalcount` bounds the unconditional mass of bad cells.
This core uses `good_scale_count`, `minimal_failure_count`,
`surviving_scales`, and `compulsory_mass_gain`. -/
theorem bad_path_mass_of_deps
    (h_good_scale_count :
      ∀ {cH : Ioo (0 : ℝ) 1} {κ : PairConstants} (hB : Balance cH)
        (hprod : ProductiveBound cH κ),
        ∃ c₀ : ℝ, 0 < c₀ ∧
        ∀ d : ℕ, 2 ≤ d → ∀ C₀ : ℝ, 0 < C₀ →
        ∀ r : ℕ, 10 ≤ r → ∀ L : ℝ, 1 ≤ L →
        ∃ J₀ : ℕ, 6 ≤ J₀ ∧ ∀ J ≥ J₀,
          ∀ (s : FixedScales d J r cH κ L) (he : EligibleLengths C₀ (2^J)),
            badCell s.normalized.1 s.cell C₀ he (c₀*s.params.gamma/r) →
            Integrable (fun z => ((s.good z.1 z.2).card : ℝ)) s.joint ∧
            κ.pStar * s.K / 4 ≤ ∫ z, ((s.good z.1 z.2).card : ℝ) ∂s.joint)
    (h_minimal_failure_count :
      ∀ {cH : Ioo (0 : ℝ) 1} {κ : PairConstants} (hB : Balance cH),
        ∃ r₀ : ℕ, 10 ≤ r₀ ∧ ∀ r ≥ r₀, ∀ d J L (s : FixedScales d J r cH κ L),
          MinimalMass s ≤ κ.pStar*s.K/8)
    (h_surviving_scales :
      ∀ {d J r : ℕ} {cH : Ioo (0 : ℝ) 1} {κ : PairConstants} {L : ℝ}
        (s : FixedScales d J r cH κ L) (hK : 0 < s.K)
        (hgoodInt : Integrable (fun z => ((s.good z.1 z.2).card : ℝ)) s.joint)
        (hgood : κ.pStar*s.K/4 ≤ ∫ z, ((s.good z.1 z.2).card : ℝ) ∂s.joint)
        (hmin : MinimalMass s ≤ κ.pStar*s.K/8),
        letI : Fact (LogConcaveDensity s.f) := ⟨s.normalized.1.1⟩
        ∃ o : Fin (2^J),
          mass (Pπ s.cell) {w | κ.pStar/16*s.K ≤ (s.survivor o w).card} ≥ κ.pStar/16 ∧
          ∀ w S, S ⊆ s.survivor o w → simultaneousSuccess s o w S)
    (h_compulsory_mass_gain :
      ∀ {d J r : ℕ} {cH : Ioo (0 : ℝ) 1} {κ : PairConstants} {L : ℝ}
        (s : FixedScales d J r cH κ L) (_hK : 0 < s.K) (o : Fin (2^J))
        (ho : letI : Fact (LogConcaveDensity s.f) := ⟨s.normalized.1.1⟩
          κ.pStar/16 ≤ mass (Pπ s.cell) {w | κ.pStar/16*s.K ≤ (s.survivor o w).card}),
        letI : Fact (LogConcaveDensity s.f) := ⟨s.normalized.1.1⟩
        let p₀ := κ.pStar/16
        let x := s.cell.val.val.vertex o.castSucc
        p₀ * mass (μ s.f) (Strict s.f s.b s.cell.val) ≤
          (2 : ℝ)^s.K * Real.exp (-κ.aStar*p₀*L*s.K) *
            mass (μ s.f) {w | strictThrough s.b s.cell.val x w})
    {cH : Ioo (0 : ℝ) 1} {κ : PairConstants}
    (hB : Balance cH) (hprod : ProductiveBound cH κ) :
    ∃ (c₀ : ℝ) (r₀ : ℕ), 0 < c₀ ∧ 10 ≤ r₀ ∧
    ∀ (d : ℕ), 2 ≤ d → ∀ C₀ : ℝ, 0 < C₀ →
    ∀ r : ℕ, r₀ ≤ r → ∀ L : ℝ, 1 ≤ L →
    ∃ J₀ : ℕ, 6 ≤ J₀ ∧ ∀ J ≥ J₀, ∀ s : GlobalScales d J r cH κ L C₀,
      0 < s.K →
      BadMass s c₀ ≤
        (κ.pStar/16)⁻¹ * ((2^J+1 : ℕ) : ℝ)^d * (2 : ℝ)^s.K *
          Real.exp (-κ.aStar*(κ.pStar/16)*L*s.K) := by
  -- Fix the common threshold and spacing before choosing the large-length cutoff.
  obtain ⟨c₀, hc₀, hgood_range⟩ := h_good_scale_count hB hprod
  obtain ⟨r₀, hr₀, hminimal⟩ := h_minimal_failure_count (κ := κ) hB
  refine ⟨c₀, r₀, hc₀, hr₀, fun d hd C₀ hC₀ r hr L hL => ?_⟩
  obtain ⟨J₀, hJ₀, hgood⟩ := hgood_range d hd C₀ hC₀ r (hr₀.trans hr) L hL
  refine ⟨J₀, hJ₀, fun J hJ s hK => ?_⟩
  let : Fact (LogConcaveDensity s.f) := ⟨s.normalized.1.1⟩
  let B := {c : Cell s.f s.b (eligible_pos s.eligible) //
    badCell s.normalized.1 c C₀ s.eligible (s.δ c₀)}
  let p₀ := κ.pStar / 16
  let gainBound := (2 : ℝ)^s.K * Real.exp (-κ.aStar*p₀*L*s.K)
  -- Apply the survivor bound and gain estimate at the same selected level of each bad cell.
  have hgain (c : B) : ∃ o : Fin (2^J),
      p₀ * mass (μ s.f) (Strict s.f s.b c.val.val) ≤ gainBound *
        mass (μ s.f) {w | strictThrough s.b c.val.val (c.val.val.val.vertex o.castSucc) w} := by
    obtain ⟨hInt, hCount⟩ := hgood J hJ (s.fixed c.val) s.eligible c.property
    obtain ⟨o, ho, _⟩ := h_surviving_scales (s.fixed c.val) hK hInt hCount
      (hminimal r hr d J L (s.fixed c.val))
    exact ⟨o, h_compulsory_mass_gain (s.fixed c.val) hK o ho⟩
  choose o ho using hgain
  let x (c : B) : BoxVertex d (2^J) := cubeSite (c.val.val.val.scoredSite (o c))
  let E (c : B) : Set (W d (2^J)) := {w | strictThrough s.b c.val.val (x c).val w}
  -- The bad cells are disjoint global strict-winner events.
  have hbad : BadMass s c₀ = ∑ c : B, mass (μ s.f) (Strict s.f s.b c.val.val) := by
    change mass (μ s.f) (⋃ c : B, Strict s.f s.b c.val.val) = _
    apply measureReal_iUnion_fintype
    · intro c c' hne
      have hRep : c.val.val ≠ c'.val.val := fun h => hne (Subtype.ext (Subtype.ext h))
      refine Set.disjoint_left.mpr fun w hw hw' => ?_
      exact (not_lt_of_gt (hw.2 _ hRep.symm)) (hw'.2 _ hRep)
    · intro c
      exact (cell_law (hb := s.reward_finite) s.normalized.1 c.val).1
    · exact fun c => measure_ne_top (μ s.f) (Strict s.f s.b c.val.val)
  -- At each vertex the strict-through events are disjoint and have total mass at most one.
  have hfiber (v : BoxVertex d (2^J)) :
      ∑ c ∈ Finset.univ.filter (fun c : B => x c = v), mass (μ s.f) (E c) ≤ 1 := by
    calc
      _ ≤ (μ s.f).real univ := by
        apply sum_measureReal_le_measureReal_univ
        · exact fun c _ => measurableSet_strictThrough c.val.val (x c).val
        · intro c hc c' hc' hne
          have hx : (x c).val = (x c').val :=
            congrArg Subtype.val ((Finset.mem_filter.mp hc).2.trans (Finset.mem_filter.mp hc').2.symm)
          have hRep : c.val.val ≠ c'.val.val := fun h => hne (Subtype.ext (Subtype.ext h))
          refine Set.disjoint_left.mpr fun w (hw : strictThrough s.b c.val.val (x c).val w)
            (hw' : strictThrough s.b c'.val.val (x c').val w) => ?_
          rw [← hx] at hw'
          exact (not_lt_of_gt (hw.2 _ hRep.symm hw'.1)) (hw'.2 _ hRep hw.1)
      _ ≤ 1 := measureReal_le_one
  -- Group the compulsory masses by their chosen vertex and apply the box vertex count.
  have hvertex : Fintype.card (BoxVertex d (2^J)) ≤ (2^J+1)^d := by
    simpa only [Nat.card_eq_fintype_card] using (vertex_count (d := d) (n := 2^J))
  have hsum : (∑ c : B, mass (μ s.f) (E c)) ≤ ((2^J+1 : ℕ) : ℝ)^d := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := x) (t := Finset.univ)
      (fun c _ => Finset.mem_univ (x c))]
    calc
      _ ≤ ∑ _v : BoxVertex d (2^J), (1 : ℝ) := Finset.sum_le_sum fun v _ => hfiber v
      _ = (Fintype.card (BoxVertex d (2^J)) : ℝ) := by simp
      _ ≤ ((2^J+1 : ℕ) : ℝ)^d := by exact_mod_cast hvertex
  -- Sum the gain estimates and divide by the positive survivor probability threshold.
  have hgain_nonneg : 0 ≤ gainBound :=
    mul_nonneg (pow_nonneg (by norm_num) _) (Real.exp_pos _).le
  have hscaled : p₀ * BadMass s c₀ ≤ gainBound * ((2^J+1 : ℕ) : ℝ)^d := by
    calc
      _ = ∑ c : B, p₀ * mass (μ s.f) (Strict s.f s.b c.val.val) := by
        rw [hbad, Finset.mul_sum]
      _ ≤ ∑ c : B, gainBound * mass (μ s.f) (E c) := Finset.sum_le_sum fun c _ => ho c
      _ = gainBound * ∑ c : B, mass (μ s.f) (E c) := (Finset.mul_sum ..).symm
      _ ≤ _ := mul_le_mul_of_nonneg_left hsum hgain_nonneg
  have hp₀ : 0 < p₀ := div_pos κ.pStar_pos (by norm_num)
  calc
    BadMass s c₀ ≤ gainBound * ((2^J+1 : ℕ) : ℝ)^d / p₀ :=
      (le_div_iff₀ hp₀).2 (by simpa only [mul_comm (BadMass s c₀) p₀] using hscaled)
    _ = _ := by simp only [div_eq_mul_inv, p₀, gainBound, mul_assoc, mul_left_comm, mul_comm]

section

variable {cH : Ioo (0 : ℝ) 1} {κ : PairConstants}

/-- With the common cutoff and spacing, `eq:finalcount` bounds the unconditional mass of bad cells. -/
theorem bad_path_mass (hB : Balance cH) (hprod : ProductiveBound cH κ) :
    ∃ (c₀ : ℝ) (r₀ : ℕ), 0 < c₀ ∧ 10 ≤ r₀ ∧
    ∀ (d : ℕ), 2 ≤ d → ∀ C₀ : ℝ, 0 < C₀ →
    ∀ r : ℕ, r₀ ≤ r → ∀ L : ℝ, 1 ≤ L →
    ∃ J₀ : ℕ, 6 ≤ J₀ ∧ ∀ J ≥ J₀, ∀ s : GlobalScales d J r cH κ L C₀,
      0 < s.K →
      BadMass s c₀ ≤
        (κ.pStar/16)⁻¹ * ((2^J+1 : ℕ) : ℝ)^d * (2 : ℝ)^s.K *
          Real.exp (-κ.aStar*(κ.pStar/16)*L*s.K) :=
  bad_path_mass_of_deps good_scale_count minimal_failure_count surviving_scales
    compulsory_mass_gain hB hprod

end

end

end VarianceBound.Fluctuation
