module

public import VarianceBound.Core.AprioriAux
public import VarianceBound.Comparison.CellAdapters
import Mathlib.MeasureTheory.Function.ConditionalExpectation.CondJensen
import VarianceBound.Core.SegmentTail
import VarianceBound.Core.ShortBlock

@[expose] public section

open MeasureTheory Measure ProbabilityTheory Set Filter
open scoped BigOperators ENNReal

namespace VarianceBound.Fluctuation

noncomputable section

variable {d n : ℕ} {f : ℝ → ℝ} {b : Reward d n} {hn : 1 ≤ n} {C₀ : ℝ}

/-- The largest conditional translation rate among eligible blocks in `eq:Apriori`. -/
def Amax (hf : OpenDensity f) (c : Cell f b hn) (C₀ : ℝ)
    (he : EligibleLengths C₀ n) : ℝ :=
  ((eligibleBlocks C₀ n).image (A_D hf c)).max'
    ((show (eligibleBlocks C₀ n).Nonempty from ⟨fullBlock hn, fullBlock_eligible hn he⟩).image _)

/-- The cell-weighted bound in `eq:Apriori` with one eligibility witness at each length. -/
def Apriori (d : ℕ) (C₀ : ℝ) (N : ℕ) (C₂ : ℝ) : Prop :=
  ∀ n ≥ N, ∃ he : EligibleLengths C₀ n,
    ∀ f (hf : Normalized f) (b : Reward d n) (_hb : ∃ z, b z ≠ ⊥),
      letI : Fact (LogConcaveDensity f) := ⟨hf.1.1⟩
      ∑ c : Cell f b (eligible_pos he),
        mass (μ f) (Strict f b c.val) * (Amax hf.1 c C₀ he)^2 ≤ C₂

/-- The rate thresholds on a strict cell in `eq:bad`, using the cutoff from `eq:Apriori`. -/
def badCell (hf : OpenDensity f) (c : Cell f b hn)
    (C₀ : ℝ) (he : EligibleLengths C₀ n) (δ : ℝ) : Prop :=
  (n : ℝ)^(-δ) ≤ A_D hf c (fullBlock hn) ∧
    Amax hf c C₀ he ≤ (n : ℝ)^δ

/-- The scored-law mass of the union of the strict cells satisfying `eq:bad`,
as bounded in `eq:finalcount`. -/
noncomputable def badMass (hf : Normalized f) (b : Reward d n) (C₀ : ℝ)
    (he : EligibleLengths C₀ n) (δ : ℝ) : ℝ :=
  letI : Fact (LogConcaveDensity f) := ⟨hf.1.1⟩
  mass (μ f) (⋃ c : {c : Cell f b (eligible_pos he) // badCell hf.1 c C₀ he δ},
    Strict f b c.val.val)

private theorem integrable_cond {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {g : Ω → ℝ} (hg : Integrable g μ) (E : Set Ω) : Integrable g (ProbabilityTheory.cond μ E) := by
  by_cases hE : μ E = 0
  · rw [cond_eq_zero_of_meas_eq_zero hE]
    exact integrable_zero_measure
  · exact hg.restrict.smul_measure (ENNReal.inv_ne_top.mpr hE)

variable [Fact (LogConcaveDensity f)]

private abbrev cubeCell (c : Cell f b hn) : Set (CubePositive d n f) :=
  (OnCube ∘ Subtype.val) ⁻¹' Strict f b c.val

private theorem measurableSet_cubeCell (hf : OpenDensity f) (c : Cell f b hn) :
    MeasurableSet (cubeCell c) :=
  measurable_cubeRestriction
    (cell_law (hb := ⟨c.val.val.endpoint, c.val.property.1⟩) hf c).1

private theorem cell_square_le (hf : Normalized f) (c : Cell f b hn)
    (hd : 2 ≤ d) (he : EligibleLengths C₀ n)
    (hX : MemLp (SegMax hd he) 2 (cubePositiveLaw d n f)) :
    let X := SegMax hd he
    let Pc := ProbabilityTheory.cond (cubePositiveLaw d n f) (cubeCell c)
    Integrable X Pc ∧ Integrable (fun w => (X w)^2) Pc ∧
      (Amax hf.1 c C₀ he)^2 ≤ ∫ w, (X w)^2 ∂Pc := by
  let X : CubePositive d n f → ℝ := SegMax hd he
  let E : Set (CubePositive d n f) := cubeCell c
  let Pc := ProbabilityTheory.cond (cubePositiveLaw d n f) E
  have hE : MeasurableSet E := measurableSet_cubeCell hf.1 c
  have hmass : cubePositiveLaw d n f E = μ f (Strict f b c.val) := cube_cell_mass hf.1 c
  have : IsProbabilityMeasure Pc :=
    cond_isProbabilityMeasure (by rw [hmass]; exact c.property.ne')
  have hXint : Integrable X Pc := integrable_cond (hX.integrable (by norm_num)) E
  have hXsq : Integrable (fun w => (X w)^2) Pc := integrable_cond hX.integrable_sq E
  refine ⟨hXint, hXsq, ?_⟩
  -- On the pulled-back strict cell, compare every short-block majorant to X.
  have hblock (D : Block n) (hD : D ∈ eligibleBlocks C₀ n) :
      A_D hf.1 c D ≤ ∫ w, X w ∂Pc := by
    have hlen : (3 : ℝ) ≤ D.length := he.1.trans (Finset.mem_filter.mp hD).2
    have hlen' : 3 ≤ D.length := by exact_mod_cast hlen
    obtain ⟨_, hInt, hRate⟩ := short_block_rate hf c D (by omega)
    let g : Ωπ c → ℝ := fun w => 2 * (D.length : ℝ) / T c D w
    let k : E → Ωπ c := fun w => ⟨OnCube w.val.val, w.property⟩
    have hpoint (w : E) : g (k w) ≤ X w.val :=
      (block_rate_le_segMax hd he c D hD w.val w.property).2
    have hLaw : MeasurePreserving k (Pc.comap Subtype.val) (Pπ c) :=
      cube_cell_law hf.1 c
    have hmajor : Integrable (fun w : E => X w.val) (Pc.comap Subtype.val) :=
      (integrableOn_iff_comap_subtypeVal hE).mp hXint.restrict
    calc
      A_D hf.1 c D ≤ ∫ w, g w ∂Pπ c := hRate
      _ = ∫ w : E, g (k w) ∂Pc.comap Subtype.val := by
        rw [← hLaw.map_eq, integral_map hLaw.measurable.aemeasurable]
        simpa only [hLaw.map_eq] using hInt.aestronglyMeasurable
      _ ≤ ∫ w : E, X w.val ∂Pc.comap Subtype.val :=
        integral_mono (hLaw.integrable_comp_of_integrable hInt) hmajor hpoint
      _ = ∫ w, X w ∂Pc := by
        rw [integral_subtype_comap hE]
        have hPcE : Pc.restrict E = Pc := by
          dsimp only [Pc, ProbabilityTheory.cond]
          rw [Measure.restrict_smul, Measure.restrict_restrict hE, inter_self]
        rw [hPcE]
  have hmax : Amax hf.1 c C₀ he ≤ ∫ w, X w ∂Pc := by
    apply Finset.max'_le
    intro a ha
    obtain ⟨D, hD, rfl⟩ := Finset.mem_image.mp ha
    exact hblock D hD
  have hmax_nonneg : 0 ≤ Amax hf.1 c C₀ he :=
    (A_D_pos hf.1 c (fullBlock hn)).le.trans
      (Finset.le_max' _ _ (Finset.mem_image_of_mem _ (fullBlock_eligible hn he)))
  -- Apply conditional Jensen at the trivial sigma algebra of the conditional law.
  have hJ := Integrable.norm_condExp_rpow_le (μ := Pc) (m := ⊥)
    (show (1 : ℝ) ≤ 2 by norm_num)
    (show Integrable (fun w => ‖X w‖ ^ (2 : ℝ)) Pc from by
      simpa only [Real.rpow_two, Real.norm_eq_abs, sq_abs] using hXsq)
  have hJ' : (∫ w, X w ∂Pc)^2 ≤ ∫ w, (X w)^2 ∂Pc := by
    simpa only [EventuallyLE, condExp_bot, Real.rpow_two, Real.norm_eq_abs, sq_abs,
      eventually_const] using hJ
  exact (pow_le_pow_left₀ hmax_nonneg hmax 2).trans hJ'

private theorem cube_cell_integral_sum (hf : OpenDensity f) (hb : ∃ z, b z ≠ ⊥)
    {g : CubePositive d n f → ℝ} (hg : Integrable g (cubePositiveLaw d n f)) :
    (∑ c : Cell f b hn, mass (μ f) (Strict f b c.val) *
      ∫ w, g w ∂ProbabilityTheory.cond (cubePositiveLaw d n f) (cubeCell c)) =
      ∫ w, g w ∂cubePositiveLaw d n f := by
  classical
  let : MeasurableSpace (Option (Cell f b hn)) := ⊤
  let cubeMeasure := cubePositiveLaw d n f
  let select (w : CubePositive d n f) : Option (Cell f b hn) :=
    if h : ∃ c : Cell f b hn, w ∈ cubeCell c then some h.choose else none
  -- Strict score comparisons make each some fiber exactly the corresponding cell.
  have hfiber (c : Cell f b hn) : select ⁻¹' {some c} = cubeCell c := by
    ext w
    change select w = some c ↔ w ∈ cubeCell c
    by_cases h : ∃ c : Cell f b hn, w ∈ cubeCell c
    · simp only [select, dite_eq_left h, Option.some.injEq]
      refine ⟨fun hEq => hEq ▸ h.choose_spec, fun hw => ?_⟩
      apply Subtype.ext
      by_contra hne
      exact (not_lt_of_gt (hw.2 _ hne)) (h.choose_spec.2 _ (Ne.symm hne))
    · simp only [select, dite_eq_right h, reduceCtorEq, false_iff]
      exact fun hw => h ⟨c, hw⟩
  have hnone : select ⁻¹' {none} = (⋃ c : Cell f b hn, cubeCell c)ᶜ := by
    ext w
    change select w = none ↔ w ∉ ⋃ c : Cell f b hn, cubeCell c
    rw [mem_iUnion]
    by_cases h : ∃ c : Cell f b hn, w ∈ cubeCell c
    · simp only [select, dite_eq_left h, reduceCtorEq, h, not_true_eq_false]
    · simp only [select, dite_eq_right h, h, not_false_eq_true]
  have hselect : Measurable select := measurable_to_countable' fun c => by
    cases c with
    | none => rw [hnone]; exact (MeasurableSet.iUnion (measurableSet_cubeCell hf)).compl
    | some c => rw [hfiber]; exact measurableSet_cubeCell hf c
  -- Pull the almost-sure strict partition back along the scored restriction.
  have hR : MeasurePreserving (OnCube ∘ Subtype.val) cubeMeasure (μ f) :=
    ⟨measurable_cubeRestriction, cubePositive_restriction⟩
  have hpartition := hR.quasiMeasurePreserving.ae (strict_partition (hn := hn) hb hf)
  have hnull : cubeMeasure (select ⁻¹' {none}) = 0 := by
    rw [hnone]
    refine compl_mem_ae_iff.mp (hpartition.mono fun _ ⟨c, hc, _⟩ => ?_)
    exact fun hw => hw (mem_iUnion.mpr ⟨c, hc⟩)
  -- Integrate the finite mixture and drop the null fiber.
  have hmix := sum_meas_smul_cond_fiber hselect cubeMeasure
  have hint (a : Option (Cell f b hn)) :
      Integrable g (cubeMeasure (select ⁻¹' {a}) • ProbabilityTheory.cond cubeMeasure (select ⁻¹' {a})) :=
    (integrable_cond hg _).smul_measure (measure_ne_top _ _)
  calc
    _ = ∑ a : Option (Cell f b hn), cubeMeasure.real (select ⁻¹' {a}) *
        ∫ w, g w ∂ProbabilityTheory.cond cubeMeasure (select ⁻¹' {a}) := by
      rw [Fintype.sum_option]
      simp only [measureReal_def, hnull, ENNReal.toReal_zero, zero_mul, zero_add, hfiber]
      apply Finset.sum_congr rfl
      intro c _
      rw [show cubeMeasure (cubeCell c) = μ f (Strict f b c.val) from cube_cell_mass hf c]
    _ = ∫ w, g w ∂cubeMeasure := by
      conv_rhs => rw [← hmix]
      rw [integral_finsetSum_measure (fun a _ => hint a)]
      simp only [integral_smul_measure, smul_eq_mul, measureReal_def]

/-- The dimension-dependent cutoff and second-moment bound in `eq:Apriori`. -/
theorem apriori_rates (d : ℕ) (hd : 2 ≤ d) :
    ∃ C₀ C₂ : ℝ, 0 < C₀ ∧ 0 < C₂ ∧ ∃ N : ℕ, Apriori d C₀ N C₂ := by
  -- Use the same cutoff and eligibility witness as the unconditional cube moment.
  obtain ⟨C₀, C₂, hC₀, hC₂, N, hN⟩ := segment_second_moment d hd
  refine ⟨C₀, C₂, hC₀, hC₂, N, fun n hn => ?_⟩
  obtain ⟨he, hmoment⟩ := hN n hn
  refine ⟨he, fun f hf b hb => ?_⟩
  let : Fact (LogConcaveDensity f) := ⟨hf.1.1⟩
  obtain ⟨hX, hC⟩ := hmoment f hf
  -- Average the conditional square bounds with their original cell masses.
  calc
    _ ≤ ∑ c : Cell f b (eligible_pos he), mass (μ f) (Strict f b c.val) *
        ∫ w, (SegMax hd he w)^2 ∂ProbabilityTheory.cond (cubePositiveLaw d n f) (cubeCell c) :=
      Finset.sum_le_sum fun c _ =>
        mul_le_mul_of_nonneg_left (cell_square_le hf c hd he hX).2.2 measureReal_nonneg
    _ = ∫ w, (SegMax hd he w)^2 ∂cubePositiveLaw d n f :=
      cube_cell_integral_sum hf.1 hb hX.integrable_sq
    _ ≤ C₂ := hC

end
end VarianceBound.Fluctuation
