module

public import VarianceBound.Common.PlanDefs3
import VarianceBound.Core.PressureDifference
import VarianceBound.Core.RegularScale
import VarianceBound.Core.StopRate
import VarianceBound.Core.StoppedTransport
import VarianceBound.Core.TransferLawAux

@[expose] public section

open MeasureTheory Measure ProbabilityTheory Filter Set
open scoped BigOperators Classical ENNReal NNReal Topology

namespace VarianceBound.Fluctuation

noncomputable section

open TransferLaw

-- Preserve the named balance binders in the dependency statements.
set_option linter.unusedVariables false in
/-- The uniform estimates in `lem:small`. The inputs are `stopped_transport` and `successOutput_eq`, `regular_rates`,
`stop_rate`, and `small_jac` and `pressure_diff`. -/
theorem small_transfer_of_deps
    (h_stopped_transport : ∀ {d n : ℕ} {b : Reward d n} {hn : 1 ≤ n} {f : ℝ → ℝ}
      (hf : Normalized f) (c : Cell f b hn) (G : PairGeometry n),
    Nonempty (Transport hf c G) ∧ Subsingleton (Transport hf c G))
    (h_successOutput_eq : ∀ {d n : ℕ} {b : Reward d n} {hn : 1 ≤ n} {f : ℝ → ℝ}
      {hf : Normalized f} {c : Cell f b hn} {G : PairGeometry n}
    (τ : Transport hf c G) (t : ℝ) (w : U_success hf c G t),
    successOutput hf c G t w = (τ.T t w).val)
    (h_regular_rates : ∀ {cH : Ioo (0 : ℝ) 1} (hB : Balance cH),
    ∃ C : ℝ, 0 < C ∧ ∀ {d n : ℕ} {b : Reward d n} {hn : 1 ≤ n} {f : ℝ → ℝ}
      (hf : Normalized f) (c : Cell f b hn) (G : PairGeometry n)
      (ξ : ℝ), RegularAt hf.1 c G cH ξ →
      (∀ U ∈ Children G, A_D hf.1 c U ≤ C * A_D hf.1 c G.P) ∧
      (∀ U (hU : U ∈ Children G) U' (hU' : U' ∈ Children G) (hne : U ≠ U'),
        A_bal hf.1 c U U' (children_pairwise G hU hU' hne) ≤ ξ * A_D hf.1 c G.P) ∧
      A_bal hf.1 c G.D.toBlock G.E.toBlock G.disjoint ≤ ξ * A_D hf.1 c G.P)
    (h_stop_rate : ∀ {cH : Ioo (0 : ℝ) 1} (hB : Balance cH),
    ∃ C : ℝ, 0 < C ∧
      ∀ {d n : ℕ} {b : Reward d n} {hn : 1 ≤ n} {f : ℝ → ℝ}
        (hf : Normalized f) (c : Cell f b hn) (G : PairGeometry n) (ξ : ℝ),
        RegularAt hf.1 c G cH ξ →
        Filter.limsup (stopQuot hf c G) rightTime ≤ ((C*ξ*A_D hf.1 c G.P : ℝ) : EReal))
    (h_small_jac : ∀ {d n : ℕ} {b : Reward d n} {hn : 1 ≤ n} {f : ℝ → ℝ} (hf : Normalized f) (c : Cell f b hn) (G : PairGeometry n)
    (h : ℝ) (_hh : 0 < h),
    letI : Fact (LogConcaveDensity f) := ⟨hf.1.1⟩
    let m := ((Pπ c).restrict (U_success hf c G h)).comap Subtype.val
    let a := fun w : U_success hf c G h => |(R hf c G h w).toReal-1|
    Integrable a m ∧
      (∫ w, a w ∂m) ≤ 2 * U_bal hf.1 c G.D.toBlock G.E.toBlock G.disjoint h +
        mass (Pπ c) (U_success hf c G h)ᶜ + mass (Pπ c) (U_success hf c G (-h))ᶜ)
    (h_pressure_diff : ∀ {cH : Ioo (0 : ℝ) 1} (hB : Balance cH),
    ∃ C : ℝ, 0 < C ∧
    ∀ {d n : ℕ} {b : Reward d n} {hn : 1 ≤ n} {f : ℝ → ℝ}
      (hf : Normalized f) (c : Cell f b hn) (G : PairGeometry n) (ξ : ℝ),
      letI : Fact (LogConcaveDensity f) := ⟨hf.1.1⟩
      RegularAt hf.1 c G cH ξ →
      Integrable (pressureDiff hf c G) (Pπ c) ∧
        (∫ w, pressureDiff hf c G w ∂Pπ c) ≤ C*ξ*A_D hf.1 c G.P)
    {cH : Ioo (0 : ℝ) 1} (hB : Balance cH) :
    ∃ C : ℝ, 0 < C ∧
    ∀ {d n : ℕ} {b : Reward d n} {hn : 1 ≤ n} {f : ℝ → ℝ}
      (hf : Normalized f) (c : Cell f b hn) (G : PairGeometry n) (ξ : ℝ),
      RegularAt hf.1 c G cH ξ → SmallTransfer hf c G ξ C := by
  obtain ⟨Cs, hCs, hstop⟩ := h_stop_rate hB
  obtain ⟨Cp, hCp, hpressure⟩ := h_pressure_diff hB
  obtain ⟨_, _, hrates⟩ := h_regular_rates hB
  refine ⟨Cp + 2 + 2 * Cs, by positivity, ?_⟩
  intro d n b hn f hf c G ξ hreg
  let : Fact (LogConcaveDensity f) := ⟨hf.1.1⟩
  let «λ» := A_D hf.1 c G.P
  let P := Pπ c
  have hRatePos : 0 < «λ» := A_D_pos hf.1 c G.P
  have hξ := hreg.1
  let C := Cp + 2 + 2 * Cs
  have hCsC : Cs * ξ * «λ» ≤ C * ξ * «λ» := by
    have hc : Cs ≤ C := by dsimp [C]; linarith only [hCs, hCp]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc hξ.le) hRatePos.le
  have hCpC : Cp * ξ * «λ» ≤ C * ξ * «λ» := by
    have hc : Cp ≤ C := by dsimp [C]; linarith only [hCs]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc hξ.le) hRatePos.le
  -- The stopping and pressure estimates use the same regular pair and constant.
  have hstop' := hstop hf c G ξ hreg
  obtain ⟨hi, hp⟩ := hpressure hf c G ξ hreg
  refine ⟨hstop'.trans (EReal.coe_le_coe_iff.mpr hCsC), hi, hp.trans hCpC, ?_⟩
  intro t ht H hH
  obtain ⟨⟨τ⟩, _⟩ := h_stopped_transport hf c G
  have hbal := (hrates hf c G ξ hreg).2.2
  have hpeak (h : ℝ) (hh : 0 ≤ h) :
      U_bal hf.1 c G.D.toBlock G.E.toBlock G.disjoint h ≤ h * (ξ * «λ») := by
    let p := cellPDF hf.1 c
    let Ds := twoBlocks G.D.toBlock G.E.toBlock G.disjoint
    let hl := (record_pdf p (cell_pdf_lc hf.1 c) c.val Ds).2.1
    exact ((A_spec (recordPDF p c.val Ds) hl
      (balDir c.val G.D.toBlock G.E.toBlock G.disjoint)).2.2 h hh).trans
      (mul_le_mul_of_nonneg_left hbal hh)
  -- Allow arbitrary slack and use the stopping limsup at positive times.
  change |mass P (Subtype.val '' {w : U_success hf c G t | successOutput hf c G t w ∈ H}) -
    mass P H| ≤ C * t * ξ * «λ»
  simp only [h_successOutput_eq τ t]
  apply le_of_forall_pos_le_add
  intro ε hε
  have hδ : 0 < ε / (2 * t) := by positivity
  have hsmall : ∀ᶠ h in rightTime,
      stopQuot hf c G h < ((Cs * ξ * «λ» + ε / (2 * t) : ℝ) : EReal) :=
    eventually_lt_of_limsup_lt
      (hstop'.trans_lt (EReal.coe_lt_coe_iff.mpr (lt_add_of_pos_right _ hδ)))
  let step : ℕ → PosTime :=
    fun k => ⟨t / ((k : ℝ) + 1), div_pos ht (by positivity)⟩
  have hstep : Tendsto step atTop rightTime := by
    unfold rightTime
    apply tendsto_comap_iff.mpr
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, Eventually.of_forall fun k => (step k).property⟩
    change Tendsto (fun k : ℕ => t / ((k : ℝ) + 1)) atTop (𝓝 0)
    have hseq : Tendsto (fun k : ℕ => t / ((k + 1 : ℕ) : ℝ)) atTop (𝓝 0) :=
      (tendsto_const_div_atTop_nhds_zero_nat t).comp (tendsto_add_atTop_nat 1)
    simpa only [Nat.cast_add, Nat.cast_one] using hseq
  obtain ⟨k, hk⟩ := (hstep.eventually hsmall).exists
  let h := step k
  let m := k + 1
  have hm : 0 < m := Nat.succ_pos _
  have hmt : (m : ℝ) * h.val = t := by
    change (↑(k + 1) : ℝ) * (t / ((k : ℝ) + 1)) = t
    rw [Nat.cast_succ, mul_div_cancel₀ _ (by positivity)]
  have hstopReal : (mass P (U_success hf c G h.val)ᶜ +
      mass P (U_success hf c G (-h.val))ᶜ) / h.val < Cs * ξ * «λ» + ε / (2 * t) :=
    EReal.coe_lt_coe_iff.mp hk
  have hfail := (div_lt_iff₀ h.property).mp hstopReal
  -- The single-step variation is bounded by twice the balanced distance
  -- and at most twice the sum of the stopping masses.
  obtain ⟨hjacInt, hjac⟩ := h_small_jac hf c G h.val h.property
  let B := 2 * (h.val * (ξ * «λ»)) + 2 * ((Cs * ξ * «λ» + ε / (2 * t)) * h.val)
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hlocal : (Φ τ h.val P.toSignedMeasure - P.toSignedMeasure).variation univ ≤
      ENNReal.ofReal B := by
    refine (Φ_step_error τ h.val hjacInt).trans (ENNReal.ofReal_le_ofReal ?_)
    have hpeak' := hpeak h.val h.property.le
    have hforward : 0 ≤ mass P (U_success hf c G h.val)ᶜ := ENNReal.toReal_nonneg
    change (∫ w, |(R hf c G h.val w).toReal - 1|
        ∂successMeasure c _ (τ.measurable_U h.val)) ≤
      2 * U_bal hf.1 c G.D.toBlock G.E.toBlock G.disjoint h.val +
        mass P (U_success hf c G h.val)ᶜ + mass P (U_success hf c G (-h.val))ᶜ at hjac
    dsimp only [B]
    linarith only [hjac, hpeak', hforward, hfail]
  -- Iterate the contraction and identify the total time as t.
  have hiter := Φ_iterate_error τ h.property.le P.toSignedMeasure hlocal m hm
  rw [hmt, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg m)] at hiter
  have hreal : (m : ℝ) * B ≤ C * t * ξ * «λ» + ε := by
    calc
      (m : ℝ) * B = 2 * (ξ * «λ») * t + 2 * (Cs * ξ * «λ» + ε / (2 * t)) * t := by
        dsimp only [B]
        linear_combination (2 * (ξ * «λ») + 2 * (Cs * ξ * «λ» + ε / (2 * t))) * hmt
      _ = (2 + 2 * Cs) * t * ξ * «λ» + ε := by
        have hcancel : ε / (2 * t) * (2 * t) = ε := div_mul_cancel₀ _ (by positivity)
        linear_combination hcancel
      _ ≤ C * t * ξ * «λ» + ε := by
        have hcoef : 2 + 2 * Cs ≤ C := by dsimp [C]; linarith only [hCp]
        gcongr
  exact (Φ_event_error τ t P H hH (mul_nonneg (Nat.cast_nonneg m) hB) hiter).trans hreal

/-- One uniform constant gives the stopping, pressure and transfer-law estimates of `lem:small`. -/
theorem small_transfer {cH : Ioo (0 : ℝ) 1} (hB : Balance cH) :
    ∃ C : ℝ, 0 < C ∧
    ∀ {d n : ℕ} {b : Reward d n} {hn : 1 ≤ n} {f : ℝ → ℝ}
      (hf : Normalized f) (c : Cell f b hn) (G : PairGeometry n) (ξ : ℝ),
      RegularAt hf.1 c G cH ξ → SmallTransfer hf c G ξ C := by
  exact small_transfer_of_deps stopped_transport successOutput_eq regular_rates stop_rate
    small_jac pressure_diff hB

end

end VarianceBound.Fluctuation
