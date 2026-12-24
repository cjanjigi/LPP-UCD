module

public import VarianceBound.Common.PlanDefs2
public import VarianceBound.Core.Pressure
import Mathlib.Algebra.Order.Star.Int
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.MeasureTheory.Measure.Haar.Unique

@[expose] public section

open MeasureTheory Measure Filter Set
open scoped BigOperators Classical ENNReal Topology

namespace VarianceBound.Fluctuation

noncomputable section

variable {d n : ℕ} {b : Reward d n} {hn : 1 ≤ n} {π : Rep b hn} {f : ℝ → ℝ}

section Pressure

variable (hf : Normalized f)

/-- The paired log-kernel increment in `eq:firsthit` is bounded below by
integrating the pressure difference from `eq:productive`. -/
theorem firstHit_pair_log_bound (D E : LocalBlock π) (eD : Ext D) (eE : Ext E)
    (sD sE t B : ℝ) (ht : 0 ≤ t) :
    letI : Fact (LogConcaveDensity f) := ⟨hf.1.1⟩
    ∀
    (hD : ∀ v ∈ Icc 0 t, 0 < k f D eD (sD - v))
    (hE : ∀ v ∈ Icc 0 t, 0 < k f E eE (sE + v)),
    (∀ v (hv : v ∈ Icc 0 t),
      -B ≤ ψ hf D eD ⟨sD - v, hD v hv⟩ - ψ hf E eE ⟨sE + v, hE v hv⟩) →
    -B * t ≤
      (Real.log (k f D eD (sD - t)) - Real.log (k f D eD sD)) +
      (Real.log (k f E eE (sE + t)) - Real.log (k f E eE sE)) := by
  let : Fact (LogConcaveDensity f) := ⟨hf.1.1⟩
  intro hD hE hP
  let LD := Real.log ∘ k f D eD
  let LE := Real.log ∘ k f E eE
  have h0 : (0 : ℝ) ∈ Icc 0 t := ⟨le_rfl, ht⟩
  have hT : t ∈ Icc 0 t := ⟨ht, le_rfl⟩
  have hd0 : 0 < k f D eD sD := by simpa using hD 0 h0
  have he0 : 0 < k f E eE sE := by simpa using hE 0 h0
  -- Absolute continuity gives integrable derivatives on the two sum intervals.
  obtain ⟨acD, aeD⟩ := (pressure_ac hf D).2 eD
    ⟨sD - t, hD t hT⟩ ⟨sD, hd0⟩ (show sD - t ≤ sD by linarith)
  obtain ⟨acE, aeE⟩ := (pressure_ac hf E).2 eE
    ⟨sE, he0⟩ ⟨sE + t, hE t hT⟩ (show sE ≤ sE + t by linarith)
  let pD := fun v => deriv LD (sD - v)
  let pE := fun v => deriv LE (sE + v)
  have intD : IntervalIntegrable pD volume 0 t := by
    simpa only [pD, sub_self, sub_sub_cancel] using
      (acD.intervalIntegrable_deriv.comp_sub_left sD).symm
  have intE : IntervalIntegrable pE volume 0 t := by
    simpa only [pE, sub_self, add_sub_cancel_left] using
      acE.intervalIntegrable_deriv.comp_add_left sE
  -- Reflection and translation transfer the derivative laws to elapsed time.
  have db := ((volume : Measure ℝ).measurePreserving_sub_left sD).quasiMeasurePreserving.ae
    ((ae_restrict_iff' measurableSet_Icc).1 aeD)
  have eb := (measurePreserving_add_left (volume : Measure ℝ) sE).quasiMeasurePreserving.ae
    ((ae_restrict_iff' measurableSet_Icc).1 aeE)
  have hLower : ∀ᵐ v ∂volume.restrict (Icc 0 t), -B ≤ pE v - pD v := by
    apply (ae_restrict_iff' measurableSet_Icc).2
    filter_upwards [db, eb] with v dv ev hv
    obtain ⟨_, hd⟩ := dv (show sD - v ∈ Icc (sD - t) sD from
      ⟨by linarith [hv.2], by linarith [hv.1]⟩)
    obtain ⟨_, he⟩ := ev (show sE + v ∈ Icc sE (sE + t) from
      ⟨by linarith [hv.1], by linarith [hv.2]⟩)
    change -B ≤ deriv LE (sE + v) - deriv LD (sD - v)
    rw [he.deriv, hd.deriv]
    linarith only [hP v hv]
  -- Integrate the lower bound and recover both log increments by the fundamental theorem.
  have hIntegral := intervalIntegral.integral_mono_ae_restrict ht
    (intervalIntegrable_const (c := -B)) (intE.sub intD) hLower
  rw [intervalIntegral.integral_sub intE intD, intervalIntegral.integral_const,
    sub_zero, smul_eq_mul] at hIntegral
  have hId : (∫ v in (0 : ℝ)..t, pD v) = LD sD - LD (sD - t) := by
    simp only [pD, intervalIntegral.integral_comp_sub_left, sub_zero]
    exact acD.integral_deriv_eq_sub
  have hIe : (∫ v in (0 : ℝ)..t, pE v) = LE (sE + t) - LE sE := by
    simp only [pE, intervalIntegral.integral_comp_add_left, add_zero]
    exact acE.integral_deriv_eq_sub
  rw [hId, hIe] at hIntegral
  change -B * t ≤ (LD (sD - t) - LD sD) + (LE (sE + t) - LE sE)
  nlinarith only [hIntegral]

end Pressure

section Scales

variable {J r : ℕ} {cH : Ioo (0 : ℝ) 1} {κ : PairConstants} {L : ℝ}
  {s : FixedScales d J r cH κ L} {o : Fin (2^J)}

/-- The endpoint bounds `eq:ends` put a level of the tying interval outside
each active buffer, giving the prefix, suffix and whole-block cases of
`lift-exterior` used in `eq:firsthit`. -/
theorem firstHit_outside_buffers {i k j : Fin s.K} (hik : i < k) (hij : i ≤ j)
    (hj : s.setup.InMiddle j o) {g : Exc s.cell.val} (hg : g ∈ tyingFamily s o i k) :
    ¬ I g ⊆ s.setup.activeBuffers j o hj := by
  obtain ⟨a, z, ha, hz, hleft, hright⟩ := (Finset.mem_filter.mp hg).2
  let m := s.setup.m j
  let base : ℤ := (o.val / m : ℕ)
  have hm : 0 < m := by dsimp [m, ScaleSetup.m]; positivity
  have hbase : base * (m : ℤ) ≤ o.val := by
    dsimp [base]
    exact_mod_cast Nat.div_mul_le_self o.val m
  have hmark : (o.val : ℤ) < base * (m : ℤ) + m := by
    dsimp [base]
    exact_mod_cast (show o.val < o.val / m * m + m by
      have := Nat.mod_lt o.val hm
      have := Nat.mod_add_div o.val m
      rw [Nat.mul_comm m] at this
      omega)
  have hsep (l : Fin s.K) (hil : i < l) : 5 * s.setup.m i ≤ s.setup.m l := by
    change 5 * (2^r)^(i.val+1) ≤ (2^r)^(l.val+1)
    have hr : 5 ≤ (2^r : ℕ) :=
      (by norm_num : 5 ≤ (2^10 : ℕ)).trans (Nat.pow_le_pow_right (by decide) s.setup.ten_le)
    calc
      _ ≤ (2^r)^(i.val+1) * (2^r) := by
        rw [Nat.mul_comm 5]
        exact Nat.mul_le_mul_left _ hr
      _ = (2^r)^(i.val+1+1) := (pow_succ _ (i.val + 1)).symm
      _ ≤ _ := Nat.pow_le_pow_right (by positivity) (by
        change i.val < l.val at hil
        omega)
  intro hsub
  rcases lt_or_eq_of_le hij with hij' | rfl
  · have hma : (5 : ℤ) * s.setup.m i ≤ m := by exact_mod_cast hsep j hij'
    have hm' : (0 : ℤ) < m := by exact_mod_cast hm
    have hmem := hsub ha.1
    change a ∈ Finset.univ.filter _ at hmem
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hmem
    change (base + 2) * m ≤ (a.val : ℤ) ∧ (a.val : ℤ) < (base + 5) * m ∨
      (base - 4) * m ≤ (a.val : ℤ) ∧ (a.val : ℤ) < (base - 1) * m at hmem
    obtain ⟨hl, hr⟩ := abs_le.mp hleft
    rcases hmem with h | h <;> linarith only [h.1, h.2, hl, hr, hbase, hmark, hma, hm']
  · have hmk : (5 : ℤ) * m ≤ s.setup.m k := by exact_mod_cast hsep k hik
    have hm' : (0 : ℤ) < m := by exact_mod_cast hm
    have hz' : (o.val : ℤ) + 2 * s.setup.m k ≤ z.val := by exact_mod_cast hright
    have hmem := hsub hz.1
    change z ∈ Finset.univ.filter _ at hmem
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hmem
    change (base + 2) * m ≤ (z.val : ℤ) ∧ (z.val : ℤ) < (base + 5) * m ∨
      (base - 4) * m ≤ (z.val : ℤ) ∧ (z.val : ℤ) < (base - 1) * m at hmem
    rcases hmem with h | h <;> linarith only [h.2, hbase, hmk, hz', hm']

end Scales

/-- The mesh point immediately preceding the positive tie time in `eq:firsthit`.
The ceiling convention also selects the previous point for a tie on the grid. -/
theorem firstHit_mesh {N : ℕ} (hN : 0 < N) (u : Ioc (0 : ℝ) 1) :
    ∃ l : Fin N, (l.val : ℝ) / N < u.val ∧ u.val - l.val / N ≤ 1 / N := by
  have hNp : (0 : ℝ) < N := by exact_mod_cast hN
  let q := ⌈u.val * N⌉₊
  have hq : 0 < q := Nat.ceil_pos.mpr (mul_pos u.property.1 hNp)
  have hqN : q ≤ N := Nat.ceil_le.mpr (by nlinarith [u.property.2])
  obtain ⟨l, hl⟩ := Nat.exists_eq_succ_of_ne_zero hq.ne'
  refine ⟨⟨l, by omega⟩, (div_lt_iff₀ hNp).2 (Nat.lt_ceil.mp ?_), ?_⟩
  · change l < q
    omega
  · have h := Nat.le_ceil (u.val * N)
    change u.val * N ≤ (q : ℝ) at h
    rw [hl, Nat.cast_succ] at h
    apply (le_div_iff₀ hNp).2
    rw [sub_mul, div_mul_cancel₀ _ hNp.ne']
    linarith

section Transport

variable {Jx : Type*} [Fintype Jx]

/-- The image law of `eq:jac` transfers the lower density-ratio bound of
`eq:firsthit` to probability on the same strict cell. -/
theorem firstHit_transfer (hf : Normalized f) (c : Cell f b hn)
    (M : MoveFamily c.val Jx) (τ : ProductTransport hf M univ)
    (H B : Set (Ωπ c)) (hH : MeasurableSet H) (hB : MeasurableSet B) (E : ℝ)
    (hratio : ∀ w : M.source hf univ, w.val ∈ incl c '' H →
      ENNReal.ofReal (Real.exp (-E)) ≤ M.ratio hf ⟨w.val, w.property.2⟩) :
    letI : Fact (LogConcaveDensity f) := ⟨hf.1.1⟩
    mass (Pπ c) {w | ∃ z : M.source hf univ, z.val = w.val ∧
      w ∈ H ∧ M.output hf z ∈ incl c '' B} ≤
      Real.exp E * mass (Pπ c) B := by
  let : Fact (LogConcaveDensity f) := ⟨hf.1.1⟩
  let A : Set (M.source hf univ) :=
    Subtype.val ⁻¹' (incl c '' H) ∩
      (fun w => (τ.equiv w).val) ⁻¹' (incl c '' B)
  let C := {w : Ωπ c | ∃ z : M.source hf univ, z.val = w.val ∧
    w ∈ H ∧ M.output hf z ∈ incl c '' B}
  have hStrict := (cell_law (hb := ⟨c.val.val.endpoint, c.val.property.1⟩) hf.1 c).1
  have hc := MeasurableEmbedding.subtypeVal hStrict
  have hs : MeasurableEmbedding (Subtype.val : M.source hf univ → W d n) :=
    MeasurableEmbedding.subtypeVal τ.measurable_source
  have hA : MeasurableSet A := (hc.measurableSet_image.mpr hH).preimage measurable_subtypeVal |>.inter
    ((hc.measurableSet_image.mpr hB).preimage (measurable_subtypeVal.comp τ.equiv.measurable))
  have hCA : incl c '' C = Subtype.val '' A := by
    ext x
    constructor
    · rintro ⟨w, ⟨z, hz, hw, hb⟩, rfl⟩
      exact ⟨z, ⟨⟨w, hw, hz.symm⟩, by simpa only [mem_preimage, τ.map_eq] using hb⟩, hz⟩
    · rintro ⟨z, ⟨⟨w, hw, hz⟩, hb⟩, rfl⟩
      exact ⟨w, ⟨z, hz.symm, hw, by simpa only [mem_preimage, τ.map_eq] using hb⟩, hz⟩
  have himage : Subtype.val '' (τ.equiv '' A) ⊆ incl c '' B := by
    rintro x ⟨_, ⟨z, hz, rfl⟩, rfl⟩
    exact hz.2
  -- Integrate on the measurable preimage of the near-tie event in the product chart.
  have hlower : ENNReal.ofReal (Real.exp (-E)) * μ f (incl c '' C) ≤ μ f (incl c '' B) := by
    calc
      _ = ∫⁻ _ in A, ENNReal.ofReal (Real.exp (-E)) ∂M.sourceMeasure hf univ := by
        rw [lintegral_const, Measure.restrict_apply_univ, MoveFamily.sourceMeasure,
          (hs.comap_apply (μ f) A), hCA]
      _ ≤ ∫⁻ w in A, M.ratio hf ⟨w.val, w.property.2⟩ ∂M.sourceMeasure hf univ :=
        lintegral_mono_ae ((ae_restrict_iff' hA).2
          (Eventually.of_forall fun x hx => hratio x hx.1))
      _ = μ f (Subtype.val '' (τ.equiv '' A)) := (τ.image_law A hA).symm
      _ ≤ _ := measure_mono himage
  -- The identical conditioning factor occurs on input and output.
  have hcond : ENNReal.ofReal (Real.exp (-E)) * Pπ c C ≤ Pπ c B := by
    simp only [Pπ, smul_apply, smul_eq_mul, hc.comap_apply]
    rw [mul_left_comm]
    exact mul_le_mul_right hlower _
  have hp := ENNReal.toReal_mono (measure_ne_top (Pπ c) B) hcond
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_pos _).le, Real.exp_neg] at hp
  exact (inv_mul_le_iff₀ (Real.exp_pos E)).1 hp

end Transport

end

end VarianceBound.Fluctuation
