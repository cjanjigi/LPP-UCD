module

public import VarianceBound.Comparison.CellAdapters
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.MeasureTheory.Measure.RegularityCompacts
import Mathlib.Probability.Independence.Integration
import Mathlib.Topology.UniformSpace.Uniformizable
import VarianceBound.Comparison.SmoothTests
import VarianceBound.Core.SegmentTailAux
import VarianceBound.Core.ShortBlockAux
import VarianceBound.Core.Survival
import VarianceBound.Fluctuation.Model.Excursion
import VarianceBound.Fluctuation.Model.ExcursionAux

@[expose] public section

open MeasureTheory Measure ProbabilityTheory Set Filter
open scoped BigOperators ENNReal Topology ContDiff

namespace VarianceBound.Fluctuation

noncomputable section

variable {d n : ℕ} {b : Reward d n} {hn : 1 ≤ n} {f : ℝ → ℝ}
  [Fact (LogConcaveDensity f)]

private theorem shortBlock_site_level {π ρ : Path (0 : Vertex d) n} {i j : Fin n}
    (h : π.scoredSite i = ρ.scoredSite j) : i = j :=
  Fin.ext ((scoredSite_level π i).symm.trans
    ((congrArg (fun x : Site d n => level x.val) h).trans (scoredSite_level ρ j)))

private theorem shortBlock_cell_law (hf : OpenDensity f) (c : Cell f b hn) :
    MeasurableSet (Strict f b c.val) ∧
      (Pπ c).map (incl c) = volume.withDensity (pπ c) :=
  let h := cell_law (hb := ⟨c.val.val.endpoint, c.val.property.1⟩) hf c
  ⟨h.1, h.2.1⟩

private theorem shortBlock_map_incl (hf : OpenDensity f) (c : Cell f b hn) :
    (Pπ c).map (incl c) =
      (μ f (Strict f b c.val))⁻¹ • (μ f).restrict (Strict f b c.val) := by
  rw [Pπ, incl, Measure.map_smul _ measurable_subtypeVal.aemeasurable,
    map_comap_subtypeVal (shortBlock_cell_law hf c).1]

private theorem shortBlock_integral_cell (hf : OpenDensity f) (c : Cell f b hn)
    {g : W d n → ℝ} (hg : Measurable g) (hgI : IntegrableOn g (Strict f b c.val) (μ f)) :
    Integrable (g ∘ incl c) (Pπ c) ∧
    (∫ w, g (incl c w) ∂Pπ c) =
      ((μ f (Strict f b c.val))⁻¹).toReal * ∫ w in Strict f b c.val, g w ∂μ f := by
  have hmap := shortBlock_map_incl hf c
  have hint : Integrable g ((Pπ c).map (incl c)) := by
    rw [hmap]
    exact hgI.smul_measure (ENNReal.inv_ne_top.mpr c.property.ne')
  refine ⟨hint.comp_aemeasurable measurable_subtypeVal.aemeasurable, ?_⟩
  rw [← integral_map (show Measurable (incl c) from measurable_subtypeVal).aemeasurable
    hg.aestronglyMeasurable, hmap, integral_smul_measure, smul_eq_mul]

private def blockSurvival (π : Rep b hn) (s : Finset (Fin n)) (w : W d n) : ℝ :=
  ∑ i ∈ s, Q f (w (π.val.scoredSite i))

private theorem measurable_blockSurvival (π : Rep b hn) (s : Finset (Fin n)) :
    Measurable (blockSurvival (f := f) π s) :=
  Finset.measurable_sum _ fun _ _ => measurable_Q.comp (measurable_pi_apply _)

private theorem blockSurvival_nonneg (π : Rep b hn) (s : Finset (Fin n)) (w : W d n) :
    0 ≤ blockSurvival (f := f) π s w :=
  Finset.sum_nonneg fun _ _ => measureReal_nonneg

private theorem shortBlock_inv_integrable (hf : OpenDensity f) (c : Cell f b hn)
    (D : Block n) (hD : 2 ≤ D.length) :
    (∀ w : Ωπ c, 0 < T c D w) ∧
      Integrable (fun w => (2 * (D.length : ℝ)) / T c D w) (Pπ c) := by
  obtain ⟨i, j, hi, hj, hij⟩ := Finset.one_lt_card_iff.mp (show 1 < D.levels.card from hD)
  let X (i : Fin n) (w : W d n) := Q f (w (c.val.val.scoredSite i))
  have hpos (w : Ωπ c) : 0 < T c D w :=
    Finset.sum_pos (fun _ _ => Q_pos_on_support hf (w.property.1 _)) ⟨i, hi⟩
  -- Two different scored sites have independent uniform survival coordinates.
  let p (u : ℝ) := u ^ (-(1 / 2) : ℝ)
  have hp : Measurable p := measurable_id.pow_const _
  have hpow : IntegrableOn p (Ioo (0 : ℝ) 1) :=
    (intervalIntegral.integrableOn_Ioo_rpow_iff zero_lt_one).mpr (by norm_num)
  have hInt (i : Fin n) : Integrable (p ∘ X i) (μ f : Measure (W d n)) := by
    have hQ : MeasurePreserving (Q f) (μf f) (volume.restrict (Ioo (0 : ℝ) 1)) :=
      ⟨measurable_Q, survival_uniform hf.1⟩
    exact (((hQ.comp (measurePreserving_eval (fun _ : Site d n => μf f) _)).integrable_comp
      hp.aestronglyMeasurable).mpr hpow)
  have hInd : IndepFun (p ∘ X i) (p ∘ X j) (μ f) := (iIndepFun_pi (μ := fun _ : Site d n => μf f)
    (X := fun _ => p ∘ Q f) (fun _ => (hp.comp measurable_Q).aemeasurable)).indepFun
    (fun h => hij (shortBlock_site_level h))
  have hMajor : Integrable (fun w : W d n => (D.length : ℝ) * (p (X i w) * p (X j w)))
      (μ f) := (hInd.integrable_mul (hInt i) (hInt j)).const_mul _
  have hMajorCell := (hMajor.integrableOn (s := Strict f b c.val)).smul_measure
    (ENNReal.inv_ne_top.mpr c.property.ne')
  rw [← shortBlock_map_incl hf c] at hMajorCell
  let G (w : Ωπ c) := (D.length : ℝ) * (p (X i w.val) * p (X j w.val))
  have hG : Integrable G (Pπ c) :=
    hMajorCell.comp_aemeasurable measurable_subtypeVal.aemeasurable
  refine ⟨hpos, hG.mono' ?_ (ae_of_all _ fun w => ?_)⟩
  · exact (measurable_const.div
      ((measurable_blockSurvival c.val D.levels).comp measurable_subtypeVal)).aestronglyMeasurable
  -- The arithmetic–geometric mean bounds the reciprocal by integrable powers.
  have hi0 : 0 < X i w.val := Q_pos_on_support hf (w.property.1 _)
  have hj0 : 0 < X j w.val := Q_pos_on_support hf (w.property.1 _)
  have hpair : ({i, j} : Finset (Fin n)) ⊆ D.levels := by
    intro a ha
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha
    exact ha.elim (fun h => h ▸ hi) (fun h => h ▸ hj)
  have hsum : X i w.val + X j w.val ≤ T c D w := by
    calc
      _ = ∑ a ∈ ({i, j} : Finset (Fin n)), X a w.val := (Finset.sum_pair hij).symm
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hpair (fun _ _ _ => measureReal_nonneg)
  have hroot : 2 * (Real.sqrt (X i w.val) * Real.sqrt (X j w.val)) ≤ X i w.val + X j w.val := by
    nlinarith only [sq_nonneg (Real.sqrt (X i w.val) - Real.sqrt (X j w.val)),
      Real.sq_sqrt hi0.le, Real.sq_sqrt hj0.le]
  have hsqrt : 0 < Real.sqrt (X i w.val) * Real.sqrt (X j w.val) :=
    mul_pos (Real.sqrt_pos.2 hi0) (Real.sqrt_pos.2 hj0)
  rw [Real.norm_of_nonneg (div_nonneg (by positivity) (hpos w).le)]
  change _ ≤ (D.length : ℝ) * (p (X i w.val) * p (X j w.val))
  simp only [p, Real.rpow_neg hi0.le, Real.rpow_neg hj0.le, ← Real.sqrt_eq_rpow]
  rw [← mul_inv, ← div_eq_mul_inv]
  rw [div_le_div_iff₀ (hpos w) hsqrt]
  calc
    _ = (D.length : ℝ) * (2 * (Real.sqrt (X i w.val) * Real.sqrt (X j w.val))) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (hroot.trans hsum) (by positivity)

private theorem gap_update_original (π : Rep b hn) (g : Exc π) (i : Fin n)
    (w : W d n) (x : ℝ) :
    gap g (Function.update w (π.val.scoredSite i) x) =
      gap g (Function.update w (π.val.scoredSite i) 0) + if i ∈ I g then x else 0 := by
  classical
  rw [excursion_gap_sum g (Function.update w (π.val.scoredSite i) x),
    excursion_gap_sum g (Function.update w (π.val.scoredSite i) 0)]
  have hout (j : Fin n) (hj : j ∈ I g) : g.val.val.scoredSite j ≠ π.val.scoredSite i := by
    intro h
    obtain rfl := shortBlock_site_level h
    exact ((mem_excursion_levels g j).mp hj) h.symm
  have hterm (j : Fin n) (hj : j ∈ I g) :
      Function.update w (π.val.scoredSite i) x (π.val.scoredSite j) -
        Function.update w (π.val.scoredSite i) x (g.val.val.scoredSite j) =
      (Function.update w (π.val.scoredSite i) 0 (π.val.scoredSite j) -
        Function.update w (π.val.scoredSite i) 0 (g.val.val.scoredSite j)) +
        if j = i then x else 0 := by
    rw [Function.update_of_ne (hout j hj), Function.update_of_ne (hout j hj)]
    by_cases hji : j = i
    · subst j
      simp only [Function.update_self, ite_true]
      ring
    · have hne : π.val.scoredSite j ≠ π.val.scoredSite i := fun h => hji (shortBlock_site_level h)
      rw [Function.update_of_ne hne, Function.update_of_ne hne, ite_eq_right hji, add_zero]
  rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_ite_eq', add_assoc]

omit [Fact (LogConcaveDensity f)] in
private theorem feasible_section (c : Cell f b hn) (hf : OpenDensity f) (i : Fin n)
    (w : W d n) :
    let S := {x | Function.update w (c.val.val.scoredSite i) x ∈ Strict f b c.val}
    IsOpen S ∧ S.OrdConnected ∧ S ⊆ {x | 0 < f x} ∧
      ∀ x ∈ S, ∀ y ≥ x, 0 < f y → y ∈ S := by
  classical
  let site := c.val.val.scoredSite i
  let S := {x | Function.update w site x ∈ Strict f b c.val}
  have hchar (x : ℝ) : x ∈ S ↔
      (0 < f x ∧ ∀ j ≠ site, 0 < f (w j)) ∧
        ∀ g : Exc c.val, 0 < gap g (Function.update w site 0) + if i ∈ I g then x else 0 := by
    change ((∀ j, 0 < f (Function.update w site x j)) ∧ _) ↔ _
    rw [excursion_rule]
    apply and_congr
    · exact
        ⟨fun h => ⟨by simpa using h site, fun j hj => by simpa [Function.update_of_ne hj] using h j⟩,
          fun h j => by
            by_cases hj : j = site
            · simpa [hj] using h.1
            · simpa [Function.update_of_ne hj] using h.2 j hj⟩
    · refine forall_congr' fun g => ?_
      exact Iff.of_eq (congrArg (fun y : ℝ => 0 < y) (gap_update_original c.val g i w x))
  have hgap (g : Exc c.val) : Continuous
      (fun x : ℝ => gap g (Function.update w site 0) + if i ∈ I g then x else 0) := by
    by_cases hg : i ∈ I g <;> simp [hg] <;> fun_prop
  have hOpen : IsOpen S := by
    rw [show S = {x | 0 < f x} ∩ (⋂ j : {j : Site d n // j ≠ site},
        {x : ℝ | 0 < f (w j)}) ∩
        ⋂ g : Exc c.val, {x : ℝ | 0 < gap g (Function.update w site 0) +
          if i ∈ I g then x else 0} by ext x; simpa using hchar x]
    exact (hf.2.inter (isOpen_iInter_of_finite fun _ => isOpen_const)).inter
      (isOpen_iInter_of_finite fun g => isOpen_lt continuous_const (hgap g))
  have hUp : ∀ x ∈ S, ∀ y ≥ x, 0 < f y → y ∈ S := by
    intro x hx y hxy hy
    obtain ⟨⟨_, hOff⟩, hg⟩ := (hchar x).mp hx
    refine (hchar y).mpr ⟨⟨hy, hOff⟩, fun g => (hg g).trans_le ?_⟩
    by_cases hi : i ∈ I g
    · simpa only [ite_eq_left hi] using add_le_add_right hxy (gap g (Function.update w site 0))
    · simp only [ite_eq_right hi, le_refl]
  have hsupport : S ⊆ {x | 0 < f x} := fun _ hx => ((hchar _).mp hx).1.1
  have hconv : Convex ℝ {x | 0 < f x} := by
    intro x hx y hy a e ha he hae
    change 0 < f (a * x + e * y)
    rcases ha.eq_or_lt with rfl | ha'
    · rw [zero_mul, zero_add, show e = 1 by linarith, one_mul]
      exact hy
    rcases he.eq_or_lt with rfl | he'
    · rw [zero_mul, add_zero, show a = 1 by linarith, one_mul]
      exact hx
    have hea : e = 1 - a := by linarith
    subst e
    exact (mul_pos (Real.rpow_pos_of_pos hx _) (Real.rpow_pos_of_pos hy _)).trans_le
      (hf.1.2.2.2.2 x y a ha' (by linarith))
  exact ⟨hOpen, ⟨fun x hx y hy z hz =>
    hUp x hx z hz.1 (hconv.ordConnected.out (hsupport hx) (hsupport hy) hz)⟩, hsupport, hUp⟩

private theorem measurable_shortBlock_record (π : Rep b hn) (D : Block n) :
    Measurable (record π (oneBlock D)) := by
  apply measurable_pi_iff.mpr
  rintro (j | x)
  · exact Finset.measurable_sum _ fun _ _ => measurable_pi_apply _
  · exact measurable_pi_apply _

private theorem record_update_block (π : Rep b hn) (D : Block n) {i : Fin n}
    (hi : i ∈ D.levels) (w : W d n) (x : ℝ) :
    record π (oneBlock D) (Function.update w (π.val.scoredSite i) x) =
      record π (oneBlock D) (Function.update w (π.val.scoredSite i) 0) +
        x • (blockDir π D).vec := by
  classical
  unfold blockDir
  rw [directionFor_vec]
  funext j
  rcases j with j | z
  · have hj : j = 0 := Subsingleton.elim _ _
    subst j
    change (∑ a ∈ D.levels, Function.update w (π.val.scoredSite i) x (π.val.scoredSite a)) =
      (∑ a ∈ D.levels, Function.update w (π.val.scoredSite i) 0 (π.val.scoredSite a)) +
        x * sumVec π (oneBlock D) 0 (.inl 0)
    rw [← Finset.sum_erase_add _ _ hi, ← Finset.sum_erase_add _ _ hi]
    simp only [Function.update_self, add_zero, sumVec, Pi.single_eq_same, mul_one]
    congr 1
    exact Finset.sum_congr rfl fun a ha => by
      have hne : π.val.scoredSite a ≠ π.val.scoredSite i :=
        fun h => (Finset.ne_of_mem_erase ha) (shortBlock_site_level h)
      simp [Function.update_of_ne hne]
  · have hne := (z.property 0 i hi).symm
    change Function.update w (π.val.scoredSite i) x z.val =
      Function.update w (π.val.scoredSite i) 0 z.val +
        x * sumVec π (oneBlock D) 0 (.inr z)
    simp [Function.update_of_ne hne, sumVec, Pi.single_eq_of_ne]

private theorem blockSurvival_update (π : Rep b hn) (D : Block n) {i : Fin n}
    (hi : i ∈ D.levels) (w : W d n) (x : ℝ) :
    blockSurvival (f := f) π D.levels (Function.update w (π.val.scoredSite i) x) =
      Q f x + blockSurvival (f := f) π (D.levels.erase i) w := by
  classical
  unfold blockSurvival
  rw [← Finset.sum_erase_add _ _ hi, Function.update_self, add_comm]
  congr 1
  exact Finset.sum_congr rfl fun a ha => by
    have hne : π.val.scoredSite a ≠ π.val.scoredSite i :=
      fun h => (Finset.ne_of_mem_erase ha) (shortBlock_site_level h)
    simp [Function.update_of_ne hne]

private theorem shortBlock_fubini (S : Set (W d n)) (hS : MeasurableSet S)
    {g k : W d n → ℝ} (hg : Integrable g (μ f)) (hk : Integrable k (μ f)) (x : Site d n)
    (hsec : ∀ w : W d n, let s := {t | Function.update w x t ∈ S};
      (∫ t in s, g (Function.update w x t) ∂μf f) ≤
        ∫ t in s, k (Function.update w x t) ∂μf f) :
    (∫ w in S, g w ∂μ f) ≤ ∫ w in S, k w ∂μ f := by
  classical
  let P := {j : Site d n // j = x}
  let E := {j : Site d n // j ≠ x}
  let : Unique P := ⟨⟨⟨x, rfl⟩⟩, fun j => Subtype.ext j.property⟩
  let : Fintype P := Subtype.fintype (· = x)
  let : Fintype E := Subtype.fintype (· ≠ x)
  let split := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Site d n => ℝ) (· = x)
  let e := split.trans ((MeasurableEquiv.funUnique P ℝ).prodCongr (.refl (V E)))
  let mE := Measure.pi (fun _ : E => μf f)
  have he : MeasurePreserving e (μ f) ((μf f).prod mE) :=
    ((measurePreserving_eval (fun _ : P => μf f) (default : P)).prod
      (MeasurePreserving.id mE)).comp
      (measurePreserving_piEquivPiSubtypeProd (fun _ : Site d n => μf f) (· = x))
  have heval (y : V E) (t : ℝ) :
      e.symm (t, y) = Function.update (e.symm (0, y)) x t := by
    ext j
    by_cases hj : j = x
    · subst j
      simp [e, split, MeasurableEquiv.piEquivPiSubtypeProd, Equiv.piEquivPiSubtypeProd_symm_apply]
      rfl
    · simp [e, split, MeasurableEquiv.piEquivPiSubtypeProd, Equiv.piEquivPiSubtypeProd_symm_apply,
        hj]
      rfl
  have hsecMeas (y : V E) :
      MeasurableSet {t | Function.update (e.symm (0, y)) x t ∈ S} :=
    hS.preimage ((continuous_const.update x continuous_id).measurable)
  have hsection (v : W d n → ℝ) (y : V E) :
      (∫ t, S.indicator v (e.symm (t, y)) ∂μf f) =
        ∫ t in {t | Function.update (e.symm (0, y)) x t ∈ S},
          v (Function.update (e.symm (0, y)) x t) ∂μf f := by
    rw [← integral_indicator (hsecMeas y)]
    congr 1
    funext t
    rw [heval y t]
    rfl
  -- Disintegrate both strict-cell indicators along the same one-site product split.
  have hform (v : W d n → ℝ) (hv : Integrable v (μ f)) :
      (∫ w in S, v w ∂μ f) =
        ∫ y, ∫ t in {t | Function.update (e.symm (0, y)) x t ∈ S},
          v (Function.update (e.symm (0, y)) x t) ∂μf f ∂mE := by
    rw [← integral_indicator hS, ← he.symm.integral_comp' (S.indicator v)]
    change (∫ z, (S.indicator v ∘ e.symm) z ∂(μf f).prod mE) = _
    rw [integral_prod_symm _ (he.symm.integrable_comp_of_integrable (hv.indicator hS))]
    exact integral_congr_ae (ae_of_all _ (hsection v))
  rw [hform g hg, hform k hk]
  have hinner (v : W d n → ℝ) (hv : Integrable v (μ f)) :
      Integrable (fun y => ∫ t in {t | Function.update (e.symm (0, y)) x t ∈ S},
        v (Function.update (e.symm (0, y)) x t) ∂μf f) mE :=
    (he.symm.integrable_comp_of_integrable (hv.indicator hS)).integral_prod_right.congr
      (ae_of_all _ (hsection v))
  exact integral_mono (hinner g hg) (hinner k hk) (fun y => hsec (e.symm (0, y)))

private theorem shortBlock_test_bound (hf : Normalized f) (c : Cell f b hn) (D : Block n)
    {φ : Rec c.val (oneBlock D) → ℝ} (hφ : ContDiff ℝ ∞ φ) (hcomp : HasCompactSupport φ)
    (h01 : ∀ x, φ x ∈ Icc (0 : ℝ) 1) (hT : ∀ w : Ωπ c, 0 < T c D w)
    (hInt : Integrable (fun w => (2 * (D.length : ℝ)) / T c D w) (Pπ c)) :
    let v := (blockDir c.val D).vec
    Integrable (fun w => (fderiv ℝ φ (record c.val (oneBlock D) w.val)) v) (Pπ c) ∧
    (∫ w, (fderiv ℝ φ (record c.val (oneBlock D) w.val)) v ∂Pπ c) ≤
      ∫ w, (2 * (D.length : ℝ)) / T c D w ∂Pπ c := by
  classical
  let v := (blockDir c.val D).vec
  let R := record c.val (oneBlock D)
  let U := blockSurvival (f := f) c.val D.levels
  let G (w : W d n) := (fderiv ℝ φ (R w)) v
  have hcont : Continuous (fun x => (fderiv ℝ φ x) v) :=
    (hφ.continuous_fderiv (by simp)).clm_apply continuous_const
  obtain ⟨C, hC⟩ := (HasCompactSupport.fderiv_apply ℝ hcomp v).exists_bound_of_continuous hcont
  have hMG : Measurable G := hcont.measurable.comp (measurable_shortBlock_record c.val D)
  have hIG : Integrable (G ∘ incl c) (Pπ c) :=
    Integrable.of_bound (hMG.comp measurable_subtypeVal).aestronglyMeasurable C
      (ae_of_all _ fun w => hC (R w.val))
  refine ⟨hIG, ?_⟩
  have hMU := measurable_blockSurvival (f := f) c.val D.levels
  have hQR (w : W d n) {τ : ℝ} (hτ : 0 < τ) : 0 < U w + τ :=
    add_pos_of_nonneg_of_pos (blockSurvival_nonneg _ _ _) hτ
  -- A chain rule on the section turns each chosen weight derivative into ∂S_D.
  have hsecDeriv (i : Fin n) (hi : i ∈ D.levels) (w : W d n) (x : ℝ) :
      HasDerivAt (fun t => φ (R (Function.update w (c.val.val.scoredSite i) t)))
        (G (Function.update w (c.val.val.scoredSite i) x)) x := by
    have ha : HasDerivAt (fun t : ℝ =>
        R (Function.update w (c.val.val.scoredSite i) 0) + t • v) v x :=
      by simpa only [id_eq, one_smul] using
        ((hasDerivAt_id x).smul_const v).const_add
          (R (Function.update w (c.val.val.scoredSite i) 0))
    simp_rw [← show ∀ t : ℝ, R (Function.update w (c.val.val.scoredSite i) t) =
      R (Function.update w (c.val.val.scoredSite i) 0) + t • v from record_update_block _ _ hi _]
      at ha
    exact ((hφ.differentiable (by simp)) _).hasFDerivAt.comp_hasDerivAt x ha
  have hreg (τ : ℝ) (hτ : 0 < τ) :
      (∫ w : Ωπ c, T c D w / (T c D w + τ) * G w.val ∂Pπ c) ≤
        ∫ w : Ωπ c, (2 * (D.length : ℝ)) / T c D w ∂Pπ c := by
    let g (i : Fin n) (w : W d n) := Q f (w (c.val.val.scoredSite i)) / (U w + τ) * G w
    let k (w : W d n) := (2 : ℝ) / (U w + τ)
    have hgM (i : Fin n) : Measurable (g i) :=
      ((measurable_Q.comp (measurable_pi_apply _)).div (hMU.add_const _)).mul hMG
    have hkM : Measurable k := measurable_const.div (hMU.add_const _)
    have hkg (w : W d n) : ‖k w‖ ≤ 2 / τ := by
      rw [Real.norm_of_nonneg (div_nonneg (by norm_num) (hQR w hτ).le)]
      exact div_le_div_of_nonneg_left (by norm_num) hτ
        (le_add_of_nonneg_left (blockSurvival_nonneg _ _ _))
    have hgg (i : Fin n) (hi : i ∈ D.levels) (w : W d n) : ‖g i w‖ ≤ C := by
      have hQ0 : 0 ≤ Q f (w (c.val.val.scoredSite i)) := measureReal_nonneg
      have hQle : Q f (w (c.val.val.scoredSite i)) ≤ U w :=
        Finset.single_le_sum
          (fun j _ => show 0 ≤ Q f (w (c.val.val.scoredSite j)) from measureReal_nonneg) hi
      have hu := (div_le_one (hQR w hτ)).mpr (hQle.trans (le_add_of_nonneg_right hτ.le))
      rw [show g i w = _ from rfl, norm_mul, Real.norm_of_nonneg (div_nonneg hQ0 (hQR w hτ).le)]
      exact (mul_le_of_le_one_left (norm_nonneg _) hu).trans (hC (R w))
    have hg (i : Fin n) (hi : i ∈ D.levels) : Integrable (g i) (μ f) :=
      Integrable.of_bound (hgM i).aestronglyMeasurable C (ae_of_all _ (hgg i hi))
    have hk : Integrable k (μ f) :=
      Integrable.of_bound hkM.aestronglyMeasurable (2 / τ) (ae_of_all _ hkg)
    have hgCell (i : Fin n) (hi : i ∈ D.levels) : Integrable (g i ∘ incl c) (Pπ c) :=
      (shortBlock_integral_cell hf.1 c (hgM i) (hg i hi).integrableOn).1
    have hkCell : Integrable (k ∘ incl c) (Pπ c) :=
      (shortBlock_integral_cell hf.1 c hkM hk.integrableOn).1
    -- Freeze the exterior, apply interval integration by parts, and normalize the cell.
    have hcoord (i : Fin n) (hi : i ∈ D.levels) :
        (∫ w, g i (incl c w) ∂Pπ c) ≤ ∫ w, k (incl c w) ∂Pπ c := by
      rw [(shortBlock_integral_cell hf.1 c (hgM i) (hg i hi).integrableOn).2,
        (shortBlock_integral_cell hf.1 c hkM hk.integrableOn).2]
      apply mul_le_mul_of_nonneg_left _ ENNReal.toReal_nonneg
      apply shortBlock_fubini _ (shortBlock_cell_law hf.1 c).1 (hg i hi) hk
        (c.val.val.scoredSite i)
      intro w
      let a := blockSurvival (f := f) c.val (D.levels.erase i) w
      let ψ (x : ℝ) := φ (R (Function.update w (c.val.val.scoredSite i) x))
      have hψ : ContDiff ℝ 1 ψ := by
        have heq (x : ℝ) : ψ x = φ (R (Function.update w (c.val.val.scoredSite i) 0) + x • v) :=
          congrArg φ (record_update_block _ _ hi w x)
        rw [funext heq]
        have hφ₁ : ContDiff ℝ 1 φ := hφ.of_le (by simp)
        exact hφ₁.comp
          (contDiff_const.add (contDiff_id.smul contDiff_const))
      have hψD (x : ℝ) : deriv ψ x = G (Function.update w (c.val.val.scoredSite i) x) :=
        (hsecDeriv i hi w x).deriv
      obtain ⟨ho, hord, hS, hUp⟩ := feasible_section c hf.1 i w
      have hsec := shortBlock_section_bound hf ho hord hS hUp (a := a)
        (blockSurvival_nonneg _ _ _) hτ hψ (fun x => h01 _) ⟨C, fun x => by rw [hψD]; exact hC _⟩
      simpa only [g, k, U, a, blockSurvival_update _ _ hi, Function.update_self, hψD] using hsec
    -- Sum the coordinate inequalities, using the regularized weights' total mass.
    have hsum (w : Ωπ c) : (∑ i ∈ D.levels, g i (incl c w)) =
        T c D w / (T c D w + τ) * G w.val := by
      simp only [g, T, U, blockSurvival, incl, ← Finset.sum_mul, ← Finset.sum_div]
    calc
      _ = ∑ i ∈ D.levels, ∫ w, g i (incl c w) ∂Pπ c := by
        simp_rw [← hsum]
        exact integral_finsetSum _ hgCell
      _ ≤ ∑ _i ∈ D.levels, ∫ w, k (incl c w) ∂Pπ c := Finset.sum_le_sum hcoord
      _ = ∫ w : Ωπ c, (D.length : ℝ) * k (incl c w) ∂Pπ c := by
        rw [integral_const_mul, Finset.sum_const, nsmul_eq_mul, Block.length]
      _ ≤ _ := by
        apply integral_mono (hkCell.const_mul _) hInt
        intro w
        have htw := hT w
        change (D.length : ℝ) * k (incl c w) ≤ _
        rw [show (D.length : ℝ) * k (incl c w) =
          (2 * (D.length : ℝ)) / (T c D w + τ) by dsimp [k, U, incl, T, blockSurvival]; ring]
        exact div_le_div_of_nonneg_left (by positivity) htw (le_add_of_nonneg_right hτ.le)
  -- Remove the regularization by dominated convergence with the bounded test derivative.
  let F (τ : ℝ) (w : Ωπ c) := T c D w / (T c D w + τ) * G w.val
  have hlim : Tendsto (fun τ => ∫ w, F τ w ∂Pπ c) (𝓝[>] (0 : ℝ))
      (𝓝 (∫ w : Ωπ c, G w.val ∂Pπ c)) := by
    have hMT : Measurable (T c D) := hMU.comp measurable_subtypeVal
    apply tendsto_integral_filter_of_dominated_convergence (fun w => ‖G (incl c w)‖)
    · exact Eventually.of_forall fun τ =>
        ((hMT.div (hMT.add_const τ)).mul (hMG.comp measurable_subtypeVal)).aestronglyMeasurable
    · filter_upwards [self_mem_nhdsWithin] with τ hτ
      refine ae_of_all _ fun w => ?_
      have hden := add_pos (hT w) hτ
      rw [show F τ w = _ from rfl, norm_mul,
        Real.norm_of_nonneg (div_nonneg (hT w).le hden.le)]
      exact mul_le_of_le_one_left (norm_nonneg _)
        ((div_le_one hden).mpr (le_add_of_nonneg_right (le_of_lt hτ)))
    · exact hIG.norm
    · refine ae_of_all _ fun w => ?_
      have h := ((tendsto_const_nhds (x := T c D w)).div
        (tendsto_const_nhds.add tendsto_id) (show T c D w + 0 ≠ 0 by simpa using (hT w).ne')).mul
          (tendsto_const_nhds (x := G w.val))
      simpa [F, (hT w).ne'] using h.mono_left (show 𝓝[>] (0 : ℝ) ≤ 𝓝 0 from nhdsWithin_le_nhds)
  exact le_of_tendsto hlim (Eventually.mono self_mem_nhdsWithin hreg)

omit [Fact (LogConcaveDensity f)] in
/-- The short-block bound in `eq:small`. The same block survival sum is positive
on the strict cell and gives an integrable majorant for its one-block translation rate. -/
theorem short_block_rate (hf : Normalized f) (c : Cell f b hn)
    (D : Block n) (hD : 2 ≤ D.length) :
    letI : Fact (LogConcaveDensity f) := ⟨hf.1.1⟩
    (∀ w : Ωπ c, 0 < T c D w) ∧
    Integrable (fun w => (2 * (D.length : ℝ)) / T c D w) (Pπ c) ∧
    A_D hf.1 c D ≤ ∫ w, (2 * (D.length : ℝ)) / T c D w ∂Pπ c := by
  let _ : Fact (LogConcaveDensity f) := ⟨hf.1.1⟩
  obtain ⟨hT, hInt⟩ := shortBlock_inv_integrable hf.1 c D hD
  refine ⟨hT, hInt, ?_⟩
  let p := cellPDF hf.1 c
  let q := recordPDF p c.val (oneBlock D)
  let v := blockDir c.val D
  let hq : LogConcave₀ q.density := (record_pdf p (cell_pdf_lc hf.1 c) c.val (oneBlock D)).2.1
  change A q hq v ≤ _
  rw [translation_dual q hq v]
  apply csSup_le
  · refine ⟨0, fun _ => 0, contDiff_const, HasCompactSupport.zero, fun _ => ⟨le_rfl, zero_le_one⟩,
      ?_, ?_⟩ <;> simp
  rintro z ⟨φ, hφ, hcomp, h01, _, rfl⟩
  -- Pull the same smooth test back through the record law and the strict-cell law.
  have hR := measurable_shortBlock_record c.val D
  have hI : Measurable (incl c) := measurable_subtypeVal
  have hLaw : (Pπ c).map (record c.val (oneBlock D) ∘ incl c) = q.law := by
    rw [← Measure.map_map hR hI, (shortBlock_cell_law hf.1 c).2]
    exact (record_pdf p (cell_pdf_lc hf.1 c) c.val (oneBlock D)).2.2.2
  have hmD : Measurable (fun x => (fderiv ℝ φ x) v.vec) :=
    ((hφ.continuous_fderiv (by simp)).clm_apply continuous_const).measurable
  rw [← hLaw, integral_map (hR.comp hI).aemeasurable
    hmD.aestronglyMeasurable]
  exact (shortBlock_test_bound hf c D hφ hcomp h01 hT hInt).2

end
end VarianceBound.Fluctuation
