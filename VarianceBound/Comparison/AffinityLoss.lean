module

public import VarianceBound.Comparison.AffinityLossAux
import VarianceBound.Comparison.Distances
import VarianceBound.Comparison.Overlap

@[expose] public section

open MeasureTheory Measure Set
open scoped ENNReal

namespace VarianceBound.Fluctuation
open RecordCoordinates

noncomputable section

local notation "LC" => LogConcave₀
attribute [local instance 1] Fintype.ofFinite

variable {d n : ℕ} {b : Reward d n} {hn : 1 ≤ n} {π : Rep b hn}
  {p : PDF (W d n)} {D E P : Block n}

/-- This restates the private `lintegral_sqrt_mul_le` from Distances, which could replace
it if exported. -/
private theorem affinity_le_sqrt_masses {X : Type*} [MeasurableSpace X] (m : Measure X)
    {f g : X → ℝ≥0∞} (hf : Measurable f) (hg : Measurable g) :
    (∫⁻ x, (f x * g x) ^ (1 / 2 : ℝ) ∂m) ≤
      ((∫⁻ x, f x ∂m) * (∫⁻ x, g x ∂m)) ^ (1 / 2 : ℝ) := by
  have hsq (a : ℝ≥0∞) : (a ^ (2⁻¹ : ℝ)) ^ (2 : ℝ) = a := by
    rw [← ENNReal.rpow_mul]
    norm_num
  simp only [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  simpa only [one_div, Pi.mul_apply, hsq] using ENNReal.lintegral_mul_le_Lp_mul_Lq m
    Real.HolderConjugate.two_two (hf.pow_const (1 / 2 : ℝ)).aemeasurable
      (hg.pow_const (1 / 2 : ℝ)).aemeasurable

private theorem measurable_hellinger_shift {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [MeasureSpace X] [BorelSpace X]
    [IsAddHaarMeasure (volume : Measure X)] [SecondCountableTopology X] [SFinite (volume : Measure X)]
    (p : PDF X) (v : X) :
    Measurable (fun t : ℝ => H2 p (translate p (t • v))) := by
  have hm : Measurable (fun tx : ℝ × X => (p tx.2 * p (tx.2 - tx.1 • v)) ^ (1 / 2 : ℝ)) :=
    ((p.measurable_density.comp measurable_snd).mul
      (p.measurable_density.comp (measurable_snd.sub (measurable_fst.smul_const v)))).pow_const _
  exact measurable_const.sub hm.lintegral_prod_right'.ennreal_toReal

private theorem hellinger_shift_even {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [MeasureSpace X] [BorelSpace X] [IsAddHaarMeasure (volume : Measure X)]
    (p : PDF X) (v : X) (t : ℝ) :
    H2 p (translate p ((-t) • v)) = H2 p (translate p (t • v)) := by
  unfold H2
  congr 2
  calc
    (∫⁻ x, (p x * p (x - (-t) • v)) ^ (1 / 2 : ℝ)) =
        ∫⁻ x, (p (x - t • v) * p (x - t • v - (-t) • v)) ^ (1 / 2 : ℝ) :=
      (lintegral_sub_right_eq_self _ _).symm
    _ = ∫⁻ x, (p x * p (x - t • v)) ^ (1 / 2 : ℝ) := by
      apply lintegral_congr
      intro x
      rw [neg_smul, sub_neg_eq_add, sub_add_cancel, mul_comm]

/-- The change of variables in eq:Delta-int makes each projected loss even. -/
theorem balanceLoss_even (h : BalanceAt p π D E P) (j : Fin 2) (t : ℝ) :
    balanceLoss h j (-t) = balanceLoss h j t := by
  dsimp only [balanceLoss]
  rw [hellinger_shift_even, hellinger_shift_even]

/-- The sum of the projected losses in eq:Delta-int is even. -/
theorem Δ_even (h : BalanceAt p π D E P) (t : ℝ) :
    Δ h (-t) = Δ h t := by
  unfold Δ
  rw [balanceLoss_even, balanceLoss_even]

private theorem joint_shift_coarse (h : BalanceAt p π D E P) (j : Fin 2) :
    (twoBlocks_oneBlock π h.disjoint h.left_subset h.right_subset).pushVec
      (sumVec π (twoBlocks D E h.disjoint) j) = sumVec π (oneBlock P) 0 := by
  apply RecordRefinement.push_sumVec
  fin_cases j
  · exact h.left_subset
  · exact h.right_subset

/-- The Hellinger contraction of eq:monotone implies pointwise nonnegativity
of each loss in eq:Delta-int. -/
theorem balanceLoss_nonneg (hl : LC p) (h : BalanceAt p π D E P) (j : Fin 2) (t : ℝ) :
    0 ≤ balanceLoss h j t := by
  have hcontract :=
    (record_contract p hl (twoBlocks_oneBlock π h.disjoint h.left_subset h.right_subset)).2.2.1
      (sumVec π (twoBlocks D E h.disjoint) j) t
  rw [joint_shift_coarse h j] at hcontract
  exact sub_nonneg.mpr hcontract.2

/-- The sum of the projected losses in eq:Delta-int is pointwise nonnegative. -/
theorem Δ_nonneg (hl : LC p) (h : BalanceAt p π D E P) (t : ℝ) : 0 ≤ Δ h t :=
  add_nonneg (balanceLoss_nonneg hl h 0 t) (balanceLoss_nonneg hl h 1 t)

private theorem joint_shift_le (hl : LC p) (h : BalanceAt p π D E P) (t : ℝ) :
    let pq := recordPDF p π (twoBlocks D E h.disjoint)
    H2 pq (translate pq (t • sumVec π (twoBlocks D E h.disjoint) 0)) ≤
        H2 (coarsePDF p π D) (translate (coarsePDF p π D) (t • (blockDir π D).vec)) ∧
    H2 pq (translate pq (t • sumVec π (twoBlocks D E h.disjoint) 1)) ≤
        H2 (coarsePDF p π E) (translate (coarsePDF p π E) (t • (blockDir π E).vec)) := by
  let left := oneBlock_twoBlocks_left π D E h.disjoint
  let right := oneBlock_twoBlocks_right π D E h.disjoint
  have hleft : left.pushVec (sumVec π (oneBlock D) 0) =
      sumVec π (twoBlocks D E h.disjoint) 0 :=
    left.push_sumVec (j := 0) (a := 0) Finset.Subset.rfl
  have hright : right.pushVec (sumVec π (oneBlock E) 0) =
      sumVec π (twoBlocks D E h.disjoint) 1 :=
    right.push_sumVec (j := 0) (a := 1) Finset.Subset.rfl
  constructor
  · have hc := (record_contract p hl left).2.2.1 (sumVec π (oneBlock D) 0) t
    rw [hleft] at hc
    simpa only [blockDir, directionFor_vec] using hc.2
  · have hc := (record_contract p hl right).2.2.1 (sumVec π (oneBlock E) 0) t
    rw [hright] at hc
    simpa only [blockDir, directionFor_vec] using hc.2

/-- The time-integral estimate in eq:Delta-int follows by contracting the
single-block records onto the joint record and cancelling the finite parent integral. -/
theorem balanceLoss_integral_le (hl : LC p) (h : BalanceAt p π D E P) (γ : ℝ) (hγ : 0 ≤ γ)
    (hD : blockB p π D ≤ ENNReal.ofReal (1+γ) * blockB p π P)
    (hE : blockB p π E ≤ ENNReal.ofReal (1+γ) * blockB p π P) :
    (∫⁻ t : PosTime, ENNReal.ofReal (Δ h t.val) *
      ENNReal.ofReal (t.val ^ (-3/2 : ℝ))
      ∂(volume.comap (Subtype.val : PosTime → ℝ))) ≤
        ENNReal.ofReal (2*γ) * blockB p π P := by
  let m : Measure PosTime := volume.comap Subtype.val
  let weight (t : PosTime) := t.val ^ (-3/2 : ℝ)
  let ell (t : PosTime) := ENNReal.ofReal (Δ h t.val) * ENNReal.ofReal (weight t)
  let term (Q : Block n) (t : PosTime) := ENNReal.ofReal
    (H2 (coarsePDF p π Q) (translate (coarsePDF p π Q) (t.val • (blockDir π Q).vec)) * weight t)
  have hterm (Q : Block n) : Measurable (term Q) :=
    (((measurable_hellinger_shift (coarsePDF p π Q) (blockDir π Q).vec).comp
      measurable_subtypeVal).mul (by fun_prop : Measurable weight)).ennreal_ofReal
  have hB (Q : Block n) : (∫⁻ t, term Q t ∂m) = blockB p π Q := rfl
  -- Move the parent terms to the left so the time integrals stay nonnegative.
  have hpoint (t : PosTime) : term P t + term P t + ell t ≤ term D t + term E t := by
    let dist (Q : Block n) :=
      H2 (coarsePDF p π Q) (translate (coarsePDF p π Q) (t.val • (blockDir π Q).vec))
    have hdist (Q : Block n) : 0 ≤ dist Q := by
      let q := coarsePDF p π Q
      let r := translate q (t.val • (blockDir π Q).vec)
      change 0 ≤ 1 - (∫⁻ x, (q x * r x) ^ (1 / 2 : ℝ)).toReal
      apply sub_nonneg.mpr
      have ha := affinity_le_sqrt_masses volume q.measurable_density r.measurable_density
      have hmq : (∫⁻ x, q.density x) = 1 := q.unit_mass
      have hmr : (∫⁻ x, r.density x) = 1 := r.unit_mass
      rw [hmq, hmr, mul_one, ENNReal.one_rpow] at ha
      exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using ha)
    have hw : 0 ≤ weight t := Real.rpow_nonneg t.property.le _
    have hle := joint_shift_le hl h t.val
    have hparent : (blockDir π P).vec = sumVec π (oneBlock P) 0 := directionFor_vec _ _
    have hreal : dist P + dist P + Δ h t.val ≤ dist D + dist E := by
      dsimp only [Δ, balanceLoss, dist]
      simp only [hparent]
      linarith [hle.1, hle.2]
    change ENNReal.ofReal (dist P * weight t) + ENNReal.ofReal (dist P * weight t) +
      ENNReal.ofReal (Δ h t.val) * ENNReal.ofReal (weight t) ≤
        ENNReal.ofReal (dist D * weight t) + ENNReal.ofReal (dist E * weight t)
    rw [← ENNReal.ofReal_mul (Δ_nonneg hl h t.val),
      ← ENNReal.ofReal_add (mul_nonneg (hdist P) hw) (mul_nonneg (hdist P) hw),
      ← ENNReal.ofReal_add (add_nonneg (mul_nonneg (hdist P) hw) (mul_nonneg (hdist P) hw))
        (mul_nonneg (Δ_nonneg hl h t.val) hw),
      ← ENNReal.ofReal_add (mul_nonneg (hdist D) hw) (mul_nonneg (hdist E) hw)]
    apply ENNReal.ofReal_le_ofReal
    simpa only [add_mul] using mul_le_mul_of_nonneg_right hreal hw
  -- Integrate the comparison and identify each weighted distance as a block B.
  have hsum := lintegral_mono (μ := m) hpoint
  rw [lintegral_add_left (f := fun t => term P t + term P t) ((hterm P).add (hterm P)),
    lintegral_add_left (hterm P), lintegral_add_left (hterm D), hB, hB, hB] at hsum
  -- The parent term is finite by eq:equiv, so cancellation is valid in ENNReal.
  obtain ⟨_, _, _, _, hrate⟩ := hellinger_rate (X := CoarseRec π P)
  have hfin : blockB p π P < ∞ :=
    (hrate (coarsePDF p π P) (record_pdf p hl π (oneBlock P)).2.1 (blockDir π P)).2.trans_lt
      ENNReal.ofReal_lt_top
  have htotal := hsum.trans (add_le_add hD hE)
  have hc : ENNReal.ofReal (1 + γ) * blockB p π P +
      ENNReal.ofReal (1 + γ) * blockB p π P =
      (blockB p π P + blockB p π P) + ENNReal.ofReal (2 * γ) * blockB p π P := by
    rw [← add_mul, ← ENNReal.ofReal_add (by positivity : 0 ≤ 1 + γ) (by positivity),
      show (1 + γ) + (1 + γ) = 1 + 1 + 2 * γ by ring,
      ENNReal.ofReal_add (by norm_num : 0 ≤ (1 : ℝ) + 1) (mul_nonneg (by norm_num) hγ),
      ENNReal.ofReal_add zero_le_one zero_le_one, add_mul, add_mul, ENNReal.ofReal_one, one_mul]
  rw [hc] at htotal
  exact (ENNReal.add_le_add_iff_left (ENNReal.add_lt_top.mpr ⟨hfin, hfin⟩).ne).mp htotal

local notation "Residual" => BalanceResidual π D E P

private def pairVolume (h : BalanceAt p π D E P) (t : ℝ) : Measure (positivePair h t) :=
  volume.comap (Subtype.val : positivePair h t → CoarseRec π P)

private def parentAffinity (h : BalanceAt p π D E P) (t : ℝ) (y : CoarseRec π P) : ℝ≥0∞ :=
  (coarsePDF p π P y * coarsePDF p π P (shiftY h t y)) ^ (1 / 2 : ℝ)

private def fiberShift (h : BalanceAt p π D E P) (j : Fin 2) (t : ℝ) : Residual h.disjoint :=
  t • ((if j = 0 then 1 else 0), 0)

private def fiberAffinity (hl : LC p) (h : BalanceAt p π D E P) (j : Fin 2) (t : ℝ)
    (y : positivePair h t) : ℝ≥0∞ :=
  ∫⁻ z, (q hl h ⟨y.val, y.property.1⟩ (z - fiberShift h j t) *
    q hl h ⟨shiftY h t y.val, y.property.2⟩ z) ^ (1 / 2 : ℝ)

private theorem measurable_positivePair (h : BalanceAt p π D E P) (t : ℝ) :
    MeasurableSet (positivePair h t) :=
  let hm := (coarsePDF p π P).measurable_density
  (measurableSet_lt measurable_const hm).inter
    (measurableSet_lt measurable_const (hm.comp (measurable_id.add_const _)))

private theorem measurable_parentAffinity (h : BalanceAt p π D E P) (t : ℝ) :
    Measurable (parentAffinity h t) :=
  let hm := (coarsePDF p π P).measurable_density
  (hm.mul (hm.comp (measurable_id.add_const _))).pow_const _

private theorem parentAffinity_ne_top (hl : LC p) (h : BalanceAt p π D E P) (t : ℝ)
    (y : CoarseRec π P) : parentAffinity h t y ≠ ∞ := by
  have hf x := ((record_pdf p hl π (oneBlock P)).2.2.1 x).ne
  exact ENNReal.rpow_ne_top_of_nonneg (by norm_num) (ENNReal.mul_ne_top (hf y) (hf _))

private theorem parentAffinity_mass (h : BalanceAt p π D E P) (t : ℝ) :
    (∫⁻ y : positivePair h t, parentAffinity h t y.val ∂pairVolume h t) =
      ∫⁻ y, parentAffinity h t y := by
  rw [pairVolume, lintegral_subtype_comap (measurable_positivePair h t)]
  apply setLIntegral_eq_of_support_subset
  intro y hy
  by_contra hyn
  apply hy
  change ¬ (0 < coarsePDF p π P y ∧ 0 < coarsePDF p π P (shiftY h t y)) at hyn
  rcases not_and_or.mp hyn with h₀ | h₁
  · simp [parentAffinity, nonpos_iff_eq_zero.mp (le_of_not_gt h₀)]
  · simp [parentAffinity, nonpos_iff_eq_zero.mp (le_of_not_gt h₁)]

private theorem parentAffinity_mass_le (h : BalanceAt p π D E P) (t : ℝ) :
    (∫⁻ y : positivePair h t, parentAffinity h t y.val ∂pairVolume h t) ≤ 1 := by
  rw [parentAffinity_mass]
  let G := coarsePDF p π P
  have hG : (∫⁻ y, G y) = 1 := G.unit_mass
  have hshift : (∫⁻ y, G (shiftY h t y)) = 1 :=
    (lintegral_add_right_eq_self (fun y => G y) _).trans hG
  have hle := affinity_le_sqrt_masses volume G.measurable_density
    (show Measurable (fun y => G (shiftY h t y)) from
      G.measurable_density.comp (measurable_id.add_const _))
  change (∫⁻ y, (G y * G (shiftY h t y)) ^ (1 / 2 : ℝ)) ≤ 1
  simpa only [hG, hshift, mul_one, ENNReal.one_rpow] using hle

private theorem measurable_lintegral_affinity
    {X Y Z : Type*} [MeasurableSpace X] [MeasurableSpace Y] [MeasureSpace Z]
    [SFinite (volume : Measure Z)] {f : Y × Z → ℝ≥0∞} {r s : X → Y} {T : Z → Z}
    (hf : Measurable f) (hr : Measurable r) (hs : Measurable s) (hT : Measurable T) :
    Measurable (fun x => ∫⁻ z, (f (r x, T z) * f (s x, z)) ^ (1 / 2 : ℝ)) :=
  (((hf.comp ((hr.comp measurable_fst).prodMk (hT.comp measurable_snd))).mul
    (hf.comp ((hs.comp measurable_fst).prodMk measurable_snd))).pow_const (1 / 2 : ℝ)).lintegral_prod_right'

private theorem measurable_fiberAffinity (hl : LC p) (h : BalanceAt p π D E P)
    (j : Fin 2) (t : ℝ) : Measurable (fiberAffinity hl h j t) := by
  let r (y : positivePair h t) : PositiveMarginal p π P := ⟨y.val, y.property.1⟩
  let s (y : positivePair h t) : PositiveMarginal p π P := ⟨shiftY h t y.val, y.property.2⟩
  have hr : Measurable r := measurable_subtypeVal.subtype_mk
  have hs : Measurable s := (measurable_subtypeVal.add_const _).subtype_mk
  exact measurable_lintegral_affinity (r := r) (s := s) (measurable_balance_q hl h) hr hs
    (measurable_id.sub_const (fiberShift h j t))

private theorem fiberAffinity_le_one (hl : LC p) (h : BalanceAt p π D E P) (j : Fin 2)
    (t : ℝ) (y : positivePair h t) : fiberAffinity hl h j t y ≤ 1 := by
  let r := translate (q hl h ⟨y.val, y.property.1⟩) (fiberShift h j t)
  let s := q hl h ⟨shiftY h t y.val, y.property.2⟩
  have hr : (∫⁻ z, r z) = 1 := r.unit_mass
  have hs : (∫⁻ z, s z) = 1 := s.unit_mass
  have hle := affinity_le_sqrt_masses volume r.measurable_density s.measurable_density
  change (∫⁻ z, (r z * s z) ^ (1 / 2 : ℝ)) ≤ 1
  simpa only [hr, hs, mul_one, ENNReal.one_rpow] using hle

private theorem joint_affinity_disintegrate (hl : LC p) (h : BalanceAt p π D E P)
    (j : Fin 2) (t : ℝ) :
    let f := recordPDF p π (twoBlocks D E h.disjoint)
    let u := t • sumVec π (twoBlocks D E h.disjoint) j
    H2 f (translate f u) =
      1 - (∫⁻ y : positivePair h t,
        parentAffinity h t y.val * fiberAffinity hl h j t y ∂pairVolume h t).toReal := by
  dsimp only
  let e := (balChart h).equiv
  let f := recordPDF p π (twoBlocks D E h.disjoint)
  let u := t • sumVec π (twoBlocks D E h.disjoint) j
  let a := t • sumVec π (oneBlock P) 0
  let v := fiberShift h j t
  let F := fun yz => f (e.symm yz)
  let J := fun yz : CoarseRec π P × Residual h.disjoint =>
    (F (yz.1, yz.2 - v) * F (shiftY h t yz.1, yz.2)) ^ (1 / 2 : ℝ)
  let K := fun y => ∫⁻ z, J (y, z)
  have hF : Measurable F := f.measurable_density.comp e.symm.continuous.measurable
  have hJ : Measurable J :=
    ((hF.comp (measurable_fst.prodMk (measurable_snd.sub_const v))).mul
      (hF.comp ((measurable_fst.add_const a).prodMk measurable_snd))).pow_const _
  have he : e u = (a, v) := by
    change e (t • sumVec π (twoBlocks D E h.disjoint) j) = _
    rw [e.map_smul]
    rw [show e (sumVec π (twoBlocks D E h.disjoint) j) = _ from balance_sum_chart h j]
    rfl
  -- Move the affinity into the chart and translate y to align the second parent fiber.
  have hchart := (chartPDF_dist f (translate f u) e.toHomeomorph.toMeasurableEquiv
    (balChart h).volume_preserving).2
  change H2 f (translate f u) = _
  rw [← hchart, H2]
  congr 1
  congr 1
  have hpoint (yz : CoarseRec π P × Residual h.disjoint) :
      (chartPDF f e.toHomeomorph.toMeasurableEquiv (balChart h).volume_preserving yz *
        chartPDF (translate f u) e.toHomeomorph.toMeasurableEquiv
          (balChart h).volume_preserving yz) ^ (1 / 2 : ℝ) = J (yz - (a, 0)) := by
    change (F yz * f (e.symm yz - u)) ^ (1 / 2 : ℝ) = _
    rw [show e.symm yz - u = e.symm (yz - (a, v)) by
      apply e.injective
      simp [he]]
    rw [mul_comm]
    change (F (yz.1 - a, yz.2 - v) * F yz) ^ (1 / 2 : ℝ) =
      (F (yz.1 - a, yz.2 - 0 - v) * F (yz.1 - a + a, yz.2 - 0)) ^ (1 / 2 : ℝ)
    rw [sub_zero, sub_add_cancel, Prod.mk.eta]
  simp_rw [hpoint]
  have hmoved : Measurable (fun yz : CoarseRec π P × Residual h.disjoint =>
      J (yz.1 - a, yz.2)) := hJ.comp ((measurable_fst.sub_const a).prodMk measurable_snd)
  change (∫⁻ yz : CoarseRec π P × Residual h.disjoint, J (yz.1 - a, yz.2 - 0)) = _
  simp only [sub_zero]
  rw [volume_eq_prod, lintegral_prod _ hmoved.aemeasurable]
  change (∫⁻ y, K (y - a)) = _
  rw [lintegral_sub_right_eq_self K a]
  change (∫⁻ y, K y) = _
  -- Outside the positive pair, at least one translated or untranslated slice is zero a.e.
  have hz (y : CoarseRec π P) (hy : y ∉ positivePair h t) : K y = 0 := by
    have hm (x : CoarseRec π P) : Measurable (fun z => F (x, z)) :=
      hF.comp measurable_prodMk_left
    have hmarg (x : CoarseRec π P) : (∫⁻ z, F (x, z)) = coarsePDF p π P x :=
      (balChart h).marginal_eq x
    change ¬ (0 < coarsePDF p π P y ∧ 0 < coarsePDF p π P (shiftY h t y)) at hy
    apply (lintegral_eq_zero_iff (hJ.comp measurable_prodMk_left)).2
    rcases not_and_or.mp hy with h₀ | h₁
    · have hz₀ := (lintegral_eq_zero_iff ((hm y).comp (measurable_id.sub_const v))).1
        ((lintegral_sub_right_eq_self _ _).trans
          ((hmarg y).trans (nonpos_iff_eq_zero.mp (le_of_not_gt h₀))))
      filter_upwards [hz₀] with z hz
      change F (y, z - v) = 0 at hz
      simp [J, hz]
    · have hz₁ := (lintegral_eq_zero_iff (hm (shiftY h t y))).1
        ((hmarg _).trans (nonpos_iff_eq_zero.mp (le_of_not_gt h₁)))
      filter_upwards [hz₁] with z hz
      change F (shiftY h t y, z) = 0 at hz
      simp [J, hz]
  have hsupport : Function.support K ⊆ positivePair h t := fun y hy => by
    by_contra hys
    exact hy (hz y hys)
  rw [← setLIntegral_eq_of_support_subset hsupport, ← lintegral_subtype_comap
    (measurable_positivePair h t)]
  -- On the positive pair, the two normalizations factor out of the square root.
  apply lintegral_congr
  intro y
  let r := translate (q hl h ⟨y.val, y.property.1⟩) v
  let s := q hl h ⟨shiftY h t y.val, y.property.2⟩
  change (∫⁻ z, J (y.val, z)) = parentAffinity h t y.val * ∫⁻ z, (r z * s z) ^ (1 / 2 : ℝ)
  have hm : Measurable (fun z => (r z * s z) ^ (1 / 2 : ℝ)) :=
    (r.measurable_density.mul s.measurable_density).pow_const _
  rw [← lintegral_const_mul _ hm]
  apply lintegral_congr
  intro z
  change (F (y.val, z - v) * F (shiftY h t y.val, z)) ^ (1 / 2 : ℝ) = _
  change (recordDensity p π (twoBlocks D E h.disjoint) (e.symm (y.val, z - v)) *
    recordDensity p π (twoBlocks D E h.disjoint) (e.symm (shiftY h t y.val, z))) ^ (1 / 2 : ℝ) = _
  rw [← balance_q_mul hl h ⟨y.val, y.property.1⟩ (z - v),
    ← balance_q_mul hl h ⟨shiftY h t y.val, y.property.2⟩ z, mul_mul_mul_comm,
    ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  rfl

/-- Each loss in `eq:Delta-int` is the geometric-mean-weighted conditional
Hellinger distance on the domain where both fibers have positive mass. -/
private theorem balanceLoss_disintegrate_aux (hl : LC p) (h : BalanceAt p π D E P) (j : Fin 2) (t : ℝ) :
    let a := fun y : positivePair h t => (parentAffinity h t y.val).toReal *
      H2 (translate (q hl h ⟨y.val, y.property.1⟩) (fiberShift h j t))
        (q hl h ⟨shiftY h t y.val, y.property.2⟩)
    Integrable a (pairVolume h t) ∧ balanceLoss h j t = ∫ y, a y ∂pairVolume h t := by
  dsimp only
  let m := pairVolume h t
  let w := fun y : positivePair h t => parentAffinity h t y.val
  let A := fiberAffinity hl h j t
  have hw : Measurable w := (measurable_parentAffinity h t).comp measurable_subtypeVal
  have hA := measurable_fiberAffinity hl h j t
  have hfinw : (∫⁻ y, w y ∂m) ≠ ∞ := (parentAffinity_mass_le h t).trans_lt ENNReal.one_lt_top |>.ne
  have hprod (y : positivePair h t) : w y * A y ≤ w y :=
    mul_le_of_le_one_right' (fiberAffinity_le_one hl h j t y)
  have hfinA : (∫⁻ y, w y * A y ∂m) ≠ ∞ := ne_top_of_le_ne_top hfinw (lintegral_mono hprod)
  have hwi := integrable_toReal_of_lintegral_ne_top hw.aemeasurable hfinw
  have hWA : Measurable (fun y => w y * A y) := hw.mul hA
  have hAi := integrable_toReal_of_lintegral_ne_top hWA.aemeasurable hfinA
  change Integrable (fun y => (w y).toReal * (1 - (A y).toReal)) m ∧
    balanceLoss h j t = ∫ y, (w y).toReal * (1 - (A y).toReal) ∂m
  simp_rw [mul_sub, mul_one, ← ENNReal.toReal_mul]
  refine ⟨hwi.sub hAi, ?_⟩
  rw [integral_sub hwi hAi,
    integral_toReal hw.aemeasurable (ae_of_all _ fun y => (parentAffinity_ne_top hl h t y).lt_top),
    integral_toReal hWA.aemeasurable (ae_of_all _ fun y =>
      (ENNReal.mul_ne_top (parentAffinity_ne_top hl h t y)
        (ne_top_of_le_ne_top ENNReal.one_ne_top (fiberAffinity_le_one hl h j t y))).lt_top)]
  -- Subtract the joint affinity from the parent affinity after the common y shift.
  dsimp only [balanceLoss]
  rw [joint_affinity_disintegrate hl h j t]
  have hparent :
      H2 (coarsePDF p π P) (translate (coarsePDF p π P) (t • sumVec π (oneBlock P) 0)) =
        1 - (∫⁻ y, w y ∂m).toReal := by
    rw [H2]
    congr 1
    congr 1
    change _ = ∫⁻ y : positivePair h t, parentAffinity h t y.val ∂pairVolume h t
    rw [parentAffinity_mass]
    let a := t • sumVec π (oneBlock P) 0
    calc
      _ = ∫⁻ y, (coarsePDF p π P (y + a) * coarsePDF p π P (y + a - a)) ^ (1 / 2 : ℝ) :=
        (lintegral_add_right_eq_self _ a).symm
      _ = _ := by simp [parentAffinity, shiftY, a, mul_comm]
  rw [hparent]
  ring

-- Cauchy–Schwarz against a weight of mass at most one.
private theorem weighted_sqrt_le {X : Type*} [MeasurableSpace X] (m : Measure X)
    (w : X → ℝ≥0∞) (H : X → ℝ) (hw : Measurable w) (hH : Measurable H)
    (hwtop : ∀ x, w x ≠ ∞) (hwmass : (∫⁻ x, w x ∂m) ≤ 1)
    (hHbound : ∀ x, H x ∈ Icc (0 : ℝ) 1) :
    (∫ x, (w x).toReal * Real.sqrt (H x) ∂m) ≤
      Real.sqrt (∫ x, (w x).toReal * H x ∂m) := by
  let b := fun x => w x * ENNReal.ofReal (H x)
  let c := fun x => (w x * b x) ^ (1 / 2 : ℝ)
  have hb : Measurable b := hw.mul hH.ennreal_ofReal
  have hc : Measurable c := (hw.mul hb).pow_const _
  have hbtop (x : X) : b x ≠ ∞ := ENNReal.mul_ne_top (hwtop x) ENNReal.ofReal_ne_top
  have hctop (x : X) : c x ≠ ∞ :=
    ENNReal.rpow_ne_top_of_nonneg (by norm_num) (ENNReal.mul_ne_top (hwtop x) (hbtop x))
  have hbm : (∫⁻ x, b x ∂m) ≤ 1 :=
    (lintegral_mono fun x => mul_le_of_le_one_right' (by
      exact (ENNReal.ofReal_le_ofReal (hHbound x).2).trans_eq ENNReal.ofReal_one)).trans hwmass
  have hcs := affinity_le_sqrt_masses m hw hb
  have hle : (∫⁻ x, c x ∂m) ≤ (∫⁻ x, b x ∂m) ^ (1 / 2 : ℝ) :=
    hcs.trans (ENNReal.rpow_le_rpow
      (mul_le_of_le_one_left' hwmass) (by norm_num))
  have hbReal (x : X) : (b x).toReal = (w x).toReal * H x := by
    dsimp only [b]
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (hHbound x).1]
  have hcReal (x : X) : (c x).toReal = (w x).toReal * Real.sqrt (H x) := by
    dsimp only [c]
    rw [← ENNReal.toReal_rpow, ENNReal.toReal_mul, hbReal, ← Real.sqrt_eq_rpow,
      ← mul_assoc, Real.sqrt_mul (mul_self_nonneg _), Real.sqrt_mul_self ENNReal.toReal_nonneg]
  simp_rw [← hbReal, ← hcReal]
  rw [integral_toReal hc.aemeasurable (ae_of_all _ fun x => (hctop x).lt_top),
    integral_toReal hb.aemeasurable (ae_of_all _ fun x => (hbtop x).lt_top),
    Real.sqrt_eq_rpow, ENNReal.toReal_rpow]
  exact ENNReal.toReal_mono
    (ENNReal.rpow_ne_top_of_nonneg (by norm_num) (hbm.trans_lt ENNReal.one_lt_top).ne) hle

private theorem parentAffinity_toReal (hl : LC p) (h : BalanceAt p π D E P) (t : ℝ)
    (y : CoarseRec π P) :
    (parentAffinity h t y).toReal = Real.sqrt (g hl h y * g hl h (shiftY h t y)) := by
  rw [parentAffinity, ← ENNReal.toReal_rpow, ENNReal.toReal_mul, Real.sqrt_eq_rpow]
  rfl

/-- In `eq:Delta-int`, the loss for each active sum disintegrates as the
conditional squared Hellinger distance times the geometric mean of the two
parent densities, integrated over their positive pair. -/
theorem balanceLoss_disintegrate (hl : LC p) (h : BalanceAt p π D E P) (j : Fin 2) (t : ℝ) :
    let m := (volume : Measure (CoarseRec π P)).comap
      (Subtype.val : positivePair h t → CoarseRec π P)
    let a := fun y : positivePair h t => Real.sqrt (g hl h y.val * g hl h (shiftY h t y.val)) *
      H2 (translate (q hl h ⟨y.val, y.property.1⟩) (t • ((if j = 0 then 1 else 0), 0)))
        (q hl h ⟨shiftY h t y.val, y.property.2⟩)
    Integrable a m ∧ balanceLoss h j t = ∫ y, a y ∂m := by
  simpa only [parentAffinity_toReal hl, pairVolume, fiberShift] using
    balanceLoss_disintegrate_aux hl h j t

private theorem affinity_min_bound (hl : LC p) (h : BalanceAt p π D E P) (t : ℝ) :
    let m := (volume : Measure (CoarseRec π P)).comap
      (Subtype.val : positivePair h t → CoarseRec π P)
    let a := fun y : positivePair h t =>
      min (g hl h y.val) (g hl h (shiftY h t y.val)) * dyOnPair hl h t y
    Integrable a m ∧ (∫ y, a y ∂m) ≤ 2 * Real.sqrt (Δ h t) := by
  dsimp only
  let m := pairVolume h t
  let w := fun y : positivePair h t => parentAffinity h t y.val
  let H := fun j (y : positivePair h t) => 1 - (fiberAffinity hl h j t y).toReal
  let a := fun y : positivePair h t =>
    min (g hl h y.val) (g hl h (shiftY h t y.val)) * dyOnPair hl h t y
  let b := fun j (y : positivePair h t) => (w y).toReal * Real.sqrt (H j y)
  have hw : Measurable w := (measurable_parentAffinity h t).comp measurable_subtypeVal
  have hH (j : Fin 2) : Measurable (H j) :=
    measurable_const.sub (measurable_fiberAffinity hl h j t).ennreal_toReal
  have hHbound (j : Fin 2) (y : positivePair h t) : H j y ∈ Icc (0 : ℝ) 1 :=
    ⟨sub_nonneg.mpr (ENNReal.toReal_le_of_le_ofReal zero_le_one (by
      simpa only [ENNReal.ofReal_one] using fiberAffinity_le_one hl h j t y)),
      sub_le_self _ ENNReal.toReal_nonneg⟩
  have hmin (y : positivePair h t) : min (g hl h y.val) (g hl h (shiftY h t y.val)) ≤ (w y).toReal := by
    rw [parentAffinity_toReal hl]
    have h₀ : 0 ≤ g hl h y.val := ENNReal.toReal_nonneg
    have h₁ : 0 ≤ g hl h (shiftY h t y.val) := ENNReal.toReal_nonneg
    apply (Real.le_sqrt (le_min h₀ h₁) (mul_nonneg h₀ h₁)).2
    rw [pow_two]
    exact mul_le_mul (min_le_left _ _) (min_le_right _ _) (le_min h₀ h₁) h₀
  have hwi : Integrable (fun y => (w y).toReal) m :=
    integrable_toReal_of_lintegral_ne_top hw.aemeasurable
      ((parentAffinity_mass_le h t).trans_lt ENNReal.one_lt_top).ne
  have hb (j : Fin 2) : Integrable (b j) m := hwi.mono'
    (hw.ennreal_toReal.mul (Real.continuous_sqrt.measurable.comp (hH j))).aestronglyMeasurable
    (ae_of_all _ fun y => by
      rw [Real.norm_of_nonneg (mul_nonneg ENNReal.toReal_nonneg (Real.sqrt_nonneg _))]
      exact mul_le_of_le_one_right ENNReal.toReal_nonneg
        (by simpa using Real.sqrt_le_sqrt (hHbound j y).2))
  have hd : Measurable (dyOnPair hl h t) :=
    (measurable_dy hl h t).comp (Measurable.subtype_mk (f := fun y : positivePair h t => y.val) measurable_subtypeVal)
  have hg : Measurable (g hl h) := (coarsePDF p π P).measurable_density.ennreal_toReal
  have ha : Integrable a m := hwi.mono'
    (((hg.comp measurable_subtypeVal).min
      (hg.comp (measurable_subtypeVal.add_const _))).mul hd).aestronglyMeasurable
    (ae_of_all _ fun y => by
      have hdy := dy_mem_Icc hl h t ⟨y.val, y.property.1⟩
      have hn : 0 ≤ min (g hl h y.val) (g hl h (shiftY h t y.val)) :=
        le_min ENNReal.toReal_nonneg ENNReal.toReal_nonneg
      change ‖min (g hl h y.val) (g hl h (shiftY h t y.val)) *
        dy hl h t ⟨y.val, y.property.1⟩‖ ≤ _
      rw [Real.norm_of_nonneg (mul_nonneg hn hdy.1)]
      exact (mul_le_of_le_one_right hn hdy.2).trans (hmin y))
  -- The two shifted versions of q_y are compared through the same shifted parent fiber.
  have hpoint (y : positivePair h t) : a y ≤ Real.sqrt 2 * (b 0 y + b 1 y) := by
    let r := q hl h ⟨y.val, y.property.1⟩
    let s := q hl h ⟨shiftY h t y.val, y.property.2⟩
    let r₀ := translate r (fiberShift h 0 t)
    let r₁ := translate r (fiberShift h 1 t)
    have h₁ : r₁.law = r.law := by
      rw [translate_law]
      have hv : fiberShift h 1 t = 0 := by simp [fiberShift]
      rw [hv]
      simp only [add_zero]
      exact Measure.map_id
    have htri := tvDist_triangle r₀.law s.law r₁.law
    rw [tvDist_comm s.law r₁.law, tvDist_law_eq, tvDist_law_eq, tvDist_law_eq] at htri
    have hdy : dyOnPair hl h t y ≤ TV r₀ s + TV r₁ s := by
      have hTV : TV r₀ r₁ = dyOnPair hl h t y :=
        (pdf_dist_congr (p := r₀) (p' := r₀) (q := r₁) (q' := r) rfl h₁).1
      rw [hTV] at htri
      linarith
    have htv (j : Fin 2) :
        TV (translate r (fiberShift h j t)) s ≤ Real.sqrt 2 * Real.sqrt (H j y) := by
      rw [← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
      exact (tv_hell _ _).2
    have hdy₀ : 0 ≤ dyOnPair hl h t y := (dy_mem_Icc hl h t ⟨y.val, y.property.1⟩).1
    calc
      a y ≤ (w y).toReal * dyOnPair hl h t y := mul_le_mul_of_nonneg_right (hmin y) hdy₀
      _ ≤ (w y).toReal * (Real.sqrt 2 * Real.sqrt (H 0 y) + Real.sqrt 2 * Real.sqrt (H 1 y)) :=
        mul_le_mul_of_nonneg_left (hdy.trans (add_le_add (htv 0) (htv 1))) ENNReal.toReal_nonneg
      _ = _ := by dsimp [b]; ring
  -- Bound each weighted square root by Cauchy–Schwarz and its disintegrated loss.
  have hcs (j : Fin 2) : (∫ y, b j y ∂m) ≤ Real.sqrt (balanceLoss h j t) := by
    have hle := weighted_sqrt_le m w (H j) hw (hH j)
      (fun y => parentAffinity_ne_top hl h t y) (parentAffinity_mass_le h t) (hHbound j)
    rw [(balanceLoss_disintegrate_aux hl h j t).2]
    exact hle
  refine ⟨ha, ?_⟩
  change (∫ y, a y ∂m) ≤ _
  calc
    _ ≤ ∫ y, Real.sqrt 2 * (b 0 y + b 1 y) ∂m :=
      integral_mono ha (((hb 0).add (hb 1)).const_mul _) hpoint
    _ ≤ Real.sqrt 2 * (Real.sqrt (balanceLoss h 0 t) + Real.sqrt (balanceLoss h 1 t)) := by
      rw [integral_const_mul, integral_add (hb 0) (hb 1)]
      exact mul_le_mul_of_nonneg_left (add_le_add (hcs 0) (hcs 1)) (Real.sqrt_nonneg _)
    _ ≤ 2 * Real.sqrt (Δ h t) := by
      have h₀ := Real.sq_sqrt (balanceLoss_nonneg hl h 0 t)
      have h₁ := Real.sq_sqrt (balanceLoss_nonneg hl h 1 t)
      have hΔ := Real.sq_sqrt (Δ_nonneg hl h t)
      have h₂ := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
      apply le_of_sq_le_sq
      · rw [mul_pow, h₂, mul_pow, hΔ]
        norm_num only [show (2 : ℝ) ^ 2 = 4 by norm_num]
        dsimp only [Δ]
        nlinarith only [h₀, h₁, hΔ, h₂, sq_nonneg
          (Real.sqrt (balanceLoss h 0 t) - Real.sqrt (balanceLoss h 1 t))]
      · positivity

/-- The time-integrated and minimum-weight bounds of `eq:Delta-int` and
`eq:min-weight` under the two refinement bounds in `eq:hgap`. -/
theorem affinity_loss (hl : LC p) (h : BalanceAt p π D E P) (γ : ℝ) (hγ : 0 ≤ γ)
    (hD : blockB p π D ≤ ENNReal.ofReal (1+γ) * blockB p π P)
    (hE : blockB p π E ≤ ENNReal.ofReal (1+γ) * blockB p π P) :
    (∫⁻ t : PosTime, ENNReal.ofReal (Δ h t.val) *
      ENNReal.ofReal (t.val ^ (-3/2 : ℝ))
      ∂(volume.comap (Subtype.val : PosTime → ℝ))) ≤
        ENNReal.ofReal (2*γ) * blockB p π P ∧
    ∀ t, let m := (volume : Measure (CoarseRec π P)).comap
                    (Subtype.val : positivePair h t → CoarseRec π P)
         let a := fun y : positivePair h t =>
           min (g hl h y.val) (g hl h (shiftY h t y.val)) * dyOnPair hl h t y
         Integrable a m ∧ (∫ y, a y ∂m) ≤ 2 * Real.sqrt (Δ h t) :=
  ⟨balanceLoss_integral_le hl h γ hγ hD hE, affinity_min_bound hl h⟩

end

end VarianceBound.Fluctuation
