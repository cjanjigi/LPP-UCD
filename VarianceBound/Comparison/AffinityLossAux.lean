module

public import VarianceBound.Common.PlanDefs
import Mathlib.RingTheory.Finiteness.Prod
import VarianceBound.Comparison.Distances
public import Mathlib.MeasureTheory.Measure.Haar.Unique

@[expose] public section

open MeasureTheory Measure Set
open scoped ENNReal Topology

namespace VarianceBound.Fluctuation
open RecordCoordinates

noncomputable section

local notation "LC" => LogConcave₀
attribute [local instance 1] Fintype.ofFinite

variable {d n : ℕ} {b : Reward d n} {hn : 1 ≤ n} {π : Rep b hn}
  {p : PDF (W d n)} {D E P : Block n}

private abbrev Inside (π : Rep b hn) (D E P : Block n)
    (h : Disjoint D.levels E.levels) :=
  {x : Kept π (twoBlocks D E h) // ∃ i ∈ P.levels, π.val.scoredSite i = x.val}

private def outsideEquiv (h : BalanceAt p π D E P) :
    Kept π (oneBlock P) ≃ {x : Kept π (twoBlocks D E h.disjoint) //
      ¬ ∃ i ∈ P.levels, π.val.scoredSite i = x.val} where
  toFun x :=
    ⟨⟨x.val, fun j i hi => x.property 0 i (by
      fin_cases j
      · exact h.left_subset hi
      · exact h.right_subset hi)⟩, fun ⟨i, hi, he⟩ => x.property 0 i hi he⟩
  invFun x := ⟨x.val.val, fun _ i hi he => x.property ⟨i, hi, he⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl

private def balanceSplit (h : BalanceAt p π D E P) :
    RecIndex π (oneBlock P) ⊕ (Unit ⊕ Inside π D E P h.disjoint) ≃
      RecIndex π (twoBlocks D E h.disjoint) := by
  classical
  -- List the coarse representatives first and leave the left sum free.
  let rotate := (Equiv.sumAssoc (Fin 1) (Kept π (oneBlock P))
    (Unit ⊕ Inside π D E P h.disjoint)).trans
    ((Equiv.refl (Fin 1)).sumCongr <|
      (Equiv.sumAssoc _ _ _).symm.trans <|
        (Equiv.sumComm (Kept π (oneBlock P)) Unit).sumCongr
          (Equiv.refl (Inside π D E P h.disjoint)))
  let group := (Equiv.sumAssoc (Fin 1) (Unit ⊕ Kept π (oneBlock P))
      (Inside π D E P h.disjoint)).symm
  let regroup := (Equiv.sumAssoc (Fin 1) Unit (Kept π (oneBlock P))).symm
  let block : Fin 1 ⊕ Unit ≃ Fin 2 :=
    (Equiv.sumComm (Fin 1) Unit).trans
      (((Equiv.ofUnique Unit (Fin 1)).sumCongr (Equiv.refl (Fin 1))).trans finSumFinEquiv)
  let kept := ((Equiv.sumComm _ _).trans <|
    ((Equiv.refl (Inside π D E P h.disjoint)).sumCongr (outsideEquiv h)).trans <|
      Equiv.sumCompl fun x : Kept π (twoBlocks D E h.disjoint) =>
        ∃ i ∈ P.levels, π.val.scoredSite i = x.val)
  exact rotate.trans (group.trans
    (((regroup.sumCongr (Equiv.refl _)).trans (Equiv.sumAssoc _ _ _)).trans
      (block.sumCongr kept)))

private theorem balanceSplit_coarse (h : BalanceAt p π D E P)
    (a : RecIndex π (oneBlock P)) :
    (twoBlocks_oneBlock π h.disjoint h.left_subset h.right_subset).dst
      (balanceSplit h (.inl a)) = a := by
  classical
  rcases a with a | x
  · have ha : a = 0 := Subsingleton.elim _ _
    subst a
    change (twoBlocks_oneBlock π h.disjoint h.left_subset h.right_subset).dst (.inl 1) = .inl 0
    exact RecordRefinement.dst_sum_of_subset _ (j := 1) (a := 0) h.right_subset
  · change (twoBlocks_oneBlock π h.disjoint h.left_subset h.right_subset).dst
      (.inr (outsideEquiv h x).val) = .inr x
    have hx : ¬ ∃ (a : Fin 1) (i : Fin n), i ∈ ((oneBlock P).val a).levels ∧
        π.val.scoredSite i = (outsideEquiv h x).val.val := by
      rintro ⟨a, i, hi, he⟩
      exact x.property a i hi he
    simp only [RecordRefinement.dst]
    rw [dite_eq_right hx]
    exact congrArg Sum.inr (Subtype.ext rfl)

/-- The change of coordinates in lem:balance keeps the parent sum, the left
sum, and the individually retained sites. The chart supplies
the volume-preserving shear. -/
theorem balance_coordinates (h : BalanceAt p π D E P) :
    ∃ e : Rec π (twoBlocks D E h.disjoint) ≃L[ℝ]
        CoarseRec π P × BalanceResidual π D E P h.disjoint,
      (∀ w, (e (record π (twoBlocks D E h.disjoint) w)).1 = record π (oneBlock P) w) ∧
      (∀ x, (e x).2 = (x (.inl 0), fun i => x (.inr i.val))) ∧
      MeasurePreserving e := by
  classical
  let split := balanceSplit h
  let dst := (twoBlocks_oneBlock π h.disjoint h.left_subset h.right_subset).dst
  let shear := RecordCoordinates.sumChart split (dst ∘ split ∘ Sum.inr)
  let prod := LinearEquiv.sumPiEquivProdPi ℝ Unit (Inside π D E P h.disjoint) (fun _ => ℝ)
  let reindex := prod.trans ((LinearEquiv.funUnique Unit ℝ ℝ).prodCongr (LinearEquiv.refl ℝ _))
  let e := (shear.trans ((LinearEquiv.refl ℝ _).prodCongr reindex)).toContinuousLinearEquiv
  refine ⟨e, ?_, ?_, ?_⟩
  · -- Each coarse representative receives the sum over its projection fiber.
    intro w
    change (shear (record π (twoBlocks D E h.disjoint) w)).1 = _
    rw [show (shear (record π (twoBlocks D E h.disjoint) w)).1 =
      recordProj (twoBlocks_oneBlock π h.disjoint h.left_subset h.right_subset)
        (record π (twoBlocks D E h.disjoint) w) from
        RecordCoordinates.sumChart_fst split dst (balanceSplit_coarse h) _]
    exact recordProj_record _ _
  · -- The shear leaves the residual coordinates unchanged.
    intro x
    refine Prod.ext ?_ (funext fun i => ?_)
    · rfl
    · simp [e, reindex, prod, shear, RecordCoordinates.sumChart, split, balanceSplit,
        LinearEquiv.piCongrLeft]
  · -- Both splitting the residual coordinates and evaluating its singleton preserve volume.
    have hprod : MeasurePreserving prod volume volume := volume_measurePreserving_sumPiEquivProdPi _
    have hscalar : MeasurePreserving (LinearEquiv.funUnique Unit ℝ ℝ) volume volume :=
      volume_preserving_funUnique Unit ℝ
    have hreindex : MeasurePreserving reindex volume volume :=
      (hscalar.prod (MeasurePreserving.id volume)).comp hprod
    exact ((MeasurePreserving.id volume).prod hreindex).comp
      (RecordCoordinates.sumChart_preserving split (dst ∘ split ∘ Sum.inr))

/-- The pointwise chart formula also certifies the volume normalization of the record chart.
This restates the chart preservation used in the private `record_law` in BlockRecord and
could be replaced by that preservation lemma if exported. -/
private theorem recordChart_preserving {k : ℕ} (p : PDF (W d n)) (Ds : Blocks n k) :
    MeasurePreserving (recordChart π Ds).toContinuousLinearEquiv := by
  let e := (recordChart π Ds).toContinuousLinearEquiv
  let ν : Measure (W d n) := volume.map e.symm
  have : IsAddHaarMeasure (volume : Measure (Rec π Ds × V (Free Ds))) := by
    rw [volume_eq_prod]
    infer_instance
  have : IsAddHaarMeasure ν := e.symm.isAddHaarMeasure_map (volume : Measure (Rec π Ds × V (Free Ds)))
  have hν := isAddLeftInvariant_eq_smul ν (volume : Measure (W d n))
  have hmass : (∫⁻ w, p w ∂ν) = 1 := by
    rw [lintegral_map p.measurable_density e.symm.continuous.measurable, volume_eq_prod,
      lintegral_prod (fun a => p.density (e.symm a))
        (p.measurable_density.comp e.symm.continuous.measurable).aemeasurable]
    change (∫⁻ y, ∫⁻ u, p ((recordChart π Ds).symm (y, u))) = 1
    simp_rw [← recordDensity_eq]
    exact (record_density_mass p π Ds).2
  rw [hν, lintegral_smul_measure] at hmass
  have hp : (∫⁻ w, p.density w) = 1 := p.unit_mass
  rw [hp] at hmass
  change (ν.addHaarScalarFactor volume : ℝ≥0∞) * 1 = 1 at hmass
  rw [mul_one, ENNReal.coe_eq_one] at hmass
  have he : MeasurePreserving e.symm := ⟨e.symm.continuous.measurable, by
    simpa only [hmass, one_smul] using hν⟩
  exact he.symm e.symm.toHomeomorph.toMeasurableEquiv

-- A volume-preserving linear change that fixes the first coordinate preserves
-- each fiber integral. Tonelli with a finite positive base window cancels its volume.
private theorem lintegral_chart_fiber
    {Y Z U : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [ProperSpace Y]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] [SecondCountableTopology Z]
    [NormedAddCommGroup U] [NormedSpace ℝ U] [SecondCountableTopology U]
    [MeasureSpace Y] [BorelSpace Y] [IsOpenPosMeasure (volume : Measure Y)]
    [IsFiniteMeasureOnCompacts (volume : Measure Y)]
    [MeasureSpace Z] [BorelSpace Z] [SFinite (volume : Measure Z)]
    [MeasureSpace U] [BorelSpace U] [SFinite (volume : Measure U)]
    [IsAddLeftInvariant (volume : Measure U)] [SecondCountableTopology Y]
    (e : (Y × Z) ≃L[ℝ] (Y × U)) (he : MeasurePreserving (e : Y × Z → Y × U) volume volume)
    (hfst : ∀ x : Y × Z, (e x).1 = x.1)
    (y : Y) (f : U → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ z, f (e (y, z)).2) = ∫⁻ u, f u := by
  let s := Metric.ball (0 : Y) 1
  let a : Y → ℝ≥0∞ := s.indicator 1
  let F : Y × U → ℝ≥0∞ := fun xu => a xu.1 * f (xu.2 + (e (y - xu.1, 0)).2)
  have ha : Measurable a := measurable_const.indicator Metric.isOpen_ball.measurableSet
  have hF : Measurable F := (ha.comp measurable_fst).mul (hf.comp (by fun_prop))
  have h := he.lintegral_comp hF
  rw [volume_eq_prod, lintegral_prod (fun a => F (e a)) (hF.comp he.measurable).aemeasurable,
    volume_eq_prod, lintegral_prod _ hF.aemeasurable] at h
  have hsource (x : Y) (z : Z) : F (e (x, z)) = a x * f (e (y, z)).2 := by
    have hadd : e (x, z) + e (y - x, 0) = e (y, z) := by
      rw [← e.map_add]
      congr 1
      exact Prod.ext (by change x + (y - x) = y; abel) (add_zero z)
    simp only [F, hfst]
    rw [← Prod.snd_add, hadd]
  change (∫⁻ x : Y, ∫⁻ z : Z, F (e (x, z))) = (∫⁻ x : Y, ∫⁻ u : U, F (x, u)) at h
  have hm' : Measurable (fun z : Z => f (e (y, z)).2) :=
    hf.comp (measurable_snd.comp (e.continuous.measurable.comp measurable_prodMk_left))
  simp_rw [hsource, lintegral_const_mul _ hm'] at h
  have htarget (x : Y) :
      (∫⁻ u, F (x, u)) = a x * ∫⁻ u, f u := by
    change (∫⁻ u, a x * f (u + (e (y - x, 0)).2)) = _
    have hm : Measurable (fun u => f (u + (e (y - x, 0)).2)) :=
      hf.comp (measurable_id.add_const _)
    rw [lintegral_const_mul _ hm, lintegral_add_right_eq_self]
  simp_rw [htarget, lintegral_mul_const _ ha] at h
  have hm : (∫⁻ x, a x) = volume s := by
    rw [lintegral_indicator Metric.isOpen_ball.measurableSet]
    change (∫⁻ _ : Y in s, (1 : ℝ≥0∞)) = volume s
    rw [lintegral_one, restrict_apply_univ]
  rw [hm, ENNReal.mul_right_inj (Metric.measure_ball_pos volume _ zero_lt_one).ne'
    (measure_ball_lt_top (μ := volume)).ne] at h
  exact h

/-- The chart in `lem:balance` has the prescribed parent and residual coordinates,
with the pointwise marginal identity from the volume-preserving shear and Tonelli. -/
theorem balance_chart (h : BalanceAt p π D E P) :
    ∃! _τ : BalanceChart p π D E P h, True := by
  obtain ⟨e, hc, hr, he⟩ := balance_coordinates h
  let f := (recordChart π (twoBlocks D E h.disjoint)).toContinuousLinearEquiv
  let g₀ := (recordChart π (oneBlock P)).toContinuousLinearEquiv
  let regroup := (LinearEquiv.prodAssoc ℝ (CoarseRec π P)
    (BalanceResidual π D E P h.disjoint) (V (Free (twoBlocks D E h.disjoint)))).toContinuousLinearEquiv
  let c := (f.trans (e.prodCongr (ContinuousLinearEquiv.refl ℝ _))).trans regroup
  have hregroup : MeasurePreserving regroup := volume_preserving_prodAssoc
  have hcf : MeasurePreserving c :=
    hregroup.comp ((he.prod (MeasurePreserving.id volume)).comp
      (recordChart_preserving p (twoBlocks D E h.disjoint)))
  have hc₁ (w : W d n) : (c w).1 = (g₀ w).1 := by
    change (e (recordChart π (twoBlocks D E h.disjoint) w).1).1 =
      (recordChart π (oneBlock P) w).1
    rw [recordChart_fst, recordChart_fst, hc]
  -- First integrate over the free coordinates using the fine record formula.
  have hmarg (y : CoarseRec π P) :
      (∫⁻ z, recordDensity p π (twoBlocks D E h.disjoint) (e.symm (y, z))) =
        recordDensity p π (oneBlock P) y := by
    simp_rw [recordDensity_eq]
    let e' := c.symm.trans g₀
    have : BorelSpace (BalanceResidual π D E P h.disjoint) := by infer_instance
    have : BorelSpace (BalanceResidual π D E P h.disjoint × V (Free (twoBlocks D E h.disjoint))) :=
      by infer_instance
    have hpres : MeasurePreserving e' :=
      (recordChart_preserving p (oneBlock P)).comp
        (hcf.symm c.toHomeomorph.toMeasurableEquiv)
    have hfst (x : CoarseRec π P × _) : (e' x).1 = x.1 := by
      change (g₀ (c.symm x)).1 = x.1
      rw [← hc₁, c.apply_symm_apply]
    let F := fun u => p (g₀.symm (y, u))
    have hF : Measurable F :=
      p.measurable_density.comp (g₀.symm.continuous.measurable.comp measurable_prodMk_left)
    have hchange := lintegral_chart_fiber e' hpres hfst y F hF
    change (∫⁻ z, ∫⁻ u, p (c.symm (y, (z, u)))) = _
    rw [← lintegral_prod (fun v => p (c.symm (y, v))) (p.measurable_density.comp
      (c.symm.continuous.measurable.comp measurable_prodMk_left)).aemeasurable]
    -- The transition between the two full charts fixes the parent coordinate.
    refine (lintegral_congr fun v => ?_).trans hchange
    have hv : (y, (e' (y, v)).2) = e' (y, v) := Prod.ext (hfst (y, v)).symm rfl
    change p (c.symm (y, v)) = p (g₀.symm (y, (e' (y, v)).2))
    rw [hv]
    exact congrArg (fun w : W d n => p w) (g₀.symm_apply_apply (c.symm (y, v))).symm
  refine ⟨⟨e, hc, hr, he, hmarg⟩, trivial, ?_⟩
  -- The fine recording map is onto, so the prescribed components determine the chart.
  intro τ _
  have heq : τ.equiv = e := by
    apply ContinuousLinearEquiv.ext
    funext x
    let w := f.symm (x, 0)
    have hw : record π (twoBlocks D E h.disjoint) w = x := by
      rw [← recordChart_fst]
      exact congrArg Prod.fst (f.apply_symm_apply (x, 0))
    exact Prod.ext (by rw [← hw, τ.coarse, hc]) ((τ.residual x).trans (hr x).symm)
  cases τ
  cases heq
  rfl

/-- The unique parent and residual chart of `lem:balance`. -/
def balChart (h : BalanceAt p π D E P) :=
  Classical.choose (balance_chart h).exists

local notation "Residual" => BalanceResidual π D E P

/-- The conditional density of `lem:balance` has unit mass on every positive
parent fiber, by the pointwise identity in the chart. -/
theorem balance_fiber_mass (hl : LC p) (h : BalanceAt p π D E P)
    (y : PositiveMarginal p π P) :
    let r := fun z => recordDensity p π (twoBlocks D E h.disjoint)
      ((balChart h).equiv.symm (y.val, z)) / coarsePDF p π P y.val
    Measurable r ∧ LInt r = 1 := by
  let G := coarsePDF p π P
  have hm : Measurable (fun z => recordDensity p π (twoBlocks D E h.disjoint)
      ((balChart h).equiv.symm (y.val, z))) :=
    (record_density_mass p π (twoBlocks D E h.disjoint)).1.comp
      ((balChart h).equiv.symm.continuous.measurable.comp measurable_prodMk_left)
  refine ⟨hm.div_const _, ?_⟩
  change (∫⁻ z, recordDensity p π (twoBlocks D E h.disjoint)
      ((balChart h).equiv.symm (y.val, z)) / G y.val) = 1
  simp_rw [div_eq_mul_inv]
  rw [lintegral_mul_const _ hm, (balChart h).marginal_eq]
  exact ENNReal.mul_inv_cancel y.property.ne'
    ((record_pdf p hl π (oneBlock P)).2.2.1 y.val).ne

/-- The conditional PDF in `lem:balance` on a positive parent fiber. -/
def q (hl : LC p) (h : BalanceAt p π D E P) (y : PositiveMarginal p π P) :
    PDF (Residual h.disjoint) :=
  let r := fun z => recordDensity p π (twoBlocks D E h.disjoint)
    ((balChart h).equiv.symm (y.val, z)) / coarsePDF p π P y.val
  ⟨r, (balance_fiber_mass hl h y).1, (balance_fiber_mass hl h y).2⟩

/-- The fibers of `lem:balance` inherit log-concavity by affine restriction
and normalization. -/
theorem balance_fiber_lc (hl : LC p) (h : BalanceAt p π D E P)
    (y : PositiveMarginal p π P) : LC (q hl h y) := by
  let T : (Residual h.disjoint) →ᵃ[ℝ] CoarseRec π P × (Residual h.disjoint) :=
    (AffineMap.const ℝ (Residual h.disjoint) y.val).prod (AffineMap.id ℝ (Residual h.disjoint))
  let f := recordDensity p π (twoBlocks D E h.disjoint)
  have hs : LC (fun z : (Residual h.disjoint) => f ((balChart h).equiv.symm (y.val, z))) :=
    lc_pull (record_pdf p hl π (twoBlocks D E h.disjoint)).2.1
      ((balChart h).equiv.symm.toLinearEquiv.toAffineEquiv.toAffineMap.comp T)
  have hscaled := lc_scale hs (coarsePDF p π P y.val)⁻¹
    (ENNReal.inv_lt_top.mpr y.property)
  change LC (fun z : Residual h.disjoint => f ((balChart h).equiv.symm (y.val, z)) /
    coarsePDF p π P y.val)
  simpa only [div_eq_mul_inv, mul_comm] using hscaled

/-- The fiber TV in `lem:balance` compares the two shifts of the same
conditional PDF, in the residual coordinates with the first sum retained. -/
def dy (hl : LC p) (h : BalanceAt p π D E P) (t : ℝ)
    (y : PositiveMarginal p π P) : ℝ :=
  TV (translate (q hl h y) (t • ((1 : ℝ), (0 : V _)))) (q hl h y)

/-- The fiber TV in `eq:min-weight` restricted to the positive-pair domain. -/
def dyOnPair (hl : LC p) (h : BalanceAt p π D E P) (t : ℝ)
    (y : positivePair h t) : ℝ :=
  dy hl h t ⟨y.val, y.property.1⟩

/-- In the coordinates of `lem:balance`, shifting either active sum translates
the parent sum, and only the first shift changes the retained sum. -/
theorem balance_sum_chart (h : BalanceAt p π D E P) (j : Fin 2) :
    (balChart h).equiv (sumVec π (twoBlocks D E h.disjoint) j) =
      (sumVec π (oneBlock P) 0, ((if j = 0 then 1 else 0), 0)) := by
  let ref := twoBlocks_oneBlock π h.disjoint h.left_subset h.right_subset
  let f := recordChart π (twoBlocks D E h.disjoint)
  let v := sumVec π (twoBlocks D E h.disjoint) j
  have hv : record π (twoBlocks D E h.disjoint) (f.symm (v, 0)) = v := by
    rw [← recordChart_fst, LinearEquiv.apply_symm_apply]
  apply Prod.ext
  · change ((balChart h).equiv v).1 = _
    rw [← hv, (balChart h).coarse, ← recordProj_record ref, hv]
    change ref.pushVec v = _
    apply RecordRefinement.push_sumVec
    fin_cases j
    · exact h.left_subset
    · exact h.right_subset
  · rw [(balChart h).residual]
    fin_cases j <;> ext i <;> simp [sumVec]

/-- Joint measurability of the conditional densities in `lem:balance`. -/
theorem measurable_balance_q (hl : LC p) (h : BalanceAt p π D E P) :
    Measurable (fun yz : PositiveMarginal p π P × Residual h.disjoint => q hl h yz.1 yz.2) := by
  have hm : Measurable (fun yz : PositiveMarginal p π P × Residual h.disjoint =>
      ((yz.1 : CoarseRec π P), yz.2)) :=
    (measurable_subtypeVal.comp measurable_fst).prodMk measurable_snd
  exact ((record_density_mass p π (twoBlocks D E h.disjoint)).1.comp
    ((balChart h).equiv.symm.continuous.measurable.comp hm)).div
      ((coarsePDF p π P).measurable_density.comp (measurable_subtypeVal.comp measurable_fst))

/-- On positive fibers, multiplying the normalized density by the parent
density recovers the joint density in `lem:balance`. -/
theorem balance_q_mul (hl : LC p) (h : BalanceAt p π D E P)
    (y : PositiveMarginal p π P) (z : Residual h.disjoint) :
    coarsePDF p π P y.val * q hl h y z =
      recordDensity p π (twoBlocks D E h.disjoint) ((balChart h).equiv.symm (y.val, z)) := by
  change coarsePDF p π P y.val * (_ / coarsePDF p π P y.val) = _
  rw [mul_comm, ENNReal.div_mul_cancel y.property.ne'
    ((record_pdf p hl π (oneBlock P)).2.2.1 y.val).ne]

/-- This restates the private `measurable_edist_density` from Distances, which could
replace it if exported. -/
private theorem measurable_edist {X : Type*} [MeasurableSpace X] {f g : X → ℝ≥0∞}
    (hf : Measurable f) (hg : Measurable g) : Measurable (fun x => edist (f x) (g x)) := by
  simp only [ENNReal.edist_eq_max]
  exact (hf.sub hg).max (hg.sub hf)

/-- This restates the private `lintegral_edist_pdf_le` from Distances after dividing
by two, and that lemma could replace the local bound if exported. -/
private theorem edist_integral_half_le_one {X : Type*} [MeasureSpace X] (r s : PDF X) :
    (∫⁻ x, edist (r x) (s x)) / 2 ≤ 1 := by
  have h (x : X) : edist (r x) (s x) ≤ r x + s x := by
    simpa only [ENNReal.edist_zero_right, ENNReal.edist_zero_left] using
      (edist_triangle (r x) 0 (s x))
  have hs : (∫⁻ x, r x + s x) = 2 := by
    have hr : (∫⁻ x, r x) = 1 := r.unit_mass
    have hs : (∫⁻ x, s x) = 1 := s.unit_mass
    rw [lintegral_add_left r.measurable_density, hr, hs, one_add_one_eq_two]
  have hle := (lintegral_mono h).trans_eq hs
  exact (ENNReal.div_le_iff_le_mul (by norm_num) (by norm_num)).2 (by simpa using hle)

/-- The fiber TV of `lem:balance` is measurable on the positive parent subtype. -/
theorem measurable_dy (hl : LC p) (h : BalanceAt p π D E P) (t : ℝ) :
    Measurable (dy hl h t) := by
  have hq := measurable_balance_q hl h
  have hs : Measurable (fun yz : PositiveMarginal p π P × Residual h.disjoint =>
      q hl h yz.1 (yz.2 - t • ((1 : ℝ), (0 : V _)))) :=
    hq.comp (measurable_fst.prodMk (measurable_snd.sub_const _))
  exact (((measurable_edist hs hq).lintegral_prod_right').div_const 2).ennreal_toReal

/-- The fiber TV in `lem:balance` is between zero and one. -/
theorem dy_mem_Icc (hl : LC p) (h : BalanceAt p π D E P) (t : ℝ)
    (y : PositiveMarginal p π P) : dy hl h t y ∈ Icc (0 : ℝ) 1 := by
  refine ⟨ENNReal.toReal_nonneg, ?_⟩
  rw [dy, tv_eq_one_sub_overlap]
  exact sub_le_self _ ENNReal.toReal_nonneg

/-- Disintegration of balanced TV in `lem:balance` through the law of the
positive parent fibers. -/
theorem balanced_fibers (hl : LC p) (h : BalanceAt p π D E P) (t : ℝ) :
    Integrable (dy hl h t) (coarseLaw h) ∧
    U_bal_pdf p π D E h.disjoint t = ∫ y, dy hl h t y ∂coarseLaw h := by
  let G := coarsePDF p π P
  let s : Set (CoarseRec π P) := {y | 0 < G y}
  let e := (balChart h).equiv
  let f := recordPDF p π (twoBlocks D E h.disjoint)
  let F := fun yz => f (e.symm yz)
  let v : Residual h.disjoint := t • ((1 : ℝ), (0 : V _))
  let J := fun yz : CoarseRec π P × Residual h.disjoint =>
    edist (F (yz.1, yz.2 - v)) (F yz)
  let k := fun y => (∫⁻ z, J (y, z)) / 2
  have hs : MeasurableSet s := measurableSet_lt measurable_const G.measurable_density
  have hF : Measurable F := f.measurable_density.comp e.symm.continuous.measurable
  have hJ : Measurable J :=
    measurable_edist (hF.comp (measurable_fst.prodMk (measurable_snd.sub_const _))) hF
  have : IsFiniteMeasure (coarseLaw h) :=
    MeasureTheory.IsFiniteMeasure_comap _ (μ := G.law)
  have hint : Integrable (dy hl h t) (coarseLaw h) :=
    (integrable_const 1).mono' (measurable_dy hl h t).aestronglyMeasurable
      (ae_of_all _ fun y => by
        rw [Real.norm_of_nonneg (dy_mem_Icc hl h t y).1]
        exact (dy_mem_Icc hl h t y).2)
  refine ⟨hint, ?_⟩
  -- The balanced shift fixes y and moves the residual by -v.
  have he : e (t • (balDir π D E h.disjoint).vec) = (0, -v) := by
    change e (t • (directionFor (balVec π D E h.disjoint) _).vec) = _
    rw [directionFor_vec, e.map_smul, balVec, e.map_sub]
    simp [e, balance_sum_chart, v]
  let f' := translate f (t • (balDir π D E h.disjoint).vec)
  have hdist := (chartPDF_dist f f' e.toHomeomorph.toMeasurableEquiv
    (balChart h).volume_preserving).1
  -- Shift z by -v inside the chart's TV formula and apply Tonelli.
  have hTV : U_bal_pdf p π D E h.disjoint t = (∫⁻ y, k y).toReal := by
    change TV f f' = _
    rw [← hdist, TV]
    have hpoint (yz : CoarseRec π P × Residual h.disjoint) :
        edist (chartPDF f e.toHomeomorph.toMeasurableEquiv (balChart h).volume_preserving yz)
          (chartPDF f' e.toHomeomorph.toMeasurableEquiv (balChart h).volume_preserving yz) =
          J (yz.1, yz.2 + v) := by
      change edist (F yz) (f (e.symm yz - t • (balDir π D E h.disjoint).vec)) = _
      rw [show e.symm yz - t • (balDir π D E h.disjoint).vec =
        e.symm (yz.1, yz.2 + v) by apply e.injective; simp [he, Prod.sub_def]]
      simp [J]
      rfl
    simp_rw [hpoint]
    rw [volume_eq_prod, lintegral_prod (fun yz => J (yz.1, yz.2 + v)) (hJ.comp
      (measurable_fst.prodMk (measurable_snd.add_const v))).aemeasurable]
    have hshift (y : CoarseRec π P) : (∫⁻ z, J (y, z + v)) = ∫⁻ z, J (y, z) :=
      lintegral_add_right_eq_self (fun z => J (y, z)) v
    change ((∫⁻ y, ∫⁻ z, J (y, z + v)) / 2).toReal = _
    simp_rw [hshift]
    congr 1
    simp only [k, div_eq_mul_inv, ← lintegral_mul_const _ hJ.lintegral_prod_right']
  -- Each zero-marginal slice and its translated copy vanish almost everywhere.
  have hzero (y : CoarseRec π P) (hy : y ∉ s) : k y = 0 := by
    have hmass : (∫⁻ z, F (y, z)) = 0 := by
      change ¬ 0 < G y at hy
      exact ((balChart h).marginal_eq y).trans (nonpos_iff_eq_zero.mp (le_of_not_gt hy))
    have hm : Measurable (fun z => F (y, z)) := hF.comp measurable_prodMk_left
    have h₀ := (lintegral_eq_zero_iff hm).1 hmass
    have h₁ := (lintegral_eq_zero_iff (hm.comp (measurable_id.sub_const v))).1
      ((lintegral_sub_right_eq_self (fun z => F (y, z)) v).trans hmass)
    have hj : ∀ᵐ z ∂(volume : Measure (Residual h.disjoint)), J (y, z) = 0 := by
      filter_upwards [h₀, h₁] with z hz hz'
      change F (y, z - v) = 0 at hz'
      simp [J, hz, hz']
    simp only [k, lintegral_congr_ae hj, lintegral_zero, ENNReal.zero_div]
  -- The other slices factor as the parent density times the conditional TV.
  have hpos (y : s) : k y.val = G y.val * ENNReal.ofReal (dy hl h t y) := by
    let r := q hl h y
    let r' := translate r v
    have hm := measurable_edist r'.measurable_density r.measurable_density
    have hJ' (z : Residual h.disjoint) : J (y, z) = G y.val * edist (r' z) (r z) := by
      change edist (F (y, z - v)) (F (y, z)) = _
      change edist (recordDensity p π (twoBlocks D E h.disjoint) (e.symm (y.val, z - v)))
        (recordDensity p π (twoBlocks D E h.disjoint) (e.symm (y.val, z))) = _
      rw [← balance_q_mul hl h y (z - v), ← balance_q_mul hl h y z]
      exact ENNReal.edist_mul_left (r' z) (r z)
        ((record_pdf p hl π (oneBlock P)).2.2.1 y.val).ne
    have hfinite := ne_top_of_le_ne_top ENNReal.one_ne_top (edist_integral_half_le_one r' r)
    change (∫⁻ z, J (y, z)) / 2 = G y.val * ENNReal.ofReal (((∫⁻ z, edist (r' z) (r z)) / 2).toReal)
    simp_rw [hJ', lintegral_const_mul _ hm, ENNReal.ofReal_toReal hfinite,
      div_eq_mul_inv, mul_assoc]
  -- Restrict to the positive fibers and absorb their density in the parent law.
  have hIntegral : (∫⁻ y, k y) = ∫⁻ y, ENNReal.ofReal (dy hl h t y) ∂coarseLaw h := by
    have hsupport : Function.support k ⊆ s := fun y hy => by
      by_contra hys
      exact hy (hzero y hys)
    rw [← setLIntegral_eq_of_support_subset hsupport, ← lintegral_subtype_comap hs]
    have hlaw : coarseLaw h = (volume.comap (Subtype.val : s → CoarseRec π P)).withDensity
        (fun y : s => G y.val) :=
      by
        refine Measure.ext fun S hS => ?_
        change ((volume.withDensity G.density).comap (Subtype.val : s → CoarseRec π P)) S = _
        rw [comap_subtypeVal_apply hs, withDensity_apply _ (hs.subtype_image hS),
          withDensity_apply _ hS]
        exact (setLIntegral_subtype hs S (fun y => G y)).symm
    rw [hlaw]
    have hm : Measurable (fun y : s => G y.val) :=
      G.measurable_density.comp measurable_subtypeVal
    have hd : Measurable (fun y : s => ENNReal.ofReal (dy hl h t y)) :=
      (measurable_dy hl h t).ennreal_ofReal
    change (∫⁻ y : s, k y.val ∂volume.comap Subtype.val) =
      ∫⁻ y : s, ENNReal.ofReal (dy hl h t y) ∂(volume.comap Subtype.val).withDensity (fun y : s => G y.val)
    rw [lintegral_withDensity_eq_lintegral_mul _ hm hd]
    exact lintegral_congr hpos
  rw [hTV, hIntegral, ← integral_toReal (measurable_dy hl h t).ennreal_ofReal.aemeasurable
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  exact integral_congr_ae (ae_of_all _ fun y => ENNReal.toReal_ofReal (dy_mem_Icc hl h t y).1)

end

end VarianceBound.Fluctuation
