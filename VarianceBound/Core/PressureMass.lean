module

public import VarianceBound.Common.PlanDefs3
import Mathlib.MeasureTheory.Order.Group.Lattice
import VarianceBound.Comparison.Overlap
import VarianceBound.Core.FiberRatio
import VarianceBound.Core.PressureAux
import VarianceBound.Core.PressureMassAux
import VarianceBound.Fluctuation.Model.ExcursionAux

@[expose] public section

open MeasureTheory Measure Filter Set
open scoped BigOperators ENNReal Topology

namespace VarianceBound.Fluctuation

noncomputable section

variable {d n : ℕ} {b : Reward d n} {hn : 1 ≤ n} {π : Rep b hn} {f : ℝ → ℝ}

private theorem block_level_in_buffer (D : LocalBlock π) : D.levels ⊆ D.buffer.levels := by
  intro i hi
  simp only [Block.levels, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
  exact ⟨(Nat.sub_le ..).trans hi.1, hi.2.trans_le (Nat.le_add_right ..)⟩

private abbrev ExtSite (D : LocalBlock π) :=
  {x : Site d n // ∀ i : Fin D.length, π.val.scoredSite (D.toBlock.index i) ≠ x}
private theorem local_sum_from_buffer [Fact (LogConcaveDensity f)] (D : LocalBlock π)
    (e e' : Ext D)
    (h : ∀ x : ExtSite D, (∃ i ∈ D.buffer.levels, level x.val.val = i.val) → e x = e' x) :
    k f D e = k f D e' := by
  have hfeas : Feasible f D e = Feasible f D e' := by
    ext v
    suffices hgap : ∀ g ∈ D.localExcursions, gap g (assemble e v) = gap g (assemble e' v) by
      change ((∀ i, 0 < f (v i)) ∧ _) ↔ ((∀ i, 0 < f (v i)) ∧ _)
      exact and_congr_right fun _ =>
        ⟨fun h g hg => hgap g hg ▸ h g hg, fun h g hg => (hgap g hg).symm ▸ h g hg⟩
    intro g hg
    have hgB : I g ⊆ D.buffer.levels := (Finset.mem_filter.mp hg).2.1
    have hshift (ρ : Path (0 : Vertex d) n) (i : Fin n) (hi : i ∈ I g) :
        assemble e v (ρ.scoredSite i) = assemble e' v (ρ.scoredSite i) := by
      by_cases ha : ∃ j : Fin D.length, π.val.scoredSite (D.toBlock.index j) = ρ.scoredSite i
      · simp only [assemble, dite_eq_left ha]
      · rw [assemble, dite_eq_right ha, assemble, dite_eq_right ha]
        exact h _ ⟨i, hgB hi, scoredSite_level ρ i⟩
    rw [excursion_gap_sum g (assemble e v), excursion_gap_sum g (assemble e' v)]
    apply congrArg (gap g 0 + ·)
    apply Finset.sum_congr rfl
    intro i hi
    rw [hshift π.val i hi, hshift g.val.val i hi]
  funext s
  unfold k
  apply integral_congr_ae
  refine ae_of_all _ fun v => ?_
  simp only [hfeas]

private theorem pressure_eq_of_local_sum (hf : Normalized f) (D : LocalBlock π)
    (e e' : Ext D) :
    letI : Fact (LogConcaveDensity f) := ⟨hf.1.1⟩
    k f D e = k f D e' → ∀ (s : ℝ) (hs : 0 < k f D e s) (hs' : 0 < k f D e' s),
      ψ hf D e ⟨s, hs⟩ = ψ hf D e' ⟨s, hs'⟩ := by
  intro h s hs hs'
  have hd := Classical.choose_spec (pressure_right hf D e ⟨s, hs⟩)
  have hd' := Classical.choose_spec (pressure_right hf D e' ⟨s, hs'⟩)
  unfold ψ
  have heq := congrArg (fun K => derivWithin (Real.log ∘ K) (Ici s) s) h
  exact congrArg Neg.neg ((hd.derivWithin (uniqueDiffWithinAt_Ici s)).symm.trans
    (heq.trans (hd'.derivWithin (uniqueDiffWithinAt_Ici s))))

private theorem blockSum_eq_record (D : LocalBlock π) (w : W d n) :
    blockSum D w = ∑ i ∈ D.levels, w (π.val.scoredSite i) := by
  rw [Finset.sum_subtype D.levels (fun _ => Iff.rfl)]
  exact Fintype.sum_equiv (D.levels.orderIsoOfFin rfl).toEquiv _ _ (fun _ => rfl)

private abbrev ResidualSites (D E : LocalBlock π) (h : Disjoint D.levels E.levels) :=
  Kept π (twoBlocks D.toBlock E.toBlock h)

private def readResidual (D E : LocalBlock π) {h : Disjoint D.levels E.levels}
    (z : PairRecord π D.toBlock E.toBlock h) : ResidualRecord π D.toBlock E.toBlock h :=
  (z (.inl 1), fun i => z (.inr i))

private theorem residual_kernel_eq (D E : LocalBlock π)
    (hbDE : Disjoint D.buffer.levels E.buffer.levels) [Fact (LogConcaveDensity f)]
    (w : W d n) :
    let h := local_disjoint hbDE
    let y := readResidual D E (pairRecord π D.toBlock E.toBlock h w)
    k f D (extD D E y) = k f D (exterior D w) ∧
    k f E (extE D E y) = k f E (exterior E w) := by
  let h := local_disjoint hbDE
  let y := readResidual D E (pairRecord π D.toBlock E.toBlock h w)
  have hsite (A B : LocalBlock π) (hAB : Disjoint A.buffer.levels B.buffer.levels)
      (x : ExtSite A) (i : Fin n) (hi : i ∈ A.buffer.levels) (hlev : level x.val.val = i.val) :
      (∀ j ∈ A.levels, π.val.scoredSite j ≠ x.val) ∧
      (∀ j ∈ B.levels, π.val.scoredSite j ≠ x.val) := by
    constructor
    · intro j hj
      let a := A.levels.orderIsoOfFin rfl
      let u := a.symm ⟨j, hj⟩
      have hu : A.toBlock.index u = j := congrArg Subtype.val (a.apply_symm_apply ⟨j, hj⟩)
      exact hu ▸ x.property u
    · intro j hj he
      have hej : j = i := Fin.ext ((scoredSite_level π.val j).symm.trans
        ((congrArg (fun x : Site d n => level x.val) he).trans hlev))
      exact Finset.disjoint_left.mp hAB hi (hej ▸ block_level_in_buffer B hj)
  constructor
  · apply local_sum_from_buffer
    rintro x ⟨i, hi, hl⟩
    obtain ⟨hD, hE⟩ := hsite D E hbDE x i hi hl
    have hkeep : ∀ j i, i ∈ ((twoBlocks D.toBlock E.toBlock h).val j).levels →
        π.val.scoredSite i ≠ x.val := by
      intro j
      fin_cases j
      · exact hD
      · exact hE
    simp only [extD, residualExterior, dite_eq_left hkeep]
    rfl
  · apply local_sum_from_buffer
    rintro x ⟨i, hi, hl⟩
    obtain ⟨hE, hD⟩ := hsite E D hbDE.symm x i hi hl
    have hkeep : ∀ j i, i ∈ ((twoBlocks D.toBlock E.toBlock h).val j).levels →
        π.val.scoredSite i ≠ x.val := by
      intro j
      fin_cases j
      · exact hD
      · exact hE
    simp only [extE, dite_eq_left hkeep]
    rfl

private def splitPair (D E : LocalBlock π) (h : Disjoint D.levels E.levels) :
    PairRecord π D.toBlock E.toBlock h ≃L[ℝ] ℝ × V (Fin 1 ⊕ ResidualSites D E h) :=
  let I := ResidualSites D E h
  let e := ((Equiv.sumCongr (finSumFinEquiv (m := 1) (n := 1)) (Equiv.refl I)).symm).trans
    (Equiv.sumAssoc (Fin 1) (Fin 1) I)
  let reindex := LinearEquiv.piCongrLeft ℝ (fun _ : Fin 1 ⊕ (Fin 1 ⊕ I) => ℝ) e
  let split := LinearEquiv.sumPiEquivProdPi ℝ (Fin 1) (Fin 1 ⊕ I) (fun _ => ℝ)
  (reindex.trans (split.trans
    ((LinearEquiv.funUnique (Fin 1) ℝ ℝ).prodCongr (LinearEquiv.refl ℝ _)))).toContinuousLinearEquiv

private theorem splitPair_preserving (D E : LocalBlock π) (h : Disjoint D.levels E.levels) :
    MeasurePreserving (splitPair D E h) := by
  unfold splitPair
  let I := ResidualSites D E h
  let e := ((Equiv.sumCongr (finSumFinEquiv (m := 1) (n := 1)) (Equiv.refl I)).symm).trans
    (Equiv.sumAssoc (Fin 1) (Fin 1) I)
  have he := volume_measurePreserving_piCongrLeft (fun _ : Fin 1 ⊕ (Fin 1 ⊕ I) => ℝ) e
  exact ((volume_preserving_funUnique (Fin 1) ℝ).prod (MeasurePreserving.id volume)).comp
    ((volume_measurePreserving_sumPiEquivProdPi _).comp he)

private def splitResidual (D E : LocalBlock π) {h : Disjoint D.levels E.levels}
    (y : V (Fin 1 ⊕ ResidualSites D E h)) : ResidualRecord π D.toBlock E.toBlock h :=
  (y (.inl 0), fun i => y (.inr i))

private theorem splitPair_symm (D E : LocalBlock π) (h : Disjoint D.levels E.levels)
    (s : ℝ) (y : V (Fin 1 ⊕ ResidualSites D E h)) :
    (splitPair D E h).symm (s, y) = insertPair s (splitResidual D E y) := by
  funext i
  rcases i with j | x
  · fin_cases j <;> rfl
  · rfl

private theorem splitPair_sumVec (D E : LocalBlock π) (h : Disjoint D.levels E.levels) :
    splitPair D E h (sumVec π (twoBlocks D.toBlock E.toBlock h) 0) = (1, 0) := by
  apply (splitPair D E h).symm.injective
  rw [ContinuousLinearEquiv.symm_apply_apply, splitPair_symm]
  funext i
  rcases i with j | x
  · fin_cases j <;> rfl
  · rfl

private theorem capped_fiber_tv {I : Type*} [Fintype I] (p : PDF (ℝ × V I))
    (hl : LogConcave₀ p) (t : ℝ) (ht : 0 ≤ t) (y : V I) (B : ℝ≥0∞)
    (hB : ∀ᵐ s ∂(volume : Measure ℝ), p (s, y) ≤ B) :
    (∫⁻ s, edist (p (s, y)) (p (s - t, y))) / 2 ≤
      min (∫⁻ s, p (s, y)) (ENNReal.ofReal t * B) := by
  apply le_min
  · -- Both translates have the same fiber mass.
    let u : ℝ → ℝ≥0∞ := fun s => p (s, y)
    have hu : Measurable u := p.measurable_density.comp measurable_prodMk_right
    calc
      _ ≤ (∫⁻ s, u s + u (s - t)) / 2 := by
        gcongr with s
        rw [ENNReal.edist_eq_max]
        exact max_le (tsub_le_self.trans le_self_add) (tsub_le_self.trans le_add_self)
      _ = _ := by
        rw [lintegral_add_left hu, lintegral_sub_right_eq_self u t, ← two_mul,
          mul_comm, ENNReal.mul_div_cancel_right (by norm_num) (by norm_num)]
  · -- Apply tv-fiber and remove all heights beyond the essential peak bound.
    rw [fiber_tv p hl t ht]
    let J := {r : ℝ | r ∈ Ioi (0 : ℝ) ∧ ENNReal.ofReal r ≤ B}
    have hJ : MeasurableSet J :=
      measurableSet_Ioi.inter (measurableSet_le continuous_id.measurable.ennreal_ofReal measurable_const)
    have hdom (r : ℝ) (hr : r ∈ Ioi (0 : ℝ)) :
        min (ENNReal.ofReal t) (volume {s : ℝ | ENNReal.ofReal r < p (s, y)}) ≤
          J.indicator (fun _ => ENNReal.ofReal t) r := by
      by_cases h : ENNReal.ofReal r ≤ B
      · rw [indicator_of_mem (show r ∈ J from ⟨hr, h⟩)]
        exact min_le_left _ _
      · have hz : volume {s : ℝ | ENNReal.ofReal r < p (s, y)} = 0 := by
          have hae : ∀ᵐ s ∂(volume : Measure ℝ), ¬ENNReal.ofReal r < p (s, y) :=
            hB.mono fun _ hs => not_lt_of_ge (hs.trans (le_of_not_ge h))
          simpa only [not_not] using (ae_iff.mp hae)
        rw [hz, min_eq_right (zero_le : (0 : ℝ≥0∞) ≤ _),
          indicator_of_notMem (fun hrJ : r ∈ J => h hrJ.2)]
    refine (lintegral_mono_ae ((ae_restrict_mem measurableSet_Ioi).mono hdom)).trans ?_
    rw [lintegral_indicator hJ, setLIntegral_const, Measure.restrict_apply hJ,
      inter_eq_left.mpr (show J ⊆ Ioi (0 : ℝ) from fun _ hr => hr.1)]
    by_cases htop : B = ⊤
    · rw [htop]
      gcongr
      exact le_top
    · have hsub : J ⊆ Ioc (0 : ℝ) B.toReal := by
        intro r hr
        exact ⟨hr.1, (ENNReal.ofReal_le_iff_le_toReal htop).mp hr.2⟩
      gcongr
      exact (measure_mono hsub).trans_eq (by
        rw [Real.volume_Ioc, sub_zero, ENNReal.ofReal_toReal htop])

private theorem measurable_guarded_pressure {X : Type*} [MeasurableSpace X]
    (hf : Normalized f) (D : LocalBlock π) (z : X → Ext D × ℝ) (hz : Measurable z) :
    letI : Fact (LogConcaveDensity f) := ⟨hf.1.1⟩
    Measurable (fun x => if h : 0 < k f D (z x).1 (z x).2 then
      ψ hf D (z x).1 ⟨(z x).2, h⟩ else 0) := by
  let : Fact (LogConcaveDensity f) := ⟨hf.1.1⟩
  let S := {x | 0 < k f D (z x).1 (z x).2}
  let lift (x : S) : {z : Ext D × ℝ // 0 < k f D z.1 z.2} := ⟨z x.val, x.property⟩
  have hK : Measurable (fun z : Ext D × ℝ => k f D z.1 z.2) := (local_kernel D hf).1
  have hS : MeasurableSet S := measurableSet_lt measurable_const (hK.comp hz)
  have hLift : Measurable lift := (hz.comp measurable_subtypeVal).subtype_mk
  have hM := (pressure_ac hf D).1.comp hLift
  exact hM.dite measurable_const hS

/-- The capped pressure test of `eq:mass-test`. This uses `ratio_monotone`, `positive_first_sum` and `positive_residual_sum`. -/
theorem pressure_mass_test_of_deps
    (h_ratio_monotone : ∀ {d n : ℕ} {b : Reward d n} {hn : 1 ≤ n} {f : ℝ → ℝ}
        (hf : Normalized f) (c : Cell f b hn) (D E : LocalBlock c.val)
        (hbDE : Disjoint D.buffer.levels E.buffer.levels),
        letI : Fact (LogConcaveDensity f) := ⟨hf.1.1⟩
        let h : Disjoint D.toBlock.levels E.toBlock.levels := local_disjoint hbDE
        ∀ y : ResidualRecord c.val D.toBlock E.toBlock h,
          let q := fun s : Sums f D (extD D E y) =>
            pDE hf.1 c D E h s.val y / k f D (extD D E y) s.val
          Monotone q ∧ ∃ M : ℝ, ∀ s, q s ≤ M)
    (h_positive_first_sum : ∀ {d n : ℕ} {b : Reward d n} {hn : 1 ≤ n} {f : ℝ → ℝ}
        (hf : Normalized f) (c : Cell f b hn) (D E : LocalBlock c.val)
        (hbDE : Disjoint D.buffer.levels E.buffer.levels),
        letI : Fact (LogConcaveDensity f) := ⟨hf.1.1⟩
        let h : Disjoint D.toBlock.levels E.toBlock.levels := local_disjoint hbDE
        ∀ {y : ResidualRecord c.val D.toBlock E.toBlock h},
          ∀ s : ℝ, 0 < pDE hf.1 c D E h s y → 0 < k f D (extD D E y) s)
    (h_positive_residual_sum : ∀ {d n : ℕ} {b : Reward d n} {hn : 1 ≤ n} {f : ℝ → ℝ}
        (hf : Normalized f) (c : Cell f b hn) (D E : LocalBlock c.val)
        (hbDE : Disjoint D.buffer.levels E.buffer.levels),
        letI : Fact (LogConcaveDensity f) := ⟨hf.1.1⟩
        let h : Disjoint D.toBlock.levels E.toBlock.levels := local_disjoint hbDE
        ∀ {y : ResidualRecord c.val D.toBlock E.toBlock h},
          (∃ s, 0 < pDE hf.1 c D E h s y) → 0 < k f E (extE D E y) y.1)
    {d n : ℕ} {b : Reward d n} {hn : 1 ≤ n} {f : ℝ → ℝ} (hf : Normalized f) (c : Cell f b hn)
    (G : PairGeometry n) (t : ℝ) (ht : 0 < t) :
    letI : Fact (LogConcaveDensity f) := ⟨hf.1.1⟩
    let a := fun w : Ωπ c => min 1 (t * max 0 (ψAt hf c (onPath c.val G.E) w))
    Integrable a (Pπ c) ∧ Integrable (pressureDiff hf c G) (Pπ c) ∧
    1 - Real.exp (-t * A_D hf.1 c G.P) ≤
      (∫ w, a w ∂Pπ c) + t * ∫ w, pressureDiff hf c G w ∂Pπ c := by
  let : Fact (LogConcaveDensity f) := ⟨hf.1.1⟩
  let D := onPath c.val G.D
  let E := onPath c.val G.E
  let a (w : Ωπ c) := min 1 (t * max 0 (ψAt hf c E w))
  let δ := pressureDiff hf c G
  change Integrable a (Pπ c) ∧ Integrable δ (Pπ c) ∧
    1 - Real.exp (-t * A_D hf.1 c G.P) ≤ (∫ w, a w ∂Pπ c) + t * ∫ w, δ w ∂Pπ c
  -- The local unimodality estimate supplies the two finite conditional pressures.
  have hiD := (pressure_cell_integrable hf c D).1
  have hiE := (pressure_cell_integrable hf c E).1
  have ha0 (w : Ωπ c) : 0 ≤ a w := le_min zero_le_one (mul_nonneg ht.le (le_max_left _ _))
  have hconst (u : ℝ) : AEMeasurable (fun _ : Ωπ c => u) (Pπ c) := aemeasurable_const
  have hma : AEMeasurable a (Pπ c) :=
    (hconst 1).min ((hconst t).mul ((hconst 0).max hiE.aestronglyMeasurable.aemeasurable))
  have hia : Integrable a (Pπ c) :=
    (integrable_const (1 : ℝ)).mono' hma.aestronglyMeasurable
      (ae_of_all _ fun w => by rw [Real.norm_eq_abs, abs_of_nonneg (ha0 w)]; exact min_le_left _ _)
  have hiδ : Integrable δ (Pπ c) := (hiD.sub hiE).abs
  refine ⟨hia, hiδ, ?_⟩
  obtain ⟨hBuffers, hDP, hEP, _⟩ := pair_geometry_properties G
  have hbDE : Disjoint D.buffer.levels E.buffer.levels := hBuffers
  let h := local_disjoint (D := D) (E := E) hbDE
  let Ds := twoBlocks D.toBlock E.toBlock h
  let p := cellPDF hf.1 c
  let q := recordPDF p c.val Ds
  have hrec := record_pdf p (cell_pdf_lc hf.1 c) c.val Ds
  let ref := twoBlocks_oneBlock c.val h ((block_level_in_buffer D).trans hDP)
    ((block_level_in_buffer E).trans hEP)
  let v := directionFor (sumVec c.val Ds 0) (sumVec_ne_zero c.val Ds 0)
  have hv : v.vec = sumVec c.val Ds 0 := directionFor_vec _ _
  have hvP : ref.pushVec v.vec = (blockDir c.val G.P).vec := by
    rw [hv, blockDir, directionFor_vec, ref.push_sumVec (j := 0) (a := 0)]
    exact (block_level_in_buffer D).trans hDP
  have hP0 : ref.pushVec v.vec ≠ 0 := by
    rw [hvP, blockDir, directionFor_vec]
    exact sumVec_ne_zero c.val (oneBlock G.P) 0
  have hvDir : ref.push v hP0 = blockDir c.val G.P := by
    have hcongr (x y : Rec c.val (oneBlock G.P)) (hx : x ≠ 0) (hy : y ≠ 0)
        (hxy : x = y) : directionFor x hx = directionFor y hy := by
      subst y
      rfl
    unfold RecordRefinement.push blockDir
    exact hcongr _ _ _ _ (hvP.trans (directionFor_vec _ _))
  -- Coarsening projects the positive D shift to the positive parent shift.
  have hA : A_D hf.1 c G.P ≤ A q hrec.2.1 v := by
    have h := ((record_contract p (cell_pdf_lc hf.1 c) ref).2.2.2 v hP0).1
    rwa [hvDir] at h
  have hlo : 1 - Real.exp (-t * A_D hf.1 c G.P) ≤ U q v t :=
    (sub_le_sub_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left hA (neg_nonpos.mpr ht.le))) 1).trans
      (overlap_bound q hrec.2.1 v t ht.le).1
  let I := Fin 1 ⊕ ResidualSites D E h
  let e := splitPair D E h
  let em := e.toHomeomorph.toMeasurableEquiv
  let he := splitPair_preserving D E h
  let Q := RecordCoordinates.chartPDF q em he
  have hLC : LogConcave₀ Q := lc_pull hrec.2.1 e.symm.toLinearEquiv.toAffineEquiv.toAffineMap
  have hQ (s : ℝ) (y : V I) :
      Q (s, y) = q (insertPair s (splitResidual D E y)) := by
    change q (e.symm (s, y)) = _
    rw [splitPair_symm]
  have hQfin (z : ℝ × V I) : Q z ≠ ⊤ := (hrec.2.2.1 (e.symm z)).ne
  let R (w : Ωπ c) := e (record c.val Ds w.val)
  have hrecord : Measurable (record c.val Ds) := by
    apply measurable_pi_iff.mpr
    rintro (j | x)
    · exact Finset.measurable_sum _ fun _ _ => measurable_pi_apply _
    · exact measurable_pi_apply x.val
  have hR : Measurable R := e.continuous.measurable.comp (hrecord.comp measurable_subtypeVal)
  have hRlaw : (Pπ c).map R = Q.law := by
    have hb : ∃ z, b z ≠ ⊥ := ⟨c.val.val.endpoint, c.val.property.1⟩
    have hcell : (Pπ c).map (incl c) = p.law := (cell_law (hb := hb) hf.1 c).2.1
    have hqLaw : p.law.map (record c.val Ds) = q.law := hrec.2.2.2
    have hmIncl : Measurable (incl c) := measurable_subtypeVal
    have hcomp := Measure.map_map hrecord hmIncl (μ := Pπ c)
    have hcomp' := Measure.map_map em.measurable (hrecord.comp hmIncl) (μ := Pπ c)
    exact hcomp'.symm.trans
      ((congrArg (Measure.map em) (hcomp.symm.trans ((congrArg (Measure.map (record c.val Ds))
        hcell).trans hqLaw))).trans (RecordCoordinates.chartPDF_law q em he).symm)
  have hU : U q v t = U Q sumDirection t := by
    have hshift : RecordCoordinates.chartPDF (translate q (t • v.vec)) em he =
        translate Q (t • (sumDirection (I := I)).vec) := by
      have heq : (RecordCoordinates.chartPDF (translate q (t • v.vec)) em he).density =
          (translate Q (t • (sumDirection (I := I)).vec)).density := by
        funext z
        change q (e.symm z - t • v.vec) = q (e.symm (z - t • (sumDirection (I := I)).vec))
        have hv0 : e.symm (sumDirection (I := I)).vec = v.vec := by
          rw [hv]
          exact e.symm_apply_eq.mpr (splitPair_sumVec D E h).symm
        rw [e.symm.map_sub, e.symm.map_smul, hv0]
      generalize RecordCoordinates.chartPDF (translate q (t • v.vec)) em he = p₁ at heq ⊢
      generalize translate Q (t • (sumDirection (I := I)).vec) = p₂ at heq ⊢
      cases p₁
      cases p₂
      congr
    unfold U
    rw [← hshift]
    exact (RecordCoordinates.chartPDF_dist q (translate q (t • v.vec)) em he).1.symm
  rw [hU] at hlo
  -- On the strict cell, the two exterior kernels agree with the kernels read from the record.
  let yOf : V I → ResidualRecord c.val D.toBlock E.toBlock h := splitResidual D E
  let KD (z : ℝ × V I) := k f D (extD D E (yOf z.2)) z.1
  let KE (y : V I) := k f E (extE D E (yOf y)) (yOf y).1
  let AD (z : ℝ × V I) : ℝ :=
    if hz : 0 < KD z then ψ hf D (extD D E (yOf z.2)) ⟨z.1, hz⟩ else 0
  let AE (y : V I) : ℝ :=
    if hy : 0 < KE y then ψ hf E (extE D E (yOf y)) ⟨(yOf y).1, hy⟩ else 0
  have hRcoords (w : Ωπ c) :
      (R w).1 = blockSum D w.val ∧
      yOf (R w).2 = readResidual D E (pairRecord c.val D.toBlock E.toBlock h w.val) := by
    have H : record c.val Ds w.val = insertPair (R w).1 (yOf (R w).2) :=
      (e.symm_apply_apply (record c.val Ds w.val)).symm.trans
        (splitPair_symm D E h (R w).1 (R w).2)
    refine ⟨?_, ?_⟩
    · rw [blockSum_eq_record]
      exact (congrFun H (.inl 0)).symm
    · exact (congrArg (readResidual D E) H).symm
  have hAE (w : Ωπ c) : AE (R w).2 = ψAt hf c E w := by
    have hk := (residual_kernel_eq (f := f) D E hbDE w.val).2
    rw [← (hRcoords w).2] at hk
    have hs : (yOf (R w).2).1 = blockSum E w.val := by
      rw [(hRcoords w).2, blockSum_eq_record]
      rfl
    have hp := strict_local_sum_pos hf c E w
    have hp' : 0 < KE (R w).2 := by
      change 0 < k f E (extE D E (yOf (R w).2)) (yOf (R w).2).1
      rw [hs, hk]
      exact hp
    have hpExt : 0 < k f E (exterior E w.val) (yOf (R w).2).1 := by rwa [hs]
    calc
      _ = ψ hf E (extE D E (yOf (R w).2)) ⟨(yOf (R w).2).1, hp'⟩ := dite_eq_left hp'
      _ = ψ hf E (exterior E w.val) ⟨(yOf (R w).2).1, hpExt⟩ :=
        pressure_eq_of_local_sum hf E _ _ hk _ _ _
      _ = _ := congrArg (ψ hf E (exterior E w.val)) (Subtype.ext hs)
  have hAD (w : Ωπ c) : AD (R w) = ψAt hf c D w := by
    have hk := (residual_kernel_eq (f := f) D E hbDE w.val).1
    rw [← (hRcoords w).2] at hk
    have hp := strict_local_sum_pos hf c D w
    have hp' : 0 < KD (R w) := by
      change 0 < k f D (extD D E (yOf (R w).2)) (R w).1
      rw [(hRcoords w).1, hk]
      exact hp
    have hpExt : 0 < k f D (exterior D w.val) (R w).1 := by rwa [(hRcoords w).1]
    calc
      _ = ψ hf D (extD D E (yOf (R w).2)) ⟨(R w).1, hp'⟩ := dite_eq_left hp'
      _ = ψ hf D (exterior D w.val) ⟨(R w).1, hpExt⟩ :=
        pressure_eq_of_local_sum hf D _ _ hk _ _ _
      _ = _ := congrArg (ψ hf D (exterior D w.val)) (Subtype.ext (hRcoords w).1)
  have hyMeas : Measurable yOf :=
    (measurable_pi_apply _).prodMk (measurable_pi_iff.mpr fun i => measurable_pi_apply _)
  have hExtD : Measurable (fun y => extD D E (yOf y)) := by
    apply measurable_pi_iff.mpr
    intro x
    unfold extD residualExterior
    split
    · exact (measurable_pi_apply _).comp (measurable_snd.comp hyMeas)
    · exact measurable_const
  have hExtE : Measurable (fun y => extE D E (yOf y)) := by
    apply measurable_pi_iff.mpr
    intro x
    unfold extE
    split
    · exact (measurable_pi_apply _).comp (measurable_snd.comp hyMeas)
    · exact measurable_const
  let zD (z : ℝ × V I) := (extD D E (yOf z.2), z.1)
  let zE (y : V I) := (extE D E (yOf y), (yOf y).1)
  have hpairD : Measurable zD := (hExtD.comp measurable_snd).prodMk measurable_fst
  have hpairE : Measurable zE := hExtE.prodMk (measurable_fst.comp hyMeas)
  have hmD : Measurable AD := measurable_guarded_pressure hf D zD hpairD
  have hmE : Measurable AE := measurable_guarded_pressure hf E zE hpairE
  let B (y : V I) := ∫⁻ s, ENNReal.ofReal (max 0 (AD (s, y))) * Q (s, y)
  let m (y : V I) := ∫⁻ s, Q (s, y)
  let err (z : ℝ × V I) := ENNReal.ofReal |AD z - AE z.2|
  let cap (z : ℝ × V I) := ENNReal.ofReal (min 1 (t * max 0 (AE z.2)))
  have herr : Measurable err := (hmD.sub (hmE.comp measurable_snd)).abs.ennreal_ofReal
  have hcap : Measurable cap :=
    (measurable_const.min ((measurable_const.max (hmE.comp measurable_snd)).const_mul t)).ennreal_ofReal
  -- On every positive residual fiber, the common E pressure is the guarded record pressure.
  have hres (y : V I) (hy : ∃ s, 0 < pDE hf.1 c D E h s (yOf y)) :
      AE y = ψERecord hf c D E hbDE ⟨yOf y, hy⟩ := by
    have hp : 0 < KE y := h_positive_residual_sum hf c D E hbDE hy
    have hAE' : AE y = ψ hf E (extE D E (yOf y)) ⟨(yOf y).1, hp⟩ := dite_eq_left hp
    refine hAE'.trans ?_
    have hpR : 0 < k f E (extE D E (yOf y)) (yOf y).1 := hp
    simp only [ψERecord, Subtype.coe_mk, dite_eq_left hpR]
  have hsec (y : V I) : ∀ᵐ s ∂(volume : Measure ℝ), Q (s, y) ≤ B y := by
    let φ (s : ℝ) := pDE hf.1 c D E h s (yOf y)
    let eD := extD D E (yOf y)
    let J := {s | 0 < k f D eD s}
    let F (s : J) := max 0 (ψ hf D eD s) * φ s.val
    have hJ : MeasurableSet J := (isOpen_positive_local_sum hf D eD).measurableSet
    have hφ (s : ℝ) : ENNReal.ofReal (φ s) = Q (s, y) := by
      rw [hQ]
      exact ENNReal.ofReal_toReal (hrec.2.2.1 _).ne
    obtain ⟨hi, hpk⟩ :=
      positive_pressure_peak_of_deps h_ratio_monotone h_positive_first_sum hf c D E hbDE (yOf y)
    have hnn (s : J) : 0 ≤ F s := mul_nonneg (le_max_left _ _) ENNReal.toReal_nonneg
    have hiF : Integrable F (sumVolume f D eD) := hi
    have hB : B y = ENNReal.ofReal (∫ s : J, F s ∂sumVolume f D eD) := by
      rw [ofReal_integral_eq_lintegral_ofReal hiF (ae_of_all _ hnn)]
      let P (s : ℝ) := ENNReal.ofReal (max 0 (AD (s, y))) * Q (s, y)
      change (∫⁻ s, P s) = _
      have hP : J.indicator P = P := by
        funext s
        by_cases hs : s ∈ J
        · exact indicator_of_mem hs _
        · have hs' : ¬ 0 < KD (s, y) := hs
          simp [P, AD, hs', hs]
      rw [← hP, lintegral_indicator hJ, ← lintegral_subtype_comap hJ]
      apply lintegral_congr
      intro s
      have hs : 0 < KD (s.val, y) := s.property
      have hsAD : AD (s.val, y) = ψ hf D eD s := dite_eq_left hs
      dsimp only [P, F]
      rw [hsAD, ← hφ, ← ENNReal.ofReal_mul (le_max_left _ _)]
    obtain ⟨M, hM⟩ := (h_ratio_monotone hf c D E hbDE (yOf y)).2
    have hbd : IsBoundedUnder (· ≤ ·) (ae (volume : Measure ℝ)) φ := by
      refine isBoundedUnder_of ⟨max 0 M, fun s => ?_⟩
      by_cases hs : 0 < φ s
      · have hk : s ∈ J := h_positive_first_sum hf c D E hbDE s hs
        exact ((div_le_iff₀ hk).mp (hM ⟨s, hk⟩)).trans
          ((mul_le_mul_of_nonneg_right (le_max_right _ _) hk.le).trans
            (mul_le_of_le_one_right (le_max_left _ _) (((local_kernel D hf).2 eD).2.1 s).2))
      · exact (le_of_not_gt hs).trans (le_max_left _ _)
    filter_upwards [ae_le_essSup hbd] with s hs
    rw [hB, ← hφ]
    exact ENNReal.ofReal_le_ofReal (hs.trans hpk)
  have hpoint (y : V I) :
      (∫⁻ s, edist (Q (s, y)) (Q (s - t, y))) / 2 ≤
        ∫⁻ s, (cap (s, y) + ENNReal.ofReal t * err (s, y)) * Q (s, y) := by
    have htv := capped_fiber_tv Q hLC t ht.le y (B y) (hsec y)
    by_cases hpos : ∃ s, 0 < pDE hf.1 c D E h s (yOf y)
    swap
    · have hz (s : ℝ) : Q (s, y) = 0 := by
        rw [← ENNReal.ofReal_toReal (hQfin (s,y))]
        apply ENNReal.ofReal_eq_zero.mpr
        rw [hQ]
        exact le_of_not_gt (fun hs => hpos ⟨s, hs⟩)
      simp [hz]
    -- The E pressure is constant in s. Cap its contribution after applying the triangle bound.
    let Eplus := max 0 (ψERecord hf c D E hbDE ⟨yOf y, hpos⟩)
    have hEplus : max 0 (AE y) = Eplus := congrArg (max 0) (hres y hpos)
    let eY := ∫⁻ s, err (s, y) * Q (s, y)
    have hmQY : Measurable (fun s : ℝ => Q (s, y)) :=
      Q.measurable_density.comp measurable_prodMk_right
    have hBY : B y ≤ ENNReal.ofReal Eplus * m y + eY := by
      calc
        _ ≤ ∫⁻ s, (ENNReal.ofReal Eplus + err (s, y)) * Q (s, y) := by
          apply lintegral_mono
          intro s
          apply mul_le_mul_left
          rw [← ENNReal.ofReal_add (show 0 ≤ Eplus from le_max_left _ _) (abs_nonneg _)]
          apply ENNReal.ofReal_le_ofReal
          change max 0 (AD (s,y)) ≤ Eplus + |AD (s,y) - AE y|
          rw [← hEplus]
          exact max_le (by positivity) (by
            linarith only [le_abs_self (AD (s,y) - AE y), le_max_right 0 (AE y)])
        _ = _ := by
          simp_rw [add_mul]
          rw [lintegral_add_left (hmQY.const_mul _), lintegral_const_mul _ hmQY]
    have hright :
        (∫⁻ s, (cap (s, y) + ENNReal.ofReal t * err (s, y)) * Q (s, y)) =
          min 1 (ENNReal.ofReal t * ENNReal.ofReal Eplus) * m y + ENNReal.ofReal t * eY := by
      have hc (s : ℝ) : cap (s,y) = min 1 (ENNReal.ofReal t * ENNReal.ofReal Eplus) := by
        simp only [cap, hEplus, ENNReal.ofReal_min, ENNReal.ofReal_one, ENNReal.ofReal_mul ht.le]
      simp_rw [hc, add_mul, mul_assoc (ENNReal.ofReal t)]
      have hErrY : Measurable (fun s : ℝ => err (s, y) * Q (s, y)) :=
        (herr.comp measurable_prodMk_right).mul hmQY
      rw [lintegral_add_left (hmQY.const_mul _),
        lintegral_const_mul _ hmQY, lintegral_const_mul _ hErrY]
    apply htv.trans
    rw [hright]
    refine (min_le_min_left _ (mul_le_mul_right hBY _)).trans ?_
    rw [mul_add, ← mul_assoc, min_mul, one_mul, ← min_add_add_right]
    exact min_le_min le_self_add le_rfl
  let VQ (z : ℝ × V I) := edist (Q z) (translate Q (t • (sumDirection (I := I)).vec) z)
  have hmVQ : Measurable VQ := by
    simp only [VQ, ENNReal.edist_eq_max]
    exact (Q.measurable_density.sub (translate Q _).measurable_density).max
      ((translate Q _).measurable_density.sub Q.measurable_density)
  -- Tonelli assembles the one-dimensional tests into the joint shift bound.
  have htotal : (∫⁻ z, VQ z) / 2 ≤
      ∫⁻ z, (cap z + ENNReal.ofReal t * err z) * Q z := by
    change (∫⁻ z, VQ z ∂(volume : Measure ℝ).prod (volume : Measure (V I))) / 2 ≤
      ∫⁻ z, (cap z + ENNReal.ofReal t * err z) * Q z
        ∂(volume : Measure ℝ).prod (volume : Measure (V I))
    have hWhole : Measurable (fun z => (cap z + ENNReal.ofReal t * err z) * Q z) :=
      (hcap.add (herr.const_mul _)).mul Q.measurable_density
    rw [lintegral_prod_symm _ hmVQ.aemeasurable, lintegral_prod_symm _ hWhole.aemeasurable,
      div_eq_mul_inv, ← lintegral_mul_const _ hmVQ.lintegral_prod_left']
    apply lintegral_mono
    intro y
    simpa only [VQ, translate, sumDirection, Prod.smul_mk, smul_eq_mul, mul_one, smul_zero,
      Prod.mk_sub_mk, sub_zero, div_eq_mul_inv] using hpoint y
  -- Pull the two integrals back along the same conditional record law.
  have hpull : (∫⁻ z, (cap z + ENNReal.ofReal t * err z) * Q z) =
      ENNReal.ofReal ((∫ w, a w ∂Pπ c) + t * ∫ w, δ w ∂Pπ c) := by
    let H (z : ℝ × V I) := cap z + ENNReal.ofReal t * err z
    have hmH : Measurable H := hcap.add (herr.const_mul _)
    have hchange : (∫⁻ z, H z * Q z) = ∫⁻ w, H (R w) ∂Pπ c := by
      calc
        _ = ∫⁻ z, H z ∂Q.law := by
          rw [PDF.law, lintegral_withDensity_eq_lintegral_mul _ Q.measurable_density hmH]
          exact lintegral_congr fun _ => mul_comm _ _
        _ = _ := by rw [← hRlaw, lintegral_map hmH hR]
    rw [hchange]
    have hEq (w : Ωπ c) : H (R w) = ENNReal.ofReal (a w + t * δ w) := by
      simp only [H, cap, err, hAD, hAE, a, δ, pressureDiff, D, E]
      rw [ENNReal.ofReal_add (ha0 w) (mul_nonneg ht.le (abs_nonneg _)), ENNReal.ofReal_mul ht.le]
    simp_rw [hEq]
    have hiSum : Integrable (fun w => a w + t * δ w) (Pπ c) := hia.add (hiδ.const_mul t)
    rw [← ofReal_integral_eq_lintegral_ofReal hiSum
      (ae_of_all _ fun w => add_nonneg (ha0 w) (mul_nonneg ht.le (abs_nonneg _))),
      integral_add hia (hiδ.const_mul t), integral_const_mul]
  exact hlo.trans (ENNReal.toReal_le_of_le_ofReal
    (add_nonneg (integral_nonneg ha0) (mul_nonneg ht.le (integral_nonneg fun _ => abs_nonneg _)))
    (htotal.trans_eq hpull))

/-- The capped pressure moment and pressure difference satisfy `eq:mass-test`. -/
theorem pressure_mass_test (hf : Normalized f) (c : Cell f b hn)
    (G : PairGeometry n) (t : ℝ) (ht : 0 < t) :
    letI : Fact (LogConcaveDensity f) := ⟨hf.1.1⟩
    let a := fun w : Ωπ c => min 1 (t * max 0 (ψAt hf c (onPath c.val G.E) w))
    Integrable a (Pπ c) ∧ Integrable (pressureDiff hf c G) (Pπ c) ∧
    1 - Real.exp (-t * A_D hf.1 c G.P) ≤
      (∫ w, a w ∂Pπ c) + t * ∫ w, pressureDiff hf c G w ∂Pπ c := by
  exact pressure_mass_test_of_deps ratio_monotone positive_first_sum positive_residual_sum
    hf c G t ht

end
end VarianceBound.Fluctuation
