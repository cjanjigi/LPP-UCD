module

public import VarianceBound.Comparison.CellAdapters
public import VarianceBound.Core.NearTie
import VarianceBound.Comparison.Distances
import VarianceBound.Comparison.Overlap
import VarianceBound.Fluctuation.Model.Excursion
import VarianceBound.Fluctuation.Model.ExcursionAux

@[expose] public section

open Filter MeasureTheory Set
open scoped BigOperators Topology

namespace VarianceBound.Fluctuation

noncomputable section

variable {d n k : ℕ} {f : ℝ → ℝ} {b : Reward d n} {hn : 1 ≤ n} {π : Rep b hn}
variable {Ds : Blocks n k} {j : Fin k} {g : Exc π}

-- Original sites on the excursion interval outside the selected block are retained.
private theorem original_kept {i : Fin n} (hi : i ∈ I g \ (Ds.val j).levels)
    (hmiss : ∀ a, a ≠ j → Disjoint (I g) (Ds.val a).levels) :
    ∀ a l, l ∈ (Ds.val a).levels → π.val.scoredSite l ≠ π.val.scoredSite i := by
  intro a l hl he
  have hli : l = i := Fin.ext (by
    simpa only [scoredSite_level] using congrArg (fun x : Site d n => level x.val) he)
  subst l
  rcases Finset.mem_sdiff.mp hi with ⟨hiI, hij⟩
  by_cases ha : a = j
  · exact hij (ha ▸ hl)
  · exact Finset.disjoint_left.mp (hmiss a ha) hiI hl

-- Changed competitor sites are retained, since a coincident site must have the same level.
private theorem competitor_kept {i : Fin n} (hi : i ∈ I g) :
    ∀ a l, l ∈ (Ds.val a).levels → π.val.scoredSite l ≠ g.val.val.scoredSite i := by
  intro _ l _ he
  have hli : l = i := Fin.ext (by
    simpa only [scoredSite_level] using congrArg (fun x : Site d n => level x.val) he)
  subst l
  exact (mem_excursion_levels g i).mp hi he

-- The gap uses the selected sum, the retained original and competing weights, and the reward.
private def recordGap (Ds : Blocks n k) (j : Fin k) (g : Exc π)
    (hmiss : ∀ a, a ≠ j → Disjoint (I g) (Ds.val a).levels) (y : Rec π Ds) : ℝ :=
  gap g 0 + (y (.inl j) +
    ∑ i ∈ (I g \ (Ds.val j).levels).attach, y (.inr ⟨π.val.scoredSite i.val,
      original_kept (g := g) i.property hmiss⟩)) -
    ∑ i ∈ (I g).attach, y (.inr ⟨g.val.val.scoredSite i.val, competitor_kept i.property⟩)

private theorem recordGap_record (hcover : (Ds.val j).levels ⊆ I g)
    (hmiss : ∀ a, a ≠ j → Disjoint (I g) (Ds.val a).levels) (w : W d n) :
    recordGap Ds j g hmiss (record π Ds w) = gap g w := by
  rw [excursion_gap_sum, Finset.sum_sub_distrib]
  simp only [recordGap, record]
  rw [Finset.sum_attach _ (fun i => w (π.val.scoredSite i)),
    Finset.sum_attach _ (fun i => w (g.val.val.scoredSite i))]
  rw [← Finset.sum_sdiff (f := fun i => w (π.val.scoredSite i)) hcover]
  ring

private theorem measurable_recordGap
    (hmiss : ∀ a, a ≠ j → Disjoint (I g) (Ds.val a).levels) :
    Measurable (recordGap Ds j g hmiss) := by
  unfold recordGap
  apply Measurable.sub
  · apply measurable_const.add
    exact (measurable_pi_apply _).add (Finset.measurable_sum _ fun _ _ => measurable_pi_apply _)
  · exact Finset.measurable_sum _ fun _ _ => measurable_pi_apply _

private theorem recordGap_add (hmiss : ∀ a, a ≠ j → Disjoint (I g) (Ds.val a).levels)
    (y v : Rec π Ds) (hv : ∀ x : Kept π Ds, v (.inr x) = 0) :
    recordGap Ds j g hmiss (y + v) = recordGap Ds j g hmiss y + v (.inl j) := by
  simp only [recordGap, Pi.add_apply, hv, add_zero]
  ring

private def recordGapEvent {X G : Type*} (q : G → X → ℝ) (J : Set ℝ) : Set X :=
  ⋃ g, q g ⁻¹' J

-- Transfer event mass from the record density to the same strict cell.
private theorem cell_record_mass (hf : OpenDensity f) (c : Cell f b hn)
    (Ds : Blocks n k) (H : Set (Rec c.val Ds)) (hH : MeasurableSet H) :
    letI : Fact (LogConcaveDensity f) := ⟨hf.1⟩
    mass (recordPDF (cellPDF hf c) c.val Ds).law H =
      mass (Pπ c) ((record c.val Ds ∘ incl c) ⁻¹' H) := by
  let : Fact (LogConcaveDensity f) := ⟨hf.1⟩
  have hb : ∃ z, b z ≠ ⊥ := ⟨c.val.val.endpoint, c.val.property.1⟩
  have hm : Measurable (record c.val Ds) := by
    apply measurable_pi_iff.mpr
    rintro (a | x)
    · exact Finset.measurable_sum _ fun _ _ => measurable_pi_apply _
    · exact measurable_pi_apply x.val
  have hRecord : (cellPDF hf c).law.map (record c.val Ds) =
      (recordPDF (cellPDF hf c) c.val Ds).law :=
    (record_pdf (cellPDF hf c) (cell_pdf_lc hf c) c.val Ds).2.2.2
  have hIncl : (Pπ c).map (incl c) = (cellPDF hf c).law := (cell_law (hb := hb) hf c).2.1
  change ((recordPDF (cellPDF hf c) c.val Ds).law H).toReal =
    (Pπ c ((record c.val Ds ∘ incl c) ⁻¹' H)).toReal
  have hi : Measurable (incl c) := measurable_subtypeVal
  rw [← hRecord, ← hIncl, Measure.map_map hm hi, Measure.map_apply (hm.comp hi) hH]

-- Transfer translated mass using the pullback by addition before recording the cell mass.
private theorem shifted_cell_record_mass (hf : OpenDensity f) (c : Cell f b hn)
    (Ds : Blocks n k) (v : Rec c.val Ds) (H : Set (Rec c.val Ds)) (hH : MeasurableSet H) :
    letI : Fact (LogConcaveDensity f) := ⟨hf.1⟩
    mass (translate (recordPDF (cellPDF hf c) c.val Ds) v).law H =
      mass (Pπ c) ((fun w : Ωπ c => record c.val Ds w.val + v) ⁻¹' H) := by
  let : Fact (LogConcaveDensity f) := ⟨hf.1⟩
  have hm : Measurable (fun y : Rec c.val Ds => y + v) := measurable_id.add_const v
  change ((translate (recordPDF (cellPDF hf c) c.val Ds) v).law H).toReal = _
  rw [RecordCoordinates.translate_law, Measure.map_apply hm hH]
  exact cell_record_mass hf c Ds _ (hm hH)

/-- In `eq:unweighted`, the total near-tie rate of excursions covering a block
is bounded by the translation rate of its sum record. -/
theorem gap_flux (hf : Normalized f) (c : Cell f b hn) (D : Block n) :
    ∑ g ∈ Finset.univ.filter (fun g : Exc c.val => D.levels ⊆ I g), ν hf c g
      ≤ A_D hf.1 c D := by
  classical
  let : Fact (LogConcaveDensity f) := ⟨hf.1.1⟩
  let S := Finset.univ.filter (fun g : Exc c.val => D.levels ⊆ I g)
  let Ds := oneBlock D
  let p := recordPDF (cellPDF hf.1 c) c.val Ds
  let v := blockDir c.val D
  -- Every selected gap factors through the one-block record.
  let q (g : {g // g ∈ S}) := recordGap Ds 0 g.val
    (fun a ha => (ha (Subsingleton.elim a 0)).elim)
  have hGap (g : {g // g ∈ S}) (w : Ωπ c) :
      q g (record c.val Ds w.val) = gap g.val w.val :=
    recordGap_record (Finset.mem_filter.mp g.property).2 _ _
  have hpos (w : Ωπ c) (g : Exc c.val) : 0 < gap g w.val :=
    (excursion_rule c.val w.val).1 w.property.2 g
  have hLC : LogConcave₀ p :=
    (record_pdf (cellPDF hf.1 c) (cell_pdf_lc hf.1 c) c.val Ds).2.1
  -- Divide the event comparison by positive time and pass to the union limit.
  apply le_of_tendsto' (near_tie_union hf c S)
  intro t
  rw [rightQuot, div_le_iff₀ t.property]
  let H := recordGapEvent q (Ioc 0 t.val)
  have hH : MeasurableSet H :=
    MeasurableSet.iUnion fun _ => measurable_recordGap _ measurableSet_Ioc
  have hvec : v.vec = sumVec c.val Ds 0 := directionFor_vec _ _
  have hShift (g : {g // g ∈ S}) (w : Ωπ c) :
      q g (record c.val Ds w.val + t.val • v.vec) = gap g.val w.val + t.val := by
    have hkept (x : Kept c.val Ds) : (t.val • v.vec) (.inr x) = 0 := by
      simp [hvec, sumVec, Pi.smul_apply]
    calc
      _ = q g (record c.val Ds w.val) + (t.val • v.vec) (.inl 0) :=
        recordGap_add _ _ _ hkept
      _ = _ := by simp [hGap, hvec, sumVec, Pi.smul_apply]
  -- The strip pulls back to the original union and is empty after the upward shift.
  have hOriginal : (record c.val Ds ∘ incl c) ⁻¹' H = nearTie c S t.val := by
    ext w
    simp only [H, recordGapEvent, mem_iUnion, mem_preimage, Function.comp_apply,
      incl, hGap, nearTie, mem_ofPred_eq, mem_Ioc, Subtype.exists, exists_prop]
  have hTranslated : (fun w : Ωπ c => record c.val Ds w.val + t.val • v.vec) ⁻¹' H = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro w hw
    obtain ⟨g, hg⟩ := mem_iUnion.mp hw
    change q g (record c.val Ds w.val + t.val • v.vec) ∈ Ioc 0 t.val at hg
    rw [hShift] at hg
    exact (not_le_of_gt (lt_add_of_pos_left _ (hpos w g.val))) hg.2
  -- Bound the strip mass by TV, then apply the upper bound in eq:peak.
  have hTV := tv_event p (translate p (t.val • v.vec)) H hH
  rw [cell_record_mass hf.1 c Ds H hH, shifted_cell_record_mass hf.1 c Ds _ H hH,
    hOriginal, hTranslated] at hTV
  simp only [mass, measure_empty, ENNReal.toReal_zero, sub_zero,
    abs_of_nonneg ENNReal.toReal_nonneg] at hTV
  have hOverlap := (overlap_bound p hLC v t.val t.property.le).2
  exact hTV.trans (hOverlap.trans_eq (mul_comm _ _))

/-- In `eq:balflux`, the total rate of excursions covering the first block
and missing the second is bounded by the balanced translation rate.
The event comparison uses the nonpositive-gap event. -/
theorem balanced_gap_flux (hf : Normalized f) (c : Cell f b hn) (D E : Block n)
    (hDE : Disjoint D.levels E.levels) :
    ∑ g ∈ Finset.univ.filter
      (fun g : Exc c.val => D.levels ⊆ I g ∧ Disjoint (I g) E.levels), ν hf c g
      ≤ A_bal hf.1 c D E hDE := by
  classical
  let : Fact (LogConcaveDensity f) := ⟨hf.1.1⟩
  let S := Finset.univ.filter
    (fun g : Exc c.val => D.levels ⊆ I g ∧ Disjoint (I g) E.levels)
  let Ds := twoBlocks D E hDE
  let p := recordPDF (cellPDF hf.1 c) c.val Ds
  let v := balDir c.val D E hDE
  -- The selected gaps depend on the first block sum and the retained weights.
  have hMiss (g : {g // g ∈ S}) (a : Fin 2) (ha : a ≠ 0) :
      Disjoint (I g.val) (Ds.val a).levels := by
    have ha₁ : a = 1 := by omega
    subst a
    exact (Finset.mem_filter.mp g.property).2.2
  let q (g : {g // g ∈ S}) := recordGap Ds 0 g.val (hMiss g)
  have hGap (g : {g // g ∈ S}) (w : Ωπ c) :
      q g (record c.val Ds w.val) = gap g.val w.val :=
    recordGap_record (Finset.mem_filter.mp g.property).2.1 _ _
  have hpos (w : Ωπ c) (g : Exc c.val) : 0 < gap g w.val :=
    (excursion_rule c.val w.val).1 w.property.2 g
  have hLC : LogConcave₀ p :=
    (record_pdf (cellPDF hf.1 c) (cell_pdf_lc hf.1 c) c.val Ds).2.1
  -- Divide by positive time and use the same finite-union limit as in eq:unweighted.
  apply le_of_tendsto' (near_tie_union hf c S)
  intro t
  rw [rightQuot, div_le_iff₀ t.property]
  let H := recordGapEvent q (Iic 0)
  have hH : MeasurableSet H :=
    MeasurableSet.iUnion fun _ => measurable_recordGap _ measurableSet_Iic
  have hvec : v.vec = balVec c.val D E hDE := directionFor_vec _ _
  have hShift (g : {g // g ∈ S}) (w : Ωπ c) :
      q g (record c.val Ds w.val + t.val • v.vec) = gap g.val w.val - t.val := by
    have hkept (x : Kept c.val Ds) : (t.val • v.vec) (.inr x) = 0 := by
      simp [hvec, balVec, sumVec, Pi.smul_apply, Pi.sub_apply]
    calc
      _ = q g (record c.val Ds w.val) + (t.val • v.vec) (.inl 0) :=
        recordGap_add _ _ _ hkept
      _ = _ := by simp [hGap, hvec, balVec, sumVec, Pi.smul_apply, sub_eq_add_neg]
  -- Test for a nonpositive gap. Only the translated mass is the near-tie mass.
  have hOriginal : (record c.val Ds ∘ incl c) ⁻¹' H = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro w hw
    obtain ⟨g, hg⟩ := mem_iUnion.mp hw
    change q g (record c.val Ds w.val) ≤ 0 at hg
    rw [hGap] at hg
    exact (not_le_of_gt (hpos w g.val)) hg
  have hTranslated :
      (fun w : Ωπ c => record c.val Ds w.val + t.val • v.vec) ⁻¹' H =
        nearTie c S t.val := by
    ext w
    simp only [H, recordGapEvent, mem_iUnion, mem_preimage, hShift, mem_Iic, sub_nonpos,
      nearTie, mem_ofPred_eq, Subtype.exists, exists_prop, hpos, true_and]
  -- TV bounds the absolute mass difference, and eq:peak bounds TV.
  have hTV := tv_event p (translate p (t.val • v.vec)) H hH
  rw [cell_record_mass hf.1 c Ds H hH, shifted_cell_record_mass hf.1 c Ds _ H hH,
    hOriginal, hTranslated] at hTV
  simp only [mass, measure_empty, ENNReal.toReal_zero, zero_sub, abs_neg,
    abs_of_nonneg ENNReal.toReal_nonneg] at hTV
  have hOverlap := (overlap_bound p hLC v t.val t.property.le).2
  exact hTV.trans (hOverlap.trans_eq (mul_comm _ _))

end

end VarianceBound.Fluctuation
