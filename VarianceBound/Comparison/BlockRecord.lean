module

public import VarianceBound.Common.Record
public import VarianceBound.Comparison.BlockRecordAux
public import VarianceBound.Comparison.TranslationRate
import VarianceBound.Analysis.AffineMarginal
import VarianceBound.Analysis.MarginalFinite
import VarianceBound.Analysis.MarginalSupport
import VarianceBound.Analysis.Prekopa
import VarianceBound.Proofs.Setting.PathGeometry

@[expose] public section

open MeasureTheory Filter
open scoped BigOperators ENNReal Topology

namespace VarianceBound.Fluctuation

noncomputable section

open RecordCoordinates
local notation "LC" => LogConcave₀

variable {d n k l : ℕ} {b : Reward d n} {hn : 1 ≤ n} {π : Rep b hn}
variable {Ds : Blocks n k} {Es : Blocks n l}

/-- The individually retained sites of the record in sec:comparison. -/
abbrev Kept (π : Rep b hn) (Ds : Blocks n k) :=
  {x : Site d n // ∀ j i, i ∈ (Ds.val j).levels → π.val.scoredSite i ≠ x}

/-- The block sums and individually retained sites in sec:comparison. -/
abbrev RecIndex (π : Rep b hn) (Ds : Blocks n k) := Fin k ⊕ Kept π Ds

/-- The retained coordinate set of sec:comparison is finite. -/
instance (π : Rep b hn) (Ds : Blocks n k) : Fintype (Kept π Ds) := Fintype.ofFinite _
/-- The scored levels after each block's first level of the block record. -/
abbrev Free (Ds : Blocks n k) :=
  {a : Fin k × Fin n // a.2 ∈ (Ds.val a.1).levels ∧ (Ds.val a.1).lo < a.2.val}
/-- The free coordinates of the block record form a finite set. -/
instance (Ds : Blocks n k) : Fintype (Free Ds) := Fintype.ofFinite _

private def firstLevel (D : Block n) : Fin n :=
  ⟨D.lo, D.nonempty.trans_le D.upper⟩

private theorem firstLevel_mem (D : Block n) : firstLevel D ∈ D.levels := by
  simp [Block.levels, firstLevel, D.nonempty]

private theorem scoredSite_injective (π : Rep b hn) : Function.Injective π.val.scoredSite := by
  have hlevel (i : Fin n) : level (π.val.scoredSite i).val = i.val := by
    rw [Path.scoredSite, level_vertex]
    simp [level]
  intro i j hij
  apply Fin.ext
  rw [← hlevel i, ← hlevel j, hij]

private theorem block_eq_of_mem {i : Fin n} {j a : Fin k}
    (hj : i ∈ (Ds.val j).levels) (ha : i ∈ (Ds.val a).levels) : j = a := by
  by_contra h
  exact (Finset.disjoint_left.mp (Ds.property h)) hj ha

private def siteSplit (π : Rep b hn) (Ds : Blocks n k) (x : Site d n) :
    RecIndex π Ds ⊕ Free Ds := by
  classical
  exact if hx : ∃ j i, i ∈ (Ds.val j).levels ∧ π.val.scoredSite i = x then
    let j := Classical.choose hx
    let i := Classical.choose (Classical.choose_spec hx)
    let hi := (Classical.choose_spec (Classical.choose_spec hx)).1
    if h : (Ds.val j).lo < i.val then .inr ⟨(j, i), hi, h⟩ else .inl (.inl j)
  else .inl (.inr ⟨x, fun j i hi he => hx ⟨j, i, hi, he⟩⟩)

private theorem siteSplit_scored (j : Fin k) {i : Fin n} (hi : i ∈ (Ds.val j).levels) :
    siteSplit π Ds (π.val.scoredSite i) =
      if h : (Ds.val j).lo < i.val then .inr ⟨(j, i), hi, h⟩ else .inl (.inl j) := by
  classical
  have hex : ∃ a i', i' ∈ (Ds.val a).levels ∧ π.val.scoredSite i' = π.val.scoredSite i :=
    ⟨j, i, hi, rfl⟩
  let a := Classical.choose hex
  let m := Classical.choose (Classical.choose_spec hex)
  have hchosen : m ∈ (Ds.val a).levels ∧ π.val.scoredSite m = π.val.scoredSite i :=
    Classical.choose_spec (Classical.choose_spec hex)
  have hm : m = i := scoredSite_injective π hchosen.2
  have hmem : i ∈ (Ds.val a).levels := hm ▸ hchosen.1
  have ha : a = j := block_eq_of_mem hmem hi
  have hSame : (Ds.val a).lo < m.val ↔ (Ds.val j).lo < i.val := by rw [ha, hm]
  unfold siteSplit
  rw [dite_eq_left hex]
  change (if h : (Ds.val a).lo < m.val then
    (Sum.inr ⟨(a, m), hchosen.1, h⟩ : RecIndex π Ds ⊕ Free Ds)
    else .inl (.inl a)) = _
  split
  · rename_i h
    rw [dite_eq_left (hSame.mp h)]
    exact congrArg Sum.inr (Subtype.ext (Prod.ext ha hm))
  · rename_i h
    rw [dite_eq_right (fun h' => h (hSame.mpr h')), ha]

private theorem siteSplit_kept (x : Kept π Ds) :
    siteSplit π Ds x.val = .inl (.inr x) := by
  classical
  unfold siteSplit
  rw [dite_eq_right (fun ⟨j, i, hi, he⟩ => x.property j i hi he)]

private def splitSite (π : Rep b hn) (Ds : Blocks n k) :
    RecIndex π Ds ⊕ Free Ds → Site d n
  | .inl (.inl j) => π.val.scoredSite (firstLevel (Ds.val j))
  | .inl (.inr x) => x.val
  | .inr a => π.val.scoredSite a.val.2

private def recordSplit (π : Rep b hn) (Ds : Blocks n k) :
    RecIndex π Ds ⊕ Free Ds ≃ Site d n where
  toFun := splitSite π Ds
  invFun := siteSplit π Ds
  left_inv := by
    rintro ((j | x) | a)
    · change siteSplit π Ds (π.val.scoredSite (firstLevel (Ds.val j))) = _
      rw [siteSplit_scored j (firstLevel_mem _)]
      simp [firstLevel]
    · exact siteSplit_kept x
    · simp [splitSite, siteSplit_scored (π := π) a.val.1 a.property.1, a.property.2]
  right_inv := by
    intro x
    classical
    by_cases hx : ∃ j i, i ∈ (Ds.val j).levels ∧ π.val.scoredSite i = x
    · obtain ⟨j, i, hi, rfl⟩ := hx
      rw [siteSplit_scored j hi]
      split
      · rfl
      · rename_i h
        have hle := ((Finset.mem_filter.mp hi).2).1
        have heq : firstLevel (Ds.val j) = i := Fin.ext (by
          change (Ds.val j).lo = i.val
          omega)
        change π.val.scoredSite (firstLevel (Ds.val j)) = π.val.scoredSite i
        rw [heq]
    · exact congrArg (splitSite π Ds) (siteSplit_kept
        (⟨x, fun j i hi he => hx ⟨j, i, hi, he⟩⟩ : Kept π Ds))

private def freeIndex (π : Rep b hn) (Ds : Blocks n k) (a : Free Ds) : RecIndex π Ds :=
  .inl a.val.1

private def siteIndex (π : Rep b hn) (Ds : Blocks n k) (x : Site d n) : RecIndex π Ds :=
  (siteSplit π Ds x).elim id (freeIndex π Ds)

private theorem siteIndex_scored {i : Fin n} (j : Fin k) (hi : i ∈ (Ds.val j).levels) :
    siteIndex π Ds (π.val.scoredSite i) = .inl j := by
  unfold siteIndex
  rw [siteSplit_scored j hi]
  split <;> rfl

private theorem siteIndex_kept (x : Kept π Ds) : siteIndex π Ds x.val = .inr x := by
  simp only [siteIndex, siteSplit_kept, Sum.elim_inl, id_eq]

private theorem record_eq_fiberSum (w : W d n) :
    record π Ds w = fiberSum (siteIndex π Ds) w := by
  classical
  funext a
  rw [fiberSum_apply, ← Finset.sum_filter]
  cases a with
  | inl j =>
    -- The sites in this fiber are exactly the scored sites of the block.
    let f : Fin n ↪ Site d n := ⟨π.val.scoredSite, scoredSite_injective π⟩
    have hsites : Finset.univ.filter (fun x => siteIndex π Ds x = .inl j) =
        (Ds.val j).levels.map f := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
      constructor
      · intro hx
        by_cases h : ∃ a i, i ∈ (Ds.val a).levels ∧ π.val.scoredSite i = x
        · obtain ⟨a, i, hi, rfl⟩ := h
          rw [siteIndex_scored a hi] at hx
          cases hx
          exact ⟨i, hi, rfl⟩
        · rw [siteIndex_kept (⟨x, fun a i hi he => h ⟨a, i, hi, he⟩⟩ : Kept π Ds)] at hx
          cases hx
      · rintro ⟨i, hi, rfl⟩
        exact siteIndex_scored j hi
    rw [hsites, Finset.sum_map]
    rfl
  | inr a =>
    -- An individually retained site is the sole member of its fiber.
    have hsites : Finset.univ.filter (fun x => siteIndex π Ds x = .inr a) = {a.val} := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      by_cases h : ∃ j i, i ∈ (Ds.val j).levels ∧ π.val.scoredSite i = x
      · obtain ⟨j, i, hi, rfl⟩ := h
        rw [siteIndex_scored j hi]
        exact iff_of_false (by simp) (a.property j i hi)
      · rw [siteIndex_kept (⟨x, fun j i hi he => h ⟨j, i, hi, he⟩⟩ : Kept π Ds)]
        exact ⟨fun he => congrArg Subtype.val (Sum.inr.inj he),
          fun he => congrArg Sum.inr (Subtype.ext he)⟩
    rw [hsites, Finset.sum_singleton]
    rfl
/-- The chart of the block record gives the record and the free coordinates. -/
@[no_expose] def recordChart (π : Rep b hn) (Ds : Blocks n k) : W d n ≃ₗ[ℝ] Rec π Ds × V (Free Ds) :=
  sumChart (recordSplit π Ds) (freeIndex π Ds)
/-- The first chart component of the block record is the record. -/
theorem recordChart_fst (w : W d n) : (recordChart π Ds w).1 = record π Ds w := by
  rw [record_eq_fiberSum]
  have hdist (a : RecIndex π Ds) : siteIndex π Ds (recordSplit π Ds (.inl a)) = a := by
    change ((recordSplit π Ds).symm (recordSplit π Ds (.inl a))).elim id (freeIndex π Ds) = a
    rw [Equiv.symm_apply_apply]
    rfl
  have hfree : siteIndex π Ds ∘ recordSplit π Ds ∘ Sum.inr = freeIndex π Ds := by
    funext i
    change ((recordSplit π Ds).symm (recordSplit π Ds (.inr i))).elim id (freeIndex π Ds) = _
    rw [Equiv.symm_apply_apply]
    rfl
  simpa only [recordChart, hfree] using sumChart_fst (recordSplit π Ds) (siteIndex π Ds) hdist w
/-- The pointwise density of the block record integrates out the free coordinates of the chart. -/
theorem recordDensity_eq (p : PDF (W d n)) (y : Rec π Ds) :
    recordDensity p π Ds y = ∫⁻ u : V (Free Ds), p ((recordChart π Ds).symm (y, u)) := by
  classical
  unfold recordDensity
  apply lintegral_congr
  intro u
  apply congrArg (fun w : W d n => p w)
  funext x
  dsimp only
  -- Use the exact site and block selected in the pointwise density.
  split
  · rename_i hx
    let j := Classical.choose hx
    let i := Classical.choose (Classical.choose_spec hx)
    have hi : i ∈ (Ds.val j).levels := (Classical.choose_spec (Classical.choose_spec hx)).1
    have he : π.val.scoredSite i = x := (Classical.choose_spec (Classical.choose_spec hx)).2
    split
    · rename_i h
      let a : Free Ds := ⟨(j, i), hi, h⟩
      change u a = (recordChart π Ds).symm (y, u) x
      rw [← he]
      exact (sumChart_symm_inr (recordSplit π Ds) (freeIndex π Ds) y u a).symm
    · rename_i h
      have hle := ((Finset.mem_filter.mp hi).2).1
      have heq : firstLevel (Ds.val j) = i := Fin.ext (by
        change (Ds.val j).lo = i.val
        change ¬ (Ds.val j).lo < i.val at h
        omega)
      conv_rhs => rw [← he, ← heq]
      change _ = (recordChart π Ds).symm (y, u) (recordSplit π Ds (.inl (.inl j)))
      rw [recordChart, sumChart_symm_inl]
      rw [fiberSum_apply]
      apply congrArg (y (.inl j) - ·)
      exact Finset.sum_congr rfl fun a _ => by
        by_cases ha : a.val.1 = j <;> simp [freeIndex, ha, j]
  · rename_i hx
    let a : Kept π Ds := ⟨x, fun j i hi he => hx ⟨j, i, hi, he⟩⟩
    change y (.inr a) = (recordChart π Ds).symm (y, u) (recordSplit π Ds (.inl (.inr a)))
    rw [recordChart, sumChart_symm_inl, fiberSum_apply]
    simp [freeIndex]

private def recordJoint (p : PDF (W d n)) (π : Rep b hn) (Ds : Blocks n k) :
    PDF (Rec π Ds × V (Free Ds)) :=
  chartPDF p (recordChart π Ds).toContinuousLinearEquiv.toHomeomorph.toMeasurableEquiv
    (sumChart_preserving (recordSplit π Ds) (freeIndex π Ds))

private theorem record_marginal_eq (p : PDF (W d n)) :
    (marginalPDF (recordJoint p π Ds) : Rec π Ds → ℝ≥0∞) = recordDensity p π Ds :=
  funext fun y => (recordDensity_eq p y).symm

private theorem record_law (p : PDF (W d n)) :
    p.law.map (record π Ds) = volume.withDensity (recordDensity p π Ds) := by
  -- Project the chart law and integrate the very same pointwise representative.
  let e := (recordChart π Ds).toContinuousLinearEquiv.toHomeomorph.toMeasurableEquiv
  have hchart : (recordJoint p π Ds).law = p.law.map e :=
    chartPDF_law p e (sumChart_preserving (recordSplit π Ds) (freeIndex π Ds))
  have hf : Prod.fst ∘ e = record π Ds := funext recordChart_fst
  rw [← hf, ← Measure.map_map measurable_fst e.measurable, ← hchart,
    PDF.law, Measure.volume_eq_prod, map_marginal _ _ _ (recordJoint p π Ds).measurable_density]
  exact congrArg (volume.withDensity) (record_marginal_eq p)

/-- The law of the block record in `sec:comparison`. The actual omitted-site marginal
is measurable and has unit Lebesgue mass for every parent PDF. -/
theorem record_density_mass (p : PDF (W d n)) (π : Rep b hn) (Ds : Blocks n k) :
    Measurable (recordDensity p π Ds) ∧ LInt (recordDensity p π Ds) = 1 := by
  rw [← record_marginal_eq p]
  exact ⟨(marginalPDF (recordJoint p π Ds)).measurable_density,
    (marginalPDF (recordJoint p π Ds)).unit_mass⟩

/-- The law of the block record in `sec:comparison`. Package the actual omitted-site
integral as a probability density. -/
def recordPDF (p : PDF (W d n)) (π : Rep b hn) (Ds : Blocks n k) : PDF (Rec π Ds) :=
  ⟨recordDensity p π Ds, (record_density_mass p π Ds).1, (record_density_mass p π Ds).2⟩

/-- The law of the block record in `sec:comparison`. Prékopa gives log-concavity of the
actual marginal, and the finite-peak bound gives finiteness at every record value. -/
theorem record_pdf (p : PDF (W d n)) (hl : LC p) (π : Rep b hn) (Ds : Blocks n k) :
    Measurable (recordDensity p π Ds) ∧ LC (recordDensity p π Ds) ∧
    (∀ y, recordDensity p π Ds y < ⊤) ∧
    p.law.map (record π Ds) = volume.withDensity (recordDensity p π Ds) := by
  -- The inverse chart is linear, so its joint density inherits log-concavity.
  let q := recordJoint p π Ds
  have hLC : LC q := lc_pull hl (recordChart π Ds).symm.toAffineEquiv.toAffineMap
  obtain ⟨hm, hlMarginal⟩ := prekopa q.measurable_density hLC
  -- Unit mass makes the uniform bound finite.
  obtain ⟨C, hC⟩ := marginal_bounded q.measurable_density hLC
    (by rw [q.unit_mass]; exact zero_lt_one)
    (by rw [q.unit_mass]; exact ENNReal.one_lt_top)
  have heq := record_marginal_eq (π := π) (Ds := Ds) p
  exact ⟨heq ▸ hm, heq ▸ hlMarginal,
    fun y => heq ▸ (hC y).trans_lt ENNReal.coe_lt_top, record_law p⟩

/-- The law of the block record. For a parent PDF
with open positivity set, the actual record density is positive exactly on
the projected set, which is open and convex. -/
theorem record_density_pos (p : PDF (W d n)) (hl : LC p)
    (π : Rep b hn) (Ds : Blocks n k) (ho : IsOpen {w | 0 < p w}) :
    {y | 0 < recordDensity p π Ds y} = record π Ds '' {w | 0 < p w} ∧
    IsOpen {y | 0 < recordDensity p π Ds y} ∧
    Convex ℝ {y | 0 < recordDensity p π Ds y} := by
  -- Pull openness and log-concavity back through the inverse chart.
  let e := (recordChart π Ds).toContinuousLinearEquiv
  let q := recordJoint p π Ds
  have hLC : LC q := lc_pull hl (recordChart π Ds).symm.toAffineEquiv.toAffineMap
  have hOpen : IsOpen {z | 0 < q z} := ho.preimage e.symm.continuous
  -- Project the positive set and identify both sides with the record coordinates.
  have hImage : Prod.fst '' {z | 0 < q z} = record π Ds '' {w | 0 < p w} := by
    ext y
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact ⟨e.symm z, hz, (recordChart_fst (e.symm z)).symm.trans
        (congrArg Prod.fst (e.apply_symm_apply z))⟩
    · rintro ⟨w, hw, rfl⟩
      have hw' : 0 < p (e.symm (e w)) := by
        rw [e.symm_apply_apply]
        exact hw
      exact ⟨e w, hw', recordChart_fst w⟩
  have hPos := marginal_pos q.measurable_density hLC hOpen
  change {y | 0 < marginalPDF q y} = _ ∧
    IsOpen {y | 0 < marginalPDF q y} ∧ Convex ℝ {y | 0 < marginalPDF q y} at hPos
  rw [hImage] at hPos
  simpa only [q, ← record_marginal_eq p] using hPos

/-- The single active block of sec:comparison, viewed as a disjoint family. -/
def oneBlock (D : Block n) : Blocks n 1 :=
  ⟨fun _ => D, fun _ _ hij => (hij (Subsingleton.elim _ _)).elim⟩

/-- The two disjoint active blocks of sec:comparison, in the order D, E. -/
def twoBlocks (D E : Block n) (h : Disjoint D.levels E.levels) : Blocks n 2 := by
  refine ⟨![D, E], ?_⟩
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp_all [disjoint_comm]

/-- In eq:monotone every fine block is contained in some coarse block. -/
structure RecordRefinement (π : Rep b hn) (Ds : Blocks n k) (Es : Blocks n l) : Prop where
  /-- In eq:monotone the whole fine block has a single coarse destination. -/
  fits : ∀ j : Fin k, ∃ a : Fin l, (Ds.val j).levels ⊆ (Es.val a).levels

/-- The destination in eq:monotone of a fine sum or individually retained site. -/
def RecordRefinement.dst (ref : RecordRefinement π Ds Es) : RecIndex π Ds → RecIndex π Es
  | .inl j => .inl (Classical.choose (ref.fits j))
  | .inr x => by
      classical
      exact if h : ∃ a i, i ∈ (Es.val a).levels ∧ π.val.scoredSite i = x.val then
        .inl (Classical.choose h)
      else
        .inr ⟨x.val, fun a i hi he => h ⟨a, i, hi, he⟩⟩

/-- The coarsening in eq:monotone adds every fine coordinate at its destination. -/
def recordProj (ref : RecordRefinement π Ds Es) (x : Rec π Ds) : Rec π Es :=
  fiberSum ref.dst x

/-- The projected vector in eq:monotone, including vectors sent to zero. -/
abbrev RecordRefinement.pushVec (ref : RecordRefinement π Ds Es) (v : Rec π Ds) : Rec π Es :=
  recordProj ref v

/-- The projected direction in eq:monotone when the projected vector is nonzero. -/
def RecordRefinement.push (ref : RecordRefinement π Ds Es) (v : Direction (Rec π Ds))
    (hv : ref.pushVec v.vec ≠ 0) : Direction (Rec π Es) :=
  directionFor (ref.pushVec v.vec) hv

/-- In eq:monotone a fine sum is sent to the sum of the block containing it. -/
theorem RecordRefinement.dst_sum_of_subset (ref : RecordRefinement π Ds Es)
    {j : Fin k} {a : Fin l} (h : (Ds.val j).levels ⊆ (Es.val a).levels) :
    ref.dst (.inl j) = .inl a := by
  have hi := firstLevel_mem (Ds.val j)
  exact congrArg Sum.inl (block_eq_of_mem (Classical.choose_spec (ref.fits j) hi) (h hi))

/-- The one-child refinement of eq:monotone. -/
theorem oneBlock_refinement (π : Rep b hn) {D P : Block n} (h : D.levels ⊆ P.levels) :
    RecordRefinement π (oneBlock D) (oneBlock P) :=
  ⟨fun _ => ⟨0, h⟩⟩

/-- The D-only record refines the joint record of lem:balance. -/
theorem oneBlock_twoBlocks_left (π : Rep b hn) (D E : Block n)
    (h : Disjoint D.levels E.levels) : RecordRefinement π (oneBlock D) (twoBlocks D E h) :=
  ⟨fun _ => ⟨0, Finset.Subset.rfl⟩⟩

/-- The E-only record refines the joint record of lem:balance. -/
theorem oneBlock_twoBlocks_right (π : Rep b hn) (D E : Block n)
    (h : Disjoint D.levels E.levels) : RecordRefinement π (oneBlock E) (twoBlocks D E h) :=
  ⟨fun _ => ⟨1, Finset.Subset.rfl⟩⟩

/-- The joint record in lem:balance refines the common parent record. -/
theorem twoBlocks_oneBlock (π : Rep b hn) {D E P : Block n}
    (h : Disjoint D.levels E.levels) (hD : D.levels ⊆ P.levels) (hE : E.levels ⊆ P.levels) :
    RecordRefinement π (twoBlocks D E h) (oneBlock P) := by
  refine ⟨fun j => ⟨0, ?_⟩⟩
  fin_cases j
  · exact hD
  · exact hE

/-- In eq:monotone two disjoint child sums can coarsen separately into their
respective disjoint containing blocks. -/
theorem twoBlocks_refinement (π : Rep b hn) {D E P Q : Block n}
    (h : Disjoint D.levels E.levels) (h' : Disjoint P.levels Q.levels)
    (hD : D.levels ⊆ P.levels) (hE : E.levels ⊆ Q.levels) :
    RecordRefinement π (twoBlocks D E h) (twoBlocks P Q h') := by
  refine ⟨fun j => ⟨j, ?_⟩⟩
  fin_cases j
  · exact hD
  · exact hE

private theorem dst_kept (ref : RecordRefinement π Ds Es) (x : Kept π Ds) :
    ref.dst (.inr x) = siteIndex π Es x.val := by
  classical
  simp only [RecordRefinement.dst, siteIndex, siteSplit]
  split
  · split <;> rfl
  · rfl

private theorem siteIndex_refine (ref : RecordRefinement π Ds Es) :
    ref.dst ∘ siteIndex π Ds = siteIndex π Es := by
  classical
  funext x
  by_cases hx : ∃ j i, i ∈ (Ds.val j).levels ∧ π.val.scoredSite i = x
  · obtain ⟨j, i, hi, rfl⟩ := hx
    obtain ⟨a, ha⟩ := ref.fits j
    simp only [Function.comp_apply, siteIndex_scored j hi, siteIndex_scored a (ha hi),
      ref.dst_sum_of_subset ha]
  · rw [Function.comp_apply, siteIndex_kept
      (⟨x, fun j i hi he => hx ⟨j, i, hi, he⟩⟩ : Kept π Ds), dst_kept]

/-- The projections in eq:monotone factor the coarse recording map through
the fine recording map. -/
theorem recordProj_record (ref : RecordRefinement π Ds Es) (w : W d n) :
    recordProj ref (record π Ds w) = record π Es w := by
  rw [record_eq_fiberSum, record_eq_fiberSum]
  unfold recordProj
  rw [fiberSum_comp, siteIndex_refine]

private theorem record_measurable (π : Rep b hn) (Ds : Blocks n k) :
    Measurable (record π Ds) := by
  rw [← show Prod.fst ∘ recordChart π Ds = record π Ds from funext recordChart_fst]
  exact measurable_fst.comp (recordChart π Ds).continuous_of_finiteDimensional.measurable

private theorem record_surjective (π : Rep b hn) (Ds : Blocks n k) :
    Function.Surjective (record π Ds) := by
  intro y
  refine ⟨(recordChart π Ds).symm (y, 0), ?_⟩
  rw [← recordChart_fst, LinearEquiv.apply_symm_apply]

private theorem dst_surjective (ref : RecordRefinement π Ds Es) : Function.Surjective ref.dst := by
  classical
  -- The omitted-site fill makes the coarse recording map onto, so the projection is onto.
  have hProj : Function.Surjective (recordProj ref) := by
    intro y
    obtain ⟨w, hw⟩ := record_surjective π Es y
    exact ⟨record π Ds w, (recordProj_record ref w).trans hw⟩
  -- An empty destination fiber could not produce a unit coordinate.
  intro a
  obtain ⟨x, hx⟩ := hProj (Pi.single a 1)
  by_contra h
  have hempty (i : RecIndex π Ds) : ref.dst i ≠ a := fun hi => h ⟨i, hi⟩
  have hzero : fiberSum ref.dst x a = 0 := by
    rw [fiberSum_apply]
    simp [hempty]
  have ha := congrFun hx a
  change fiberSum ref.dst x a = _ at ha
  rw [hzero] at ha
  simp at ha

/-- The positive unit vector translating one block sum in sec:comparison. -/
def sumVec (π : Rep b hn) (Ds : Blocks n k) (j : Fin k) : Rec π Ds := by
  classical exact Pi.single (.inl j) 1

/-- The balanced vector of sec:comparison lowers D and raises E. -/
def balVec (π : Rep b hn) (D E : Block n) (h : Disjoint D.levels E.levels) :
    Rec π (twoBlocks D E h) :=
  sumVec π (twoBlocks D E h) 1 - sumVec π (twoBlocks D E h) 0

/-- In sec:comparison the selected sum coordinate of a unit shift equals one. -/
theorem sumVec_ne_zero (π : Rep b hn) (Ds : Blocks n k) (j : Fin k) :
    sumVec π Ds j ≠ 0 := by
  intro h
  have hz := congrFun h (.inl j)
  simp [sumVec] at hz

/-- The balanced vector of sec:comparison is nonzero on the E sum coordinate. -/
theorem balVec_ne_zero (π : Rep b hn) (D E : Block n) (h : Disjoint D.levels E.levels) :
    balVec π D E h ≠ 0 := by
  intro hz
  have he := congrFun hz (.inl 1)
  simp [balVec, sumVec] at he

/-- Under eq:monotone a positive fine sum shift becomes the positive unit shift
in its destination sum. This applies with the same parent to each child of lem:balance. -/
theorem RecordRefinement.push_sumVec (ref : RecordRefinement π Ds Es)
    {j : Fin k} {a : Fin l} (h : (Ds.val j).levels ⊆ (Es.val a).levels) :
    ref.pushVec (sumVec π Ds j) = sumVec π Es a := by
  classical
  funext i
  change fiberSum ref.dst (sumVec π Ds j) i = sumVec π Es a i
  rw [fiberSum_apply]
  unfold sumVec
  rw [Finset.sum_eq_single (.inl j)]
  · rw [ref.dst_sum_of_subset h]
    by_cases hi : i = .inl a
    · subst i
      simp
    · simp [hi, Ne.symm hi]
  · intro x _ hx
    simp [hx]
  · simp

/-- The normalized direction of a single block sum in sec:comparison. -/
def blockDir (π : Rep b hn) (D : Block n) : Direction (Rec π (oneBlock D)) :=
  directionFor (sumVec π (oneBlock D) 0) (sumVec_ne_zero π (oneBlock D) 0)

/-- The normalized balanced direction of the joint record in sec:comparison. -/
def balDir (π : Rep b hn) (D E : Block n) (h : Disjoint D.levels E.levels) :
    Direction (Rec π (twoBlocks D E h)) :=
  directionFor (balVec π D E h) (balVec_ne_zero π D E h)

/-- The right translation rate A_D of the one-block record in eq:monotone. -/
def blockA (p : PDF (W d n)) (hl : LC p) (π : Rep b hn) (D : Block n) : ℝ :=
  A (recordPDF p π (oneBlock D)) (record_pdf p hl π (oneBlock D)).2.1 (blockDir π D)

/-- The smoothed translation quantity B_D of the one-block record in eq:monotone. -/
def blockB (p : PDF (W d n)) (π : Rep b hn) (D : Block n) : ℝ≥0∞ :=
  B (recordPDF p π (oneBlock D)) (blockDir π D)

/-- The right translation rate of the balanced shift in lem:balance. -/
def pairA (p : PDF (W d n)) (hl : LC p) (π : Rep b hn)
    (D E : Block n) (h : Disjoint D.levels E.levels) : ℝ :=
  A (recordPDF p π (twoBlocks D E h)) (record_pdf p hl π (twoBlocks D E h)).2.1
    (balDir π D E h)

/-- In eq:monotone coarsening sends the fine law to the coarse law, commutes
with shifts, and contracts the distances and the rates of nonzero projected directions. -/
theorem record_contract (p : PDF (W d n)) (hl : LC p)
    (ref : RecordRefinement π Ds Es) :
    let q := recordPDF p π Ds
    let q' := recordPDF p π Es
    let hq := (record_pdf p hl π Ds).2.1
    let hq' := (record_pdf p hl π Es).2.1
    q.law.map (recordProj ref) = q'.law ∧
    (∀ x v (t : ℝ), recordProj ref (x + t • v) = recordProj ref x + t • ref.pushVec v) ∧
    (∀ v (t : ℝ),
      TV q' (translate q' (t • ref.pushVec v)) ≤ TV q (translate q (t • v)) ∧
      H2 q' (translate q' (t • ref.pushVec v)) ≤ H2 q (translate q (t • v))) ∧
    (∀ (v : Direction (Rec π Ds)) (hv : ref.pushVec v.vec ≠ 0),
      A q' hq' (ref.push v hv) ≤ A q hq v ∧ B q' (ref.push v hv) ≤ B q v) := by
  dsimp only
  let q := recordPDF p π Ds
  let q' := recordPDF p π Es
  let hq : LC q := (record_pdf p hl π Ds).2.1
  let hq' : LC q' := (record_pdf p hl π Es).2.1
  let T := fiberSum ref.dst
  have hm : Measurable (recordProj ref) := T.continuous_of_finiteDimensional.measurable
  -- The fine and coarse laws factor through the same original field.
  have hLaw : q.law.map (recordProj ref) = q'.law := by
    have hFine : q.law = p.law.map (record π Ds) := (record_law p).symm
    have hCoarse : q'.law = p.law.map (record π Es) := (record_law p).symm
    rw [hFine, hCoarse, Measure.map_map hm (record_measurable π Ds)]
    exact congrArg (fun f => p.law.map f) (funext (recordProj_record ref))
  -- Linearity commutes the fine and coarse shifts for every vector.
  have hShift (x v : Rec π Ds) (t : ℝ) :
      recordProj ref (x + t • v) = recordProj ref x + t • ref.pushVec v :=
    (T.map_add x (t • v)).trans (congrArg (T x + ·) (T.map_smul t v))
  -- Transport both shifted laws through the projection before contracting distances.
  have hDist (v : Rec π Ds) (t : ℝ) :
      TV q' (translate q' (t • ref.pushVec v)) ≤ TV q (translate q (t • v)) ∧
      H2 q' (translate q' (t • ref.pushVec v)) ≤ H2 q (translate q (t • v)) := by
    have hShiftLaw : (translate q (t • v)).law.map (recordProj ref) =
        (translate q' (t • ref.pushVec v)).law := by
      have hmFine : Measurable (fun x : Rec π Ds => x + t • v) := measurable_id.add_const _
      have hmCoarse : Measurable (fun x : Rec π Es => x + t • ref.pushVec v) :=
        measurable_id.add_const _
      rw [translate_law, translate_law, ← hLaw, Measure.map_map hm hmFine,
        Measure.map_map hmCoarse hm]
      exact congrArg (fun f => q.law.map f) (funext fun x => hShift x v t)
    exact fiberSum_dist_contract ref.dst (dst_surjective ref) hLaw hShiftLaw
  refine ⟨hLaw, hShift, hDist, ?_⟩
  intro v hv
  have hvec : (ref.push v hv).vec = ref.pushVec v.vec := directionFor_vec _ _
  -- Divide by positive time and pass the TV comparison to the two right limits.
  have hA : A q' hq' (ref.push v hv) ≤ A q hq v := by
    apply le_of_tendsto_of_tendsto' (A_spec q' hq' (ref.push v hv)).2.1 (A_spec q hq v).2.1
    intro t
    unfold rightQuot U
    rw [hvec]
    exact div_le_div_of_nonneg_right (hDist v.vec t.val).1 t.property.le
  -- Integrate the squared Hellinger comparison with its common positive-time weight.
  have hB : B q' (ref.push v hv) ≤ B q v := by
    unfold B
    refine lintegral_mono fun t => ENNReal.ofReal_le_ofReal ?_
    rw [hvec]
    exact mul_le_mul_of_nonneg_right (hDist v.vec t.val).2
      (Real.rpow_nonneg t.property.le _)
  exact ⟨hA, hB⟩

end

end VarianceBound.Fluctuation
