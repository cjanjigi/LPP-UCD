module

public import VarianceBound.Common.PlanDefs
public import VarianceBound.Core.SegmentTail
public import Mathlib.Probability.ConditionalProbability

@[expose] public section

open MeasureTheory Measure ProbabilityTheory Set
open scoped BigOperators ENNReal

namespace VarianceBound.Fluctuation

noncomputable section

variable {d n : ℕ} {C₀ : ℝ} {f : ℝ → ℝ} {b : Reward d n} {hn : 1 ≤ n}

/-- The cells in `eq:Apriori` are defined at positive lengths by eligibility. -/
theorem eligible_pos (he : EligibleLengths C₀ n) : 1 ≤ n := by
  have h : (3 : ℝ) ≤ n := he.1.trans he.2
  exact (by decide : 1 ≤ 3).trans (by exact_mod_cast h)

/-- The full scored interval belongs to the block maximum in `eq:Apriori`. -/
theorem fullBlock_eligible (hn : 1 ≤ n) (he : EligibleLengths C₀ n) :
    fullBlock hn ∈ eligibleBlocks C₀ n := by
  have hlevels : (fullBlock hn).levels = Finset.univ := by
    ext i
    simp [Block.levels, fullBlock]
  rw [eligibleBlocks, Finset.mem_filter]
  exact ⟨Finset.mem_univ _, by simpa [Block.length, hlevels] using he.2⟩

private theorem block_length_eq (D : Block n) : D.length = D.hi - D.lo := by
  have hlevels : D.levels.map Fin.valEmbedding = Finset.Ico D.lo D.hi := by
    ext k
    simp only [Finset.mem_map, Block.levels, Finset.mem_filter, Finset.mem_univ, true_and,
      Fin.valEmbedding_apply, Finset.mem_Ico]
    constructor
    · rintro ⟨i, hi, rfl⟩
      exact hi
    · intro hk
      exact ⟨⟨k, hk.2.trans_le D.upper⟩, hk, rfl⟩
  rw [Block.length, ← Finset.card_map Fin.valEmbedding, hlevels, Nat.card_Ico]

private theorem block_index_val (D : Block n) (i : Fin D.length) :
    (D.index i).val = D.lo + i.val := by
  have hlen := block_length_eq D
  let offset (j : Fin D.length) : Fin n :=
    ⟨D.lo + j.val, by have := j.isLt; have := D.upper; omega⟩
  have hmem (j : Fin D.length) : offset j ∈ D.levels := by
    have hj := j.isLt
    simp only [Block.levels, Finset.mem_filter, Finset.mem_univ, true_and, offset]
    omega
  have hmono : StrictMono offset := fun _ _ hij => Nat.add_lt_add_left hij _
  exact (congrArg Fin.val (congrFun (Finset.orderEmbOfFin_unique rfl hmem hmono) i)).symm

private def blockVertexIndex (D : Block n) (i : Fin (D.length + 1)) : Fin (n + 1) :=
  ⟨D.lo + i.val, by
    have hi := i.isLt
    have hlen := block_length_eq D
    have := D.upper
    have := D.nonempty
    omega⟩

private theorem blockVertexIndex_castSucc (D : Block n) (i : Fin D.length) :
    blockVertexIndex D i.castSucc = (D.index i).castSucc :=
  Fin.ext (block_index_val D i).symm

private def blockStart (π : Rep b hn) (D : Block n) : BoxVertex d n :=
  cubeSite (π.val.scoredSite ⟨D.lo, D.nonempty.trans_le D.upper⟩)

private def blockPath (π : Rep b hn) (D : Block n) :
    Path (blockStart π D).val D.length where
  vertex i := π.val.vertex (blockVertexIndex D i)
  start := congrArg π.val.vertex (Fin.ext (Nat.add_zero _))
  step i := by
    have hsucc : blockVertexIndex D i.succ = (D.index i).succ :=
      Fin.ext (by change D.lo + (i.val + 1) = (D.index i).val + 1; rw [block_index_val, Nat.add_assoc])
    rw [blockVertexIndex_castSucc, hsucc]
    exact π.val.step (D.index i)

variable [Fact (LogConcaveDensity f)]

private abbrev scoredRestriction : CubePositive d n f → W d n := OnCube ∘ Subtype.val

/-- The cube-to-scored restriction used to pull back strict cells in `eq:Apriori`
is measurable, as in `cubePositive_restriction`. -/
theorem measurable_cubeRestriction :
    Measurable (OnCube ∘ Subtype.val : CubePositive d n f → W d n) :=
  measurable_pi_iff.mpr fun x => (measurable_pi_apply (cubeSite x)).comp measurable_subtypeVal

/-- Each eligible block of the winning path is a cube segment in `eq:Apriori`.
Its survival sum is positive, and twice the block length divided by that sum
is bounded by the all-segment maximum on the same field. -/
theorem block_rate_le_segMax (hd : 2 ≤ d) (he : EligibleLengths C₀ n)
    (c : Cell f b hn) (D : Block n) (hD : D ∈ eligibleBlocks C₀ n)
    (w : CubePositive d n f) (hw : OnCube w.val ∈ Strict f b c.val) :
    0 < T c D ⟨OnCube w.val, hw⟩ ∧
      2 * (D.length : ℝ) / T c D ⟨OnCube w.val, hw⟩ ≤ SegMax hd he w := by
  have hcut : C₀ * Real.log (n : ℝ) ≤ D.length := (Finset.mem_filter.mp hD).2
  have hnd : n ≤ d * n := by
    simpa only [one_mul] using Nat.mul_le_mul_right n (show 1 ≤ d by omega)
  -- Slice at the lower endpoint. Only the scored vertices need to be in the cube.
  have hsite (i : Fin D.length) :
      (blockPath c.val D).vertex i.castSucc = (c.val.val.scoredSite (D.index i)).val :=
    congrArg c.val.val.vertex (blockVertexIndex_castSucc D i)
  let s : Segment d n C₀ :=
    { m := ⟨D.length, by rw [block_length_eq D]; have := D.upper; omega⟩
      start := blockStart c.val D
      path := blockPath c.val D
      eligible := hcut
      scored i j := by
        change (blockPath c.val D).vertex i.castSucc j ≤ n
        rw [hsite i]
        exact (cubeSite (c.val.val.scoredSite (D.index i))).property j }
  -- Sum over the ordered block levels to identify the two survival sums.
  have hsum : T c D ⟨OnCube w.val, hw⟩ =
      ∑ i : Fin s.m.val, Q f (w.val ⟨s.path.vertex i.castSucc, s.scored i⟩) := by
    unfold T
    rw [← Finset.map_orderEmbOfFin_univ D.levels (rfl : D.levels.card = D.length), Finset.sum_map]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    exact congrArg (fun x : BoxVertex d n => Q f (w.val x)) (Subtype.ext (hsite i).symm)
  rw [hsum]
  have hm : 0 < D.length := by rw [block_length_eq D]; exact Nat.sub_pos_of_lt D.nonempty
  let : Nonempty (Fin s.m.val) := ⟨⟨0, hm⟩⟩
  refine ⟨Finset.sum_pos (fun i _ => w.property ⟨s.path.vertex i.castSucc, s.scored i⟩)
    Finset.univ_nonempty, ?_⟩
  unfold SegMax
  apply Finset.le_max'
  exact Finset.mem_image_of_mem _ (Finset.mem_univ s)

/-- The pullback of a strict cell in `eq:Apriori` has its original scored-law mass. -/
theorem cube_cell_mass (hf : OpenDensity f) (c : Cell f b hn) :
    cubePositiveLaw d n f ((OnCube ∘ Subtype.val) ⁻¹' Strict f b c.val) =
      μ f (Strict f b c.val) := by
  have hs := (cell_law (hb := ⟨c.val.val.endpoint, c.val.property.1⟩) hf c).1
  rw [← Measure.map_apply measurable_cubeRestriction hs, cubePositive_restriction]

/-- The normalized pullback of the cell in `eq:Apriori` projects to the law `Pπ c`
from `sec:condition` on the strict-cell subtype. -/
theorem cube_cell_law (hf : OpenDensity f) (c : Cell f b hn) :
    let E : Set (CubePositive d n f) := (OnCube ∘ Subtype.val) ⁻¹' Strict f b c.val
    MeasurePreserving (fun w : E => (⟨OnCube w.val.val, w.property⟩ : Ωπ c))
      ((ProbabilityTheory.cond (cubePositiveLaw d n f) E).comap Subtype.val) (Pπ c) := by
  let S := Strict f b c.val
  let E : Set (CubePositive d n f) := scoredRestriction ⁻¹' S
  let cubeMeasure := cubePositiveLaw d n f
  let k : E → Ωπ c := fun w => ⟨OnCube w.val.val, w.property⟩
  have hS : MeasurableSet S :=
    (cell_law (hb := ⟨c.val.val.endpoint, c.val.property.1⟩) hf c).1
  have hE : MeasurableSet E := measurable_cubeRestriction hS
  have hk : Measurable k :=
    (measurable_cubeRestriction.comp measurable_subtypeVal).subtype_mk
  refine ⟨hk, (MeasurableEmbedding.subtypeVal hS).map_injective ?_⟩
  -- The normalized restriction pushes forward before passing to the subtypes.
  have hmap : (ProbabilityTheory.cond cubeMeasure E).map scoredRestriction = ProbabilityTheory.cond (μ f) S := by
    rw [ProbabilityTheory.cond, ProbabilityTheory.cond, Measure.map_smul _ measurable_cubeRestriction.aemeasurable,
      cube_cell_mass hf c, ← Measure.restrict_map measurable_cubeRestriction hS,
      cubePositive_restriction]
  have hcond : (ProbabilityTheory.cond cubeMeasure E).restrict E = ProbabilityTheory.cond cubeMeasure E := by
    rw [ProbabilityTheory.cond, Measure.restrict_smul, Measure.restrict_restrict hE, inter_self]
  rw [Measure.map_map measurable_subtypeVal hk,
    show Subtype.val ∘ k = scoredRestriction ∘ (Subtype.val : E → _) from rfl,
    ← Measure.map_map measurable_cubeRestriction measurable_subtypeVal,
    map_comap_subtypeVal hE, hcond, hmap, Pπ,
    Measure.map_smul _ measurable_subtypeVal.aemeasurable, map_comap_subtypeVal hS]
  rfl

end
end VarianceBound.Fluctuation
