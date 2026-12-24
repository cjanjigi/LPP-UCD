module

public import VarianceBound.Common.Local
public import Mathlib.MeasureTheory.Integral.Marginal
public import VarianceBound.Analysis.LogConcavity
import Mathlib.MeasureTheory.Measure.Haar.Unique
import VarianceBound.Analysis.MarginalSupport
import VarianceBound.Fluctuation.Model.ExcursionAux

@[expose] public section

open MeasureTheory Measure Set Filter
open scoped BigOperators ENNReal Matrix

namespace VarianceBound.Fluctuation

noncomputable section

variable {d n : ℕ} {b : Reward d n} {hn : 1 ≤ n} {π : Rep b hn} {f : ℝ → ℝ}

/-- The one-site factors in `eq:kernel` are log-concave on the extended nonnegative scale.
This restates the private `site_density_lc` in `LPP.StrictCells` and is a direction of the private
`lc_ofReal_iff` in `Analysis.DensityEnvelope`, so either could supply the result if exported. -/
theorem local_site_lc (hf : LogConcaveDensity f) : LogConcave₀ (ENNReal.ofReal ∘ f) := by
  intro x y a c ha hc hac
  have hc' : c = 1 - a := by linarith
  change ENNReal.ofReal (f x) ^ a * ENNReal.ofReal (f y) ^ c ≤
    ENNReal.ofReal (f (a * x + c * y))
  rw [ENNReal.ofReal_rpow_of_nonneg (hf.2.1 x) ha.le,
    ENNReal.ofReal_rpow_of_nonneg (hf.2.1 y) hc.le,
    ← ENNReal.ofReal_mul (Real.rpow_nonneg (hf.2.1 x) _), hc']
  exact ENNReal.ofReal_le_ofReal (hf.2.2.2.2 x y a ha (by linarith))

/-- The normalized open-support representative in `sec:lift` is pointwise bounded by one. -/
theorem normalized_site_cap (hf : Normalized f) (x : ℝ) : ENNReal.ofReal (f x) ≤ 1 := by
  -- The open-support representative has open strict superlevel sets.
  have hopen : IsOpen {x | (1 : ℝ≥0∞) < (ENNReal.ofReal ∘ f) x} :=
    (lc_continuous hf.1.1.1.ennreal_ofReal (local_site_lc hf.1.1) (fun _ => ENNReal.ofReal_lt_top)
      (by simpa only [Function.comp_apply, ENNReal.ofReal_pos] using hf.1.2)).2 1
  have hcap := ENNReal.ae_le_essSup (μ := (volume : Measure ℝ)) (ENNReal.ofReal ∘ f)
  change ∀ᵐ x ∂volume, ENNReal.ofReal (f x) ≤ densityNorm (ENNReal.ofReal ∘ f) at hcap
  rw [hf.2] at hcap
  by_contra! hx
  exact (hopen.measure_pos volume ⟨x, hx⟩).ne'
    (by simpa only [ae_iff, not_le, Function.comp_apply] using hcap)

private theorem block_index_strictMono (D : Block n) : StrictMono D.index :=
  fun _ _ hij => (D.levels.orderIsoOfFin rfl).strictMono hij

private theorem block_index_mem (D : Block n) (i : Fin D.length) : D.index i ∈ D.levels :=
  (D.levels.orderIsoOfFin rfl i).property

private theorem exists_block_index (D : Block n) {j : Fin n} (hj : j ∈ D.levels) :
    ∃ i, D.index i = j :=
  ⟨(D.levels.orderIsoOfFin rfl).symm ⟨j, hj⟩,
    congrArg Subtype.val ((D.levels.orderIsoOfFin rfl).apply_symm_apply ⟨j, hj⟩)⟩

private theorem scoredSite_index_eq {ρ : Rep b hn} {i j : Fin n}
    (h : ρ.val.scoredSite i = π.val.scoredSite j) : i = j :=
  Fin.ext (by rw [← scoredSite_level ρ.val i, h, scoredSite_level π.val j])

private theorem assemble_active (D : LocalBlock π) (e : Ext D) (w : V (Fin D.length))
    (i : Fin D.length) : assemble e w (π.val.scoredSite (D.toBlock.index i)) = w i := by
  classical
  have hi : ∃ j, π.val.scoredSite (D.toBlock.index j) = π.val.scoredSite (D.toBlock.index i) :=
    ⟨i, rfl⟩
  rw [assemble, dite_eq_left hi,
    (block_index_strictMono D.toBlock).injective (scoredSite_index_eq (Classical.choose_spec hi))]

private theorem active_gap_sum (D : LocalBlock π) (e : Ext D) (g : Exc π) (w : V (Fin D.length)) :
    gap g (assemble e w) = gap g (assemble e 0) +
      ∑ i ∈ Finset.univ.filter (fun i => D.toBlock.index i ∈ I g), w i := by
  classical
  -- The competitor's sites on its difference interval are all exterior.
  have hcomp (j : Fin n) (hj : j ∈ I g) :
      assemble e w (g.val.val.scoredSite j) = assemble e 0 (g.val.val.scoredSite j) := by
    have h : ¬∃ i, π.val.scoredSite (D.toBlock.index i) = g.val.val.scoredSite j := by
      rintro ⟨i, hi⟩
      have hidx := scoredSite_index_eq hi.symm
      exact (mem_excursion_levels g j).mp hj (hidx ▸ hi)
    simp only [assemble, dite_eq_right h]
  have horig (j : Fin n) :
      assemble e w (π.val.scoredSite j) - assemble e 0 (π.val.scoredSite j) =
        if h : j ∈ D.levels then w ((D.levels.orderIsoOfFin rfl).symm ⟨j, h⟩) else 0 := by
    by_cases hj : j ∈ D.levels
    · let i : Fin D.length := (D.levels.orderIsoOfFin rfl).symm ⟨j, hj⟩
      have he : D.toBlock.index i = j :=
        congrArg Subtype.val ((D.levels.orderIsoOfFin rfl).apply_symm_apply ⟨j, hj⟩)
      rw [dite_eq_left hj]
      change assemble e w (π.val.scoredSite j) - assemble e 0 (π.val.scoredSite j) = w i
      rw [← he, assemble_active, assemble_active, Pi.zero_apply, sub_zero]
    · have h : ¬∃ i, π.val.scoredSite (D.toBlock.index i) = π.val.scoredSite j := by
        rintro ⟨i, hi⟩
        exact hj (scoredSite_index_eq hi ▸ block_index_mem D.toBlock i)
      simp only [dite_eq_right hj, assemble, dite_eq_right h, sub_self]
  rw [excursion_gap_sum g (assemble e w), excursion_gap_sum g (assemble e 0)]
  rw [add_assoc]
  apply congrArg (gap g 0 + ·)
  apply sub_eq_iff_eq_add'.mp
  rw [← Finset.sum_sub_distrib]
  have hadd (j : Fin n) (hj : j ∈ I g) :
      (assemble e w (π.val.scoredSite j) - assemble e w (g.val.val.scoredSite j)) -
        (assemble e 0 (π.val.scoredSite j) - assemble e 0 (g.val.val.scoredSite j)) =
      if h : j ∈ D.levels then w ((D.levels.orderIsoOfFin rfl).symm ⟨j, h⟩) else 0 := by
    rw [hcomp j hj, sub_sub_sub_cancel_right, horig]
  rw [Finset.sum_congr rfl hadd, Finset.sum_dite]
  simp only [Finset.sum_const_zero, add_zero]
  let toActive (j : ↥(I g |>.filter fun k => k ∈ D.levels)) : Fin D.length :=
    (D.levels.orderIsoOfFin rfl).symm ⟨j.val, (Finset.mem_filter.mp j.property).2⟩
  change (∑ j, w (toActive j)) = ∑ i ∈ Finset.univ.filter (fun i => D.toBlock.index i ∈ I g), w i
  apply Finset.sum_nbij toActive
  · intro j _
    have hj := (Finset.mem_filter.mp j.property).1
    have he : D.toBlock.index (toActive j) = j.val :=
      congrArg Subtype.val ((D.levels.orderIsoOfFin rfl).apply_symm_apply _)
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, he.symm ▸ hj⟩
  · intro j _ k _ he
    exact Subtype.ext (congrArg (fun x : ↥D.levels => x.val) ((D.levels.orderIsoOfFin rfl).symm.injective he))
  · intro i hi
    let j : ↥(I g |>.filter fun k => k ∈ D.levels) :=
      ⟨D.toBlock.index i, Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hi).2, block_index_mem _ _⟩⟩
    exact ⟨j, Finset.mem_univ _, (D.levels.orderIsoOfFin rfl).symm_apply_apply i⟩
  · intro _ _
    rfl

private theorem count_block_filter (D : Block n) (p : Fin n → Prop) [DecidablePred p] :
    (D.levels.filter p).card = (Finset.univ.filter fun i => p (D.index i)).card := by
  classical
  symm
  apply Finset.card_nbij D.index
  · intro i hi
    exact Finset.mem_filter.mpr ⟨block_index_mem _ _, (Finset.mem_filter.mp hi).2⟩
  · intro i _ j _ he
    exact (block_index_strictMono D).injective he
  · intro j hj
    obtain ⟨i, rfl⟩ := exists_block_index D (Finset.mem_filter.mp hj).1
    exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2⟩, rfl⟩

private theorem mem_initial_segment {m : ℕ} {p : Fin m → Prop} [DecidablePred p]
    (hp : ∀ i j, i ≤ j → p j → p i) (i : Fin m) :
    p i ↔ i.val < (Finset.univ.filter p).card := by
  classical
  constructor
  · intro hi
    have hsub : Finset.Iio i ⊂ Finset.univ.filter p :=
      Finset.ssubset_iff_of_subset
        (fun j hj => Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp j i
          (Finset.mem_Iio.mp hj).le hi⟩) |>.mpr
        ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩, by simp⟩
    simpa only [Fin.card_Iio] using Finset.card_lt_card hsub
  · intro h
    by_contra hi
    have hsub : Finset.univ.filter p ⊆ Finset.Iio i := by
      intro j hj
      exact Finset.mem_Iio.mpr (lt_of_not_ge fun hij => hi (hp i j hij (Finset.mem_filter.mp hj).2))
    exact (not_lt_of_ge (Fin.card_Iio i ▸ Finset.card_le_card hsub)) h

private theorem active_excursion_interval (D : LocalBlock π) (g : Exc π) (i : Fin D.length) :
    D.toBlock.index i ∈ I g ↔ (D.left g).val ≤ i.val ∧ i.val < (D.right g).val := by
  classical
  have hleft : (∀ j ∈ I g, D.toBlock.index i < j) ↔ i.val < (D.left g).val := by
    change (∀ j ∈ I g, D.toBlock.index i < j) ↔
      i.val < (D.toBlock.levels.filter fun k => ∀ j ∈ I g, k < j).card
    rw [count_block_filter]
    exact mem_initial_segment (p := fun i => ∀ j ∈ I g, D.toBlock.index i < j)
      (fun j k hjk hk t ht =>
      ((block_index_strictMono D.toBlock).monotone hjk).trans_lt (hk t ht)) i
  have hright : (∃ j ∈ I g, D.toBlock.index i ≤ j) ↔ i.val < (D.right g).val := by
    change (∃ j ∈ I g, D.toBlock.index i ≤ j) ↔
      i.val < (D.toBlock.levels.filter fun k => ∃ j ∈ I g, k ≤ j).card
    rw [count_block_filter]
    exact mem_initial_segment (p := fun i => ∃ j ∈ I g, D.toBlock.index i ≤ j)
      (fun j k hjk ⟨t, ht, hkt⟩ =>
      ⟨t, ht, ((block_index_strictMono D.toBlock).monotone hjk).trans hkt⟩) i
  obtain ⟨B, hB⟩ := g.property
  have hI (j : Fin n) : j ∈ I g ↔ B.lo ≤ j.val ∧ j.val < B.hi := by
    simp only [I, Finset.mem_filter, Finset.mem_univ, true_and, hB, Block.levels]
  rw [← not_lt, ← hleft, ← hright, hI]
  push Not
  constructor
  · intro hi
    exact ⟨⟨D.toBlock.index i, (hI _).mpr hi, le_rfl⟩, D.toBlock.index i, (hI _).mpr hi, le_rfl⟩
  · rintro ⟨⟨j, hj, hj'⟩, ⟨k, hk, hk'⟩⟩
    exact ⟨((hI j).mp hj).1.trans hj', (show (D.toBlock.index i).val ≤ k.val from hk').trans_lt ((hI k).mp hk).2⟩

/-- Adjacent height differences telescope to the active contribution of a
local excursion in `eq:kernel`. -/
theorem gap_height_difference (D : LocalBlock π) (e : Ext D) (g : Exc π)
    (hg : g ∈ D.localExcursions) (h : Fin (D.length + 1) → ℝ) :
    gap g (assemble e (fun i => h i.succ - h i.castSucc)) =
      h (D.right g) - h (D.left g) - D.threshold e g := by
  classical
  let a := (D.left g).val
  let c := (D.right g).val
  have ha : a ≤ D.length := Nat.le_of_lt_succ (D.left g).isLt
  have hc : c ≤ D.length := Nat.le_of_lt_succ (D.right g).isLt
  have hac : a ≤ c := by
    have hne : ¬Disjoint (I g) D.levels := (Finset.mem_filter.mp hg).2.2
    obtain ⟨j, hj⟩ := Finset.not_disjoint_iff_nonempty_inter.mp hne
    obtain ⟨i, hi⟩ := exists_block_index D.toBlock (Finset.mem_inter.mp hj).2
    have hm := (active_excursion_interval D g i).mp (hi ▸ (Finset.mem_inter.mp hj).1)
    exact hm.1.trans hm.2.le
  let H (j : ℕ) : ℝ := h ⟨min j D.length, Nat.lt_succ_of_le (min_le_right _ _)⟩
  have hs : (∑ i ∈ Finset.univ.filter (fun i => D.toBlock.index i ∈ I g),
      (h i.succ - h i.castSucc)) = ∑ j ∈ Finset.Ico a c, (H (j + 1) - H j) := by
    apply Finset.sum_nbij Fin.val
    · intro i hi
      exact Finset.mem_Ico.mpr ((active_excursion_interval D g i).mp (Finset.mem_filter.mp hi).2)
    · intro i _ j _ he
      exact Fin.ext he
    · intro j hj
      have hm := Finset.mem_Ico.mp hj
      let i : Fin D.length := ⟨j, hm.2.trans_le hc⟩
      exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (active_excursion_interval D g i).mpr hm⟩, rfl⟩
    · intro i _
      have hi := i.isLt
      simp only [H, Nat.min_eq_left hi.le, Nat.min_eq_left (Nat.succ_le_of_lt hi)]
      rfl
  rw [active_gap_sum, hs, Finset.sum_Ico_eq_sub _ hac, Finset.sum_range_sub, Finset.sum_range_sub]
  simp only [H, Nat.min_eq_left ha, Nat.min_eq_left hc, LocalBlock.threshold]
  ring

/-- The heights in `eq:kernel` completed with the prescribed left and right endpoints. -/
def completeHeights {m : ℕ} (l r : ℝ) (u : V (Fin m)) : V (Fin (m + 1 + 1)) :=
  Fin.cons l (Fin.lastCases r u)

/-- The retained increments in `eq:kernel` follow the omitted first increment. -/
def retainedIncrements {m : ℕ} (r : ℝ) (u : V (Fin m)) : V (Fin m) :=
  fun i => Fin.lastCases r u i.succ - u i

private def incrementMatrix (m : ℕ) : Matrix (Fin m) (Fin m) ℝ :=
  fun i j => (if j.val = i.val + 1 then 1 else 0) - (if j = i then 1 else 0)

private theorem incrementMatrix_diag (m : ℕ) (i : Fin m) : incrementMatrix m i i = -1 := by
  simp [incrementMatrix]

private theorem incrementMatrix_abs_det (m : ℕ) : |(incrementMatrix m).det| = 1 := by
  have htri : (incrementMatrix m).IsUpperTriangular := by
    intro i j hji
    have hlt : j.val < i.val := hji
    have hne : j.val ≠ i.val + 1 := by omega
    simp [incrementMatrix, hne, (show j < i from hji).ne]
  rw [Matrix.det_of_isUpperTriangular htri]
  simp only [incrementMatrix_diag, Finset.abs_prod, abs_neg, abs_one, Finset.prod_const_one]

private theorem retainedIncrements_matrix {m : ℕ} (r : ℝ) (u : V (Fin m)) :
    retainedIncrements r u = (incrementMatrix m).mulVecLin u +
      fun i => if i.val + 1 = m then r else 0 := by
  ext i
  have hsum :
      ((incrementMatrix m).mulVecLin u) i =
        (∑ j : Fin m, if j.val = i.val + 1 then u j else 0) - u i := by
    simp [Matrix.mulVec, dotProduct, incrementMatrix,
      sub_mul, ite_mul, Finset.sum_sub_distrib]
  rw [Pi.add_apply, hsum]
  by_cases hi : i.val + 1 < m
  · let j : Fin m := ⟨i.val + 1, hi⟩
    have hjs : j.castSucc = i.succ := Fin.ext rfl
    have heq (k : Fin m) : k.val = i.val + 1 ↔ k = j := (Fin.ext_iff (a := k) (b := j)).symm
    simp only [heq, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
      ite_eq_right (Nat.ne_of_lt hi), add_zero, retainedIncrements, ← hjs, Fin.lastCases_castSucc]
  · have hi' : i.val + 1 = m := by have := i.isLt; omega
    have heq (j : Fin m) : j.val ≠ i.val + 1 := by rw [hi']; exact j.isLt.ne
    have hjs : i.succ = Fin.last m := Fin.ext hi'
    simp only [heq, ite_false, Finset.sum_const_zero]
    simp only [hi', ite_true,
      retainedIncrements, hjs, Fin.lastCases_last]
    ring

/-- At fixed endpoints in `eq:kernel`, changing from internal heights to
the retained increments preserves Lebesgue measure. -/
theorem retainedIncrements_preserving {m : ℕ} (r : ℝ) :
    MeasurePreserving (retainedIncrements (m := m) r) volume volume := by
  -- The linear part is upper triangular with diagonal −1, followed by translation.
  have hdet := incrementMatrix_abs_det m
  have hne : (incrementMatrix m).det ≠ 0 := by
    intro hz
    simp [hz] at hdet
  have hmap : Measure.map (incrementMatrix m).mulVecLin volume = volume := by
    rw [Real.map_matrix_volume_pi_eq_smul_volume_pi hne, abs_inv, hdet, inv_one,
      ENNReal.ofReal_one, one_smul]
  have hlin : MeasurePreserving (incrementMatrix m).mulVecLin volume volume :=
    ⟨(incrementMatrix m).mulVecLin.continuous_of_finiteDimensional.measurable, hmap⟩
  have heq : retainedIncrements (m := m) r =
      (fun x => x + fun i => if i.val + 1 = m then r else 0) ∘ (incrementMatrix m).mulVecLin :=
    funext (retainedIncrements_matrix r)
  rw [heq]
  exact (measurePreserving_add_right (volume : Measure (V (Fin m)))
      (fun i => if i.val + 1 = m then r else 0)).comp hlin

/-- In `eq:kernel`, the height density is the restricted product of
increment densities in the same fixed exterior. -/
theorem height_kernel_restrict (D : LocalBlock π) (e : Ext D) (h : V (Fin (D.length + 1))) :
    let w (i : Fin D.length) := h i.succ - h i.castSucc
    K f D e h = (Feasible f D e).indicator (fun w => ∏ i, ENNReal.ofReal (f (w i))) w := by
  classical
  let w (i : Fin D.length) := h i.succ - h i.castSucc
  change K f D e h = (Feasible f D e).indicator (fun w => ∏ i, ENNReal.ofReal (f (w i))) w
  have hgap (g : Exc π) (hg : g ∈ D.localExcursions) :
      0 < gap g (assemble e w) ↔ D.threshold e g < h (D.right g) - h (D.left g) := by
    rw [gap_height_difference D e g hg h, sub_pos]
  by_cases hp : ∀ i, 0 < f (w i)
  · by_cases hg : ∀ g ∈ D.localExcursions, 0 < gap g (assemble e w)
    · rw [indicator_of_mem (show w ∈ Feasible f D e from ⟨hp, hg⟩), K]
      have hi : (∏ g ∈ D.localExcursions,
          (if D.threshold e g < h (D.right g) - h (D.left g) then 1 else 0 : ℝ≥0∞)) = 1 :=
        Finset.prod_eq_one fun g hg' => ite_eq_left ((hgap g hg').mp (hg g hg'))
      rw [hi, mul_one]
    · push Not at hg
      obtain ⟨g, hg, hng⟩ := hg
      rw [indicator_of_notMem (show w ∉ Feasible f D e from fun h => hng.not_gt (h.2 g hg)), K]
      rw [Finset.prod_eq_zero hg (ite_eq_right (fun h => hng.not_gt ((hgap g hg).mpr h))), mul_zero]
  · push Not at hp
    obtain ⟨i, hi⟩ := hp
    rw [indicator_of_notMem (show w ∉ Feasible f D e from fun h => hi.not_gt (h.1 i)), K]
    rw [Finset.prod_eq_zero (Finset.mem_univ i) (ENNReal.ofReal_eq_zero.mpr hi), zero_mul]

private def heightFactor (f : ℝ → ℝ) {m : ℕ} (i : Fin (m + 1)) (h : V (Fin (m + 1))) : ℝ≥0∞ :=
  if hi : i.val < m then ENNReal.ofReal (f (h (Fin.succ ⟨i.val, hi⟩) - h i)) else 1

private theorem measurable_heightProduct {m : ℕ} (hf : Measurable f) (S : Finset (Fin (m + 1))) :
    Measurable (fun h => ∏ i ∈ S, heightFactor f i h) := by
  apply Finset.measurable_prod
  intro i _
  unfold heightFactor
  split
  · exact hf.ennreal_ofReal.comp ((measurable_pi_apply _).sub (measurable_pi_apply i))
  · exact measurable_const

private theorem lintegral_heightProduct (hf : LogConcaveDensity f) {m : ℕ}
    (S : Finset (Fin (m + 1))) (hS : ∀ i ∈ S, i.val < m) (h : V (Fin (m + 1))) :
    lmarginal (fun _ => volume) S (fun h => ∏ i ∈ S, heightFactor f i h) h = 1 := by
  classical
  induction S using Finset.strongInduction generalizing h with
  | H S ih =>
    rcases S.eq_empty_or_nonempty with rfl | hne
    · simp
    let i := S.min' hne
    have hi : i ∈ S := S.min'_mem hne
    have him : i.val < m := hS i hi
    have hmin (j : Fin (m + 1)) (hj : j ∈ S.erase i) : i < j :=
      (S.min'_le _ (Finset.mem_of_mem_erase hj)).lt_of_ne ((Finset.mem_erase.mp hj).1.symm)
    rw [lmarginal_erase' _ (measurable_heightProduct hf.1 S) hi]
    have hsection (x : V (Fin (m + 1))) :
        (∫⁻ t : ℝ, ∏ j ∈ S, heightFactor f j (Function.update x i t)) =
          ∏ j ∈ S.erase i, heightFactor f j x := by
      -- The smallest integrated height appears only in its outgoing factor.
      have hprod (t : ℝ) : (∏ j ∈ S, heightFactor f j (Function.update x i t)) =
          ENNReal.ofReal (f (x (Fin.succ ⟨i.val, him⟩) - t)) *
            ∏ j ∈ S.erase i, heightFactor f j x := by
        rw [← Finset.mul_prod_erase S _ hi]
        congr 1
        · simp only [heightFactor, dite_eq_left him, Function.update_self]
          rw [Function.update_of_ne (show Fin.succ ⟨i.val, him⟩ ≠ i from by
            intro he
            have := congrArg Fin.val he
            simp at this)]
        · apply Finset.prod_congr rfl
          intro j hj
          have hjm := hS j (Finset.mem_of_mem_erase hj)
          simp only [heightFactor, dite_eq_left hjm, Function.update_of_ne (hmin j hj).ne']
          rw [Function.update_of_ne (show Fin.succ ⟨j.val, hjm⟩ ≠ i from by
            have hlt : i.val < j.val := hmin j hj
            intro he
            have he' := congrArg Fin.val he
            simp only [Fin.val_succ] at he'
            omega)]
      simp_rw [hprod]
      let p (t : ℝ) := ENNReal.ofReal (f (x (Fin.succ ⟨i.val, him⟩) - t))
      have hp : Measurable p :=
        (hf.1.comp (measurable_const.sub measurable_id)).ennreal_ofReal
      change (∫⁻ t : ℝ, p t * _) = _
      rw [lintegral_mul_const _ hp]
      let diff (t : ℝ) := x (Fin.succ ⟨i.val, him⟩) + -t
      have hmap : MeasurePreserving diff volume volume :=
        (measurePreserving_add_left (volume : Measure ℝ) (x (Fin.succ ⟨i.val, him⟩))).comp
          (Measure.measurePreserving_neg (volume : Measure ℝ))
      have hpint : (∫⁻ t, p t) = ∫⁻ t, ENNReal.ofReal (f t) := by
        simp only [p, sub_eq_add_neg]
        exact hmap.lintegral_comp hf.1.ennreal_ofReal
      rw [hpint,
        ← ofReal_integral_eq_lintegral_ofReal hf.2.2.1 (ae_of_all _ hf.2.1), hf.2.2.2.1,
        ENNReal.ofReal_one, one_mul]
    simp_rw [hsection]
    exact ih _ (Finset.erase_ssubset hi)
      (fun j hj => hS j (Finset.mem_of_mem_erase hj)) h

/-- The partial height integrals in `eq:mtp` are bounded by one. Keep the
outgoing density factor of each integrated height and drop the other factors. -/
theorem height_partial_bound (hf : Normalized f) (D : LocalBlock π) (e : Ext D)
    (S : Finset (Fin (D.length + 1))) (hS : S ⊆ D.internalHeights)
    (h : V (Fin (D.length + 1))) :
    lmarginal (fun _ => volume) S (K f D e) h ≤ 1 := by
  classical
  have hm (i : Fin (D.length + 1)) (hi : i ∈ S) : i.val < D.length :=
    ((Finset.mem_filter.mp (hS hi)).2).2
  rw [← lintegral_heightProduct hf.1.1 S hm h]
  apply lmarginal_mono
  intro u
  have hprod :
      (∏ i : Fin D.length, ENNReal.ofReal (f (u i.succ - u i.castSucc))) =
        ∏ i ∈ Finset.univ.filter (fun i : Fin (D.length + 1) => i.val < D.length),
          heightFactor f i u := by
    symm
    apply Finset.prod_nbij (fun i => if hi : i.val < D.length then ⟨i.val, hi⟩
      else ⟨0, by have := D.two; omega⟩)
    · intro _ _
      exact Finset.mem_univ _
    · intro i hi j hj he
      simp only [dite_eq_left (Finset.mem_filter.mp hi).2, dite_eq_left (Finset.mem_filter.mp hj).2] at he
      exact Fin.ext (congrArg (fun j : Fin D.length => j.val) he)
    · intro i _
      exact ⟨i.castSucc, Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.isLt⟩, dite_eq_left i.isLt⟩
    · intro i hi
      have hi' := (Finset.mem_filter.mp hi).2
      simp only [heightFactor, dite_eq_left hi']
      rfl
  rw [K, hprod]
  have hind : (∏ g ∈ D.localExcursions,
      (if D.threshold e g < u (D.right g) - u (D.left g) then 1 else 0 : ℝ≥0∞)) ≤ 1 :=
    Finset.prod_le_one fun g _ => by split <;> simp
  exact (mul_le_of_le_one_right' hind).trans
    (Finset.prod_le_prod_of_subset_of_le_one
      (fun i hi => Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm i hi⟩)
      (fun i hi _ => by
        simp only [heightFactor, dite_eq_left (Finset.mem_filter.mp hi).2]
        exact normalized_site_cap hf _))

end

end VarianceBound.Fluctuation
