module

public import Mathlib.MeasureTheory.Measure.TotalVariation.Defs
public import VarianceBound.GrowthRoughness.Frozen.Stationary.DeterministicHeight
public import VarianceBound.GrowthRoughness.Proofs.GeometryDefs
public import VarianceBound.GrowthRoughness.Frozen.Stationary.CenterProfile
public import VarianceBound.GrowthRoughness.Frozen.Stationary.LawAt
public import VarianceBound.GrowthRoughness.Frozen.Stationary.NoiseLaw
import Mathlib.Probability.Independence.InfinitePi
import VarianceBound.GrowthRoughness.Frozen.Setting.HeightMeasurable
import VarianceBound.GrowthRoughness.Frozen.Stationary.CenterProfileEqIff
import VarianceBound.GrowthRoughness.Frozen.Stationary.CenteredUpdateEq
import VarianceBound.GrowthRoughness.Frozen.Stationary.LawAtEqMap
import VarianceBound.GrowthRoughness.Frozen.Stationary.NoiseLawIid
import VarianceBound.GrowthRoughness.Proofs.ResetEvent
import VarianceBound.GrowthRoughness.Proofs.Stationary.CenterProfileRegularity

@[expose] public section

namespace VarianceBound.GrowthRoughness

open VarianceBound.Fluctuation MeasureTheory ProbabilityTheory Filter
open scoped BigOperators ENNReal NNReal Topology

/-- Read the scored noise of complete block k, in the coordinates of `lem:reset`. -/
private def blockNoise {A : Type*} (b k : ℕ) (z : ℕ × A → ℝ)
    (i : Fin b × A) : ℝ :=
  z (k * b + i.1.val, i.2)

/-- In `contract`, the mass of failure throughout a finite prefix of blocks is the
product of the identical one-block failure probabilities. -/
private theorem measureReal_noReset (D : ℕ+) (L : TorusSize)
    (f : ℝ → ℝ) (hf : LogConcaveDensity f) (b : ℕ) (hb : 0 < b)
    (E : Set ((Fin b × Sites D (.torus L)) → ℝ)) (hE : MeasurableSet E) (m : ℕ) :
    let Q := (noiseLaw D (.torus L) f hf).val
    let F := {z | ∀ k < m, blockNoise b k z ∉ E}
    MeasurableSet F ∧ Q.real F = (1 - Q.real (blockNoise b 0 ⁻¹' E)) ^ m := by
  let A := Sites D (.torus L)
  let Q := (noiseLaw D (.torus L) f hf).val
  let : ∀ (_ : Fin b × A), IsProbabilityMeasure (noiseMarginal f hf).val :=
    fun _ => (noiseMarginal f hf).property
  let R := Measure.infinitePi (fun _ : Fin b × A => (noiseMarginal f hf).val)
  let : IsProbabilityMeasure R := by dsimp only [R]; infer_instance
  let : ∀ (_ : ℕ), IsProbabilityMeasure R := fun _ => ‹IsProbabilityMeasure R›
  let Z (z : ℕ × A → ℝ) (k : ℕ) := blockNoise b k z
  let idx (p : ℕ × (Fin b × A)) : ℕ × A := (p.1 * b + p.2.1.val, p.2.2)
  have hZ : Measurable Z :=
    measurable_pi_iff.2 fun k => measurable_pi_iff.2 fun i => measurable_pi_apply (idx (k, i))
  -- Distinct coordinates in the array of blocks use distinct time-site noises.
  have hIdx : Function.Injective idx := by
    intro i j hij
    have hTime : i.1 * b + i.2.1.val = j.1 * b + j.2.1.val := congrArg Prod.fst hij
    have hDiv (k : ℕ) (s : Fin b) : (k * b + s.val) / b = k := by
      rw [Nat.mul_comm k b, Nat.mul_add_div hb, Nat.div_eq_of_lt s.isLt, Nat.add_zero]
    have hBlock : i.1 = j.1 := by
      simpa only [hDiv] using congrArg (· / b) hTime
    have hSite : i.2.2 = j.2.2 := congrArg (Prod.snd : ℕ × A → A) hij
    exact Prod.ext hBlock (Prod.ext (Fin.ext (by rw [hBlock] at hTime; omega)) hSite)
  -- Regroup the product law into independent vectors with a common block law.
  have hLaw : Q.map Z = Measure.infinitePi (fun _ : ℕ => R) := by
    let flat (z : ℕ × A → ℝ) (p : ℕ × (Fin b × A)) := z (idx p)
    let curry := MeasurableEquiv.curry ℕ (Fin b × A) ℝ
    have hFlat : Measurable flat := measurable_pi_iff.2 fun p => measurable_pi_apply (idx p)
    change Q.map (curry ∘ flat) = _
    rw [← Measure.map_map curry.measurable hFlat]
    have hFlatLaw : Q.map flat =
        Measure.infinitePi (fun _ : ℕ × (Fin b × A) => (noiseMarginal f hf).val) :=
      Measure.map_infinitePi_infinitePi_of_inj hIdx
    rw [hFlatLaw]
    exact Measure.infinitePi_map_curry (fun _ _ => (noiseMarginal f hf).val)
      (hμ := fun _ _ => (noiseMarginal f hf).property)
  have hFirst : Q.map (blockNoise b 0) = R := by
    change Q.map ((fun w => w (0 : ℕ)) ∘ Z) = R
    rw [← Measure.map_map (measurable_pi_apply 0) hZ, hLaw, Measure.infinitePi_map_eval]
  have hp : R.real E = Q.real (blockNoise b 0 ⁻¹' E) := by
    have hFirstMeas : Measurable (blockNoise b 0 : (ℕ × A → ℝ) → Fin b × A → ℝ) :=
      (measurable_pi_apply 0).comp hZ
    rw [← hFirst, map_measureReal_apply hFirstMeas hE]
  -- The no-reset event is the cylinder with every complete block in Eᶜ.
  let S := (↑(Finset.range m) : Set ℕ).pi (fun _ => Eᶜ)
  have hS : MeasurableSet S := MeasurableSet.pi (Finset.range m).countable_toSet
    (fun _ _ => hE.compl)
  have hEvent : {z | ∀ k < m, blockNoise b k z ∉ E} = Z ⁻¹' S := by
    ext z
    simp [S, Z, Set.mem_pi]
  refine ⟨hEvent ▸ hZ hS, ?_⟩
  rw [hEvent, ← map_measureReal_apply hZ hS, hLaw, ← hp]
  rw [measureReal_def, Measure.infinitePi_pi _ (fun _ _ => hE.compl)]
  rw [Finset.prod_const, Finset.card_range, ENNReal.toReal_pow]
  rw [← measureReal_def, measureReal_compl hE, probReal_univ]

/-- The recursion `rec` restarted at s uses the height at s and the shifted noise. -/
private theorem height_add_eq_shift {Ω : Type*} {D : ℕ+} {L : TorusSize}
    (η : ℕ × Sites D (.torus L) → Ω → ℝ) (g : Ω → Sites D (.torus L) → ℝ)
    (ω : Ω) (s n : ℕ) :
    height η g (s + n) ω =
      deterministicHeight (height η g s ω) n (fun i => η (s + i.1, i.2) ω) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    exact congrArg (fun h => update (D := D) (S := .torus L) h
      (fun x => η (s + n, x) ω)) ih

/-- Once the centered profiles in `contract` agree, common noise preserves agreement. -/
private theorem centeredHeight_eq_of_le {Ω : Type*} {D : ℕ+} {L : TorusSize}
    (η : ℕ × Sites D (.torus L) → Ω → ℝ) (g g' : Ω → Sites D (.torus L) → ℝ)
    (ω : Ω) {s t : ℕ} (hst : s ≤ t)
    (h : centerProfile (height η g s ω) = centerProfile (height η g' s ω)) :
    centerProfile (height η g t ω) = centerProfile (height η g' t ω) := by
  induction t, hst using Nat.le_induction with
  | base => exact h
  | succ n _ ih =>
    exact centeredUpdate_eq ((centerProfile_eq_iff _ _).1 ih) (fun x => η (n, x) ω)

/-- The finite-partition estimate in `contract` bounds variation by twice the
probability that the two profiles disagree. -/
private theorem tvDist_map_le_two_mul {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    (P : Measure Ω) [IsProbabilityMeasure P] {X Y : Ω → α}
    (hX : Measurable X) (hY : Measurable Y) :
    tvDist (P.map X) (P.map Y) ≤ 2 * P.real {ω | X ω ≠ Y ω} := by
  classical
  let B := {ω | X ω ≠ Y ω}
  rw [tvDist_eq_iSup_finPartition_abs]
  refine ciSup_le fun partition => ?_
  -- In each cell, the common preimage cancels from the marginal difference.
  let onlyX (p : {s : Set α // MeasurableSet s}) := X ⁻¹' p.val \ Y ⁻¹' p.val
  let onlyY (p : {s : Set α // MeasurableSet s}) := Y ⁻¹' p.val \ X ⁻¹' p.val
  have hCell (p : {s : Set α // MeasurableSet s}) :
      |(P.map X).real p.val - (P.map Y).real p.val| ≤ P.real (onlyX p) + P.real (onlyY p) := by
    rw [map_measureReal_apply hX p.property, map_measureReal_apply hY p.property]
    have hDiff := abs_measureReal_sub_le_measureReal_symmDiff
      (μ := P) (hX p.property).nullMeasurableSet (hY p.property).nullMeasurableSet
    rw [measureReal_symmDiff_eq (hX p.property) (hY p.property)] at hDiff
    exact hDiff
  -- The one-sided preimages are disjoint within each family and lie in B.
  have hParts : (partition.parts : Set {s : Set α // MeasurableSet s}).PairwiseDisjoint
      (Subtype.val : {s : Set α // MeasurableSet s} → Set α) :=
    partition.pairwiseDisjoint_apply (fun _ _ => rfl) rfl
  have hSum {U V : Ω → α} (hU : Measurable U) (hV : Measurable V)
      (hUV : ∀ ω, U ω ≠ V ω → ω ∈ B) :
      (∑ p ∈ partition.parts, P.real (U ⁻¹' p.val \ V ⁻¹' p.val)) ≤ P.real B := by
    rw [← measureReal_biUnion_finset]
    · refine measureReal_mono ?_
      intro ω hω
      obtain ⟨p, _, hp⟩ := Set.mem_iUnion₂.1 hω
      exact hUV ω (fun heq => hp.2 (by simpa only [Set.mem_preimage, ← heq] using hp.1))
    · intro p hp q hq hpq
      exact (Disjoint.preimage U (hParts hp hq hpq)).mono Set.sdiff_subset Set.sdiff_subset
    · exact fun p _ => (hU p.property).diff (hV p.property)
  calc
    _ ≤ ∑ p ∈ partition.parts, (P.real (onlyX p) + P.real (onlyY p)) :=
      Finset.sum_le_sum fun p _ => hCell p
    _ ≤ 2 * P.real B := by
      rw [Finset.sum_add_distrib, two_mul]
      exact add_le_add (hSum hX hY (fun _ h => h)) (hSum hY hX (fun _ h => Ne.symm h))

/-- The common reset probability gives the uniform total variation bound in `contract`
using `exists_reset_event`. -/
theorem lawAt_coupling_bound_of_deps
    (h_exists_reset_event : ∀ (D : ℕ+) (L : TorusSize)
      (f : ℝ → ℝ) (hf : LogConcaveDensity f),
      let q := (diameterSteps D L).val
      let restrictBlock := fun (z : ℕ × Sites D (.torus L) → ℝ)
        (i : Fin (2 * q) × Sites D (.torus L)) => z (i.1.val, i.2)
      ∃ E : Set (Fin (2 * q) × Sites D (.torus L) → ℝ),
        MeasurableSet E ∧ 0 < (noiseLaw D (.torus L) f hf).val (restrictBlock ⁻¹' E) ∧
        ∀ z, restrictBlock z ∈ E → ∀ g g' : Sites D (.torus L) → ℝ,
          centerProfile (deterministicHeight g (2 * q) z) =
            centerProfile (deterministicHeight g' (2 * q) z))
    (D : ℕ+) (L : TorusSize)
    (f : ℝ → ℝ) (hf : LogConcaveDensity f) :
    ∃ p : ℝ, p ∈ Set.Ioc (0 : ℝ) 1 ∧
      ∀ (μ ν : ProbabilityMeasure (CenteredProfile D L)) (t : ℕ),
        tvDist (lawAt f hf μ t).val (lawAt f hf ν t).val ≤
          2 * (1 - p) ^ (t / (2 * (diameterSteps D L).val)) := by
  let b := 2 * (diameterSteps D L).val
  let A := Sites D (.torus L)
  let C := CenteredProfile D L
  let Q := (noiseLaw D (.torus L) f hf).val
  let : IsProbabilityMeasure Q := (noiseLaw D (.torus L) f hf).property
  have hb : 0 < b := Nat.mul_pos (by decide) (diameterSteps D L).property
  -- Fix the reset event and its probability before choosing the initial laws or time.
  obtain ⟨E, hE, hPos, hReset⟩ := h_exists_reset_event D L f hf
  have hZero : blockNoise b 0 = (fun (z : ℕ × A → ℝ) (i : Fin b × A) => z (i.1.val, i.2)) := by
    funext z i
    simp only [blockNoise, Nat.zero_mul, Nat.zero_add]
  rw [← hZero] at hPos hReset
  let p := Q.real (blockNoise b 0 ⁻¹' E)
  refine ⟨p, ⟨ENNReal.toReal_pos hPos.ne' (measure_ne_top _ _), measureReal_le_one⟩, ?_⟩
  intro μ ν t
  -- Sample both initial profiles and the common field on a probability product.
  let : IsProbabilityMeasure μ.val := μ.property
  let : IsProbabilityMeasure ν.val := ν.property
  let P := (μ.val.prod ν.val).prod Q
  let : IsProbabilityMeasure P := by dsimp only [P]; infer_instance
  let η (i : ℕ × A) (ω : (C × C) × (ℕ × A → ℝ)) := ω.2 i
  let hNoise : MeasurePreserving (@Prod.snd (C × C) (ℕ × A → ℝ)) P Q :=
    measurePreserving_snd
  have hηm (i : ℕ × A) : Measurable (η i) := (measurable_pi_apply i).comp measurable_snd
  have hη : IIDNoise P f hf η := by
    have hBase := noiseLaw_iid D (.torus L) f hf
    have hCoord (i : ℕ × A) : P.map (η i) = Q.map (fun z => z i) := by
      change P.map ((fun z => z i) ∘ Prod.snd) = _
      rw [← Measure.map_map (measurable_pi_apply i) measurable_snd, hNoise.map_eq]
    refine ⟨(iIndepFun_iff_map_fun_eq_infinitePi_map hηm).2 ?_,
      fun i => (hBase.2 i).comp hNoise⟩
    simp_rw [hCoord]
    have hProd := hBase.1.map_fun_eq_infinitePi_map fun i => (hBase.2 i).measurable
    change Q.map id = _ at hProd
    rw [Measure.map_id] at hProd
    exact hNoise.map_eq.trans hProd
  -- Each sampled starting law is independent of the shared field and is already centered.
  let H (a : C × C → C) := centerProfile ∘ height η (fun ω => (a ω.1).val) t
  have hMarginal {a : C × C → C} {ρ : ProbabilityMeasure C}
      (ha : MeasurePreserving a (μ.val.prod ν.val) ρ.val) :
      Measurable (H a) ∧ (lawAt f hf ρ t).val = P.map (H a) := by
    let g (ω : (C × C) × (ℕ × A → ℝ)) := (a ω.1).val
    have hInit : IsIndependentInitial P η g :=
      ⟨measurable_subtypeVal.comp (ha.measurable.comp measurable_fst),
        indepFun_prod (measurable_subtypeVal.comp ha.measurable) measurable_id⟩
    have hCenter : (centerProfile ∘ g) = a ∘ Prod.fst := by
      funext ω
      apply Subtype.ext
      funext x
      change (a ω.1).val x - (a ω.1).val 0 = (a ω.1).val x
      rw [(a ω.1).property, sub_zero]
    have hStart : P.toProbabilityMeasure.map (centerProfile ∘ g) = ρ := by
      rw [hCenter]
      apply Subtype.ext
      change P.map (a ∘ Prod.fst) = ρ.val
      rw [← Measure.map_map ha.measurable measurable_fst, measurePreserving_fst.map_eq, ha.map_eq]
    have hLaw := lawAt_eq_map hη hInit t
    rw [hStart] at hLaw
    exact ⟨measurable_centerProfile.comp (height_measurable hηm hInit.1 t), hLaw⟩
  obtain ⟨hX, hμ⟩ := hMarginal (a := Prod.fst) (ρ := μ) measurePreserving_fst
  obtain ⟨hY, hν⟩ := hMarginal (a := Prod.snd) (ρ := ν) measurePreserving_snd
  -- The probability of failure through all t / b complete blocks transfers from Q.
  let F := {z : ℕ × A → ℝ | ∀ k < t / b, blockNoise b k z ∉ E}
  obtain ⟨hF, hMass⟩ := measureReal_noReset D L f hf b hb E hE (t / b)
  have hFailure : P.real (Prod.snd ⁻¹' F) = (1 - p) ^ (t / b) := by
    rw [← map_measureReal_apply hNoise.measurable hF, hNoise.map_eq]
    exact hMass
  -- A successful complete block resets both profiles, and all later updates preserve equality.
  have hDisagree (ω : (C × C) × (ℕ × A → ℝ)) (hω : H Prod.fst ω ≠ H Prod.snd ω) :
      ω ∈ Prod.snd ⁻¹' F := by
    intro k hk hHit
    let g (ω : (C × C) × (ℕ × A → ℝ)) := ω.1.1.val
    let g' (ω : (C × C) × (ℕ × A → ℝ)) := ω.1.2.val
    have hEnd : k * b + b ≤ t := by
      rw [← Nat.succ_mul]
      exact (Nat.mul_le_mul_right b hk).trans (Nat.div_mul_le_self t b)
    have hBlockEq : centerProfile (height η g (k * b + b) ω) =
        centerProfile (height η g' (k * b + b) ω) := by
      let z (i : ℕ × A) := η (k * b + i.1, i.2) ω
      have hShiftHit : blockNoise b 0 z ∈ E := by
        rw [hZero]
        exact hHit
      rw [height_add_eq_shift, height_add_eq_shift]
      exact hReset z hShiftHit _ _
    exact hω (centeredHeight_eq_of_le η g g' ω hEnd hBlockEq)
  -- Apply the partition bound to the two marginals on the common product.
  rw [hμ, hν]
  have hDisagreeMass : P.real {ω | H Prod.fst ω ≠ H Prod.snd ω} ≤ P.real (Prod.snd ⁻¹' F) :=
    measureReal_mono (fun ω hω => hDisagree ω hω)
  rw [hFailure] at hDisagreeMass
  exact (tvDist_map_le_two_mul P hX hY).trans (mul_le_mul_of_nonneg_left hDisagreeMass zero_le_two)

/-- The common reset probability gives the uniform total variation bound in `contract`. -/
theorem lawAt_coupling_bound (D : ℕ+) (L : TorusSize)
    (f : ℝ → ℝ) (hf : LogConcaveDensity f) :
    ∃ p : ℝ, p ∈ Set.Ioc (0 : ℝ) 1 ∧
      ∀ (μ ν : ProbabilityMeasure (CenteredProfile D L)) (t : ℕ),
        tvDist (lawAt f hf μ t).val (lawAt f hf ν t).val ≤
          2 * (1 - p) ^ (t / (2 * (diameterSteps D L).val)) :=
  lawAt_coupling_bound_of_deps exists_reset_event D L f hf

end VarianceBound.GrowthRoughness
