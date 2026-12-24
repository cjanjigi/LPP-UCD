module

public import VarianceBound.GrowthRoughness.Frozen.Stationary.CenterProfile
public import VarianceBound.GrowthRoughness.Frozen.Stationary.DeterministicHeight
public import VarianceBound.GrowthRoughness.Proofs.GeometryDefs
public import VarianceBound.GrowthRoughness.Frozen.Stationary.NoiseLaw
import Mathlib.MeasureTheory.Measure.RegularityCompacts
import Mathlib.Topology.UniformSpace.Uniformizable
import VarianceBound.GrowthRoughness.Frozen.Stationary.NoiseLawIid
import VarianceBound.GrowthRoughness.Proofs.ResetPath
import VarianceBound.Proofs.Results.DensityGeometry

@[expose] public section

namespace VarianceBound.GrowthRoughness

open VarianceBound.Fluctuation MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal

private theorem reset_intervals {f : ℝ → ℝ} (hf : LogConcaveDensity f) (q : ℕ) :
    ∃ a b ε : ℝ, 0 < ε ∧ (2 * q : ℝ) * ε < b - (a + ε) ∧
      (∀ x ∈ Set.Icc a (a + ε), 0 < f x) ∧ (∀ x ∈ Set.Icc b (b + ε), 0 < f x) := by
  -- Log-concavity gives positive density between the two positive-density points.
  obtain ⟨u, v, huv, hu, hv⟩ := logConcave_positive_pair hf
  have hsegment : ∀ x ∈ Set.Ioo u v, 0 < f x := by
    intro x hx
    let t := (x - u) / (v - u)
    have ht₀ : 0 < t := div_pos (sub_pos.mpr hx.1) (sub_pos.mpr huv)
    have ht₁ : t < 1 := (div_lt_one (sub_pos.mpr huv)).mpr (by linarith [hx.2])
    have hx' : t * v + (1 - t) * u = x := by
      dsimp [t]
      field_simp
      ring
    have hlog := hf.2.2.2.2 v u t ht₀ ht₁
    rw [hx'] at hlog
    exact (mul_pos (Real.rpow_pos_of_pos hv _) (Real.rpow_pos_of_pos hu _)).trans_le hlog
  -- Fix two interior points and take a common length small enough for the gap.
  let a := u + (v - u) / 4
  let b := u + (v - u) / 2
  let ε := (b - a) / (2 * (q : ℝ) + 2)
  have hab : a < b := by dsimp [a, b]; linarith
  have hden : 0 < 2 * (q : ℝ) + 2 := by positivity
  have hε : 0 < ε := div_pos (sub_pos.mpr hab) hden
  have hlength : ε * (2 * (q : ℝ) + 2) = b - a :=
    div_mul_cancel₀ _ hden.ne'
  have hone : 1 ≤ 2 * (q : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) q]
  have hsmall : ε ≤ b - a := by
    calc
      ε = ε * 1 := (mul_one _).symm
      _ ≤ ε * (2 * (q : ℝ) + 2) := mul_le_mul_of_nonneg_left hone hε.le
      _ = b - a := hlength
  have hgap : (2 * q : ℝ) * ε < b - (a + ε) := by nlinarith only [hlength, hε]
  have hau : u < a := by dsimp [a]; linarith
  have hbv : b + (b - a) < v := by dsimp [a, b]; linarith
  refine ⟨a, b, ε, hε, hgap, ?_, ?_⟩
  · intro x hx
    exact hsegment x ⟨hau.trans_le hx.1, by linarith [hx.2]⟩
  · intro x hx
    exact hsegment x ⟨(hau.trans hab).trans_le hx.1, by linarith [hx.2]⟩

private theorem noiseMarginal_Icc_pos {f : ℝ → ℝ} (hf : LogConcaveDensity f)
    {c d : ℝ} (hcd : c < d) (hpos : ∀ x ∈ Set.Icc c d, 0 < f x) :
    0 < (noiseMarginal f hf).val (Set.Icc c d) := by
  -- The interval has positive Lebesgue measure and lies in the density support.
  change 0 < (volume.withDensity (fun x => ENNReal.ofReal (f x))) (Set.Icc c d)
  rw [withDensity_apply _ measurableSet_Icc, setLIntegral_pos_iff hf.1.ennreal_ofReal]
  have hsub : Set.Icc c d ⊆ Function.support (ENNReal.ofReal ∘ f) ∩ Set.Icc c d :=
    fun x hx => ⟨(ENNReal.ofReal_pos.mpr (hpos x hx)).ne', hx⟩
  have hvolume : 0 < volume (Set.Icc c d) := by
    rw [Real.volume_Icc]
    exact ENNReal.ofReal_pos.mpr (sub_pos.mpr hcd)
  exact hvolume.trans_le (measure_mono hsub)

-- Preserve the premise names in the `lem:reset#path` interface.
set_option linter.unusedVariables false in
/-- The finite block event in `lem:reset` has positive probability and resets all initial profiles
using `centerProfile_eq_on_reset_block`. -/
theorem exists_reset_event_of_deps
    (h_centerProfile_eq_on_reset_block : ∀ (D : ℕ+) (L : TorusSize)
      (z : ℕ × Sites D (.torus L) → ℝ) (a b ε : ℝ) (hε : 0 < ε)
      (hgap : (2 * (diameterSteps D L).val : ℝ) * ε < b - (a + ε))
      (hhigh : z ((diameterSteps D L).val - 1, 0) ∈ Set.Icc b (b + ε))
      (hlow : ∀ i : ℕ × Sites D (.torus L), i.1 < 2 * (diameterSteps D L).val →
        i ≠ ((diameterSteps D L).val - 1, 0) → z i ∈ Set.Icc a (a + ε))
      (g g' : Sites D (.torus L) → ℝ),
      centerProfile (deterministicHeight g (2 * (diameterSteps D L).val) z) =
        centerProfile (deterministicHeight g' (2 * (diameterSteps D L).val) z))
    (D : ℕ+) (L : TorusSize)
    (f : ℝ → ℝ) (hf : LogConcaveDensity f) :
    let q := (diameterSteps D L).val
    let restrictBlock := fun (z : ℕ × Sites D (.torus L) → ℝ)
      (i : Fin (2 * q) × Sites D (.torus L)) => z (i.1.val, i.2)
    ∃ E : Set (Fin (2 * q) × Sites D (.torus L) → ℝ),
      MeasurableSet E ∧ 0 < (noiseLaw D (.torus L) f hf).val (restrictBlock ⁻¹' E) ∧
      ∀ z, restrictBlock z ∈ E → ∀ g g' : Sites D (.torus L) → ℝ,
        centerProfile (deterministicHeight g (2 * q) z) =
          centerProfile (deterministicHeight g' (2 * q) z) := by
  classical
  intro q restrictBlock
  let : NeZero L.val := ⟨by have := L.property; omega⟩
  obtain ⟨a, b, ε, hε, hgap, hlowDensity, hhighDensity⟩ := reset_intervals hf q
  -- The marked coordinate at time q - 1 takes the higher interval.
  let I := Fin (2 * q) × Sites D (.torus L)
  have hq : 0 < q := (diameterSteps D L).property
  let marker : I := (⟨q - 1, by omega⟩, 0)
  let intervals (i : I) := if i = marker then Set.Icc b (b + ε) else Set.Icc a (a + ε)
  let E : Set (I → ℝ) := Set.univ.pi intervals
  have hE : MeasurableSet E := .univ_pi fun i => by
    dsimp only [intervals]
    split <;> exact measurableSet_Icc
  let P := (noiseLaw D (.torus L) f hf).val
  let μ := (noiseMarginal f hf).val
  let : IsProbabilityMeasure μ := inferInstanceAs
    (IsProbabilityMeasure (noiseMarginal f hf : Measure ℝ))
  -- Restrict independence and the common marginal to the distinct block coordinates.
  let blockIndex (i : I) : ℕ × Sites D (.torus L) := (i.1.val, i.2)
  have hindex : Function.Injective blockIndex := by
    intro i j hij
    exact Prod.ext (Fin.ext (congrArg Prod.fst hij))
      (congrArg (fun k : ℕ × Sites D (.torus L) => k.2) hij)
  have hiid := noiseLaw_iid D (.torus L) f hf
  have hm (i : I) : Measurable (fun (z : ℕ × Sites D (.torus L) → ℝ) => z (blockIndex i)) :=
    (hiid.2 (blockIndex i)).measurable
  have hmap : P.map restrictBlock = Measure.pi (fun _ : I => μ) := by
    calc
      P.map restrictBlock = Measure.pi (fun i : I => P.map fun z => z (blockIndex i)) :=
        (hiid.1.precomp hindex).map_fun_eq_pi_map (fun i => (hm i).aemeasurable)
      _ = Measure.pi (fun _ : I => μ) :=
        congrArg Measure.pi (funext fun i => (hiid.2 (blockIndex i)).map_eq)
  -- The product of the positive one-coordinate probabilities is positive.
  have hmass : 0 < P (restrictBlock ⁻¹' E) := by
    rw [← Measure.map_apply (Measurable.of_eval hm) hE, hmap, show E = Set.univ.pi intervals from rfl,
      Measure.pi_pi]
    refine CanonicallyOrderedAdd.prod_pos.mpr fun i _ => ?_
    by_cases hi : i = marker
    · simpa only [intervals, ite_eq_left hi] using
        noiseMarginal_Icc_pos hf (lt_add_of_pos_right b hε) hhighDensity
    · simpa only [intervals, ite_eq_right hi] using
        noiseMarginal_Icc_pos hf (lt_add_of_pos_right a hε) hlowDensity
  -- Pass the same event's coordinate bounds to the path result for arbitrary starts.
  refine ⟨E, hE, hmass, ?_⟩
  intro z hz g g'
  have hzIntervals (i : I) : restrictBlock z i ∈ intervals i := hz i (Set.mem_univ i)
  have hhigh : z (q - 1, 0) ∈ Set.Icc b (b + ε) := by
    simpa only [intervals, ite_eq_left rfl] using hzIntervals marker
  have hlow (i : ℕ × Sites D (.torus L)) (hi : i.1 < 2 * q) (hne : i ≠ (q - 1, 0)) :
      z i ∈ Set.Icc a (a + ε) := by
    let j : I := (⟨i.1, hi⟩, i.2)
    have hj : j ≠ marker := fun heq => hne (congrArg blockIndex heq)
    simpa only [intervals, ite_eq_right hj] using hzIntervals j
  exact h_centerProfile_eq_on_reset_block D L z a b ε hε hgap hhigh hlow g g'

/-- The reset event in `lem:reset` is measurable on the finite block and has positive probability. -/
theorem exists_reset_event (D : ℕ+) (L : TorusSize)
    (f : ℝ → ℝ) (hf : LogConcaveDensity f) :
    let q := (diameterSteps D L).val
    let restrictBlock := fun (z : ℕ × Sites D (.torus L) → ℝ)
      (i : Fin (2 * q) × Sites D (.torus L)) => z (i.1.val, i.2)
    ∃ E : Set (Fin (2 * q) × Sites D (.torus L) → ℝ),
      MeasurableSet E ∧ 0 < (noiseLaw D (.torus L) f hf).val (restrictBlock ⁻¹' E) ∧
      ∀ z, restrictBlock z ∈ E → ∀ g g' : Sites D (.torus L) → ℝ,
        centerProfile (deterministicHeight g (2 * q) z) =
          centerProfile (deterministicHeight g' (2 * q) z) :=
  exists_reset_event_of_deps centerProfile_eq_on_reset_block D L f hf
