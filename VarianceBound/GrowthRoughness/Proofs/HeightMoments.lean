module

public import VarianceBound.GrowthRoughness.Frozen.Stationary.DeterministicWidthSq
public import VarianceBound.GrowthRoughness.Frozen.Stationary.NoiseLaw
import VarianceBound.Fluctuation.Frozen.Results.FMeasurableMemLp
import VarianceBound.GrowthRoughness.Frozen.Stationary.NoiseLawIid
import VarianceBound.GrowthRoughness.Frozen.Setting.WidthAtMeasurable
import VarianceBound.GrowthRoughness.Proofs.HeightWindow
import VarianceBound.Proofs.Setting.PathGeometry
import all VarianceBound.GrowthRoughness.Frozen.Setting.Hm
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Tactic.Positivity.Finset

@[expose] public section

open VarianceBound.Fluctuation MeasureTheory ProbabilityTheory
open scoped BigOperators

namespace VarianceBound.GrowthRoughness

/-- The noise marginal has a second moment, filling the finiteness step in
`thm:growth#site-L2` using `VarianceBound.Fluctuation.F_measurable_memLp`. -/
theorem noiseMarginal_memLp (f : ℝ → ℝ) (hf : LogConcaveDensity f) :
    MemLp (id : ℝ → ℝ) 2 (noiseMarginal f hf).val := by
  classical
  -- Realize the orthant weights as coordinate evaluations of the independent product.
  let μ := (noiseMarginal f hf).val
  let : IsProbabilityMeasure μ :=
    inferInstanceAs (IsProbabilityMeasure (noiseMarginal f hf : Measure ℝ))
  let P := Measure.infinitePi (fun _ : Vertex 2 => μ)
  let : IsProbabilityMeasure P :=
    inferInstanceAs (IsProbabilityMeasure (Measure.infinitePi (fun _ : Vertex 2 => μ)))
  let ω (x : Vertex 2) (z : Vertex 2 → ℝ) := z x
  have hEval := measurePreserving_eval_infinitePi (fun _ : Vertex 2 => μ)
  have hω : IIDWeights P f hf ω :=
    ⟨iIndepFun_infinitePi (X := fun _ : Vertex 2 => id) (fun _ => measurable_id), hEval⟩
  -- All length-one paths earn zero terminal reward and score only the origin.
  let b : Reward 2 1 := fun _ => ((0 : ℝ) : WithBot ℝ)
  let y : LevelVertex 2 1 := ⟨Pi.single 0 1, by simp [level, Pi.single_apply]⟩
  have hb : ∃ z, b z ≠ ⊥ := ⟨y, WithBot.coe_ne_bot⟩
  obtain ⟨π, _⟩ := path_exists (x := (0 : Vertex 2)) (y := y.val)
    (fun i => Nat.zero_le (y.val i)) (by simpa [level] using y.property)
  let Admitted := {q : VarianceBound.Fluctuation.Path (0 : Vertex 2) 1 // b q.endpoint ≠ ⊥}
  let : Nonempty Admitted := ⟨⟨π, WithBot.coe_ne_bot⟩⟩
  have hF : F ω b hb = ω 0 := by
    funext z
    change (⨆ q : Admitted, pathWeight ω q.val z + (b q.val.endpoint).unbot q.property) = ω 0 z
    calc
      _ = ⨆ _ : Admitted, ω 0 z := by
        congr 1
        funext q
        have hstart : q.val.vertex (0 : Fin 1).castSucc = 0 := q.val.start
        simp only [pathWeight, Fin.sum_univ_one, hstart, b, WithBot.unbot_coe, add_zero]
      _ = ω 0 z := ciSup_const
  -- Transfer the passage moment to the marginal by the projection law.
  have h₂ := (F_measurable_memLp hω b hb).2
  rw [hF] at h₂
  change MemLp id 2 μ
  rw [← (hEval 0).map_eq]
  exact (memLp_map_measure_iff measurable_id.aestronglyMeasurable
    (hEval 0).measurable.aemeasurable).2 h₂

/-- Each height from a deterministic start is square integrable as used in
`thm:growth#height-L2`, by the passage representation `var` and the coordinate laws. -/
theorem deterministicHeight_memLp (D : ℕ+) (S : Substrate)
    (f : ℝ → ℝ) (hf : LogConcaveDensity f) (g : Sites D S → ℝ) (t : ℕ) (x : Sites D S) :
    MemLp (fun z => deterministicHeight g t z x) 2 (noiseLaw D S f hf).val := by
  let : IsProbabilityMeasure (noiseLaw D S f hf).val :=
    inferInstanceAs (IsProbabilityMeasure (noiseLaw D S f hf : Measure (ℕ × Sites D S → ℝ)))
  cases t with
  | zero =>
    -- The time-zero height is the constant initial value at x.
    exact memLp_const (g x)
  | succ t =>
    -- Each time-site evaluation inherits the marginal moment from the product law.
    let P := (noiseLaw D S f hf).val
    have hη (i : ℕ × Sites D S) :
        MemLp (fun z => z i) 2 P :=
      (noiseMarginal_memLp f hf).comp_measurePreserving ((noiseLaw_iid D S f hf).2 i)
    -- Apply the full positive-time window, with g as the terminal reward.
    let m : ℕ+ := ⟨t + 1, Nat.succ_pos t⟩
    have hstart : t + 1 - m.val = 0 := Nat.sub_self _
    have hvar : (fun z => deterministicHeight g (t + 1) z x) =
        Hm (fun i (z : ℕ × Sites D S → ℝ) => z i) m x g := by
      funext z
      simpa only [deterministicHeight, hstart, Nat.zero_add, height] using
        (height_eq_Hm (fun i (z : ℕ × Sites D S → ℝ) => z i) (fun _ => g)
          (t + 1) m le_rfl z x)
    let : Finite (Paths m x) := paths_finite
    let : Fintype (Paths m x) := Fintype.ofFinite _
    rw [hvar]
    unfold Hm
    dsimp only
    generalize_proofs
    have hnonempty : (Finset.univ : Finset (Paths m x)).Nonempty := by assumption
    -- Each path score is a finite sum plus a constant, and the maximum is finite.
    let score (p : Paths m x) (z : ℕ × Sites D S → ℝ) :=
      (∑ j : Fin m.val, z (m.val - 1 - j.val, p.val j.castSucc)) + g (p.val (Fin.last m.val))
    have hscore (p : Paths m x) : MemLp (score p) 2 P :=
      (memLp_finsetSum Finset.univ
        (fun j _ => hη (m.val - 1 - j.val, p.val j.castSucc))).add (memLp_const _)
    have hmax : MemLp (Finset.univ.sup' hnonempty score) 2 P :=
      Finset.sup'_induction (p := fun X => MemLp X 2 P) hnonempty score
        (fun _ h _ h' => h.sup h') (fun p _ => hscore p)
    refine (memLp_congr_ae (ae_of_all P fun z => ?_)).1 hmax
    exact Finset.sup'_apply hnonempty score z

private theorem widthSq_le_mean_of_squares {D : ℕ+} {L : TorusSize} [NeZero L.val]
    (h : Sites D (.torus L) → ℝ) :
    widthSq h ≤ (∑ x, h x ^ 2) / (L.val : ℝ) ^ D.val := by
  let N : ℝ := (L.val : ℝ) ^ D.val
  let a := meanHeight h
  have hN : 0 < N := by
    have hL : 0 < L.val := by have := L.property; omega
    dsimp [N]
    positivity
  have hcard : (Fintype.card (Sites D (.torus L)) : ℝ) = N := by
    change (Fintype.card (Fin D.val → ZMod L.val) : ℝ) = (L.val : ℝ) ^ D.val
    rw [Fintype.card_pi_const, ZMod.card, Nat.cast_pow]
  have hsum : (∑ x, h x) = a * N := (div_mul_cancel₀ _ hN.ne').symm
  -- Centering subtracts N times the squared mean from the sum of squares.
  have hcentered : (∑ x, (h x - a) ^ 2) = (∑ x, h x ^ 2) - N * a ^ 2 := by
    calc
      _ = ∑ x, (h x ^ 2 - (2 * a) * h x + a ^ 2) := by
        apply Finset.sum_congr rfl
        intro x _
        ring
      _ = _ := by
        rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hsum,
          Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard]
        ring
  change (∑ x, (h x - a) ^ 2) / N ≤ _
  rw [hcentered]
  exact div_le_div_of_nonneg_right
    (sub_le_self _ (mul_nonneg hN.le (sq_nonneg a))) hN.le

/-- Deterministic-start squared widths are integrable at every time, as required for `wt` and `thm:stat(b)`, using the mean-square bound from `width`. -/
theorem deterministicWidthSq_integrable (D : ℕ+) (L : TorusSize)
    (f : ℝ → ℝ) (hf : LogConcaveDensity f) (g : Sites D (.torus L) → ℝ) (t : ℕ) :
    Integrable (deterministicWidthSq g t) (noiseLaw D (.torus L) f hf).val := by
  let : NeZero L.val := ⟨by have := L.property; omega⟩
  let P := (noiseLaw D (.torus L) f hf).val
  -- The spatial average of the height squares is integrable.
  have havg : Integrable
      (fun z => (∑ x, deterministicHeight g t z x ^ 2) / (L.val : ℝ) ^ D.val) P :=
    (integrable_finsetSum Finset.univ
      (fun x _ => (deterministicHeight_memLp D (.torus L) f hf g t x).integrable_sq)).div_const _
  -- Squared width is measurable and lies between zero and that average.
  have hmeas : Measurable (deterministicWidthSq g t) :=
    (widthAt_measurable (D := D) (L := L) (fun i => measurable_pi_apply i)
      (h₀ := fun _ => g) measurable_const t).pow_const 2
  refine havg.mono_nonneg hmeas.aestronglyMeasurable (ae_of_all _ fun z => sq_nonneg _) ?_
  refine ae_of_all _ fun z => ?_
  have hnonneg : 0 ≤ widthSq (deterministicHeight g t z) := by
    unfold widthSq
    positivity
  change Real.sqrt (widthSq (deterministicHeight g t z)) ^ 2 ≤ _
  rw [Real.sq_sqrt hnonneg]
  exact widthSq_le_mean_of_squares (deterministicHeight g t z)

end VarianceBound.GrowthRoughness
