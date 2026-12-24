module

public import VarianceBound.GrowthRoughness.Frozen.Stationary.ExpectedWidthSq
public import VarianceBound.GrowthRoughness.Frozen.Stationary.NoiseLaw
public import VarianceBound.GrowthRoughness.Frozen.Setting.SitesZero
public import VarianceBound.GrowthRoughness.Proofs.FlatWidthCovariance

@[expose] public section

namespace VarianceBound.GrowthRoughness

open VarianceBound.Fluctuation MeasureTheory ProbabilityTheory Filter
open scoped Topology

set_option linter.unusedVariables false in
/-- The large-torus expectation in `wt` converges to the one-site variance in
`thm:growth#limit`. This uses `deterministicHeight_memLp` and
`deterministicWidthSq_integrable` and
`flat_width_variance_error`. -/
theorem flat_width_tendsto_variance_of_deps
    (h_deterministicHeight_memLp : ∀ (D : ℕ+) (S : Substrate)
      (f : ℝ → ℝ) (hf : LogConcaveDensity f) (g : Sites D S → ℝ) (t : ℕ) (x : Sites D S),
      MemLp (fun z => deterministicHeight g t z x) 2 (noiseLaw D S f hf).val)
    (h_deterministicWidthSq_integrable : ∀ (D : ℕ+) (L : TorusSize)
      (f : ℝ → ℝ) (hf : LogConcaveDensity f) (g : Sites D (.torus L) → ℝ) (t : ℕ),
      Integrable (deterministicWidthSq g t) (noiseLaw D (.torus L) f hf).val)
    (h_flat_width_variance_error : ∀ (D : ℕ+) (L : TorusSize)
      (f : ℝ → ℝ) (hf : LogConcaveDensity f) (t : ℕ) (ht : 1 ≤ t) (hL : 2 * t ≤ L.val),
      let P := (noiseLaw D .infinite f hf).val
      let X := fun z => deterministicHeight (D := D) (S := .infinite) 0 t z 0
      ∃ (_h₂ : MemLp X 2 P)
        (hfin : Integrable (deterministicWidthSq (D := D) (L := L) 0 t)
          (noiseLaw D (.torus L) f hf).val),
        let e := variance X P - expectedWidthSq (L := L) f hf 0 t hfin
        0 ≤ e ∧ e ≤ (4 * (t : ℝ)) ^ D.val * variance X P / (L.val : ℝ) ^ D.val)
    (D : ℕ+) (f : ℝ → ℝ)
    (hf : LogConcaveDensity f) (t : ℕ) (ht : 1 ≤ t) :
    let P := (noiseLaw D .infinite f hf).val
    let X := fun z => deterministicHeight (D := D) (S := .infinite) 0 t z 0
    ∃ (_h₂ : MemLp X 2 P)
      (hfin : ∀ L : TorusSize, Integrable (deterministicWidthSq (D := D) (L := L) 0 t)
        (noiseLaw D (.torus L) f hf).val),
      Tendsto (fun L : TorusSize => expectedWidthSq (L := L) f hf 0 t (hfin L))
        atTop (𝓝 (variance X P)) := by
  intro P X
  -- Supply the infinite-site second moment and integrability on every torus.
  have h₂ : MemLp X 2 P := h_deterministicHeight_memLp D .infinite f hf 0 t 0
  have hfin (L : TorusSize) :
      Integrable (deterministicWidthSq (D := D) (L := L) 0 t)
        (noiseLaw D (.torus L) f hf).val :=
    h_deterministicWidthSq_integrable D L f hf 0 t
  refine ⟨h₂, hfin, ?_⟩
  let σSq := variance X P
  let e (L : TorusSize) := σSq - expectedWidthSq (L := L) f hf 0 t (hfin L)
  -- Torus side lengths tend to infinity, so the covariance estimate applies eventually.
  have hLTop : Tendsto (fun L : TorusSize => L.val) atTop atTop :=
    le_of_eq (map_val_Ici_atTop (2 : ℕ))
  have hBounds : ∀ᶠ L : TorusSize in atTop,
      0 ≤ e L ∧ e L ≤ (4 * (t : ℝ)) ^ D.val * σSq / (L.val : ℝ) ^ D.val := by
    filter_upwards [hLTop.eventually_ge_atTop (2 * t)] with L hL
    obtain ⟨_, _, hCov⟩ := h_flat_width_variance_error D L f hf t ht hL
    -- The integrability witnesses give the same expectation by proof irrelevance.
    exact hCov
  -- For fixed time, the power of the side length sends the upper bound to zero.
  have hRealTop : Tendsto (fun L : TorusSize => (L.val : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hLTop
  have hPowerTop : Tendsto (fun L : TorusSize => (L.val : ℝ) ^ D.val) atTop atTop :=
    (tendsto_pow_atTop D.pos.ne').comp hRealTop
  have hBoundZero : Tendsto
      (fun L : TorusSize => (4 * (t : ℝ)) ^ D.val * σSq / (L.val : ℝ) ^ D.val)
      atTop (𝓝 0) :=
    hPowerTop.const_div_atTop _
  -- Squeeze the error to zero and recover the limit of the expectations.
  have hErrorZero : Tendsto e atTop (𝓝 0) :=
    squeeze_zero' (hBounds.mono fun _ h => h.1) (hBounds.mono fun _ h => h.2) hBoundZero
  simpa only [e, sub_zero, sub_sub_cancel] using hErrorZero.const_sub σSq

/-- The large-torus expectation limit in `wt` equals the one-site variance in `thm:growth#limit`. -/
theorem flat_width_tendsto_variance (D : ℕ+) (f : ℝ → ℝ)
    (hf : LogConcaveDensity f) (t : ℕ) (ht : 1 ≤ t) :
    let P := (noiseLaw D .infinite f hf).val
    let X := fun z => deterministicHeight (D := D) (S := .infinite) 0 t z 0
    ∃ (_h₂ : MemLp X 2 P)
      (hfin : ∀ L : TorusSize, Integrable (deterministicWidthSq (D := D) (L := L) 0 t)
        (noiseLaw D (.torus L) f hf).val),
      Tendsto (fun L : TorusSize => expectedWidthSq (L := L) f hf 0 t (hfin L))
        atTop (𝓝 (variance X P)) := by
  exact flat_width_tendsto_variance_of_deps deterministicHeight_memLp
    deterministicWidthSq_integrable flat_width_variance_error D f hf t ht

end VarianceBound.GrowthRoughness
