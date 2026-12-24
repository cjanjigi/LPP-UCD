module

public import Mathlib.MeasureTheory.Function.L1Space.Integrable

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal Topology

namespace VarianceBound.Fluctuation

/-- Every centered absolute qth power in `dens-var` is integrable under the stated moment premise. -/
theorem integrable_centered_power_provider {Ω : Type*} [_mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [_hP : IsProbabilityMeasure P] {X : (_a : Ω) → ℝ} {q : ℝ}
    (hq : 0 < q) (hX : MemLp X (ENNReal.ofReal q) P) (a : ℝ) :
    Integrable (fun x => |X x - a| ^ q) P := by
  -- Translation by a constant preserves L^q on a probability space.
  have hcentered := hX.sub (memLp_const a)
  -- The qth power of the absolute value is integrable.
  have hpower := hcentered.integrable_norm_rpow'
  simpa [Pi.sub_apply, Real.norm_eq_abs, ENNReal.toReal_ofReal hq.le] using hpower

end VarianceBound.Fluctuation
