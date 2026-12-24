module

import VarianceBound.Proofs.Results.IntegrableCenteredPower
public import Mathlib.MeasureTheory.Function.L1Space.Integrable

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal Topology

namespace VarianceBound.Fluctuation

/-- Every centered absolute qth power in `dens-var` is integrable under the stated moment premise. -/
theorem integrable_centered_power {Ω : Type*} [_mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [_hP : IsProbabilityMeasure P] {X : (_a : Ω) → ℝ} {q : ℝ}
    (hq : 0 < q) (hX : MemLp X (ENNReal.ofReal q) P) (a : ℝ) :
    Integrable (fun x => |X x - a| ^ q) P :=
by exact VarianceBound.Fluctuation.integrable_centered_power_provider hq hX a

end VarianceBound.Fluctuation
