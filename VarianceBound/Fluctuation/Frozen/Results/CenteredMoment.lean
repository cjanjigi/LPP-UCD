module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal Topology

namespace VarianceBound.Fluctuation

/-- The real moment E|X − a|^q in `dens-var`, on integrable inputs. -/
noncomputable def centeredMoment {Ω : Type*} [_mΩ : MeasurableSpace Ω] (P : Measure Ω)
    [_hP : IsProbabilityMeasure P] (X : (_a : Ω) → ℝ) (_hX : Measurable X) (q a : ℝ) (_hq : 0 < q)
    (_h : Integrable (fun x => |X x - a| ^ q) P) : ℝ :=
  ∫ x, |X x - a| ^ q ∂P

end VarianceBound.Fluctuation
