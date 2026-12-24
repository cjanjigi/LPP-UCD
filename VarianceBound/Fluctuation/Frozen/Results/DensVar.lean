module

public import VarianceBound.Fluctuation.Frozen.Results.HasDensityBound
public import VarianceBound.Fluctuation.Frozen.Results.DensityCapPos
public import VarianceBound.Fluctuation.Frozen.Results.BallMass
public import VarianceBound.Fluctuation.Frozen.Results.MomentInf
import VarianceBound.Proof.DensVar

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal Topology

namespace VarianceBound.Fluctuation

/-- The interval mass, real moment, and ordinary variance bounds of `lm:dens-var`,
with the L^q and L² premises. Mass one supplies the positivity of κ used in
the two lower bounds. -/
theorem dens_var {Ω : Type*} [_mΩ : MeasurableSpace Ω] (P : Measure Ω) [_hP : IsProbabilityMeasure P]
    (X : (_a : Ω) → ℝ) (κ : ℝ≥0) (hX : HasDensityBound P X κ) :
    let hκ : (0 : ℝ) < κ := NNReal.coe_pos.mpr (ENNReal.coe_pos.mp (density_cap_pos hX))
    let intervalCap (s : ℝ) := ENNReal.ofReal (2 * (κ : ℝ) * s)
    let momentLowerBound (q : ℝ) (_hq : 0 < q) (_hκ : (0 : ℝ) < κ) :=
      (2 * (κ : ℝ)) ^ (-q) / (q + 1)
    let varianceBound (_hκ : (0 : ℝ) < κ) := 1 / (12 * (κ : ℝ)^2)
    (∀ (a s : ℝ) (_hs : 0 < s), ballMass P X hX.1 a s ≤ intervalCap s) ∧
    (∀ (q : ℝ) (hq : 0 < q) (hXq : MemLp X (ENNReal.ofReal q) P),
      momentLowerBound q hq hκ ≤ momentInf P X hX.1 q hq hXq) ∧
    (∀ _hL2 : MemLp X 2 P, varianceBound hκ ≤ variance X P) :=
by exact VarianceBound.Fluctuation.dens_var_provider P X κ hX

end VarianceBound.Fluctuation
