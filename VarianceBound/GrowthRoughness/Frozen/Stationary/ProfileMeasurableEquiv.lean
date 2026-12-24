module

public import VarianceBound.GrowthRoughness.Frozen.Stationary.ProfileHomeomorph
import all VarianceBound.GrowthRoughness.Frozen.Stationary.ProfileHomeomorph
import VarianceBound.GrowthRoughness.Proofs.Stationary.CenterProfileRegularity

@[expose] public section

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology

namespace VarianceBound.GrowthRoughness

open VarianceBound.Fluctuation

/-- The quotient σ-algebra in `thm:stat` agrees with the Borel subspace σ-algebra on
the representatives vanishing at 0. -/
@[no_expose] def profileMeasurableEquiv (D : ℕ+) (L : TorusSize) :
    Quotient (profileSetoid D L) ≃ᵐ CenteredProfile D L where
  toEquiv := (profileHomeomorph D L).toEquiv
  measurable_toFun := measurable_from_quotient.2 measurable_centerProfile
  measurable_invFun := measurable_quotient_mk''.comp measurable_subtypeVal

end VarianceBound.GrowthRoughness
