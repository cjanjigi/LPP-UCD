module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis

@[expose] public section

open MeasureTheory ProbabilityTheory

namespace VarianceBound.Fluctuation

/-- A log-concave probability density f in `thm:lc`. We use the pointwise weighted
geometric mean definition of log-concavity, including densities that vanish. The endpoints
of the interpolation inequality are identities. -/
def LogConcaveDensity (f : (_x : ℝ) → ℝ) : Prop :=
  Measurable f ∧ (∀ x, 0 ≤ f x) ∧ Integrable f volume ∧ (∫ x, f x) = 1 ∧
    ∀ (x y θ : ℝ) (_hθ₀ : 0 < θ) (_hθ₁ : θ < 1),
      f x ^ θ * f y ^ (1 - θ) ≤ f (θ * x + (1 - θ) * y)

end VarianceBound.Fluctuation
