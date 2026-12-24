module

public import VarianceBound.GrowthRoughness.Frozen.Setting.TorusSize
public import VarianceBound.GrowthRoughness.Frozen.Setting.Sites

@[expose] public section

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology

namespace VarianceBound.GrowthRoughness

open VarianceBound.Fluctuation

/-- The relation defining ℝ^Λ_L / ℝ1 in `thm:stat`: two profiles differ by a constant. -/
def profileSetoid (D : ℕ+) (L : TorusSize) : Setoid (Sites D (.torus L) → ℝ) where
  r h g := ∃ b : ℝ, ∀ x, h x = g x + b
  iseqv := ⟨fun h => ⟨0, fun x => (add_zero (h x)).symm⟩,
    fun ⟨b, hb⟩ => ⟨-b, fun x => by linarith [hb x]⟩,
    fun ⟨b, hb⟩ ⟨a, ha⟩ => ⟨a + b, fun x => by linarith [hb x, ha x]⟩⟩

end VarianceBound.GrowthRoughness
