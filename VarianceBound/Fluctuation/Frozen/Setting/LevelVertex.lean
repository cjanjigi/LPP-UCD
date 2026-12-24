module

public import VarianceBound.Fluctuation.Frozen.Setting.Vertex
public import VarianceBound.Fluctuation.Frozen.Setting.Level

@[expose] public section

open MeasureTheory ProbabilityTheory

namespace VarianceBound.Fluctuation

/-- The level-n vertices in `F-reward`. -/
abbrev LevelVertex (d n : ℕ) := {x : Vertex d // level x = n}

end VarianceBound.Fluctuation
