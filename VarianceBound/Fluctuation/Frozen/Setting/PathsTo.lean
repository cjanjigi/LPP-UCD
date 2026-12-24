module

public import VarianceBound.Fluctuation.Frozen.Setting.Vertex
public import VarianceBound.Fluctuation.Frozen.Setting.Level
public import VarianceBound.Fluctuation.Frozen.Setting.Path

@[expose] public section

open MeasureTheory ProbabilityTheory

namespace VarianceBound.Fluctuation

/-- The up-right path family from x to y in `G`, with length equal to the level
of the displacement y − x. -/
abbrev PathsTo {d : ℕ} (x y : Vertex d) (_hxy : x ≤ y) :=
  {π : Path x (level (y - x)) // π.vertex (Fin.last _) = y}

end VarianceBound.Fluctuation
