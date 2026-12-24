module

public import VarianceBound.Fluctuation.Frozen.Setting.Vertex
public import VarianceBound.Fluctuation.Frozen.Setting.Path
public import VarianceBound.Fluctuation.Frozen.Setting.LevelVertex
public import VarianceBound.Fluctuation.Frozen.Setting.PathLevelEq

@[expose] public section

open MeasureTheory ProbabilityTheory

namespace VarianceBound.Fluctuation

/-- The endpoint πₙ of an origin path, on the level-n carrier used in `F-reward`. -/
def Path.endpoint {d n : ℕ} (π : Path (0 : Vertex d) n) : LevelVertex d n :=
  let j := Fin.last n
  ⟨π.vertex j, π.level_eq j⟩

end VarianceBound.Fluctuation
