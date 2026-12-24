module

public import VarianceBound.Fluctuation.Frozen.Setting.Vertex
public import VarianceBound.Fluctuation.Frozen.Setting.PathsTo
public import VarianceBound.Fluctuation.Frozen.Setting.PathWeight
public import VarianceBound.Fluctuation.Frozen.Setting.G
public import VarianceBound.Proofs.Setting.PathFinite
import all VarianceBound.Proofs.Setting.PathGeometry

@[expose] public section

open MeasureTheory ProbabilityTheory

namespace VarianceBound.Fluctuation

private theorem level_displacement {d : ℕ} {x y : Vertex d} (hxy : x ≤ y) :
    level y = level x + level (y - x) := by
  rw [← level_add]
  congr 1
  funext i
  exact (Nat.add_sub_of_le (hxy i)).symm

/-- The maximum defining G(x,y) in `G` is attained and dominates every path score. -/
theorem G_isGreatest_provider {Ω : Type*} {d : ℕ} (ω : (_x : Vertex d) → (_a : Ω) → ℝ)
    (x y : Vertex d) (hxy : x ≤ y) (a : Ω) :
    IsGreatest (Set.range fun π : PathsTo x y hxy => pathWeight ω π.val a) (G ω x y hxy a) := by
  -- Reachability makes the finite score range nonempty.
  obtain ⟨π, hπ⟩ := path_exists hxy (level_displacement hxy)
  let : Nonempty (PathsTo x y hxy) := ⟨⟨π, hπ⟩⟩
  let : Finite (Path x (level (y - x))) := Path.finite_provider
  exact (Set.range_nonempty _).isGreatest_csSup (Set.finite_range _)

end VarianceBound.Fluctuation
