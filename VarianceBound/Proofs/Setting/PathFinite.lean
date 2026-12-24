module

public import VarianceBound.Fluctuation.Frozen.Setting.Vertex
public import VarianceBound.Fluctuation.Frozen.Setting.Path

@[expose] public section

open MeasureTheory ProbabilityTheory

namespace VarianceBound.Fluctuation

private noncomputable def stepCode {d n : ℕ} {x : Vertex d} (π : Path x n) :
    Fin n → Fin d := fun j => Classical.choose (π.step j)

private theorem stepCode_injective {d n : ℕ} {x : Vertex d} :
    Function.Injective (stepCode : Path x n → Fin n → Fin d) := by
  intro π ρ h
  -- Starting from the same vertex, equal step codes give equal vertices at every time.
  have vertices (j : Fin (n + 1)) : π.vertex j = ρ.vertex j := by
    induction j using Fin.induction with
    | zero => rw [π.start, ρ.start]
    | succ j ih =>
      have hs := congrFun h j
      calc
        π.vertex j.succ = π.vertex j.castSucc + Pi.single (stepCode π j) 1 :=
          Classical.choose_spec (π.step j)
        _ = ρ.vertex j.castSucc + Pi.single (stepCode ρ j) 1 := by rw [ih, hs]
        _ = ρ.vertex j.succ := (Classical.choose_spec (ρ.step j)).symm
  cases π
  cases ρ
  congr
  exact funext vertices

/-- The fixed-length path family of `G` and `F-reward` is finite, since each path
is determined by its sequence of coordinate steps. -/
theorem Path.finite_provider {d n : ℕ} {x : Vertex d} : Finite (Path x n) :=
  Finite.of_injective stepCode stepCode_injective

end VarianceBound.Fluctuation
