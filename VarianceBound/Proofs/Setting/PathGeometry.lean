module

public import VarianceBound.Fluctuation.Frozen.Setting.Level
public import VarianceBound.Fluctuation.Frozen.Setting.Path
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Order.SuccPred.Nat

@[expose] public section

namespace VarianceBound.Fluctuation

private theorem level_add {d : ℕ} (x y : Vertex d) :
    level (x + y) = level x + level y :=
  Finset.sum_add_distrib

private theorem level_basis {d : ℕ} (i : Fin d) : level (Pi.single i 1) = 1 := by
  simp [level, Pi.single_apply]

/-- The level identity in `sec:setting` follows because each step adds one to the starting level. -/
theorem level_vertex {d n : ℕ} {x : Vertex d} (π : Path x n) (j : Fin (n + 1)) :
    level (π.vertex j) = level x + j := by
  induction j using Fin.induction with
  | zero => simp [π.start]
  | succ j ih =>
    obtain ⟨i, hi⟩ := π.step j
    rw [hi, level_add, level_basis, ih]
    rfl

/-- Reachability for `G` and `F-reward` gives a path between ordered vertices at the prescribed length. -/
theorem path_exists {d n : ℕ} {x y : Vertex d} (hxy : x ≤ y)
    (hlevel : level y = level x + n) :
    ∃ π : Path x n, π.vertex (Fin.last n) = y := by
  induction n generalizing x with
  | zero =>
    -- Equal levels for comparable vertices force equality in all coordinates.
    have hyx : y = x := by
      funext i
      apply le_antisymm _ (hxy i)
      by_contra! hi
      have hlt := Finset.sum_lt_sum (fun j _ => hxy j) ⟨i, Finset.mem_univ i, hi⟩
      exact (ne_of_lt hlt) (by simpa [level] using hlevel.symm)
    exact ⟨⟨fun _ => x, rfl, Fin.elim0⟩, hyx.symm⟩
  | succ n ih =>
    -- Take a step in a coordinate with a positive remaining displacement.
    obtain ⟨i, hi⟩ : ∃ i, x i < y i := by
      by_contra! h
      have he : x = y := le_antisymm hxy h
      rw [← he] at hlevel
      omega
    let x' := x + Pi.single i 1
    have hx'y : x' ≤ y := by
      intro j
      by_cases hij : j = i
      · subst j
        simpa [x'] using hi
      · simpa [x', Pi.single_apply, hij] using hxy j
    have hl : level x' = level x + 1 := by rw [level_add, level_basis]
    obtain ⟨π, hπ⟩ := ih hx'y (by omega)
    -- Prepend the initial vertex to the shorter path.
    refine ⟨⟨Fin.cons x π.vertex, rfl, ?_⟩, ?_⟩
    · intro j
      refine Fin.cases ?_ (fun k => ?_) j
      · exact ⟨i, π.start⟩
      · obtain ⟨k', hk'⟩ := π.step k
        exact ⟨k', hk'⟩
    · exact hπ

end VarianceBound.Fluctuation
