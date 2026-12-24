module

public import VarianceBound.Fluctuation.Frozen.Setting.Vertex
public import Mathlib.Algebra.GroupWithZero.Nat
public import Mathlib.Algebra.Notation.Pi.Basic
public import Mathlib.Tactic.Attr.Core

@[expose] public section

namespace VarianceBound.Fluctuation

/-- An n-step up-right path π starting at x in `sec:setting`. Its terminal site is
the last vertex of the sequence. -/
structure Path {d : ℕ} (x : Vertex d) (n : ℕ) where
  vertex : (_j : Fin (n + 1)) → Vertex d
  start : vertex 0 = x
  step : ∀ j : Fin n, ∃ i : Fin d, vertex j.succ = vertex j.castSucc + Pi.single i 1

end VarianceBound.Fluctuation
