module

public import VarianceBound.GrowthRoughness.Frozen.Setting.SitesAdd
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Order.Interval.Finset.Nat

@[expose] public section

open scoped BigOperators

namespace VarianceBound.GrowthRoughness

/-- The signed displacement underlying the scored envelope in `lem:cond(b)`. -/
def signedOffset (D : ℕ+) (S : Substrate) (v : Fin (D : ℕ) → ℤ) : Sites D S :=
  match S with
  | .infinite => v
  | .torus L => fun i => (v i : ZMod L.val)

/-- The symmetric envelope B_m of scored sites in `lem:cond(b)`. -/
def scoredBall {D : ℕ+} {S : Substrate} (m : ℕ+) (x : Sites D S) : Set (Sites D S) :=
  {y | ∃ v : Fin (D : ℕ) → ℤ,
    (∑ i, (v i).natAbs) ≤ m.val - 1 ∧ y = x + signedOffset D S v}

/-- The cyclic distance test used for the first coordinate in `far`. -/
def cyclicNear {L : TorusSize} (r : ℕ) (x y : ZMod L.val) : Prop :=
  ∃ a : ℤ, a.natAbs ≤ r ∧ y = x + (a : ZMod L.val)

/-- First-coordinate separation at least twice the window length, as in `far`. -/
def far {D : ℕ+} {L : TorusSize} (m : ℕ+) (x y : Sites D (.torus L)) : Prop :=
  ¬ cyclicNear (L := L) (2 * m.val - 1) (x ⟨0, D.property⟩) (y ⟨0, D.property⟩)

/-- The positive block length q for directed reachability in `diam`. -/
def diameterSteps (D : ℕ+) (L : TorusSize) : ℕ+ :=
  ⟨D.val * (L.val - 1), Nat.mul_pos D.property (by have := L.property; omega)⟩

/-- The sum R_t of the last q layer oscillations in `lem:span`. -/
noncomputable def noiseRange {D : ℕ+} {L : TorusSize}
    (t : ℕ) (_ht : (diameterSteps D L).val ≤ t)
    (z : ℕ × Sites D (.torus L) → ℝ) : ℝ :=
  ∑ i ∈ Finset.Ico (t - (diameterSteps D L).val) t,
    ((⨆ x : Sites D (.torus L), z (i, x)) - (⨅ x : Sites D (.torus L), z (i, x)))

end VarianceBound.GrowthRoughness
