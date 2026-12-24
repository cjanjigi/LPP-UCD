module

public import VarianceBound.Common.Lattice

@[expose] public section

open MeasureTheory
open scoped ENNReal BigOperators

namespace VarianceBound.Fluctuation

noncomputable section

variable {d n k : ℕ} {b : Reward d n} {hn : 1 ≤ n}

/-- sec:comparison. The record coordinates are the
block sums followed by the scored sites retained individually. -/
abbrev Rec (π : Rep b hn) (Ds : Blocks n k) :=
  V (Fin k ⊕ {x : Site d n // ∀ j i, i ∈ (Ds.val j).levels → π.val.scoredSite i ≠ x})

/-- sec:comparison. Replace each block's weights by their
sum, retaining the weights at all other sites. -/
def record (π : Rep b hn) (Ds : Blocks n k) (w : W d n) : Rec π Ds
  | .inl j => ∑ i ∈ (Ds.val j).levels, w (π.val.scoredSite i)
  | .inr x => w x.val

/-- sec:comparison. The fiber density is integrated
against Lebesgue measure in the block coordinates other than each block's
first scored site. This chart uses the retained values and sums as written. -/
def recordDensity (p : PDF (W d n)) (π : Rep b hn) (Ds : Blocks n k)
    (y : Rec π Ds) : ℝ≥0∞ := by
  classical
  let free := {a : Fin k × Fin n //
    a.2 ∈ (Ds.val a.1).levels ∧ (Ds.val a.1).lo < a.2.val}
  let : Fintype free := Fintype.ofFinite _
  let assemble (u : V free) (x : Site d n) : ℝ :=
    if hx : ∃ j i, i ∈ (Ds.val j).levels ∧ π.val.scoredSite i = x then
      let j := Classical.choose hx
      let i := Classical.choose (Classical.choose_spec hx)
      let hi := (Classical.choose_spec (Classical.choose_spec hx)).1
      if h : (Ds.val j).lo < i.val then
        u ⟨(j, i), hi, h⟩
      else
        y (.inl j) - ∑ a : free, if a.val.1 = j then u a else 0
    else
      y (.inr ⟨x, fun j i hi he => hx ⟨j, i, hi, he⟩⟩)
  exact ∫⁻ u : V free, p (assemble u)

/-- lem:balance. The hypothesis on the two
active blocks is exactly disjointness and containment in the common parent. -/
structure BalanceAt (_p : PDF (W d n)) (_π : Rep b hn) (D E P : Block n) : Prop where
  /-- lem:balance. The active blocks are disjoint. -/
  disjoint : Disjoint D.levels E.levels
  /-- lem:balance. The left block lies in the parent. -/
  left_subset : D.levels ⊆ P.levels
  /-- lem:balance. The right block lies in the parent. -/
  right_subset : E.levels ⊆ P.levels

end

end VarianceBound.Fluctuation
