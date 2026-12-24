module

public import VarianceBound.Comparison.BlockRecord
public import VarianceBound.Fluctuation.Model.StrictCells

@[expose] public section

open scoped ENNReal

namespace VarianceBound.Fluctuation

noncomputable section

variable {d n : ℕ} {b : Reward d n} {hn : 1 ≤ n}

/-- The single-block translation rate of the conditional law in `sec:condition`
and `eq:unweighted`. -/
def A_D {f : ℝ → ℝ} (hf : OpenDensity f)
    (c : Cell f b hn) (D : Block n) : ℝ :=
  blockA (cellPDF hf c) (cell_pdf_lc hf c) c.val D

/-- The smoothed single-block translation quantity of the conditional law in
`sec:condition`, used in `eq:regular`. -/
def B_D {f : ℝ → ℝ} (hf : OpenDensity f)
    (c : Cell f b hn) (D : Block n) : ℝ≥0∞ :=
  blockB (cellPDF hf c) c.val D

/-- The balanced translation rate of the joint block record of the conditional
law in `sec:condition` and `eq:balflux`. -/
def A_bal {f : ℝ → ℝ} (hf : OpenDensity f) (c : Cell f b hn)
    (D E : Block n) (h : Disjoint D.levels E.levels) : ℝ :=
  pairA (cellPDF hf c) (cell_pdf_lc hf c) c.val D E h

/-- The one-block rate on a strict cell is positive by `lem:translations`,
applied to the log-concave record of `sec:condition`. -/
theorem A_D_pos {f : ℝ → ℝ} (hf : OpenDensity f) (c : Cell f b hn) (D : Block n) :
    0 < A_D hf c D := by
  -- The strict-cell density and its one-block marginal are log-concave.
  have hCell := cell_pdf_lc hf c
  have hRecord := (record_pdf (cellPDF hf c) hCell c.val (oneBlock D)).2.1
  -- Apply translation-rate positivity in the single-block direction.
  exact (A_spec (recordPDF (cellPDF hf c) c.val (oneBlock D)) hRecord (blockDir c.val D)).1

end
end VarianceBound.Fluctuation
