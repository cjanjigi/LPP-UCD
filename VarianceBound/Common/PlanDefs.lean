module

public import VarianceBound.Common.Local
public import VarianceBound.Comparison.BlockRecord
public import VarianceBound.Fluctuation.Model.StrictCells

@[expose] public section

open MeasureTheory Measure Set Filter
open scoped BigOperators Classical ENNReal NNReal Topology

namespace VarianceBound.Fluctuation

noncomputable section

local notation "LC" => LogConcave₀

variable {d n : ℕ} {b : Reward d n} {hn : 1 ≤ n} {π : Rep b hn}

section BalanceDefinitions

attribute [local instance 1] Fintype.ofFinite

variable {p : PDF (W d n)} {D E P : Block n}

/-- The parent record in the coordinates of `lem:balance`. -/
abbrev CoarseRec (π : Rep b hn) (P : Block n) := Rec π (oneBlock P)

/-- The residual coordinates for `lem:balance`, retaining the first sum
and the individually recorded sites inside the parent. -/
abbrev BalanceResidual (π : Rep b hn) (D E P : Block n)
    (h : Disjoint D.levels E.levels) :=
  ℝ × V {x : Kept π (twoBlocks D E h) //
    ∃ i ∈ P.levels, π.val.scoredSite i = x.val}

/-- The coordinate chart and pointwise marginal identity used in
`lem:balance` and `eq:Delta-int`. -/
structure BalanceChart (p : PDF (W d n)) (π : Rep b hn) (D E P : Block n)
    (h : BalanceAt p π D E P) where
  equiv : Rec π (twoBlocks D E h.disjoint) ≃L[ℝ]
    CoarseRec π P × BalanceResidual π D E P h.disjoint
  coarse : ∀ w, (equiv (record π (twoBlocks D E h.disjoint) w)).1 =
    record π (oneBlock P) w
  residual : ∀ x, (equiv x).2 = (x (.inl 0), fun i => x (.inr i.val))
  volume_preserving : MeasurePreserving equiv
  marginal_eq : ∀ y, (∫⁻ z, recordDensity p π (twoBlocks D E h.disjoint)
      (equiv.symm (y, z))) = recordDensity p π (oneBlock P) y

/-- The parent density used for the balance comparison in `lem:balance`. -/
noncomputable abbrev coarsePDF (p : PDF (W d n)) (π : Rep b hn) (P : Block n) :=
  recordPDF p π (oneBlock P)

/-- The real parent marginal in `eq:min-weight`, with the finiteness guard from C4. -/
noncomputable def g (_hl : LC p) (_h : BalanceAt p π D E P)
    (y : CoarseRec π P) : ℝ :=
  (coarsePDF p π P y).toReal

/-- The positive parent fibers used in `lem:balance`. -/
abbrev PositiveMarginal (p : PDF (W d n)) (π : Rep b hn) (P : Block n) :=
  {y : CoarseRec π P // 0 < coarsePDF p π P y}

/-- The parent law on the positive marginal domain of `lem:balance`. -/
noncomputable def coarseLaw (_h : BalanceAt p π D E P) :
    Measure (PositiveMarginal p π P) :=
  (coarsePDF p π P).law.comap Subtype.val

/-- The parent translation of its sum coordinate in `lem:balance`. -/
def shiftY (_h : BalanceAt p π D E P) (t : ℝ) (y : CoarseRec π P) :
    CoarseRec π P :=
  y + t • sumVec π (oneBlock P) 0

/-- The fibers where both marginal values used in `eq:min-weight` are positive. -/
def positivePair (h : BalanceAt p π D E P) (t : ℝ) : Set (CoarseRec π P) :=
  {y | 0 < coarsePDF p π P y ∧ 0 < coarsePDF p π P (shiftY h t y)}

/-- The balanced translation distance of the pair density in `lem:balance`. -/
noncomputable def U_bal_pdf (p : PDF (W d n)) (π : Rep b hn)
    (D E : Block n) (h : Disjoint D.levels E.levels) (t : ℝ) : ℝ :=
  U (recordPDF p π (twoBlocks D E h)) (balDir π D E h) t

end BalanceDefinitions

/-- The balanced translation distance on a positive strict cell in `eq:small-jac`. -/
noncomputable def U_bal {f : ℝ → ℝ} (hf : OpenDensity f) (c : Cell f b hn)
    (D E : Block n) (h : Disjoint D.levels E.levels) (t : ℝ) : ℝ :=
  U_bal_pdf (cellPDF hf c) c.val D E h t

section BalanceLoss

variable {p : PDF (W d n)} {D E P : Block n}

/-- The Hellinger loss under projection for one shift in `eq:Delta-int`. -/
noncomputable def balanceLoss (h : BalanceAt p π D E P) (j : Fin 2) (t : ℝ) : ℝ :=
  let pq := recordPDF p π (twoBlocks D E h.disjoint)
  let pg := coarsePDF p π P
  H2 pq (translate pq (t • sumVec π (twoBlocks D E h.disjoint) j)) -
    H2 pg (translate pg (t • sumVec π (oneBlock P) 0))

/-- The combined Hellinger loss in `eq:Delta-int` and `eq:min-weight`. -/
noncomputable def Δ (h : BalanceAt p π D E P) (t : ℝ) : ℝ :=
  balanceLoss h 0 t + balanceLoss h 1 t

end BalanceLoss

/-- The balance implication in `lem:balance` at a fixed balance constant. -/
def Balance (cH : Set.Ioo (0 : ℝ) 1) : Prop :=
  ∀ {d n} {b : Reward d n} {hn : 1 ≤ n}
    (p : PDF (W d n)) (hl : LC p) (π : Rep b hn) (D E P : Block n)
    (h : BalanceAt p π D E P) (ξ : ℝ), 0 < ξ → ξ ≤ 1 →
    blockB p π D ≤ ENNReal.ofReal (1 + cH.val * ξ^2) * blockB p π P →
    blockB p π E ≤ ENNReal.ofReal (1 + cH.val * ξ^2) * blockB p π P →
    pairA p hl π D E h.disjoint ≤ ξ * blockA p hl π P

/-- The blocks meeting the common logarithmic cutoff in `eq:Apriori`. -/
def eligibleBlocks (C₀ : ℝ) (n : ℕ) : Finset (Block n) :=
  Finset.univ.filter (fun D => C₀ * Real.log (n : ℝ) ≤ D.length)

/-- The two-block record for the density in `eq:ratio`. -/
abbrev PairRecord (π : Rep b hn) (D E : Block n) (h : Disjoint D.levels E.levels) :=
  Rec π (twoBlocks D E h)

/-- Record the two active sums and retain the other weights as in `eq:ratio`. -/
noncomputable abbrev pairRecord (π : Rep b hn) (D E : Block n)
    (h : Disjoint D.levels E.levels) :=
  record π (twoBlocks D E h)

/-- The remaining sum and exterior coordinates when the first sum
is varied in `eq:ratio`. -/
abbrev ResidualRecord (π : Rep b hn) (D E : Block n) (h : Disjoint D.levels E.levels) :=
  ℝ × V (Kept π (twoBlocks D E h))

/-- Restore the first sum coordinate in the record of `eq:ratio`. -/
def insertPair {D E : Block n} {h : Disjoint D.levels E.levels}
    (s : ℝ) (y : ResidualRecord π D E h) : PairRecord π D E h
  | .inl j => if j = 0 then s else y.1
  | .inr x => y.2 x

section ResidualExterior

variable {f : ℝ → ℝ}

/-- The joint record density of the positive strict cell used in `eq:ratio`. -/
noncomputable def pDE (hf : OpenDensity f) (c : Cell f b hn)
    (D E : LocalBlock c.val) (h : Disjoint D.toBlock.levels E.toBlock.levels)
    (s : ℝ) (y : ResidualRecord c.val D.toBlock E.toBlock h) : ℝ :=
  (recordPDF (cellPDF hf c) c.val (twoBlocks D.toBlock E.toBlock h)
    (insertPair s y)).toReal

/-- Read the first block exterior for `eq:ratio`, filling the
second block coordinates ignored by its local kernel. -/
noncomputable def residualExterior (D E : LocalBlock π)
    {h : Disjoint D.toBlock.levels E.toBlock.levels}
    (y : V (Kept π (twoBlocks D.toBlock E.toBlock h))) : Ext D :=
  fun x =>
    if hx : ∀ j i, i ∈ ((twoBlocks D.toBlock E.toBlock h).val j).levels →
        π.val.scoredSite i ≠ x.val
    then y ⟨x.val, hx⟩
    else 0

/-- The first block exterior recovered from the residual record in `eq:ratio`. -/
noncomputable def extD (D E : LocalBlock π)
    {h : Disjoint D.toBlock.levels E.toBlock.levels}
    (y : ResidualRecord π D.toBlock E.toBlock h) : Ext D :=
  residualExterior D E y.2

/-- The second block exterior used for the pressure in `eq:positive`,
with a zero fill on the first block coordinates ignored by its kernel. -/
noncomputable def extE (D E : LocalBlock π)
    {h : Disjoint D.toBlock.levels E.toBlock.levels}
    (y : ResidualRecord π D.toBlock E.toBlock h) : Ext E :=
  fun x =>
    if hx : ∀ j i, i ∈ ((twoBlocks D.toBlock E.toBlock h).val j).levels →
        π.val.scoredSite i ≠ x.val
    then y.2 ⟨x.val, hx⟩
    else 0

end ResidualExterior

end

end VarianceBound.Fluctuation
