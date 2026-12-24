module

public import VarianceBound.Common.Lattice

@[expose] public section

open MeasureTheory Measure Set
open scoped ENNReal BigOperators

namespace VarianceBound.Fluctuation

noncomputable section

variable {d n : ℕ}

/-- sec:lift. A scored block of length at least two
with the whole one-block padding on each side inside the scored range. -/
structure BufferedBlock (n : ℕ) extends Block n where
  /-- sec:lift. The active block has at least two scored levels. -/
  two : 2 ≤ toBlock.length
  /-- sec:lift. The left padding stays at or above level zero. -/
  leftPadding : hi - lo ≤ lo
  /-- sec:lift. The right padding ends within the scored range. -/
  rightPadding : hi + (hi - lo) ≤ n

/-- Use the same scored block in geometric comparisons. -/
instance : Coe (BufferedBlock n) (Block n) :=
  ⟨BufferedBlock.toBlock⟩

/-- sec:lift. The buffer adds one block length at each end. -/
def BufferedBlock.buffer (D : BufferedBlock n) : Block n :=
  ⟨D.lo - (D.hi - D.lo), D.hi + (D.hi - D.lo), by have := D.nonempty; omega, D.rightPadding⟩

/-- sec:lift. A padded scored block used on the given representative. -/
structure LocalBlock {b : Reward d n} {hn : 1 ≤ n} (_π : Rep b hn) extends
  BufferedBlock n

/-- sec:lift. Block weights are indexed by the increasing order
on the scored interval. -/
def Block.index (D : Block n) (i : Fin D.length) : Fin n :=
  (D.levels.orderIsoOfFin rfl i).val

/-- sec:pair. A dyadic pair input includes its parent block
and a marked level in the middle half of the parent. -/
structure PairInput (n : ℕ) where
  /-- sec:pair. The base-two exponent of the active block length. -/
  a : ℕ
  /-- sec:pair. The active length is at least eight. -/
  a_min : 8 ≤ 2 ^ a
  /-- sec:pair. The parent of the two buffers. -/
  P : Block n
  /-- sec:pair. The parent has 64 active block lengths. -/
  parent_length : P.hi - P.lo = 64 * 2 ^ a
  /-- sec:pair. The parent is aligned on the dyadic grid. -/
  parent_dyadic : P.lo % (64 * 2 ^ a) = 0
  /-- sec:pair. The marked scored level. -/
  o : Fin n
  /-- sec:pair. The lower endpoint of the middle half is included. -/
  middle_left : P.lo + 16 * 2 ^ a ≤ o.val
  /-- sec:pair. The upper endpoint of the middle half is excluded. -/
  middle_right : o.val < P.lo + 48 * 2 ^ a

/-- sec:pair. The common block length of a pair. -/
def PairInput.m (a : PairInput n) : ℕ :=
  2 ^ a.a

/-- sec:pair. The two padded blocks use signed
offsets +3 and -3 from the length-m block containing the marked level. -/
structure PairGeometry (n : ℕ) where
  /-- The dyadic input fixes the parent and marked level. -/
  input : PairInput n
  /-- sec:pair. The padded block with offset +3. -/
  D : BufferedBlock n
  /-- sec:pair. The padded block with offset -3. -/
  E : BufferedBlock n
  /-- sec:pair. The right block starts three block indices later. -/
  D_lo : (D.lo : ℤ) = ((input.o.val / input.m : ℕ) + 3 : ℤ) * input.m
  /-- sec:pair. The left block starts three block indices earlier. -/
  E_lo : (E.lo : ℤ) = ((input.o.val / input.m : ℕ) - 3 : ℤ) * input.m
  /-- sec:pair. The right active block has the input length. -/
  D_length : D.hi - D.lo = input.m
  /-- sec:pair. The left active block has the input length. -/
  E_length : E.hi - E.lo = input.m
  /-- The active blocks are disjoint, as required by the balanced rate. -/
  disjoint : Disjoint D.toBlock.levels E.toBlock.levels

/-- The pair's parent block is the parent of its input. -/
abbrev PairGeometry.P (G : PairGeometry n) : Block n := G.input.P

/-- The pair's marked level is the marked level of its input. -/
abbrev PairGeometry.o (G : PairGeometry n) : Fin n := G.input.o

/-- Both blocks have the length of the input scale. -/
abbrev PairGeometry.m (G : PairGeometry n) : ℕ := G.input.m

/-- The bounded interval endpoints form a finite type. -/
instance (n : ℕ) : Fintype (Block n) :=
  Fintype.ofInjective
    (fun D : Block n =>
      ((⟨D.lo, Nat.lt_succ_of_le (D.nonempty.le.trans D.upper)⟩ : Fin (n + 1)),
       (⟨D.hi, Nat.lt_succ_of_le D.upper⟩ : Fin (n + 1))))
    (by
      intro D E h
      have hlo := congrArg (fun p : Fin (n + 1) × Fin (n + 1) => p.1.val) h
      have hhi := congrArg (fun p : Fin (n + 1) × Fin (n + 1) => p.2.val) h
      cases D
      cases E
      congr)

/-- eq:regular. The length-m/8 dyadic blocks inside the parent. -/
def Children (G : PairGeometry n) : Finset (Block n) := by
  classical
  exact Finset.univ.filter fun U =>
    U.hi - U.lo = G.m / 8 ∧ U.lo % (G.m / 8) = 0 ∧ U.levels ⊆ G.P.levels

/-- eq:near. A long excursion is exceptional when
one of its two endpoints is at distance at most 5m from the marked level. -/
def Exceptional (G : PairGeometry n) {b : Reward d n} {hn : 1 ≤ n}
    {π : Rep b hn} (g : Exc π) : Prop :=
  G.m ≤ (I g).card ∧ ∃ i ∈ I g,
    (IsLeast (↑(I g) : Set (Fin n)) i ∨ IsGreatest (↑(I g) : Set (Fin n)) i) ∧
      |(i.val : ℤ) - G.o.val| ≤ 5 * G.m

/-- prop:one. The three shared positive constants with the
stated upper bounds on probability and the regularity coefficient. -/
structure PairConstants where
  /-- prop:one. The gain coefficient. -/
  aStar : ℝ
  /-- prop:one. The probability lower bound. -/
  pStar : ℝ
  /-- prop:one. The regularity coefficient. -/
  cStar : ℝ
  /-- prop:one. The gain coefficient is positive. -/
  aStar_pos : 0 < aStar
  /-- prop:one. The probability lower bound is positive. -/
  pStar_pos : 0 < pStar
  /-- prop:one. The regularity coefficient is positive. -/
  cStar_pos : 0 < cStar
  /-- The probability lower bound is at most one. -/
  pStar_le : pStar ≤ 1
  /-- The regularity coefficient is at most one. -/
  cStar_le : cStar ≤ 1

/-- eq:choices. Retain the same balance constant, witnesses and L
for all parameters of a pair transfer. -/
structure Params where
  /-- eq:choices. The fixed balance constant in the open unit interval. -/
  cH : Ioo (0 : ℝ) 1
  /-- eq:choices. The shared gain, probability and regularity witnesses. -/
  constants : PairConstants
  /-- eq:choices. The parameter used to set the transfer time and tolerances. -/
  L : ℝ
  /-- eq:choices. The lower bound on L guards the divisions. -/
  one_le_L : 1 ≤ L

/-- eq:choices. Bundle the transfer parameters. -/
abbrev params (cH : Ioo (0 : ℝ) 1) (κ : PairConstants) (L : ℝ) (hL : 1 ≤ L) : Params :=
  ⟨cH, κ, L, hL⟩

/-- eq:choices. The allowed pressure difference coefficient. -/
def Params.eps (p : Params) : ℝ := 1 / (32 * p.L)

/-- eq:choices. The regularity scale used in the balance estimate. -/
def Params.xi (p : Params) : ℝ := p.constants.cStar / p.L

/-- eq:choices. The relative increment allowed for the child rates. -/
def Params.gamma (p : Params) : ℝ := p.cH.val * p.xi ^ 2

/-- Admissible range of the scale parameters. -/
structure ScaleSetup (J r : ℕ) where
  /-- The dyadic exponent is at least six. -/
  six_le : 6 ≤ J
  /-- lem:scales. Consecutive scales have exponent spacing at least ten. -/
  ten_le : 10 ≤ r

/-- The number of scales in a dyadic box. -/
def ScaleSetup.K {J r : ℕ} (_s : ScaleSetup J r) : ℕ := (J - 6) / r

/-- lem:scales. Scale indices begin at zero. -/
abbrev Scale {J r : ℕ} (s : ScaleSetup J r) := Fin s.K

/-- lem:scales. The first scale length is 2^r. -/
def ScaleSetup.m {J r : ℕ} (s : ScaleSetup J r) (j : Scale s) : ℕ :=
  (2 ^ r) ^ (j.val + 1)

/-- The scored levels of the dyadic parent containing o.
The geometry contract supplies containment of its upper endpoint in the box. -/
def ScaleSetup.parent {J r : ℕ} (s : ScaleSetup J r) (j : Scale s) (o : Fin (2 ^ J)) :
    Finset (Fin (2 ^ J)) :=
  let len := 64 * s.m j
  Finset.univ.filter fun i => i.val / len = o.val / len

/-- lem:scales. The dyadic child of size m/8 containing o. -/
def ScaleSetup.child {J r : ℕ} (s : ScaleSetup J r) (j : Scale s) (o : Fin (2 ^ J)) :
    Finset (Fin (2 ^ J)) :=
  let len := s.m j / 8
  Finset.univ.filter fun i => i.val / len = o.val / len

/-- lem:scales. The marked level is in the middle half
of the dyadic parent. -/
def ScaleSetup.InMiddle {J r : ℕ} (s : ScaleSetup J r) (j : Scale s) (o : Fin (2 ^ J)) : Prop :=
  let len := 64 * s.m j
  16 * s.m j ≤ o.val % len ∧ o.val % len < 48 * s.m j

/-- lem:scales. The levels of the two padded blocks, computed
with signed offsets on the middle-half domain. -/
def ScaleSetup.activeBuffers {J r : ℕ} (s : ScaleSetup J r) (j : Scale s) (o : Fin (2 ^ J))
    (_ho : s.InMiddle j o) : Finset (Fin (2 ^ J)) :=
  let m := s.m j
  let base : ℤ := (o.val / m : ℕ)
  Finset.univ.filter fun i =>
    ((base + 2) * m ≤ (i.val : ℤ) ∧ (i.val : ℤ) < (base + 5) * m) ∨
    ((base - 4) * m ≤ (i.val : ℤ) ∧ (i.val : ℤ) < (base - 1) * m)

/-- lem:scales. The dyadic setup and parameters
share a single normalized weight law, reward and positive strict cell. -/
structure FixedScales (d J r : ℕ) (_cH : Ioo (0 : ℝ) 1)
    (_κ : PairConstants) (L : ℝ) where
  /-- The dyadic setup is fixed across all scales. -/
  setup : ScaleSetup J r
  /-- The shared L satisfies the transfer parameter bound. -/
  one_le_L : 1 ≤ L
  /-- The weight density is shared by all scales. -/
  f : ℝ → ℝ
  /-- thm:lc. The weight density satisfies the normalization convention. -/
  normalized : Normalized f
  /-- The reward belongs to the same dyadic box. -/
  b : Reward d (2 ^ J)
  /-- The joint law uses this single positive strict cell. -/
  cell : Cell f b (Nat.one_le_pow' J 1)

/-- Use the fixed transfer witnesses at every scale. -/
def FixedScales.params {J r : ℕ} {cH : Ioo (0 : ℝ) 1} {κ : PairConstants} {L : ℝ}
    (s : FixedScales d J r cH κ L) : Params :=
  VarianceBound.Fluctuation.params cH κ L s.one_le_L

/-- The fixed setup has the scale count used in `sec:many`. -/
abbrev FixedScales.K {J r : ℕ} {cH : Ioo (0 : ℝ) 1} {κ : PairConstants} {L : ℝ}
    (s : FixedScales d J r cH κ L) : ℕ :=
  s.setup.K

/-- The fixed setup uses a single scale spacing. -/
abbrev FixedScales.r {J r : ℕ} {cH : Ioo (0 : ℝ) 1} {κ : PairConstants} {L : ℝ}
    (_s : FixedScales d J r cH κ L) : ℕ :=
  r

/-- lem:scales. The joint law belongs to this
same positive cell. -/
def FixedScales.joint {J r : ℕ} {cH : Ioo (0 : ℝ) 1} {κ : PairConstants} {L : ℝ}
    (s : FixedScales d J r cH κ L) : Measure (Fin (2 ^ J) × Ωπ s.cell) :=
  letI : Fact (LogConcaveDensity s.f) := ⟨s.normalized.1.1⟩
  VarianceBound.Fluctuation.joint s.cell

end

end VarianceBound.Fluctuation
