module

public import VarianceBound.Common.PlanDefs2
public import VarianceBound.Core.Apriori
public import VarianceBound.Core.DyadicGeometry
public import VarianceBound.Core.Pressure

@[expose] public section

open MeasureTheory Set
open scoped BigOperators Classical ENNReal

namespace VarianceBound.Fluctuation

noncomputable section

variable {d n : ℕ} {b : Reward d n} {hn : 1 ≤ n} {f : ℝ → ℝ}
variable {J r : ℕ} {cH : Ioo (0 : ℝ) 1} {κ : PairConstants} {L C₀ : ℝ}

/-- The second-block pressure on the positive residual records of `eq:positive`.
`positive_residual_sum` certifies positivity of the
second-block sum density at the recorded sum and discharges the guard. -/
def ψERecord (hf : Normalized f) (c : Cell f b hn)
    (D E : LocalBlock c.val) (hbDE : Disjoint D.buffer.levels E.buffer.levels)
    (y : {y : ResidualRecord c.val D.toBlock E.toBlock (local_disjoint hbDE) //
      ∃ s, 0 < pDE hf.1 c D E (local_disjoint hbDE) s y}) : ℝ :=
  letI : Fact (LogConcaveDensity f) := ⟨hf.1.1⟩
  if hp : 0 < k f E (extE D E y.val) y.val.1 then
    ψ hf E (extE D E y.val) ⟨y.val.1, hp⟩
  else 0

/-- The absolute pressure difference of the two active blocks in `eq:gdiff`. -/
def pressureDiff (hf : Normalized f) (c : Cell f b hn) (G : PairGeometry n)
    (w : Ωπ c) : ℝ :=
  |ψAt hf c (onPath c.val G.D) w - ψAt hf c (onPath c.val G.E) w|

/-- The stop, pressure difference, and endpoint law bounds in `lem:small`.
The endpoint in `eq:law` uses the successful output. -/
def SmallTransfer (hf : Normalized f) (c : Cell f b hn) (G : PairGeometry n)
    (ξ C : ℝ) : Prop :=
  letI : Fact (LogConcaveDensity f) := ⟨hf.1.1⟩
  let «λ» := A_D hf.1 c G.P
  Filter.limsup (stopQuot hf c G) rightTime ≤ ((C * ξ * «λ» : ℝ) : EReal) ∧
  Integrable (pressureDiff hf c G) (Pπ c) ∧
  (∫ w, pressureDiff hf c G w ∂Pπ c) ≤ C * ξ * «λ» ∧
  ∀ t > 0, ∀ H : Set (Ωπ c), MeasurableSet H →
    |mass (Pπ c) (Subtype.val '' {w : U_success hf c G t | successOutput hf c G t w ∈ H}) -
      mass (Pπ c) H| ≤ C * t * ξ * «λ»

/-- The successful inputs satisfying the endpoint tests for `eq:productive`,
with the terminal field given by `successOutput`. -/
def Productive (hf : Normalized f) (c : Cell f b hn)
    (G : PairGeometry n) (p : Params) : Set (Ωπ c) :=
  let «λ» := A_D hf.1 c G.P
  let t := transferTime hf.1 c G p
  let D := onPath c.val G.D
  let E := onPath c.val G.E
  {w | ∃ hw : w ∈ U_success hf c G t,
    let z := successOutput hf c G t ⟨w, hw⟩
    p.constants.aStar * «λ» ≤ ψAt hf c E w ∧
    p.constants.aStar * «λ» ≤ ψAt hf c D z ∧
    pressureDiff hf c G w ≤ p.eps * «λ» ∧
    pressureDiff hf c G z ≤ p.eps * «λ»}

/-- The uniform productive probability bound of `prop:one` at the given constants. -/
def ProductiveBound (cH : Ioo (0 : ℝ) 1) (κ : PairConstants) : Prop :=
  ∀ {d n : ℕ} {b : Reward d n} {hn : 1 ≤ n} {f : ℝ → ℝ}
    (hf : Normalized f) (c : Cell f b hn) (G : PairGeometry n) (L : ℝ) (hL : 1 ≤ L),
    letI : Fact (LogConcaveDensity f) := ⟨hf.1.1⟩
    RegularAt hf.1 c G cH (κ.cStar/L) →
    κ.pStar ≤ mass (Pπ c) (Productive hf c G (params cH κ L hL))

/-- The scales in the subset satisfy `eq:regular` and the middle-half condition
at the same marked level, as used in `eq:firsthit`. -/
def RegularSubset (s : FixedScales d J r cH κ L) (o : Fin (2^J))
    (S : Finset (Fin s.K)) : Prop :=
  ∀ j ∈ S, ∃ ho : s.setup.InMiddle j o,
    RegularAt s.normalized.1 s.cell (scalePair s.setup j o ho) cH s.params.xi

/-- The time in `eq:choices` for the selected pair at a marked middle-half level. -/
def FixedScales.time (s : FixedScales d J r cH κ L)
    (o : Fin (2^J)) (j : Fin s.K) (ho : s.setup.InMiddle j o) : ℝ :=
  transferTime s.normalized.1 s.cell (scalePair s.setup j o ho) s.params

/-- The regular productive pairs at the given level and field in `lem:scales`. -/
def FixedScales.good (s : FixedScales d J r cH κ L)
    (o : Fin (2^J)) (w : Ωπ s.cell) : Finset (Fin s.K) :=
  Finset.univ.filter fun j =>
    ∃ ho : s.setup.InMiddle j o,
      let G := scalePair s.setup j o ho
      RegularAt s.normalized.1 s.cell G cH s.params.xi ∧
        w ∈ Productive s.normalized s.cell G s.params

/-- The joint law in `lem:scales` is the product probability for the same cell
and the uniform scored level. -/
instance FixedScales.instIsProbabilityMeasureJoint (s : FixedScales d J r cH κ L) :
    IsProbabilityMeasure s.joint :=
  letI : Fact (LogConcaveDensity s.f) := ⟨s.normalized.1.1⟩
  VarianceBound.Fluctuation.instIsProbabilityMeasureJoint s.cell

/-- The two-sided and right-only move indices in `sec:many` and `eq:gain` are finite. -/
instance instFintypeScaleMoveSide (half : Bool) : Fintype (if half then Fin 1 else Fin 2) := by
  cases half
  · exact (inferInstance : Fintype (Fin 2))
  · exact (inferInstance : Fintype (Fin 1))

/-- Assemble the disjoint buffered moves of `sec:many`, retaining only the
right block for the half-transfer in `eq:gain`. -/
def scale_move_of_geometry (s : FixedScales d J r cH κ L) (o : Fin (2^J))
    (S : Finset (Fin s.K)) (hm : ∀ j ∈ S, s.setup.InMiddle j o) (half : Bool) :
    MoveFamily s.cell.val (S × (if half then Fin 1 else Fin 2)) := by
  let side : (if half then Fin 1 else Fin 2) → Fin 2 := by
    cases half
    · exact id
    · exact Fin.castLE (by decide)
  have hside : Function.Injective side := by
    cases half
    · exact fun _ _ h => h
    · exact fun (a b : Fin 1) _ => Subsingleton.elim a b
  let pair (j : S) := scalePair s.setup j.val o (hm j.val j.property)
  let active (j : S) (i : Fin 2) := if i.val = 0 then (pair j).D else (pair j).E
  refine ⟨fun a => onPath s.cell.val (active a.1 (side a.2)), fun a =>
    if (side a.2).val = 0 then -s.time o a.1.val (hm _ a.1.property)
    else s.time o a.1.val (hm _ a.1.property), ?_⟩
  rintro ⟨j, i⟩ ⟨k, l⟩ hne
  change Disjoint (active j (side i)).buffer.levels (active k (side l)).buffer.levels
  by_cases hjk : j.val = k.val
  · -- At one scale the distinct indices select the two buffers of the same pair.
    have heq : j = k := Subtype.ext hjk
    subst k
    have hil : side i ≠ side l := fun h => hne (Prod.ext rfl (hside h))
    have hpair := (pair_geometry_properties (pair j)).1
    generalize side i = a at hil ⊢
    generalize side l = b at hil ⊢
    fin_cases a <;> fin_cases b <;> simp_all [active, disjoint_comm]
  · -- At different scales each selected buffer lies in its scale's active union.
    have hsub (j : S) (a : Fin 2) :
        (active j a).buffer.levels ⊆ s.setup.activeBuffers j.val o (hm _ j.property) := by
      rw [← scalePair_activeBuffers]
      change (if a.val = 0 then (pair j).D else (pair j).E).buffer.levels ⊆ _
      split
      · exact Finset.subset_union_left
      · exact Finset.subset_union_right
    exact ((scale_geometry s.setup).2.2.2 o j.val k.val hjk (hm _ j.property)
      (hm _ k.property)).mono (hsub j (side i)) (hsub k (side l))

/-- The simultaneous moves of `sec:many` and the right-only moves of `eq:gain`
on the selected subset of scales. -/
def scaleMove (s : FixedScales d J r cH κ L) (o : Fin (2^J))
    (S : Finset (Fin s.K)) (hm : ∀ j ∈ S, s.setup.InMiddle j o) (half : Bool) :
    MoveFamily s.cell.val (S × (if half then Fin 1 else Fin 2)) :=
  scale_move_of_geometry s o S hm half

/-- The full simultaneous trajectory of `sec:many` stays in the strict cell. -/
def simultaneousSuccess (s : FixedScales d J r cH κ L) (o : Fin (2^J))
    (w : Ωπ s.cell) (S : Finset (Fin s.K)) : Prop :=
  ∃ hm : ∀ j ∈ S, s.setup.InMiddle j o,
    let M := scaleMove s o S hm false
    ∃ hw : M.Window s.normalized w.val,
      ∀ u (hu : u ∈ Icc (0 : ℝ) 1),
        M.at s.normalized ⟨w.val, hw⟩ u hu ∈ Strict s.f s.b s.cell.val

/-- The first tie along the common trajectory in the proof of `eq:ends`. -/
def FirstTie (s : FixedScales d J r cH κ L) (o : Fin (2^J))
    (w : Ωπ s.cell) (S : Finset (Fin s.K)) (u : Ioc (0 : ℝ) 1) (g : Exc s.cell.val) : Prop :=
  ∃ hm : ∀ j ∈ S, s.setup.InMiddle j o,
    let M := scaleMove s o S hm false
    ∃ hw : M.Window s.normalized w.val,
      (∀ v (hv : v ∈ Icc (0 : ℝ) 1), v < u.val →
        M.at s.normalized ⟨w.val, hw⟩ v hv ∈ Strict s.f s.b s.cell.val) ∧
      gap g (M.at s.normalized ⟨w.val, hw⟩ u.val ⟨u.property.1.le, u.property.2⟩) = 0

/-- The failing subsets of good scales with all proper subsets successful in `lem:minimal`. -/
def MinimalFail (s : FixedScales d J r cH κ L) (o : Fin (2^J))
    (w : Ωπ s.cell) (S : Finset (Fin s.K)) : Prop :=
  S ⊆ s.good o w ∧ ¬ simultaneousSuccess s o w S ∧
    ∀ S' ⊂ S, simultaneousSuccess s o w S'

/-- The sum of sizes over all minimal failures, as in `lem:minimal`. -/
def minimalSize (s : FixedScales d J r cH κ L)
    (z : Fin (2^J) × Ωπ s.cell) : ℝ :=
  ∑ S : Finset (Fin s.K), if MinimalFail s z.1 z.2 S then (S.card : ℝ) else 0

/-- The joint expectation in `lem:minimal`, guarded by integrability of the sum
of sizes. `minimal_size_integrable` discharges this guard. -/
def MinimalMass (s : FixedScales d J r cH κ L) : ℝ :=
  if Integrable (minimalSize s) s.joint then
    ∫ z, minimalSize s z ∂s.joint
  else 0

/-- The good scales left after deletion of every minimal failure in `sub:finish`. -/
def FixedScales.survivor (s : FixedScales d J r cH κ L)
    (o : Fin (2^J)) (w : Ωπ s.cell) : Finset (Fin s.K) :=
  (s.good o w).filter fun j =>
    ¬ ∃ S : Finset (Fin s.K), MinimalFail s o w S ∧ j ∈ S

/-- The unconditional mass in `eq:finalcount` at the common exponent of `eq:bad`. -/
def BadMass (s : GlobalScales d J r cH κ L C₀) (c₀ : ℝ) : ℝ :=
  badMass s.normalized s.b C₀ s.eligible (s.δ c₀)

end

end VarianceBound.Fluctuation
