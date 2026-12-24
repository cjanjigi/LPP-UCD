module

public import VarianceBound.Common.Basic
public import VarianceBound.Fluctuation.Frozen.Setting.PathEndpoint
public import VarianceBound.Fluctuation.Frozen.Setting.Reward
import VarianceBound.Proofs.Setting.PathGeometry
public import VarianceBound.Proofs.Setting.PathFinite

@[expose] public section

open MeasureTheory Measure ProbabilityTheory Set
open scoped ENNReal NNReal BigOperators

namespace VarianceBound.Fluctuation

noncomputable section

variable {d m n : ℕ}

/-- sec:condition. All vertices at scored levels of the box. -/
abbrev Site (d n : ℕ) := {x : Vertex d // level x < n}

/-- eq:finalcount. The vertices in the coordinate box of side n. -/
abbrev BoxVertex (d n : ℕ) := {x : Vertex d // ∀ i, x i ≤ n}

/-- Each vertex of the coordinate box embeds in a finite tuple. -/
instance (d n : ℕ) : Fintype (BoxVertex d n) :=
  Fintype.ofInjective
    (fun x i => (⟨x.val i, Nat.lt_succ_of_le (x.property i)⟩ : Fin (n + 1)))
    (by intro x y h; exact Subtype.ext (funext fun i => congrArg Fin.val (congrFun h i)))

/-- A scored-level vertex has every coordinate less than n. -/
instance (d n : ℕ) : Fintype (Site d n) :=
  Fintype.ofInjective (fun x : Site d n =>
    (⟨x.val, fun i => Nat.le_of_lt
      ((Finset.single_le_sum (f := x.val) (fun j _ => Nat.zero_le (x.val j))
        (Finset.mem_univ i)).trans_lt x.property)⟩ : BoxVertex d n))
    (by intro x y h; exact Subtype.ext (congrArg (fun z : BoxVertex d n => z.val) h))

/-- sec:setting. The canonical real field on scored sites. -/
abbrev W (d n : ℕ) := V (Site d n)

/-- Restrict the original field to canonical scored coordinates. -/
def field {Ω : Type*} (ω : Vertex d → Ω → ℝ) (a : Ω) : W d n :=
  fun x => ω x.val a

/-- sec:condition. The product of the one-site laws. -/
def μ (f : ℝ → ℝ) : Measure (W d n) :=
  Measure.pi fun _ : Site d n => μf f

/-- The canonical product of probability laws is a probability law. -/
instance {f : ℝ → ℝ} [Fact (LogConcaveDensity f)] : IsProbabilityMeasure (μ (d := d) (n := n) f) :=
  inferInstanceAs (IsProbabilityMeasure (Measure.pi fun _ : Site d n => μf f))

/-- The coordinates scored in the tail levels m through n-1. -/
abbrev Tail (d m n : ℕ) := V {x : Site d n // m ≤ level x.val}

/-- The head and tail restriction as a
measurable coordinate equivalence, including the empty tail when m = n. -/
def Cut (m n : ℕ) (hm : m ≤ n) : W d n ≃ᵐ W d m × Tail d m n :=
  let head : {x : Site d n // level x.val < m} ≃ Site d m :=
    { toFun := fun x => ⟨x.val.val, x.property⟩
      invFun := fun x => ⟨⟨x.val, x.property.trans_le hm⟩, x.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Site d n => ℝ)
    (fun x => level x.val < m)).trans <|
      (MeasurableEquiv.piCongrLeft (fun _ : Site d m => ℝ) head).prodCongr
        (MeasurableEquiv.piCongrLeft (fun _ : {x : Site d n // m ≤ level x.val} => ℝ)
          (Equiv.subtypeEquivRight fun _ => not_lt))

/-- The product law of the remaining scored coordinates. -/
def tailLaw (f : ℝ → ℝ) (_hm : m ≤ n) : Measure (Tail d m n) :=
  Measure.pi fun _ : {x : Site d n // m ≤ level x.val} => μf f

/-- The scored site of an origin path, indexed by its
canonical coordinate in the box. -/
def Path.scoredSite (π : Path (0 : Vertex d) n) (i : Fin n) : Site d n :=
  ⟨π.vertex i.castSucc, by
    rw [level_vertex, show level (0 : Vertex d) = 0 by simp [level]]
    simpa only [zero_add, Fin.val_castSucc] using i.isLt⟩

/-- sec:condition. Representatives use a best finite
terminal reward, with ties decided by the lexicographically least terminal vertex
in the coordinate order of Fin d. -/
abbrev Rep (b : Reward d n) (hn : 1 ≤ n) :=
  let lastScored : Fin n := ⟨n - 1, by omega⟩
  {π : Path (0 : Vertex d) n // b π.endpoint ≠ ⊥ ∧
    ∀ ρ : Path (0 : Vertex d) n,
      ρ.scoredSite lastScored = π.scoredSite lastScored →
        b ρ.endpoint ≤ b π.endpoint ∧
        (b ρ.endpoint = b π.endpoint → toLex π.endpoint.val ≤ toLex ρ.endpoint.val)}

/-- The representative family is finite. -/
instance (b : Reward d n) (hn : 1 ≤ n) : Fintype (Rep b hn) := by
  let : Finite (Path (0 : Vertex d) n) := Path.finite_provider
  change Fintype {π : Path (0 : Vertex d) n // _}
  exact Fintype.ofFinite _

/-- Representatives have the discrete measurable structure for finite selection. -/
instance (b : Reward d n) (hn : 1 ≤ n) : MeasurableSpace (Rep b hn) :=
  ⊤

/-- F-reward. The scored sum with the finite terminal reward. -/
def score (b : Reward d n) {hn : 1 ≤ n} (π : Rep b hn) (w : W d n) : ℝ :=
  (∑ i : Fin n, w (π.val.scoredSite i)) + (b π.val.endpoint).unbot π.property.1

/-- F-reward. The box maximum uses all paths
with finite terminal reward, as in F. The representative contract reduces this
maximum when n is positive. The all-path form also covers the empty scored box. -/
def Fbox (b : Reward d n) (_hb : ∃ z, b z ≠ ⊥) (w : W d n) : ℝ :=
  ⨆ π : {π : Path (0 : Vertex d) n // b π.endpoint ≠ ⊥},
    (∑ i : Fin n, w (π.val.scoredSite i)) + (b π.val.endpoint).unbot π.property

/-- The continuation reward is the maximum of
each tail path's scored sum and terminal reward. The empty maximum is bottom. -/
def suffixReward (b : Reward d n) (hm : m ≤ n) (w' : Tail d m n) (y : LevelVertex d m) :
    WithBot ℝ := by
  let : Finite (Path y.val (n - m)) := Path.finite_provider
  let : Fintype (Path y.val (n - m)) := Fintype.ofFinite _
  refine Finset.univ.sup fun π : Path y.val (n - m) => ?_
  let weight (i : Fin (n - m)) : ℝ :=
    w' ⟨⟨π.vertex i.castSucc, by
      rw [level_vertex, y.property, Fin.val_castSucc]
      have := i.isLt
      omega⟩, by
      change m ≤ level (π.vertex i.castSucc)
      rw [level_vertex, y.property]
      exact Nat.le_add_right _ _⟩
  let z : LevelVertex d n := ⟨π.vertex (Fin.last (n - m)), by
    rw [level_vertex, y.property]
    exact Nat.add_sub_of_le hm⟩
  exact (↑(∑ i, weight i) : WithBot ℝ) + b z

/-- sec:condition. Fields in the open support on
which the given representative strictly wins. -/
def Strict (f : ℝ → ℝ) (b : Reward d n) {hn : 1 ≤ n} (π : Rep b hn) : Set (W d n) :=
  {w | (∀ x, 0 < f (w x)) ∧ ∀ ρ : Rep b hn, ρ ≠ π → score b ρ w < score b π w}

/-- sec:condition. A representative of positive strict-cell mass.
The positive-length witness is the same one used by Rep. -/
abbrev Cell (f : ℝ → ℝ) (b : Reward d n) (hn : 1 ≤ n) :=
  {π : Rep b hn // 0 < μ f (Strict f b π)}

/-- Positive cells form a subtype of the finite family of representatives. -/
instance (f : ℝ → ℝ) (b : Reward d n) (hn : 1 ≤ n) : Fintype (Cell f b hn) :=
  Fintype.ofFinite {π : Rep b hn // 0 < μ f (Strict f b π)}

/-- sec:condition. The measurable subtype of the strict cell. -/
abbrev Ωπ {f : ℝ → ℝ} {b : Reward d n} {hn : 1 ≤ n} (c : Cell f b hn) :=
  Strict f b c.val

/-- Include the strict-cell subtype into the box field. -/
def incl {f : ℝ → ℝ} {b : Reward d n} {hn : 1 ≤ n} (c : Cell f b hn) : Ωπ c → W d n :=
  Subtype.val

/-- sec:condition. Restrict to the strict-cell subtype
and divide by its positive mass. The density premise supplies finiteness. -/
def Pπ {f : ℝ → ℝ} [Fact (LogConcaveDensity f)] {b : Reward d n} {hn : 1 ≤ n}
    (c : Cell f b hn) : Measure (Ωπ c) :=
  (μ f (Strict f b c.val))⁻¹ • (μ f).comap (Subtype.val : Ωπ c → W d n)

/-- The support and strict score conditions are measurable
as finite intersections, which allows normalization on the strict subtype. -/
private theorem measurable_strict {f : ℝ → ℝ} (hf : Measurable f) {b : Reward d n}
    {hn : 1 ≤ n} (π : Rep b hn) : MeasurableSet (Strict f b π) := by
  have hscore (ρ : Rep b hn) : Measurable (score b ρ) :=
    (Finset.measurable_sum _ fun i _ => measurable_pi_apply (ρ.val.scoredSite i)).add_const _
  have hpos : MeasurableSet (⋂ x : Site d n, {w : W d n | 0 < f (w x)}) :=
    MeasurableSet.iInter fun x => measurableSet_lt measurable_const (hf.comp (measurable_pi_apply x))
  have hwin : MeasurableSet (⋂ ρ : {ρ : Rep b hn // ρ ≠ π}, {w | score b ρ.val w < score b π w}) :=
    MeasurableSet.iInter fun ρ => measurableSet_lt (hscore ρ.val) (hscore π)
  convert hpos.inter hwin using 1
  ext w
  simp [Strict]

/-- The positive finite normalization makes the strict-cell law a probability. -/
instance {f : ℝ → ℝ} [hf : Fact (LogConcaveDensity f)] {b : Reward d n} {hn : 1 ≤ n}
    (c : Cell f b hn) : IsProbabilityMeasure (Pπ c) where
  measure_univ := by
    have he := MeasurableEmbedding.subtypeVal (measurable_strict hf.out.1 c.val)
    unfold Pπ
    rw [smul_apply, smul_eq_mul, he.comap_apply, Subtype.coe_image_univ]
    exact ENNReal.inv_mul_cancel c.property.ne' (measure_ne_top _ _)

/-- eq:jac. The successful-input measure on its subtype,
with the original cell normalization. -/
def successMeasure {f : ℝ → ℝ} [Fact (LogConcaveDensity f)] {b : Reward d n}
    {hn : 1 ≤ n} (c : Cell f b hn) (H : Set (Ωπ c)) (_hH : MeasurableSet H) : Measure H :=
  ((Pπ c).restrict H).comap Subtype.val

/-- lem:scales. The product of the uniform law on
scored levels and the strict-cell law. -/
def joint {f : ℝ → ℝ} [Fact (LogConcaveDensity f)] {b : Reward d n} {hn : 1 ≤ n}
    (c : Cell f b hn) : Measure (Fin n × Ωπ c) :=
  (uniformOn (univ : Set (Fin n))).prod (Pπ c)

/-- lem:scales. The joint law is a probability measure
since the scored levels are nonempty and the strict-cell law has unit mass. -/
instance instIsProbabilityMeasureJoint {f : ℝ → ℝ} [Fact (LogConcaveDensity f)]
    {b : Reward d n} {hn : 1 ≤ n} (c : Cell f b hn) : IsProbabilityMeasure (joint c) := by
  let : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  unfold joint
  infer_instance

/-- sec:condition. The product density restricted to
the strict cell and divided by its positive mass, as a box density. -/
def pπ {f : ℝ → ℝ} [Fact (LogConcaveDensity f)] {b : Reward d n} {hn : 1 ≤ n}
    (c : Cell f b hn) : W d n → ℝ≥0∞ :=
  (Strict f b c.val).indicator
    (fun w => (∏ x : Site d n, ENNReal.ofReal (f (w x))) / μ f (Strict f b c.val))

/-- sec:comparison. A nonempty half-open interval of scored levels. -/
structure Block (n : ℕ) where
  /-- The included lower endpoint. -/
  lo : ℕ
  /-- The excluded upper endpoint. -/
  hi : ℕ
  /-- The interval contains at least one scored level. -/
  nonempty : lo < hi
  /-- The interval stays inside the scored range. -/
  upper : hi ≤ n
  deriving DecidableEq

/-- The scored levels of the half-open interval. -/
def Block.levels (D : Block n) : Finset (Fin n) :=
  Finset.univ.filter fun i => D.lo ≤ i.val ∧ i.val < D.hi

/-- Block size counts its scored levels. -/
def Block.length (D : Block n) : ℕ :=
  D.levels.card

/-- sec:comparison. A family of blocks with disjoint level sets. -/
abbrev Blocks (n k : ℕ) :=
  {Ds : Fin k → Block n // Pairwise fun i j => Disjoint (Ds i).levels (Ds j).levels}

/-- sec:condition. The full scored interval for a positive length. -/
def fullBlock (hn : 1 ≤ n) : Block n :=
  ⟨0, n, hn, le_rfl⟩

/-- sec:condition. The competitor differs exactly
on a single nonempty scored interval. The representative retains the reward rule. -/
abbrev Exc {b : Reward d n} {hn : 1 ≤ n} (π : Rep b hn) :=
  {ρ : Rep b hn // ∃ D : Block n,
    ∀ i : Fin n, π.val.vertex i.castSucc ≠ ρ.val.vertex i.castSucc ↔ i ∈ D.levels}

/-- Excursions are a finite subtype of representatives. -/
instance {b : Reward d n} {hn : 1 ≤ n} (π : Rep b hn) : Fintype (Exc π) :=
  Fintype.ofFinite {ρ : Rep b hn // ∃ D : Block n,
    ∀ i : Fin n, π.val.vertex i.castSucc ≠ ρ.val.vertex i.castSucc ↔ i ∈ D.levels}

/-- sec:condition. The interval consists exactly of the levels
at which the two representatives use different scored vertices. -/
def I {b : Reward d n} {hn : 1 ≤ n} {π : Rep b hn} (g : Exc π) : Finset (Fin n) :=
  Finset.univ.filter fun i => π.val.vertex i.castSucc ≠ g.val.val.vertex i.castSucc

/-- sec:condition. The original score minus the excursion score. -/
def gap {b : Reward d n} {hn : 1 ≤ n} {π : Rep b hn} (g : Exc π) (w : W d n) : ℝ :=
  score b π w - score b g.val w

/-- sec:condition. On the difference interval, the original
sites carry coefficient +1 and the excursion sites carry coefficient -1. -/
def GapCoeff {b : Reward d n} {hn : 1 ≤ n} {π : Rep b hn} (g : Exc π) (x : Site d n) : ℝ :=
  ∑ i ∈ I g, ((if π.val.scoredSite i = x then 1 else 0) -
    (if g.val.val.scoredSite i = x then 1 else 0))

/-- sub:finish. The representative visits the
specified vertex and strictly beats every other representative that visits it
at a scored level. -/
def strictThrough (b : Reward d n) {hn : 1 ≤ n} (π : Rep b hn)
    (x : Vertex d) (w : W d n) : Prop :=
  (∃ i : Fin n, π.val.vertex i.castSucc = x) ∧
    ∀ ρ : Rep b hn, ρ ≠ π → (∃ i : Fin n, ρ.val.vertex i.castSucc = x) →
      score b ρ w < score b π w

/-- eq:cost. The near-tie event over a finite
family of excursions, evaluated inside the strict-cell subtype. -/
def nearTie {f : ℝ → ℝ} {b : Reward d n} {hn : 1 ≤ n} (c : Cell f b hn)
    (S : Finset (Exc c.val)) (h : ℝ) : Set (Ωπ c) :=
  {w | ∃ g ∈ S, 0 < gap g w.val ∧ gap g w.val ≤ h}

/-- eq:small. The sum of the one-site survival
probabilities on the block of the conditioned path. -/
def T {f : ℝ → ℝ} [Fact (LogConcaveDensity f)] {b : Reward d n} {hn : 1 ≤ n}
    (c : Cell f b hn) (D : Block n) (w : Ωπ c) : ℝ :=
  ∑ i ∈ D.levels, Q f (w.val (c.val.val.scoredSite i))

/-- eq:Apriori. The cutoff is at least three and
the full scored interval has eligible length. -/
def EligibleLengths (C₀ : ℝ) (n : ℕ) : Prop :=
  3 ≤ C₀ * Real.log (n : ℝ) ∧ C₀ * Real.log (n : ℝ) ≤ n

end

end VarianceBound.Fluctuation
