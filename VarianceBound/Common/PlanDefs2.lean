module

public import VarianceBound.Common.PlanDefsAux
public import VarianceBound.Core.LocalKernel
public import VarianceBound.Common.PlanDefs

@[expose] public section

open MeasureTheory Measure Set
open scoped BigOperators Classical ENNReal

namespace VarianceBound.Fluctuation

noncomputable section

variable {d n : ℕ} {b : Reward d n} {hn : 1 ≤ n} {π : Rep b hn}
variable {f : ℝ → ℝ} {Jx : Type*}

/-- The initial local feasibility and positive sum window for the moves in
`eq:jac` and `sec:many`. -/
def MoveFamily.Window (hf : Normalized f) (M : MoveFamily π Jx)
    (w : W d n) : Prop :=
  letI : Fact (LogConcaveDensity f) := ⟨hf.1.1⟩
  (∀ j, localWeights (M.block j) w ∈ Feasible f (M.block j) (exterior (M.block j) w)) ∧
  ∀ u ∈ Icc (0 : ℝ) 1, ∀ j,
    0 < k f (M.block j) (exterior (M.block j) w)
      (blockSum (M.block j) w + u * M.shift j)

/-- The simultaneous update in `eq:jac` and `sec:many` at fixed exterior and quantiles.
The active coordinate uses one chart in both directions, guarded by
`Nonempty (QuantileChart f D)` for its block `D`. It keeps the original weight if
the guard fails. `quantile_chart` gives the chart. The moves use `move_at_active`
and `move_at_inactive`. -/
noncomputable def MoveFamily.at (hf : Normalized f) [Fintype Jx]
    (M : MoveFamily π Jx) (w : {w : W d n // M.Window hf w})
    (u : ℝ) (hu : u ∈ Icc (0 : ℝ) 1) : W d n :=
  letI : Fact (LogConcaveDensity f) := ⟨hf.1.1⟩
  fun x =>
    if hx : ∃ j : Jx, ∃ i : Fin (M.block j).length,
        π.val.scoredSite ((M.block j).toBlock.index i) = x then
      let j := Classical.choose hx
      let i := Classical.choose (Classical.choose_spec hx)
      let D := M.block j
      let e := exterior D w.val
      if hQ : Nonempty (QuantileChart f D) then
        let τ := Classical.choice hQ
        let a := (τ.fiber e ⟨localWeights D w.val, w.property.1 j⟩).2
        let s : Sums f D e := ⟨blockSum D w.val + u * M.shift j, w.property.2 u hu j⟩
        τ.weights e s a i
      else w.val x
    else w.val x

/-- The product of the endpoint-to-input local density ratios in `eq:jac`.
The window at time zero gives positive denominators. -/
noncomputable def MoveFamily.ratio (hf : Normalized f) [Fintype Jx]
    (M : MoveFamily π Jx) (w : {w : W d n // M.Window hf w}) : ℝ≥0∞ :=
  letI : Fact (LogConcaveDensity f) := ⟨hf.1.1⟩
  ∏ j,
    let D := M.block j
    let e := exterior D w.val
    let s := blockSum D w.val
    ENNReal.ofReal (k f D e (s + M.shift j) / k f D e s)

/-- Inputs in the prescribed set with the local move window in `eq:jac`. -/
abbrev MoveFamily.source (hf : Normalized f) (M : MoveFamily π Jx) (H : Set (W d n)) :=
  {w : W d n // w ∈ H ∧ M.Window hf w}

/-- The endpoint of the simultaneous update in `eq:jac` and `sec:many`. -/
noncomputable def MoveFamily.output (hf : Normalized f) [Fintype Jx]
    (M : MoveFamily π Jx) {H : Set (W d n)} (w : M.source hf H) : W d n :=
  M.at hf ⟨w.val, w.property.2⟩ 1 (by simp)

/-- The range of the endpoint map for the product change of variables in `eq:jac`. -/
noncomputable def MoveFamily.target (hf : Normalized f) [Fintype Jx]
    (M : MoveFamily π Jx) (H : Set (W d n)) :=
  Set.range (M.output hf (H := H))

/-- The original product measure on the input subtype for `eq:jac`. -/
noncomputable def MoveFamily.sourceMeasure (hf : Normalized f)
    (M : MoveFamily π Jx) (H : Set (W d n)) : Measure (M.source hf H) :=
  (μ f).comap Subtype.val

/-- The measurable endpoint equivalence and product-measure image law of `eq:jac`
for a simultaneous update as in `sec:many`. -/
structure ProductTransport (hf : Normalized f) [Fintype Jx]
    (M : MoveFamily π Jx) (H : Set (W d n)) where
  equiv : M.source hf H ≃ᵐ M.target hf H
  map_eq : ∀ w, (equiv w).val = M.output hf w
  measurable_source : MeasurableSet {w | w ∈ H ∧ M.Window hf w}
  measurable_target : MeasurableSet (M.target hf H)
  ratio_measurable : Measurable fun w : M.source hf H => M.ratio hf ⟨w.val, w.property.2⟩
  image_law : ∀ A : Set (M.source hf H), MeasurableSet A →
    μ f (Subtype.val '' (equiv '' A)) =
      ∫⁻ w in A, M.ratio hf ⟨w.val, w.property.2⟩ ∂M.sourceMeasure hf H

/-- The two active blocks of `sec:pair`, with shifts `-t` on `D` and `t` on `E`. -/
def pairMove (π : Rep b hn) (G : PairGeometry n) (t : ℝ) : MoveFamily π (Fin 2) where
  block j := if j = 0 then onPath π G.D else onPath π G.E
  shift j := if j = 0 then -t else t
  disjoint_buffers := by
    -- The active starts are six block lengths apart, so the padded intervals cannot meet.
    have hb : Disjoint G.D.buffer.levels G.E.buffer.levels := by
      have hD := G.D_lo
      have hE := G.E_lo
      have hPD := G.D.leftPadding
      have hPE := G.E.leftPadding
      have hlenD := G.D_length
      have hlenE := G.E_length
      have hlen : (0 : ℤ) ≤ G.input.m := by positivity
      have hgap : (G.E.lo : ℤ) + 6 * G.input.m = G.D.lo := by
        rw [hE, hD]
        ring
      rw [Finset.disjoint_left]
      intro x hx hy
      simp only [Block.levels, Finset.mem_filter, Finset.mem_univ, true_and] at hx hy
      change G.D.lo - (G.D.hi - G.D.lo) ≤ x.val ∧ _ at hx
      change _ ∧ x.val < G.E.hi + (G.E.hi - G.E.lo) at hy
      have hd := G.D.nonempty
      have he := G.E.nonempty
      change G.D.hi - G.D.lo = G.input.m at hlenD
      change G.E.hi - G.E.lo = G.input.m at hlenE
      omega
    -- Distinct indices select opposite blocks.
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [onPath, disjoint_comm]

/-- Inputs for which the pair transfer in `sec:pair` stays in the strict cell
throughout the local move window, for either sign of the transfer. -/
def U_success (hf : Normalized f) (c : Cell f b hn) (G : PairGeometry n) (t : ℝ) :
    Set (Ωπ c) :=
  {w | ∃ h : (pairMove c.val G t).Window hf w.val,
    ∀ u (hu : u ∈ Icc (0 : ℝ) 1),
      (pairMove c.val G t).at hf ⟨w.val, h⟩ u hu ∈ Strict f b c.val}

/-- The successful endpoint in `eq:jac` and `eq:law`, using the same window
witness for the move and the strictness proof.
`successOutput_eq` identifies it with any stopped transport. -/
noncomputable def successOutput (hf : Normalized f)
    (c : Cell f b hn) (G : PairGeometry n) (t : ℝ)
    (w : U_success hf c G t) : Ωπ c :=
  ⟨(pairMove c.val G t).at hf
      ⟨w.val.val, w.property.choose⟩ 1 (by simp),
    w.property.choose_spec 1 (by simp)⟩

/-- The density ratio in `eq:jac` on the successful inputs of the pair move. -/
noncomputable def R (hf : Normalized f) (c : Cell f b hn) (G : PairGeometry n)
    (t : ℝ) (w : U_success hf c G t) : ℝ≥0∞ :=
  (pairMove c.val G t).ratio hf ⟨w.val.val, w.property.choose⟩

/-- The stopped equivalences, record ratio, strict-cell image law and composition
used in `eq:jac` and `eq:law`. -/
structure Transport (hf : Normalized f) (c : Cell f b hn) (G : PairGeometry n) where
  measurable_U : ∀ t, MeasurableSet (U_success hf c G t)
  T : ∀ t, U_success hf c G t ≃ᵐ U_success hf c G (-t)
  apply_T : ∀ t w, (T t w).val.val =
    (pairMove c.val G t).at hf ⟨w.val.val, w.property.choose⟩ 1 (by simp)
  ratio_record : ∀ t, ∃ r :
      PairRecord c.val G.D.toBlock G.E.toBlock G.disjoint → ℝ≥0∞,
    Measurable r ∧ ∀ w, R hf c G t w =
      r (pairRecord c.val G.D.toBlock G.E.toBlock G.disjoint (T t w).val.val)
  image_law : ∀ t (H : Set (U_success hf c G t)), MeasurableSet H →
    letI : Fact (LogConcaveDensity f) := ⟨hf.1.1⟩
    Pπ c (Subtype.val '' (T t '' H)) =
      ∫⁻ w in H, R hf c G t w ∂successMeasure c _ (measurable_U t)
  compose_U : ∀ s t : ℝ, 0 ≤ s → 0 ≤ t →
    U_success hf c G (s+t) =
      {w | ∃ hw : w ∈ U_success hf c G s, (T s ⟨w, hw⟩).val ∈ U_success hf c G t}
  compose_T : ∀ s t (hs : 0 ≤ s) (ht : 0 ≤ t) (w : U_success hf c G (s+t)),
    let h := (Set.ext_iff.mp (compose_U s t hs ht) w.val).mp w.property
    (T (s+t) w).val = (T t ⟨(T s ⟨w.val, h.choose⟩).val, h.choose_spec⟩).val

/-- The successful input for the second leg of the composition in `eq:law`,
using the intermediate witness from the same transport's success law. -/
noncomputable def afterFirstMove {hf : Normalized f} {c : Cell f b hn} {G : PairGeometry n}
    (τ : Transport hf c G) (s t : ℝ)
    (hs : 0 ≤ s) (ht : 0 ≤ t) (w : U_success hf c G (s+t)) :
    U_success hf c G t :=
  let h := (Set.ext_iff.mp (τ.compose_U s t hs ht) w.val).mp w.property
  ⟨(τ.T s ⟨w.val, h.choose⟩).val, h.choose_spec⟩

/-- The sum of the two failure probabilities per unit positive time in `eq:stop`. -/
def stopQuot (hf : Normalized f) (c : Cell f b hn) (G : PairGeometry n)
    (h : PosTime) : EReal :=
  letI : Fact (LogConcaveDensity f) := ⟨hf.1.1⟩
  (((mass (Pπ c) (U_success hf c G h.val)ᶜ +
    mass (Pπ c) (U_success hf c G (-h.val))ᶜ) / h.val : ℝ) : EReal)

end

end VarianceBound.Fluctuation
