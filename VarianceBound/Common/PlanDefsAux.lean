module

public import Mathlib.MeasureTheory.Integral.Marginal
public import VarianceBound.Common.Local
public import VarianceBound.Comparison.CellAdapters

@[expose] public section

open MeasureTheory Measure Set Filter
open scoped BigOperators Classical ENNReal NNReal Topology

namespace VarianceBound.Fluctuation

noncomputable section

variable {d n : ℕ} {b : Reward d n} {hn : 1 ≤ n} {π : Rep b hn}
variable {f : ℝ → ℝ}

section Quantiles

variable {D : LocalBlock π}

/-- The next internal height index in the sampling order of `lem:lift`. -/
def nextHeight (D : LocalBlock π) (i : Fin (D.length - 1)) :
    Fin (D.length + 1) :=
  ⟨i.val + 1, by have := i.isLt; omega⟩

/-- The vector of both boundary heights and all internal heights in `eq:kernel`. -/
abbrev HeightState (D : LocalBlock π) := V (Fin (D.length + 1))

/-- The internal coordinates integrated out at the current
sampling step in `lem:lift`. -/
def remainingHeights (D : LocalBlock π) (i : Fin (D.length - 1)) :
    Finset (Fin (D.length + 1)) :=
  D.internalHeights.filter (fun j => i.val < j.val)

/-- A prefix and terminal height admitting a positive-kernel
completion in `lem:lift`. -/
abbrev FeasiblePrefix (f : ℝ → ℝ) (D : LocalBlock π) (e : Ext D)
    (i : Fin (D.length - 1)) :=
  {x : HeightState D // ∃ h : HeightState D, 0 < K f D e h ∧
    ∀ j, j ∉ remainingHeights D i → h j = x j}

/-- The attainable next heights over a feasible prefix in `lem:lift`. -/
abbrev NextSupport (f : ℝ → ℝ) (D : LocalBlock π) (e : Ext D)
    (i : Fin (D.length - 1)) (x : FeasiblePrefix f D e i) :=
  {a : ℝ // ∃ h : HeightState D, 0 < K f D e h ∧ h (nextHeight D i) = a ∧
    ∀ j, j ∉ remainingHeights D i → h j = x.val j}

/-- The marginal kernel mass over the remaining heights in `lem:lift`. -/
noncomputable def prefixMass (f : ℝ → ℝ) (D : LocalBlock π) (e : Ext D)
    (i : Fin (D.length - 1)) (x : FeasiblePrefix f D e i) : ℝ≥0∞ :=
  lmarginal (fun _ => (volume : Measure ℝ)) (remainingHeights D i) (K f D e) x.val

/-- The part of the marginal mass below a given next height in `lem:lift`. -/
noncomputable def cdfMass (f : ℝ → ℝ) (D : LocalBlock π) (e : Ext D)
    (i : Fin (D.length - 1)) (x : FeasiblePrefix f D e i) (a : ℝ) : ℝ≥0∞ :=
  lmarginal (fun _ => (volume : Measure ℝ)) (remainingHeights D i)
    (fun h => if h (nextHeight D i) ≤ a then K f D e h else 0) x.val

/-- The joint exterior, positive sum and quantile domain of `lem:lift`. -/
abbrev ChartTarget (f : ℝ → ℝ) [Fact (LogConcaveDensity f)] (D : LocalBlock π) :=
  {z : Ext D × (ℝ × Quantiles D) // 0 < k f D z.1 z.2.1}

/-- The local and joint quantile parametrizations of `lem:lift`
with the conditional CDF, the inverse and the coupled heights. -/
structure QuantileChart (f : ℝ → ℝ) [Fact (LogConcaveDensity f)] (D : LocalBlock π) where
  equiv : Local f D ≃ᵐ ChartTarget f D
  exterior_eq : ∀ w, (equiv w).val.1 = w.val.1
  sum_eq : ∀ w, (equiv w).val.2.1 = ∑ i, w.val.2 i
  fiber : ∀ e, Feasible f D e ≃ᵐ Sums f D e × Quantiles D
  fiber_eq : ∀ e w,
    let z := equiv ⟨(e, w.val), w.property⟩
    ((fiber e w).1.val, (fiber e w).2) = z.val.2
  fiber_law : ∀ e,
    (localMeasure f D e).map (fiber e) = (sumMeasure f D e).prod (uniformCube D)
  den_pos : ∀ e i x, 0 < prefixMass f D e i x
  den_fin : ∀ e i x, prefixMass f D e i x < ⊤
  cdf : ∀ e i (x : FeasiblePrefix f D e i), NextSupport f D e i x → Ioo (0 : ℝ) 1
  cdf_eq : ∀ e i x a, (cdf e i x a).val =
    (cdfMass f D e i x a.val / prefixMass f D e i x).toReal
  inv : ∀ e i (x : FeasiblePrefix f D e i), Ioo (0 : ℝ) 1 → NextSupport f D e i x
  cdf_inv : ∀ e i x u, cdf e i x (inv e i x u) = u
  inv_cdf : ∀ e i x a, inv e i x (cdf e i x a) = a
  heights : ∀ e, EndpointHeights f D e → Quantiles D → HeightState D
  heights_ends : ∀ e z u,
    heights e z u 0 = z.val.1 ∧ heights e z u (Fin.last D.length) = z.val.2
  heights_feasible : ∀ e z u, 0 < K f D e (heights e z u)
  heights_step : ∀ e z u i,
    let h := heights e z u
    let x : FeasiblePrefix f D e i := ⟨h, h, heights_feasible e z u, fun _ _ => rfl⟩
    ∀ ha : h (nextHeight D i) ∈ {a | ∃ v : NextSupport f D e i x, v.val = a},
      cdf e i x (Classical.choose ha) = u i
  heights_mono : ∀ e (z z' : EndpointHeights f D e), z.val ≤ z'.val →
    ∀ u, heights e z u ≤ heights e z' u
  heights_add : ∀ e z t u j,
    heights e (translateEndpoints z t) u j = heights e z u j + t
  weights_eq : ∀ e (s : Sums f D e) u (z : EndpointHeights f D e),
    z.val = (0, s.val) →
    ∀ i, ((fiber e).symm (s, u)).val i = heights e z u i.succ - heights e z u i.castSucc

/-- Recover the active weights at a given sum and quantiles in `lem:lift`. -/
noncomputable def QuantileChart.weights [Fact (LogConcaveDensity f)]
    (τ : QuantileChart f D) (e : Ext D)
    (s : Sums f D e) (u : Quantiles D) : V (Fin D.length) :=
  ((τ.fiber e).symm (s, u)).val

/-- The joint exterior and feasible prefix domain of `lem:lift`. -/
abbrev PrefixInput (f : ℝ → ℝ) (D : LocalBlock π) (i : Fin (D.length - 1)) :=
  {z : Ext D × HeightState D //
    ∃ x : FeasiblePrefix f D z.1 i, x.val = z.2}

/-- The joint domain for the conditional CDF in `lem:lift`. -/
abbrev CDFInput (f : ℝ → ℝ) (D : LocalBlock π) (i : Fin (D.length - 1)) :=
  {z : PrefixInput f D i × ℝ //
    ∃ a : NextSupport f D z.1.val.1 i ⟨z.1.val.2,
      (Classical.choose_spec z.1.property) ▸ (Classical.choose z.1.property).property⟩,
      a.val = z.2}

/-- The joint exterior, feasible endpoints and quantiles for `lem:lift`. -/
abbrev HeightInput (f : ℝ → ℝ) (D : LocalBlock π) :=
  {z : (Ext D × (ℝ × ℝ)) × Quantiles D //
    ∃ a : EndpointHeights f D z.1.1, a.val = z.1.2}

end Quantiles

/-- The prescribed shifts on disjoint padded blocks in `sec:many`. -/
structure MoveFamily (π : Rep b hn) (Jx : Type*) where
  block : Jx → LocalBlock π
  shift : Jx → ℝ
  disjoint_buffers : Pairwise fun i j => Disjoint (block i).buffer.levels (block j).buffer.levels

/-- Use a buffered interval on the fixed path in `sec:pair`. -/
def onPath (π : Rep b hn) (D : BufferedBlock n) : LocalBlock π :=
  ⟨D⟩

/-- The aligned children within a parent for the regularity test
in `eq:regular`. -/
def ChildrenAt (P : Block n) (m : ℕ) : Finset (Block n) :=
  Finset.univ.filter fun U =>
    U.hi - U.lo = m / 8 ∧ U.lo % (m / 8) = 0 ∧ U.levels ⊆ P.levels

/-- The child-to-parent Hellinger bounds in `eq:regular`. -/
def RegularParent (hf : OpenDensity f) (c : Cell f b hn)
    (P : Block n) (m : ℕ) (γ : ℝ) : Prop :=
  ∀ U ∈ ChildrenAt P m,
    B_D hf c U ≤ ENNReal.ofReal (1+γ) * B_D hf c P

/-- Regularity of the parent of the active pair in `eq:regular`. -/
def Regular (hf : OpenDensity f) (c : Cell f b hn) (G : PairGeometry n) (γ : ℝ) : Prop :=
  RegularParent hf c G.P G.m γ

/-- The regularity range and relative increment of `eq:regular` and `eq:choices`. -/
def RegularAt (hf : OpenDensity f) (c : Cell f b hn) (G : PairGeometry n)
    (cH : Ioo (0 : ℝ) 1) (ξ : ℝ) : Prop :=
  0 < ξ ∧ ξ ≤ 1 ∧ Regular hf c G (cH.val * ξ^2)

/-- The normalized time of the pair transfer in `eq:choices`. -/
noncomputable def transferTime (hf : OpenDensity f) (c : Cell f b hn)
    (G : PairGeometry n) (p : Params) : ℝ :=
  let «λ» : {a : ℝ // 0 < a} := ⟨A_D hf c G.P, A_D_pos hf c G.P⟩
  p.L / «λ».val

section Scales

variable {J r : ℕ} {cH : Ioo (0 : ℝ) 1} {κ : PairConstants} {L C₀ : ℝ}

/-- The excursions with the endpoint bounds from `eq:ends`. -/
noncomputable def tyingFamily (s : FixedScales d J r cH κ L)
    (o : Fin (2^J)) (i k : Fin s.K) : Finset (Exc s.cell.val) :=
  Finset.univ.filter fun g =>
    ∃ a b : Fin (2^J),
      IsLeast (↑(I g) : Set (Fin (2^J))) a ∧
      IsGreatest (↑(I g) : Set (Fin (2^J))) b ∧
      |(a.val : ℤ) - o.val| ≤ 5 * s.setup.m i ∧
      o.val + 2 * s.setup.m k ≤ b.val

/-- The common setup and normalized input for `eq:bad` and `eq:finalcount`. -/
structure GlobalScales (d J r : ℕ) (_cH : Ioo (0 : ℝ) 1)
    (_κ : PairConstants) (L C₀ : ℝ) where
  setup : ScaleSetup J r
  one_le_L : 1 ≤ L
  f : ℝ → ℝ
  normalized : Normalized f
  b : Reward d (2^J)
  reward_finite : ∃ z, b z ≠ ⊥
  eligible : EligibleLengths C₀ (2^J)

/-- The number of scales in the common setup for `lem:scales`. -/
abbrev GlobalScales.K (s : GlobalScales d J r cH κ L C₀) := s.setup.K

/-- The shared transfer parameters of `eq:choices` for the common setup. -/
def GlobalScales.params (s : GlobalScales d J r cH κ L C₀) : Params :=
  VarianceBound.Fluctuation.params cH κ L s.one_le_L

/-- The exponent used in `eq:bad` with the shared scale spacing. -/
def GlobalScales.δ (s : GlobalScales d J r cH κ L C₀) (c₀ : ℝ) : ℝ :=
  c₀ * s.params.gamma / r

/-- Use the global setup and the same cell in the multiscale
construction of `sec:many`. -/
noncomputable def GlobalScales.fixed (s : GlobalScales d J r cH κ L C₀)
    (c : Cell s.f s.b (Nat.one_le_pow' J 1)) : FixedScales d J r cH κ L :=
  ⟨s.setup, s.one_le_L, s.f, s.normalized, s.b, c⟩

end Scales

end

end VarianceBound.Fluctuation
