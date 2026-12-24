module

public import VarianceBound.Common.Geometry
public import VarianceBound.Proofs.Results.DensityGeometry
public import Mathlib.MeasureTheory.Integral.Pi

@[expose] public section

open MeasureTheory Measure Set Filter
open scoped ENNReal BigOperators Topology

namespace VarianceBound.Fluctuation

noncomputable section

variable {d n : ℕ} {b : Reward d n} {hn : 1 ≤ n} {π : Rep b hn}

/-- sec:lift. The exterior keeps precisely the sites outside
the path's active block. -/
abbrev Ext (D : LocalBlock π) :=
  V {x : Site d n // ∀ i : Fin D.length, π.val.scoredSite (D.toBlock.index i) ≠ x}

/-- sec:lift. Assemble a scored field from the
active weights and the exterior. Each active site has a unique block index
because the scored level identifies the path position. -/
def assemble {D : LocalBlock π} (e : Ext D) (w : V (Fin D.length)) : W d n := by
  classical
  exact fun x => if h : ∃ i : Fin D.length, π.val.scoredSite (D.toBlock.index i) = x then
    w (Classical.choose h)
  else
    e ⟨x, fun i hi => h ⟨i, hi⟩⟩

/-- eq:kernel. The local gaps meet the block and stay inside
its padded buffer. -/
def LocalBlock.localExcursions (D : LocalBlock π) : Finset (Exc π) := by
  classical
  exact Finset.univ.filter fun g => I g ⊆ D.buffer.levels ∧ ¬Disjoint (I g) D.levels

/-- eq:kernel. The left boundary height is just before the
first active weight in the excursion. -/
def LocalBlock.left (D : LocalBlock π) (g : Exc π) : Fin (D.length + 1) := by
  classical
  let levels := D.levels.filter fun i => ∀ j ∈ I g, i < j
  exact ⟨levels.card, Nat.lt_succ_of_le (Finset.card_filter_le _ _)⟩

/-- eq:kernel. The right boundary height is just after the
last active weight in the excursion. -/
def LocalBlock.right (D : LocalBlock π) (g : Exc π) : Fin (D.length + 1) := by
  classical
  let levels := D.levels.filter fun i => ∃ j ∈ I g, i ≤ j
  exact ⟨levels.card, Nat.lt_succ_of_le (Finset.card_filter_le _ _)⟩

/-- eq:kernel. The fixed exterior determines the
threshold by setting the active weights to zero in the affine gap. -/
def LocalBlock.threshold (D : LocalBlock π) (e : Ext D) (g : Exc π) : ℝ :=
  -gap g (assemble e 0)

/-- sec:lift. Feasible active weights lie in the positive
support and satisfy the strict local excursion inequalities. -/
def Feasible (f : ℝ → ℝ) (D : LocalBlock π) (e : Ext D) : Set (V (Fin D.length)) :=
  {w | (∀ i, 0 < f (w i)) ∧ ∀ g ∈ D.localExcursions, 0 < gap g (assemble e w)}

/-- lem:lift. The jointly feasible exterior and active weights. -/
abbrev Local (f : ℝ → ℝ) (D : LocalBlock π) :=
  {z : Ext D × V (Fin D.length) // z.2 ∈ Feasible f D z.1}

/-- eq:kernel. The height kernel uses the adjacent
differences for support and density, and the boundary-height tests for local gaps. -/
def K (f : ℝ → ℝ) (D : LocalBlock π) (e : Ext D) (h : Fin (D.length + 1) → ℝ) : ℝ≥0∞ :=
  (∏ i : Fin D.length, ENNReal.ofReal (f (h i.succ - h i.castSucc))) *
    ∏ g ∈ D.localExcursions,
      (if D.threshold e g < h (D.right g) - h (D.left g) then 1 else 0)

/-- eq:mtp. Internal heights exclude the initial and terminal heights. -/
def LocalBlock.internalHeights (D : LocalBlock π) : Finset (Fin (D.length + 1)) :=
  Finset.univ.filter fun i => 0 < i.val ∧ i.val < D.length

/-- eq:kernel. Restrict the local product measure to
the feasible subtype without renormalizing. -/
def localMeasure (f : ℝ → ℝ) [Fact (LogConcaveDensity f)] (D : LocalBlock π) (e : Ext D) :
    Measure (Feasible f D e) :=
  (Measure.pi (fun _ : Fin D.length => μf f)).comap Subtype.val

/-- lem:lift. There is one open-unit quantile per internal height. -/
abbrev Quantiles (D : LocalBlock π) :=
  Fin (D.length - 1) → Ioo (0 : ℝ) 1

/-- lem:lift. Independent open-unit Lebesgue
coordinates, with the product convention for an empty family. -/
def uniformCube (D : LocalBlock π) : Measure (Quantiles D) :=
  Measure.pi fun _ : Fin (D.length - 1) =>
    (volume : Measure ℝ).comap (Subtype.val : Ioo (0 : ℝ) 1 → ℝ)

/-- lem:lift. Prefix sums include both boundary heights. -/
def «prefix» {m : ℕ} (w : V (Fin m)) (j : Fin (m + 1)) : ℝ :=
  ∑ i ∈ Finset.univ.filter (fun i : Fin m => i.val < j.val), w i

/-- lem:lift. The initial, internal and terminal prefix heights. -/
abbrev HeightPrefix {m : ℕ} (w : V (Fin m)) : Fin (m + 1) → ℝ :=
  «prefix» w

/-- lem:lift. The suffix begins at the indicated boundary height. -/
def suffix {m : ℕ} (w : V (Fin m)) (j : Fin (m + 1)) : ℝ :=
  ∑ i ∈ Finset.univ.filter (fun i : Fin m => j.val ≤ i.val), w i

/-- lem:lift. Endpoint heights admitting an internal
configuration with positive kernel. -/
abbrev EndpointHeights (f : ℝ → ℝ) (D : LocalBlock π) (e : Ext D) :=
  {z : ℝ × ℝ // ∃ h : Fin (D.length + 1) → ℝ,
    h 0 = z.1 ∧ h (Fin.last D.length) = z.2 ∧ 0 < K f D e h}

/-- lem:lift. Adding the same height to both endpoints
preserves feasibility because all kernel arguments are height differences. -/
def translateEndpoints {f : ℝ → ℝ} {D : LocalBlock π} {e : Ext D}
    (z : EndpointHeights f D e) (t : ℝ) : EndpointHeights f D e := by
  refine ⟨(z.val.1 + t, z.val.2 + t), ?_⟩
  obtain ⟨h, hl, hr, hK⟩ := z.property
  refine ⟨fun i => h i + t, ?_, ?_, ?_⟩
  · exact congrArg (· + t) hl
  · exact congrArg (· + t) hr
  · simpa only [K, add_sub_add_right_eq_sub] using hK

/-- sec:lift. The upper endpoint of the positive
weight support, with +∞ available for an unbounded interval. -/
def upperSupport (f : ℝ → ℝ) : EReal :=
  sSup ((fun x : ℝ => (x : EReal)) '' {x | 0 < f x})

/-- eq:kernel. Integrate the local product density
in the coordinates following the first weight, which is recovered from the sum.
The integrand is dominated by a constant times the product of the densities of
those remaining coordinates. -/
def k (f : ℝ → ℝ) [hf : Fact (LogConcaveDensity f)] (D : LocalBlock π) (e : Ext D)
    (s : ℝ) : ℝ := by
  have hlen : (D.length - 1) + 1 = D.length := by have := D.two; omega
  let head (v : V (Fin (D.length - 1))) := s - ∑ i, v i
  let fill (v : V (Fin (D.length - 1))) (i : Fin D.length) :=
    Fin.cons (α := fun _ => ℝ) (head v) v (i.cast hlen.symm)
  let density (v : V (Fin (D.length - 1))) :=
    (fill ⁻¹' Feasible f D e).indicator (fun v => f (head v) * ∏ i, f (v i)) v
  have hhead : Measurable head :=
    measurable_const.sub (Finset.measurable_sum _ fun i _ => measurable_pi_apply i)
  have hfill : Measurable fill := by
    apply Measurable.of_eval
    intro i
    unfold fill
    generalize i.cast hlen.symm = j
    refine Fin.cases ?_ (fun j => ?_) j
    · exact hhead
    · exact measurable_pi_apply j
  have hFeasible : MeasurableSet (Feasible f D e) := by
    have hassemble : Measurable (assemble e) := by
      classical
      apply Measurable.of_eval
      intro x
      by_cases hx : ∃ i : Fin D.length, π.val.scoredSite (D.toBlock.index i) = x
      · simpa only [assemble, dite_eq_left hx] using measurable_pi_apply (Classical.choose hx)
      · simpa only [assemble, dite_eq_right hx] using
          (measurable_const (a := e ⟨x, fun i hi => hx ⟨i, hi⟩⟩) :
            Measurable (fun _ : V (Fin D.length) => e ⟨x, fun i hi => hx ⟨i, hi⟩⟩))
    have hs (ρ : Rep b hn) : Measurable (score b ρ) :=
      (Finset.measurable_sum _ fun i _ => measurable_pi_apply (ρ.val.scoredSite i)).add_const _
    have hp : MeasurableSet (⋂ i : Fin D.length, {w : V (Fin D.length) | 0 < f (w i)}) :=
      MeasurableSet.iInter fun i => measurableSet_lt measurable_const (hf.out.1.comp (measurable_pi_apply i))
    have hg : MeasurableSet (⋂ g : ↥D.localExcursions, {w | 0 < gap g.val (assemble e w)}) :=
      MeasurableSet.iInter fun g =>
        measurableSet_lt measurable_const (((hs π).sub (hs g.val.val)).comp hassemble)
    convert hp.inter hg using 1
    ext w
    simp [Feasible]
  have hmeas : Measurable density := by
    exact ((hf.out.1.comp hhead).mul
      (Finset.measurable_prod _ fun i _ => hf.out.1.comp (measurable_pi_apply i))).indicator
      (hfill hFeasible)
  have hIntegrable : Integrable density volume := by
    obtain ⟨C, hC, hbound⟩ := logConcave_bounded hf.out
    have hint : Integrable (fun v : V (Fin (D.length - 1)) => C * ∏ i, f (v i)) volume :=
      (Integrable.fintype_prod (fun _ : Fin (D.length - 1) => hf.out.2.2.1)).const_mul C
    have hdom : ∀ᵐ v ∂volume, ‖density v‖ ≤ C * ∏ i, f (v i) := ae_of_all _ <| by
      intro v
      have hp : 0 ≤ ∏ i, f (v i) := Finset.prod_nonneg fun i _ => hf.out.2.1 (v i)
      by_cases hv : fill v ∈ Feasible f D e
      · simpa only [density, indicator_of_mem (show v ∈ fill ⁻¹' Feasible f D e from hv),
          Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hf.out.2.1 (head v)) hp)] using
            mul_le_mul_of_nonneg_right (hbound (head v)) hp
      · simp only [density, indicator_of_notMem (show v ∉ fill ⁻¹' Feasible f D e from hv), norm_zero]
        exact mul_nonneg hC.le hp
    exact hint.mono' hmeas.aestronglyMeasurable hdom
  let g : {g : V (Fin (D.length - 1)) → ℝ // Integrable g volume} :=
    ⟨density, hIntegrable⟩
  exact ∫ v, g.val v

/-- sec:lift. Sums where the kernel is strictly
positive, the domain used for its logarithm. -/
abbrev Sums (f : ℝ → ℝ) [Fact (LogConcaveDensity f)] (D : LocalBlock π) (e : Ext D) :=
  {s : ℝ // 0 < k f D e s}

/-- sec:lift. The upper endpoint of the positive
kernel domain, represented in the extended reals. -/
def upperSum (f : ℝ → ℝ) [Fact (LogConcaveDensity f)] (D : LocalBlock π) (e : Ext D) : EReal :=
  sSup ((fun s : ℝ => (s : EReal)) '' {s | 0 < k f D e s})

/-- sec:lift. Approach the upper endpoint from below
through real sums, including when the endpoint is positive infinity. -/
def approachUpperSum (f : ℝ → ℝ) [Fact (LogConcaveDensity f)]
    (D : LocalBlock π) (e : Ext D) : Filter ℝ :=
  Filter.comap (fun s : ℝ => (s : EReal)) (𝓝[<] (upperSum f D e))

/-- eq:positive. Lebesgue measure transported
to the subtype of positive sums. -/
def sumVolume (f : ℝ → ℝ) [Fact (LogConcaveDensity f)] (D : LocalBlock π) (e : Ext D) :
    Measure (Sums f D e) :=
  (volume : Measure ℝ).comap Subtype.val

/-- lem:lift. The unnormalized sum law on the
positive-kernel subtype. -/
def sumMeasure (f : ℝ → ℝ) [Fact (LogConcaveDensity f)] (D : LocalBlock π) (e : Ext D) :
    Measure (Sums f D e) :=
  (sumVolume f D e).withDensity (fun s => ENNReal.ofReal (k f D e s.val))

end

end VarianceBound.Fluctuation
