module

public import VarianceBound.Common.PlanDefs3
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.MeasureTheory.Order.Group.Lattice
import VarianceBound.Core.PressureMass
import VarianceBound.Core.StoppedTransport
import VarianceBound.Core.StoppedTransportAux
import VarianceBound.Core.TransferLaw
import VarianceBound.Fluctuation.Model.ExcursionAux

@[expose] public section

open MeasureTheory Measure ProbabilityTheory Filter Set
open scoped BigOperators Classical ENNReal NNReal Topology

namespace VarianceBound.Fluctuation

noncomputable section

universe u_1

variable {d n : ℕ} {b : Reward d n} {hn : 1 ≤ n} {π : Rep b hn}
  {f : ℝ → ℝ}

/-- The observed pressure in `eq:productive` is measurable. The corresponding
`measurable_pressure_at` is private in `VarianceBound/Core/Pressure.lean:417`. -/
private theorem measurable_ψAt (hf : Normalized f) (c : Cell f b hn)
    (D : LocalBlock c.val) : Measurable (ψAt hf c D) := by
  let : Fact (LogConcaveDensity f) := ⟨hf.1.1⟩
  let record (w : Ωπ c) : {z : Ext D × ℝ // 0 < k f D z.1 z.2} :=
    ⟨(exterior D w.val, blockSum D w.val), strict_local_sum_pos hf c D w⟩
  have he : Measurable (fun w : Ωπ c => exterior D w.val) :=
    measurable_pi_iff.mpr fun x => (measurable_pi_apply x.val).comp measurable_subtypeVal
  have hs : Measurable (fun w : Ωπ c => blockSum D w.val) := by
    change Measurable (fun w : Ωπ c => ∑ i : Fin D.length,
      w.val (c.val.val.scoredSite (D.toBlock.index i)))
    exact Finset.measurable_sum _ fun i _ =>
      (measurable_pi_apply (c.val.val.scoredSite (D.toBlock.index i))).comp measurable_subtypeVal
  have hpair : Measurable (fun w : Ωπ c => (exterior D w.val, blockSum D w.val)) :=
    he.prodMk hs
  have hr : Measurable record := hpair.subtype_mk
  let φ (z : {z : Ext D × ℝ // 0 < k f D z.1 z.2}) :=
    ψ hf D z.val.1 ⟨z.val.2, z.property⟩
  have hφ : Measurable φ := (pressure_ac hf D).1
  change Measurable (φ ∘ record)
  exact hφ.comp hr

private theorem measurable_pressureDiff (hf : Normalized f) (c : Cell f b hn)
    (G : PairGeometry n) : Measurable (pressureDiff hf c G) :=
  ((measurable_ψAt hf c (onPath c.val G.D)).sub
    (measurable_ψAt hf c (onPath c.val G.E))).abs

/-- The endpoint tests of `eq:productive` are Borel by `pressure_ac` and the
stopped transport of `eq:jac`. Assumes `stopped_transport` and
`successOutput_eq`. -/
theorem productive_measurable_of_deps
    (h_stopped_transport : ∀ {d n : ℕ} {b : Reward d n} {hn : 1 ≤ n} {f : ℝ → ℝ}
      (hf : Normalized f) (c : Cell f b hn) (G : PairGeometry n),
    Nonempty (Transport hf c G) ∧ Subsingleton (Transport hf c G))
    (h_successOutput_eq : ∀ {d n : ℕ} {b : Reward d n} {hn : 1 ≤ n} {f : ℝ → ℝ}
      {hf : Normalized f} {c : Cell f b hn} {G : PairGeometry n}
      (τ : Transport hf c G) (t : ℝ) (w : U_success hf c G t),
    successOutput hf c G t w = (τ.T t w).val)
    {d n : ℕ} {b : Reward d n} {hn : 1 ≤ n} {f : ℝ → ℝ}
    (hf : Normalized f) (c : Cell f b hn)
    (G : PairGeometry n) (p : Params) :
    MeasurableSet (Productive hf c G p) := by
  obtain ⟨⟨τ⟩, _⟩ := h_stopped_transport hf c G
  let t := transferTime hf.1 c G p
  let D := onPath c.val G.D
  let E := onPath c.val G.E
  let rate := A_D hf.1 c G.P
  -- Identify the successful output with the measurable stopped transport.
  have hout : Measurable (successOutput hf c G t) := by
    rw [funext (h_successOutput_eq τ t)]
    exact measurable_subtypeVal.comp (τ.T t).measurable
  have hD := (measurable_ψAt hf c D).comp hout
  have hE := (measurable_ψAt hf c E).comp
    (measurable_subtypeVal : Measurable (Subtype.val : U_success hf c G t → Ωπ c))
  have hdiff := measurable_pressureDiff hf c G
  let H : Set (U_success hf c G t) := {w |
    p.constants.aStar * rate ≤ ψAt hf c E w.val ∧
    p.constants.aStar * rate ≤ ψAt hf c D (successOutput hf c G t w) ∧
    pressureDiff hf c G w.val ≤ p.eps * rate ∧
    pressureDiff hf c G (successOutput hf c G t w) ≤ p.eps * rate}
  have hH : MeasurableSet H :=
    (measurableSet_le measurable_const hE).inter
      ((measurableSet_le measurable_const hD).inter
        ((measurableSet_le (hdiff.comp measurable_subtypeVal) measurable_const).inter
          (measurableSet_le (hdiff.comp hout) measurable_const)))
  have hEq : Productive hf c G p = Subtype.val '' H := by
    ext w
    constructor
    · rintro ⟨hw, htests⟩
      exact ⟨⟨w, hw⟩, htests, rfl⟩
    · rintro ⟨w, htests, rfl⟩
      exact ⟨w.property, htests⟩
  rw [hEq]
  exact (MeasurableEmbedding.subtypeVal (τ.measurable_U t)).measurableSet_image.mpr hH

private theorem pressure_eq_of_height_kernel_eq (hf : Normalized f) (D : LocalBlock π)
    (e e' : Ext D) (hK : K f D e = K f D e') :
    letI : Fact (LogConcaveDensity f) := ⟨hf.1.1⟩
    ∀ (s : Sums f D e) (s' : Sums f D e'), s.val = s'.val →
      ψ hf D e s = ψ hf D e' s' := by
  let : Fact (LogConcaveDensity f) := ⟨hf.1.1⟩
  intro s s' hs
  -- The common height kernel gives the same marginal and right derivative.
  have hk : k f D e = k f D e' := by
    funext a
    have hm := height_kernel_marginal D hf e 0 a
    rw [hK, height_kernel_marginal D hf e' 0 a, sub_zero] at hm
    have he := ((local_kernel D hf).2 e).2.1 a
    have he' := ((local_kernel D hf).2 e').2.1 a
    simpa only [ENNReal.toReal_ofReal he.1, ENNReal.toReal_ofReal he'.1] using
      congrArg ENNReal.toReal hm.symm
  let a := Classical.choose (pressure_right hf D e s)
  have hd : HasDerivWithinAt (Real.log ∘ k f D e) a (Ici s.val) s.val :=
    Classical.choose_spec (pressure_right hf D e s)
  have hlog : Real.log ∘ k f D e = Real.log ∘ k f D e' :=
    congrArg (fun kD : ℝ → ℝ => Real.log ∘ kD) hk
  rw [hlog, hs] at hd
  have hd' := Classical.choose_spec (pressure_right hf D e' s')
  exact congrArg Neg.neg ((uniqueDiffWithinAt_Ici _).eq_deriv _ hd hd')

private theorem pair_active_injective (M : MoveFamily π (Fin 2)) :
    Function.Injective (fun a : Σ j, Fin (M.block j).length =>
      π.val.scoredSite ((M.block a.1).toBlock.index a.2)) := by
  rintro ⟨j, i⟩ ⟨k, l⟩ he
  have hi : (M.block j).toBlock.index i = (M.block k).toBlock.index l := by
    apply Fin.ext
    simpa only [scoredSite_level] using congrArg (fun x : Site d n => level x.val) he
  have hj : j = k := by
    by_contra hne
    have hdisj := local_disjoint (D := M.block j) (E := M.block k) (M.disjoint_buffers hne)
    have hj_mem : (M.block j).toBlock.index i ∈ (M.block j).toBlock.levels :=
      ((M.block j).levels.orderIsoOfFin rfl i).property
    have hk_mem : (M.block k).toBlock.index l ∈ (M.block k).toBlock.levels :=
      ((M.block k).levels.orderIsoOfFin rfl l).property
    exact (Finset.disjoint_left.mp hdisj) hj_mem (hi ▸ hk_mem)
  subst k
  have hil : i = l := ((M.block j).levels.orderIsoOfFin rfl).injective (Subtype.ext hi)
  subst l
  rfl

private def liftPairMove (M : MoveFamily π (Fin 2)) : MoveFamily π (ULift.{u_1} (Fin 2)) where
  block j := M.block j.down
  shift j := M.shift j.down
  disjoint_buffers := fun i j hij =>
    M.disjoint_buffers (fun he => hij (by cases i; cases j; cases he; rfl))

private theorem liftPairMove_at (hf : Normalized f) (M : MoveFamily π (Fin 2))
    (w : {w : W d n // M.Window hf w}) (h : (liftPairMove.{u_1} M).Window hf w.val)
    (u : ℝ) (hu : u ∈ Icc (0 : ℝ) 1) :
    (liftPairMove.{u_1} M).at hf ⟨w.val, h⟩ u hu = M.at hf w u hu := by
  let : Fact (LogConcaveDensity f) := ⟨hf.1.1⟩
  funext x
  let P := fun j : Fin 2 => fun i : Fin (M.block j).length =>
    π.val.scoredSite ((M.block j).toBlock.index i) = x
  have hex : (∃ j : ULift.{u_1} (Fin 2), ∃ i, P j.down i) ↔ ∃ j, ∃ i, P j i :=
    ⟨fun ⟨j, i, hi⟩ => ⟨j.down, i, hi⟩, fun ⟨j, i, hi⟩ => ⟨ULift.up j, i, hi⟩⟩
  by_cases hx : ∃ j : Fin 2, ∃ i : Fin (M.block j).length,
      π.val.scoredSite ((M.block j).toBlock.index i) = x
  · have hx' : ∃ j : ULift.{u_1} (Fin 2), ∃ i : Fin (M.block j.down).length,
        π.val.scoredSite ((M.block j.down).toBlock.index i) = x := hex.mpr hx
    let a : Σ j, Fin (M.block j).length := ⟨hx.choose, hx.choose_spec.choose⟩
    let a' : Σ j, Fin (M.block j).length := ⟨hx'.choose.down, hx'.choose_spec.choose⟩
    have he : a' = a := pair_active_injective M
      (hx'.choose_spec.choose_spec.trans hx.choose_spec.choose_spec.symm)
    -- Both index sets choose the same active site, with the same local chart.
    let value (s : Σ j, Fin (M.block j).length) : ℝ :=
      let D := M.block s.1
      let e := exterior D w.val
      if hQ : Nonempty (QuantileChart f D) then
        let τ := Classical.choice hQ
        let q := (τ.fiber e ⟨localWeights D w.val, w.property.1 s.1⟩).2
        τ.weights e ⟨blockSum D w.val + u * M.shift s.1, w.property.2 u hu s.1⟩ q s.2
      else w.val x
    unfold MoveFamily.at
    rw [dite_eq_left hx]
    split
    · exact congrArg value he
    · rename_i hno
      exact (hno hx').elim
  · have hx' : ¬ ∃ j : ULift.{u_1} (Fin 2), ∃ i : Fin (M.block j.down).length,
        π.val.scoredSite ((M.block j.down).toBlock.index i) = x := mt hex.mp hx
    unfold MoveFamily.at
    rw [dite_eq_right hx]
    split
    · rename_i hyes
      exact (hx' hyes).elim
    · rfl

private theorem endpoint_ψAt (hf : Normalized f) (c : Cell f b hn) (G : PairGeometry n)
    (t : ℝ) (w : U_success hf c G t)
    (h_sum : ∀ [Fintype (ULift.{u_1} (Fin 2))] (M : MoveFamily c.val (ULift.{u_1} (Fin 2)))
      (w : {w : W d n // M.Window hf w}) (u : ℝ) (hu : u ∈ Icc (0 : ℝ) 1)
      (j : ULift.{u_1} (Fin 2)),
      blockSum (M.block j) (M.at hf w u hu) = blockSum (M.block j) w.val + u * M.shift j)
    (h_kernel : ∀ [Fintype (ULift.{u_1} (Fin 2))] (M : MoveFamily c.val (ULift.{u_1} (Fin 2)))
      (w : {w : W d n // M.Window hf w}) (u : ℝ) (hu : u ∈ Icc (0 : ℝ) 1)
      (j : ULift.{u_1} (Fin 2)),
      K f (M.block j) (exterior (M.block j) (M.at hf w u hu)) =
        K f (M.block j) (exterior (M.block j) w.val))
    (j : Fin 2) :
    letI : Fact (LogConcaveDensity f) := ⟨hf.1.1⟩
    let M := pairMove c.val G t
    let D := M.block j
    ψAt hf c D (successOutput hf c G t w) =
      ψ hf D (exterior D w.val.val)
        ⟨blockSum D w.val.val + 1 * M.shift j, w.property.choose.2 1 (by simp) j⟩ := by
  let : Fact (LogConcaveDensity f) := ⟨hf.1.1⟩
  let M := pairMove c.val G t
  let N := liftPairMove.{u_1} M
  let D := M.block j
  let h : N.Window hf w.val.val :=
    ⟨fun i => w.property.choose.1 i.down, fun u hu i => w.property.choose.2 u hu i.down⟩
  let z := successOutput hf c G t w
  have hz : N.at hf ⟨w.val.val, h⟩ 1 (by simp) = z.val :=
    liftPairMove_at hf M ⟨w.val.val, w.property.choose⟩ h 1 (by simp)
  have hs := h_sum N ⟨w.val.val, h⟩ 1 (by simp) (ULift.up j)
  have hK := h_kernel N ⟨w.val.val, h⟩ 1 (by simp) (ULift.up j)
  rw [hz] at hs hK
  exact pressure_eq_of_height_kernel_eq hf D (exterior D z.val)
    (exterior D w.val.val) hK _ _ hs

/-- The endpoint tests of `eq:productive` are equivalent to the all-time bounds.
The endpoint local sum and kernel identifications use `move_local_sum` and `move_local_quantiles`. -/
theorem productive_iff_all_time_of_deps
    (h_move_local_sum : ∀ {d n : ℕ} {b : Reward d n} {hn : 1 ≤ n} {π : Rep b hn} {f : ℝ → ℝ} {Jx : Type u_1}
      (hf : Normalized f) [Fintype Jx]
    (M : MoveFamily π Jx) (w : {w : W d n // M.Window hf w})
    (u : ℝ) (hu : u ∈ Icc (0 : ℝ) 1) (j : Jx),
    blockSum (M.block j) (M.at hf w u hu) = blockSum (M.block j) w.val + u * M.shift j)
    (h_move_local_quantiles : ∀ {d n : ℕ} {b : Reward d n} {hn : 1 ≤ n} {π : Rep b hn} {f : ℝ → ℝ} {Jx : Type u_1}
      (hf : Normalized f) [Fintype Jx]
    (M : MoveFamily π Jx) (w : {w : W d n // M.Window hf w})
    (u : ℝ) (hu : u ∈ Icc (0 : ℝ) 1) (j : Jx),
    letI : Fact (LogConcaveDensity f) := ⟨hf.1.1⟩
    let D := M.block j
    let z := M.at hf w u hu
    let e := exterior D w.val
    let e' := exterior D z
    K f D e' = K f D e ∧
      ∃ hz : localWeights D z ∈ Feasible f D e',
        ∀ τ : QuantileChart f D,
          (τ.fiber e' ⟨localWeights D z, hz⟩).2 =
            (τ.fiber e ⟨localWeights D w.val, w.property.1 j⟩).2)
    {d n : ℕ} {b : Reward d n} {hn : 1 ≤ n} {f : ℝ → ℝ}
    (hf : Normalized f) (c : Cell f b hn)
    (G : PairGeometry n) (p : Params) (w : Ωπ c) :
    letI : Fact (LogConcaveDensity f) := ⟨hf.1.1⟩
    let rate := A_D hf.1 c G.P
    let t := transferTime hf.1 c G p
    let M := pairMove c.val G t
    w ∈ Productive hf c G p ↔
      ∃ hw : w ∈ U_success hf c G t,
        ∀ u (hu : u ∈ Icc (0 : ℝ) 1),
          let pressure := fun j : Fin 2 =>
            let D := M.block j
            ψ hf D (exterior D w.val)
              ⟨blockSum D w.val + u * M.shift j, hw.choose.2 u hu j⟩
          p.constants.aStar * rate ≤ pressure 0 ∧
          p.constants.aStar * rate ≤ pressure 1 ∧
          |pressure 0 - pressure 1| ≤ p.eps * rate := by
  let : Fact (LogConcaveDensity f) := ⟨hf.1.1⟩
  let rate := A_D hf.1 c G.P
  let t := transferTime hf.1 c G p
  let M := pairMove c.val G t
  let u0 : (0 : ℝ) ∈ Icc 0 1 := by simp
  let u1 : (1 : ℝ) ∈ Icc 0 1 := by simp
  let pressure (hw : w ∈ U_success hf c G t) (u : ℝ) (hu : u ∈ Icc (0 : ℝ) 1)
      (j : Fin 2) : ℝ :=
    let D := M.block j
    ψ hf D (exterior D w.val)
      ⟨blockSum D w.val + u * M.shift j, hw.choose.2 u hu j⟩
  have hstart (hw : w ∈ U_success hf c G t) (j : Fin 2) :
      ψAt hf c (M.block j) w = pressure hw 0 u0 j := by
    apply congrArg (ψ hf (M.block j) (exterior (M.block j) w.val))
    apply Subtype.ext
    change blockSum (M.block j) w.val = blockSum (M.block j) w.val + 0 * M.shift j
    rw [zero_mul, add_zero]
  have hend (hw : w ∈ U_success hf c G t) (j : Fin 2) :
      ψAt hf c (M.block j) (successOutput hf c G t ⟨w, hw⟩) =
        pressure hw 1 u1 j := by
    exact endpoint_ψAt hf c G t ⟨w, hw⟩ (fun N y v hv i => h_move_local_sum hf N y v hv i)
      (fun N y v hv i => (h_move_local_quantiles hf N y v hv i).1) j
  have ht : 0 ≤ t :=
    div_nonneg (zero_le_one.trans p.one_le_L) (A_D_pos hf.1 c G.P).le
  -- The first pressure decreases, the second increases, and their difference decreases.
  have hmono (hw : w ∈ U_success hf c G t) (u v : ℝ)
      (hu : u ∈ Icc (0 : ℝ) 1) (hv : v ∈ Icc (0 : ℝ) 1) (huv : u ≤ v) :
      pressure hw v hv 0 ≤ pressure hw u hu 0 ∧ pressure hw u hu 1 ≤ pressure hw v hv 1 := by
    constructor
    · apply ((pressure_kernel hf (M.block 0)) _).1
      change blockSum (M.block 0) w.val + v * M.shift 0 ≤
        blockSum (M.block 0) w.val + u * M.shift 0
      exact add_le_add_right (mul_le_mul_of_nonpos_right huv (neg_nonpos.mpr ht)) _
    · apply ((pressure_kernel hf (M.block 1)) _).1
      change blockSum (M.block 1) w.val + u * M.shift 1 ≤
        blockSum (M.block 1) w.val + v * M.shift 1
      exact add_le_add_right (mul_le_mul_of_nonneg_right huv ht) _
  -- Relate the observed endpoint pressures to those on the fixed kernels.
  have htests (hw : w ∈ U_success hf c G t) :
      let z := successOutput hf c G t ⟨w, hw⟩
      (p.constants.aStar * rate ≤ ψAt hf c (onPath c.val G.E) w ∧
        p.constants.aStar * rate ≤ ψAt hf c (onPath c.val G.D) z ∧
        pressureDiff hf c G w ≤ p.eps * rate ∧
        pressureDiff hf c G z ≤ p.eps * rate) ↔
      (p.constants.aStar * rate ≤ pressure hw 0 u0 1 ∧
        p.constants.aStar * rate ≤ pressure hw 1 u1 0 ∧
        |pressure hw 0 u0 0 - pressure hw 0 u0 1| ≤ p.eps * rate ∧
        |pressure hw 1 u1 0 - pressure hw 1 u1 1| ≤ p.eps * rate) := by
    have hD : M.block 0 = onPath c.val G.D := rfl
    have hE : M.block 1 = onPath c.val G.E := rfl
    simp only [pressureDiff, ← hD, ← hE, hstart hw, hend hw]
  constructor
  · rintro ⟨hw, he⟩
    obtain ⟨hE, hD, h₀, h₁⟩ := (htests hw).mp he
    refine ⟨hw, fun u hu => ?_⟩
    have hleft := hmono hw 0 u u0 hu hu.1
    have hright := hmono hw u 1 hu u1 hu.2
    change _ ≤ pressure hw u hu 0 ∧ _ ≤ pressure hw u hu 1 ∧
      |pressure hw u hu 0 - pressure hw u hu 1| ≤ _
    exact ⟨hD.trans hright.1, hE.trans hleft.2, abs_le.mpr
      ⟨(abs_le.mp h₁).1.trans (sub_le_sub hright.1 hright.2),
        (sub_le_sub hleft.1 hleft.2).trans (abs_le.mp h₀).2⟩⟩
  · rintro ⟨hw, h⟩
    have h₀ := h 0 u0
    have h₁ := h 1 u1
    exact ⟨hw, (htests hw).mpr ⟨h₀.2.1, h₁.1, h₀.2.2, h₁.2.2⟩⟩

private theorem mass_initial_pressure [Fact (LogConcaveDensity f)] (hf : Normalized f) (c : Cell f b hn)
    (G : PairGeometry n) (hcap : Integrable
      (fun w : Ωπ c => min 1 ((1 / A_D hf.1 c G.P) *
        max 0 (ψAt hf c (onPath c.val G.E) w))) (Pπ c))
    (hmean : (1 : ℝ) / 2 ≤ ∫ w, min 1 ((1 / A_D hf.1 c G.P) *
      max 0 (ψAt hf c (onPath c.val G.E) w)) ∂Pπ c) :
    (3 : ℝ) / 8 ≤ mass (Pπ c)
      {w | (1 / 8) * A_D hf.1 c G.P ≤ ψAt hf c (onPath c.val G.E) w} := by
  let rate := A_D hf.1 c G.P
  let ψE := ψAt hf c (onPath c.val G.E)
  let H : Set (Ωπ c) := {w | (1 / 8) * rate ≤ ψE w}
  have hr := A_D_pos hf.1 c G.P
  have hH : MeasurableSet H := measurableSet_le measurable_const (measurable_ψAt hf c _)
  have hind : Integrable (H.indicator (fun _ => (1 : ℝ))) (Pπ c) :=
    (integrable_const _).indicator hH
  -- The capped integrand is at most one on the initial event and at most 1/8 off it.
  have hbound : (∫ w, min 1 ((1 / rate) * max 0 (ψE w)) ∂Pπ c) ≤ mass (Pπ c) H + 1/8 := by
    calc
      _ ≤ ∫ w, H.indicator (fun _ => (1 : ℝ)) w + 1/8 ∂Pπ c := by
        apply integral_mono hcap (hind.add (integrable_const _))
        intro w
        change min 1 ((1 / rate) * max 0 (ψE w)) ≤ H.indicator (fun _ => (1 : ℝ)) w + 1/8
        by_cases hw : w ∈ H
        · rw [indicator_of_mem hw]
          exact (min_le_left _ _).trans (by norm_num)
        · have hψ : ψE w < (1 / 8) * rate := lt_of_not_ge hw
          have hmax : max 0 (ψE w) ≤ (1 / 8) * rate :=
            max_le (by positivity) hψ.le
          rw [indicator_of_notMem hw, zero_add]
          apply (min_le_right _ _).trans
          simpa only [one_div, mul_comm rate⁻¹, ← div_eq_mul_inv] using
            (div_le_iff₀ hr).mpr hmax
      _ = _ := by
        rw [integral_add hind (integrable_const _), integral_indicator hH]
        simp [Measure.real]
  change (3 : ℝ) / 8 ≤ mass (Pπ c) H
  linarith

private theorem mass_large_pressureDiff [Fact (LogConcaveDensity f)] (hf : Normalized f) (c : Cell f b hn)
    (G : PairGeometry n) (a : ℝ) (ha : 0 < a)
    (hint : Integrable (pressureDiff hf c G) (Pπ c)) :
    mass (Pπ c) {w | a < pressureDiff hf c G w} ≤
      (∫ w, pressureDiff hf c G w ∂Pπ c) / a := by
  let δ := pressureDiff hf c G
  have hδ (w : Ωπ c) : 0 ≤ δ w := abs_nonneg _
  have hm := (measurable_pressureDiff hf c G).ennreal_ofReal
  have hMarkov := meas_ge_le_lintegral_div (μ := Pπ c) hm.aemeasurable
    (ENNReal.ofReal_ne_zero_iff.mpr ha) ENNReal.ofReal_ne_top
  have hI : 0 ≤ ∫ w, δ w ∂Pπ c := integral_nonneg hδ
  rw [← ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall hδ)] at hMarkov
  calc
    _ ≤ mass (Pπ c) {w | ENNReal.ofReal a ≤ ENNReal.ofReal (δ w)} :=
      measureReal_mono fun w hw => ENNReal.ofReal_le_ofReal (le_of_lt hw)
    _ ≤ _ := by
      have hfinite := ENNReal.div_ne_top (x := ENNReal.ofReal (∫ w, δ w ∂Pπ c))
        ENNReal.ofReal_ne_top (ENNReal.ofReal_ne_zero_iff.mpr ha)
      exact (ENNReal.toReal_mono hfinite hMarkov).trans_eq
        (by rw [ENNReal.toReal_div, ENNReal.toReal_ofReal hI, ENNReal.toReal_ofReal ha.le])

set_option linter.unusedVariables false in
/-- The constants in `prop:one` give a uniform lower bound on the productive
probability. Assumes `pressure_mass_test`, `small_transfer`, and `stopped_transport`, `move_local_sum`, and `move_local_quantiles`. -/
theorem productive_pairs_of_deps
    (h_pressure_mass_test : ∀ {d n : ℕ} {b : Reward d n} {hn : 1 ≤ n} {f : ℝ → ℝ}
      (hf : Normalized f) (c : Cell f b hn)
    (G : PairGeometry n) (t : ℝ) (ht : 0 < t),
    letI : Fact (LogConcaveDensity f) := ⟨hf.1.1⟩
    let a := fun w : Ωπ c => min 1 (t * max 0 (ψAt hf c (onPath c.val G.E) w))
    Integrable a (Pπ c) ∧ Integrable (pressureDiff hf c G) (Pπ c) ∧
    1 - Real.exp (-t * A_D hf.1 c G.P) ≤
      (∫ w, a w ∂Pπ c) + t * ∫ w, pressureDiff hf c G w ∂Pπ c)
    (h_small_transfer : ∀ {cH : Ioo (0 : ℝ) 1} (hB : Balance cH),
    ∃ C : ℝ, 0 < C ∧
    ∀ {d n : ℕ} {b : Reward d n} {hn : 1 ≤ n} {f : ℝ → ℝ}
      (hf : Normalized f) (c : Cell f b hn) (G : PairGeometry n) (ξ : ℝ),
      RegularAt hf.1 c G cH ξ → SmallTransfer hf c G ξ C)
    (h_stopped_transport : ∀ {d n : ℕ} {b : Reward d n} {hn : 1 ≤ n} {f : ℝ → ℝ}
      (hf : Normalized f) (c : Cell f b hn) (G : PairGeometry n),
    Nonempty (Transport hf c G) ∧ Subsingleton (Transport hf c G))
    (h_move_local_sum : ∀ {d n : ℕ} {b : Reward d n} {hn : 1 ≤ n} {π : Rep b hn} {f : ℝ → ℝ} {Jx : Type u_1}
      (hf : Normalized f) [Fintype Jx]
    (M : MoveFamily π Jx) (w : {w : W d n // M.Window hf w})
    (u : ℝ) (hu : u ∈ Icc (0 : ℝ) 1) (j : Jx),
    blockSum (M.block j) (M.at hf w u hu) = blockSum (M.block j) w.val + u * M.shift j)
    (h_move_local_quantiles : ∀ {d n : ℕ} {b : Reward d n} {hn : 1 ≤ n} {π : Rep b hn} {f : ℝ → ℝ} {Jx : Type u_1}
      (hf : Normalized f) [Fintype Jx]
    (M : MoveFamily π Jx) (w : {w : W d n // M.Window hf w})
    (u : ℝ) (hu : u ∈ Icc (0 : ℝ) 1) (j : Jx),
    letI : Fact (LogConcaveDensity f) := ⟨hf.1.1⟩
    let D := M.block j
    let z := M.at hf w u hu
    let e := exterior D w.val
    let e' := exterior D z
    K f D e' = K f D e ∧
      ∃ hz : localWeights D z ∈ Feasible f D e',
        ∀ τ : QuantileChart f D,
          (τ.fiber e' ⟨localWeights D z, hz⟩).2 =
            (τ.fiber e ⟨localWeights D w.val, w.property.1 j⟩).2)
    (cH : Ioo (0 : ℝ) 1) (hB : Balance cH) :
    ∃ κ : PairConstants, κ.aStar = 1/16 ∧ κ.pStar = 1/4 ∧ ProductiveBound cH κ := by
  obtain ⟨C, hC, hsmall⟩ := h_small_transfer hB
  -- Choose one regularity coefficient for the mass test and the three failure bounds.
  let cStar := min 1 (1 / (528 * C))
  have hcStar : 0 < cStar := lt_min zero_lt_one (by positivity)
  have hCstar : C * cStar ≤ 1 / 528 := by
    have hb : cStar ≤ 1 / (528 * C) := min_le_right _ _
    have h := (le_div_iff₀ (show 0 < 528 * C by positivity)).mp hb
    nlinarith only [h]
  let κ : PairConstants :=
    ⟨1/16, 1/4, cStar, by norm_num, by norm_num, hcStar,
      by norm_num, min_le_left _ _⟩
  refine ⟨κ, rfl, rfl, ?_⟩
  intro d n b hn f hf c G L hL hreg
  let : Fact (LogConcaveDensity f) := ⟨hf.1.1⟩
  let p := params cH κ L hL
  let rate := A_D hf.1 c G.P
  let t := transferTime hf.1 c G p
  let ε := p.eps
  let ξ := p.xi
  have hrate : 0 < rate := A_D_pos hf.1 c G.P
  have hLpos : 0 < L := zero_lt_one.trans_le hL
  have hε : 0 < ε := by change 0 < 1 / (32 * L); positivity
  have ht : 0 < t := div_pos hLpos hrate
  have hξ : C * ξ ≤ C * cStar := by
    apply mul_le_mul_of_nonneg_left _ hC.le
    exact (div_le_iff₀ hLpos).mpr (le_mul_of_one_le_right hcStar.le hL)
  obtain ⟨_, hδint, hδbound, hlaw⟩ := hsmall hf c G ξ hreg
  let U := U_success hf c G t
  obtain ⟨⟨τ⟩, _⟩ := h_stopped_transport hf c G
  have hU : MeasurableSet U := τ.measurable_U t
  let H : Set (Ωπ c) := {w | (1 / 8) * rate ≤ ψAt hf c (onPath c.val G.E) w}
  let B : Set (Ωπ c) := {w | ε * rate < pressureDiff hf c G w}
  let F : Set (Ωπ c) := Subtype.val '' {w : U | successOutput hf c G t w ∈ B}
  -- Apply the mass test at reciprocal parent rate and retain the initial pressure event.
  obtain ⟨hcap, _, htest⟩ := h_pressure_mass_test hf c G (1 / rate) (by positivity)
  have hexponent : -(1 / rate) * rate = -1 := by field_simp
  rw [hexponent] at htest
  have hexp : Real.exp (-1) ≤ (3 : ℝ) / 8 := by
    rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by norm_num)]
    linarith [Real.exp_one_gt_d9]
  have herror : (1 / rate) * (∫ w, pressureDiff hf c G w ∂Pπ c) ≤ 1/8 := by
    calc
      _ ≤ (1 / rate) * (C * ξ * rate) :=
        mul_le_mul_of_nonneg_left hδbound (by positivity)
      _ = C * ξ := by field_simp
      _ ≤ _ := by linarith
  have hmean : (1 : ℝ) / 2 ≤ ∫ w, min 1 ((1 / rate) *
      max 0 (ψAt hf c (onPath c.val G.E) w)) ∂Pπ c := by linarith
  have hH : (3 : ℝ) / 8 ≤ mass (Pπ c) H := mass_initial_pressure hf c G hcap hmean
  -- Markov bounds the initial difference failure by 32 C cStar.
  have hBmass : mass (Pπ c) B ≤ 32 * C * cStar := by
    calc
      _ ≤ (∫ w, pressureDiff hf c G w ∂Pπ c) / (ε * rate) :=
        mass_large_pressureDiff hf c G _ (mul_pos hε hrate) hδint
      _ ≤ (C * ξ * rate) / (ε * rate) :=
        div_le_div_of_nonneg_right hδbound (mul_pos hε hrate).le
      _ = _ := by
        change (C * (cStar / L) * rate) / ((1 / (32 * L)) * rate) = _
        field_simp
  have hlawError : C * t * ξ * rate = C * cStar := by
    change C * (L / rate) * (cStar / L) * rate = _
    field_simp
  -- Use the law with the whole space to bound stops and with B to bound terminal failures.
  have hstop : mass (Pπ c) Uᶜ ≤ C * cStar := by
    have hwhole := hlaw t ht univ MeasurableSet.univ
    have himage : Subtype.val '' {w : U | successOutput hf c G t w ∈ (univ : Set (Ωπ c))} = U := by
      ext w
      simp
    rw [himage, hlawError] at hwhole
    have hcompl : mass (Pπ c) U + mass (Pπ c) Uᶜ = mass (Pπ c) univ :=
      measureReal_add_measureReal_compl (μ := Pπ c) hU
    linarith only [(abs_le.mp hwhole).1, hcompl]
  have hF : mass (Pπ c) F ≤ 32 * C * cStar + C * cStar := by
    have hBm : MeasurableSet B := measurableSet_lt measurable_const (measurable_pressureDiff hf c G)
    have hterminal := hlaw t ht B hBm
    rw [hlawError] at hterminal
    have hterminal' : mass (Pπ c) F - mass (Pπ c) B ≤ C * cStar := (abs_le.mp hterminal).2
    linarith only [hterminal', hBmass]
  -- Outside the three failures, both difference tests hold and E starts above 2 aStar.
  have hgood : H ⊆ Productive hf c G p ∪ (Uᶜ ∪ (B ∪ F)) := by
    intro w hw
    by_cases hbad : w ∈ Uᶜ ∪ (B ∪ F)
    · exact Or.inr hbad
    · have hu : w ∈ U := by
        by_contra h
        exact hbad (Or.inl h)
      let z := successOutput hf c G t ⟨w, hu⟩
      have hδ₀ : pressureDiff hf c G w ≤ ε * rate :=
        le_of_not_gt fun h => hbad (Or.inr (Or.inl h))
      have hδ₁ : pressureDiff hf c G z ≤ ε * rate :=
        le_of_not_gt fun h => hbad (Or.inr (Or.inr ⟨⟨w, hu⟩, h, rfl⟩))
      have hεle : ε ≤ (1 : ℝ) / 32 := by
        change 1 / (32 * L) ≤ 1 / 32
        apply one_div_le_one_div_of_le (by norm_num)
        linarith
      -- Keep E's initial bound and deduce D's terminal bound from E's increase.
      have hend := endpoint_ψAt hf c G t ⟨w, hu⟩
        (fun N y v hv i => h_move_local_sum hf N y v hv i)
        (fun N y v hv i => (h_move_local_quantiles hf N y v hv i).1) 1
      have hE' : ψAt hf c (onPath c.val G.E) w ≤ ψAt hf c (onPath c.val G.E) z := by
        change ψAt hf c ((pairMove c.val G t).block 1) w ≤
          ψAt hf c ((pairMove c.val G t).block 1) z
        rw [hend]
        apply ((pressure_kernel hf (onPath c.val G.E)) _).1
        change blockSum (onPath c.val G.E) w.val ≤ blockSum (onPath c.val G.E) w.val + 1 * t
        simpa only [one_mul, le_add_iff_nonneg_right] using ht.le
      have hcut : ε * rate ≤ (1 / 32) * rate :=
        mul_le_mul_of_nonneg_right hεle hrate.le
      have hi : (1 / 8) * rate ≤ ψAt hf c (onPath c.val G.E) w := hw
      have hδ : -(ε * rate) ≤ ψAt hf c (onPath c.val G.D) z -
          ψAt hf c (onPath c.val G.E) z := (abs_le.mp hδ₁).1
      refine Or.inl ⟨hu, ?_, ?_, hδ₀, hδ₁⟩
      · change (1 / 16) * rate ≤ ψAt hf c (onPath c.val G.E) w
        linarith only [hi, hrate]
      · change (1 / 16) * rate ≤ ψAt hf c (onPath c.val G.D) z
        linarith only [hi, hE', hcut, hδ, hrate]
  let Q := Productive hf c G p
  have hUnion : mass (Pπ c) H ≤ mass (Pπ c) Q +
      (mass (Pπ c) Uᶜ + (mass (Pπ c) B + mass (Pπ c) F)) := by
    calc
      _ ≤ mass (Pπ c) (Q ∪ (Uᶜ ∪ (B ∪ F))) := measureReal_mono hgood
      _ ≤ mass (Pπ c) Q + mass (Pπ c) (Uᶜ ∪ (B ∪ F)) := measureReal_union_le _ _
      _ ≤ mass (Pπ c) Q + (mass (Pπ c) Uᶜ + mass (Pπ c) (B ∪ F)) :=
        add_le_add_right (measureReal_union_le _ _) _
      _ ≤ _ := add_le_add_right (add_le_add_right (measureReal_union_le _ _) _) _
  change (1 : ℝ) / 4 ≤ mass (Pπ c) Q
  linarith only [hH, hUnion, hstop, hBmass, hF, hCstar]

/-- The absolute constants in `prop:one` give the uniform single-pair productive probability. -/
theorem productive_pairs (cH : Ioo (0 : ℝ) 1) (hB : Balance cH) :
    ∃ κ : PairConstants, κ.aStar = 1/16 ∧ κ.pStar = 1/4 ∧ ProductiveBound cH κ :=
  productive_pairs_of_deps.{0} pressure_mass_test small_transfer stopped_transport
    move_local_sum move_local_quantiles cH hB

/-- The productive event in `eq:productive` is measurable for every admitted parameter choice. -/
theorem productive_measurable (hf : Normalized f) (c : Cell f b hn)
    (G : PairGeometry n) (p : Params) :
    MeasurableSet (Productive hf c G p) :=
  productive_measurable_of_deps stopped_transport successOutput_eq hf c G p

/-- The endpoint tests in `eq:productive` are equivalent to success and the three
pressure bounds throughout the transfer. -/
theorem productive_iff_all_time (hf : Normalized f) (c : Cell f b hn)
    (G : PairGeometry n) (p : Params) (w : Ωπ c) :
    letI : Fact (LogConcaveDensity f) := ⟨hf.1.1⟩
    let rate := A_D hf.1 c G.P
    let t := transferTime hf.1 c G p
    let M := pairMove c.val G t
    w ∈ Productive hf c G p ↔
      ∃ hw : w ∈ U_success hf c G t,
        ∀ u (hu : u ∈ Icc (0 : ℝ) 1),
          let pressure := fun j : Fin 2 =>
            let D := M.block j
            ψ hf D (exterior D w.val)
              ⟨blockSum D w.val + u * M.shift j, hw.choose.2 u hu j⟩
          p.constants.aStar * rate ≤ pressure 0 ∧
          p.constants.aStar * rate ≤ pressure 1 ∧
          |pressure 0 - pressure 1| ≤ p.eps * rate :=
  productive_iff_all_time_of_deps.{0} move_local_sum move_local_quantiles hf c G p w

end

end VarianceBound.Fluctuation
