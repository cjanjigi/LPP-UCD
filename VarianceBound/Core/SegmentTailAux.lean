module

public import VarianceBound.Common.Lattice
import Mathlib.Algebra.Order.Archimedean.Real.Hom
import Mathlib.Geometry.Euclidean.Volume.Basic
import Mathlib.Geometry.Euclidean.Volume.MeasureSimplex
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Probability.Independence.Basic
import VarianceBound.Core.Survival
import VarianceBound.Fluctuation.Model.PathFacts
import VarianceBound.Proofs.Setting.PathFinite

@[expose] public section

open MeasureTheory Measure ProbabilityTheory Set
open scoped BigOperators ENNReal

namespace VarianceBound.Fluctuation

noncomputable section

variable {d n : ℕ} {f : ℝ → ℝ} {C₀ : ℝ}

/-- The whole coordinate box used for the segment maximum in `eq:Apriori`. -/
abbrev Cube (d n : ℕ) := V (BoxVertex d n)

/-- The product law on the coordinate box in `eq:Apriori`. -/
def cubeLaw (d n : ℕ) (f : ℝ → ℝ) : Measure (Cube d n) :=
  Measure.pi fun _ : BoxVertex d n => μf f

/-- A scored site lies in the coordinate box of `eq:Apriori`. -/
def cubeSite (x : Site d n) : BoxVertex d n :=
  ⟨x.val, fun j => Nat.le_of_lt <|
    (Finset.single_le_sum (f := x.val) (fun i _ => Nat.zero_le (x.val i))
      (Finset.mem_univ j)).trans_lt x.property⟩

/-- Restrict a cube field to the scored sites used in `eq:Apriori`. -/
def OnCube (w : Cube d n) : W d n :=
  fun x => w (cubeSite x)

/-- The fields on which all survival coordinates in `eq:Apriori` are positive. -/
abbrev CubePositive (d n : ℕ) (f : ℝ → ℝ) [Fact (LogConcaveDensity f)] :=
  {w : Cube d n // ∀ x : BoxVertex d n, 0 < Q f (w x)}

/-- The cube law on the positive-survival carrier of `eq:Apriori`. -/
def cubePositiveLaw (d n : ℕ) (f : ℝ → ℝ) [Fact (LogConcaveDensity f)] :
    Measure (CubePositive d n f) :=
  (cubeLaw d n f).comap Subtype.val

/-- A segment in `eq:Apriori` has an eligible length and stays in the cube
at all scored vertices. -/
structure Segment (d n : ℕ) (C₀ : ℝ) where
  /-- Step count, bounded using the level of the last scored vertex. -/
  m : Fin (d * n + 2)
  /-- Starting vertex in the cube. -/
  start : BoxVertex d n
  /-- The up-right segment from its start. -/
  path : Path start.val m.val
  /-- The segment meets the common logarithmic cutoff. -/
  eligible : C₀ * Real.log (n : ℝ) ≤ m.val
  /-- The cube contains each scored vertex. -/
  scored : ∀ i : Fin m.val, ∀ j, path.vertex i.castSucc j ≤ n

instance : Fintype (Segment d n C₀) := by
  letI (m : Fin (d * n + 2)) (x : BoxVertex d n) : Fintype (Path x.val m.val) :=
    letI := Path.finite_provider (x := x.val) (n := m.val)
    Fintype.ofFinite _
  exact Fintype.ofInjective
    (fun s : Segment d n C₀ =>
      (⟨s.m, ⟨s.start, s.path⟩⟩ :
        Σ m : Fin (d*n+2), Σ x : BoxVertex d n, Path x.val m.val))
    (by intro a b h; cases a; cases b; cases h; rfl)

/-- A straight path of length `n` makes the eligible family in `eq:Apriori` nonempty. -/
theorem segment_nonempty (hd : 2 ≤ d) (he : EligibleLengths C₀ n) :
    Nonempty (Segment d n C₀) := by
  let j : Fin d := ⟨0, by omega⟩
  let x : BoxVertex d n := ⟨0, fun _ => Nat.zero_le n⟩
  have hnd : n ≤ d * n := by
    simpa only [one_mul] using Nat.mul_le_mul_right n (show 1 ≤ d by omega)
  let p : Path x.val n :=
    { vertex := fun i => Pi.single j i.val
      start := by simp [x]
      step := by
        intro i
        exact ⟨j, by rw [← Pi.single_add]; rfl⟩ }
  refine ⟨⟨⟨n, by omega⟩, x, p, he.2, fun i k => ?_⟩⟩
  change (Pi.single j i.val : Vertex d) k ≤ n
  by_cases h : k = j
  · subst k
    simpa only [Pi.single_eq_same] using i.isLt.le
  · rw [Pi.single_eq_of_ne h]
    exact Nat.zero_le n

/-- The maximum of the eligible segment rates in `eq:Apriori` on positive-survival fields. -/
def SegMax [Fact (LogConcaveDensity f)] (hd : 2 ≤ d) (he : EligibleLengths C₀ n)
    (w : CubePositive d n f) : ℝ :=
  ((Finset.univ : Finset (Segment d n C₀)).image fun s =>
    2 * (s.m.val : ℝ) /
      ∑ i : Fin s.m.val, Q f (w.val ⟨s.path.vertex i.castSucc, s.scored i⟩)).max'
    ((Finset.univ_nonempty_iff.mpr (segment_nonempty hd he)).image _)

private theorem cube_coordinate_law [Fact (LogConcaveDensity f)]
    {I : Type*} [Fintype I] {e : I → BoxVertex d n} (hinj : Function.Injective e) :
    (cubeLaw d n f).map (fun w i => w (e i)) = Measure.pi (fun _ : I => μf f) := by
  -- Use the distinct-coordinate argument of the finite-field law.
  have hi := (iIndepFun_pi (μ := fun _ : BoxVertex d n => μf f)
    (X := fun _ x => x) (fun _ => aemeasurable_id)).precomp hinj
  have hm (i : I) : AEMeasurable (fun w : Cube d n => w (e i)) (cubeLaw d n f) :=
    (measurable_pi_apply (e i)).aemeasurable
  unfold cubeLaw at hm ⊢
  rw [(iIndepFun_iff_map_fun_eq_pi_map hm).mp hi]
  simp only [(measurePreserving_eval (fun _ : BoxVertex d n => μf f) _).map_eq]

/-- The restriction in `eq:Apriori` has the scored product law, using the independent
coordinate argument of `box_law`. -/
theorem cube_restriction (hf : LogConcaveDensity f) :
    (cubeLaw d n f).map OnCube = (μ f : Measure (W d n)) := by
  let _ : Fact (LogConcaveDensity f) := ⟨hf⟩
  exact cube_coordinate_law (fun _ _ h => Subtype.ext (congrArg (fun x : BoxVertex d n => x.val) h))

/-- The survival coordinate used in `survival_uniform` is measurable. -/
theorem measurable_Q [Fact (LogConcaveDensity f)] : Measurable (Q f) :=
  (show Antitone (Q f) from fun _ _ h => measureReal_mono (Ioi_subset_Ioi h)).measurable

/-- The positive-survival domain of the maximum in `eq:Apriori` is measurable. -/
theorem measurableSet_cubePositive [Fact (LogConcaveDensity f)] :
    MeasurableSet {w : Cube d n | ∀ x, 0 < Q f (w x)} := by
  rw [show {w : Cube d n | ∀ x, 0 < Q f (w x)} =
      ⋂ x : BoxVertex d n, {w : Cube d n | 0 < Q f (w x)} by ext w; simp]
  exact MeasurableSet.iInter fun x =>
    measurableSet_lt measurable_const (measurable_Q.comp (measurable_pi_apply x))

private theorem ae_cubePositive [hf : Fact (LogConcaveDensity f)] :
    ∀ᵐ w ∂cubeLaw d n f, ∀ x : BoxVertex d n, 0 < Q f (w x) := by
  rw [ae_all_iff]
  intro x
  have he := measurePreserving_eval (fun _ : BoxVertex d n => μf f) x
  have hQ : MeasurePreserving (Q f) (μf f) (volume.restrict (Ioo (0 : ℝ) 1)) :=
    ⟨measurable_Q, survival_uniform hf.out⟩
  exact (hQ.comp he).quasiMeasurePreserving.ae
    ((ae_restrict_mem measurableSet_Ioo).mono fun _ h => h.1)

/-- The positive-survival domain in `eq:Apriori` has full cube mass by `survival_uniform`. -/
theorem cubePositive_full [Fact (LogConcaveDensity f)] :
    cubeLaw d n f {w | ∀ x, 0 < Q f (w x)} = 1 := by
  have : IsProbabilityMeasure (cubeLaw d n f) :=
    inferInstanceAs (IsProbabilityMeasure (Measure.pi fun _ : BoxVertex d n => μf f))
  rw [← measure_univ (μ := cubeLaw d n f)]
  exact measure_congr (ae_cubePositive.mono fun _ h => iff_of_true h (mem_univ _))

/-- Inclusion of positive-survival fields in `eq:Apriori` preserves the cube law. -/
theorem cubePositive_inclusion [Fact (LogConcaveDensity f)] :
    MeasurePreserving (Subtype.val : CubePositive d n f → Cube d n)
      (cubePositiveLaw d n f) (cubeLaw d n f) := by
  refine ⟨measurable_subtypeVal, ?_⟩
  exact (map_comap_subtypeVal measurableSet_cubePositive (cubeLaw d n f)).trans
    (restrict_eq_self_of_ae_mem ae_cubePositive)

instance [Fact (LogConcaveDensity f)] : IsProbabilityMeasure (cubePositiveLaw d n f) where
  measure_univ := by
    have h := congrArg (fun μ : Measure (Cube d n) => μ univ)
      (cubePositive_inclusion (d := d) (n := n) (f := f)).map_eq
    rw [map_apply measurable_subtypeVal MeasurableSet.univ, preimage_univ] at h
    exact h.trans (measure_univ (μ := Measure.pi fun _ : BoxVertex d n => μf f))

/-- The positive cube in `eq:Apriori` pushes forward to the original scored law
used to define strict cells. -/
theorem cubePositive_restriction [hf : Fact (LogConcaveDensity f)] :
    (cubePositiveLaw d n f).map (OnCube ∘ Subtype.val) = (μ f : Measure (W d n)) := by
  have hOn : Measurable (OnCube : Cube d n → W d n) :=
    measurable_pi_iff.mpr fun x => measurable_pi_apply (cubeSite x)
  rw [← map_map hOn measurable_subtypeVal, cubePositive_inclusion.map_eq,
    cube_restriction hf.out]

/-- The scored survival coordinates of a fixed segment in `eq:Apriori` have independent
uniform laws, by `path_level`, the finite-field law, and `survival_uniform`. -/
theorem segment_survival_law [hf : Fact (LogConcaveDensity f)] (s : Segment d n C₀) :
    MeasurePreserving
      (fun (w : CubePositive d n f) i =>
        Q f (w.val ⟨s.path.vertex i.castSucc, s.scored i⟩))
      (cubePositiveLaw d n f)
      (Measure.pi fun _ : Fin s.m.val => volume.restrict (Ioo (0 : ℝ) 1)) := by
  let e (i : Fin s.m.val) : BoxVertex d n := ⟨s.path.vertex i.castSucc, s.scored i⟩
  have he : Function.Injective e := by
    intro i j h
    have hlevel := congrArg (fun x : BoxVertex d n => level x.val) h
    change level (s.path.vertex i.castSucc) = level (s.path.vertex j.castSucc) at hlevel
    rw [path_level, path_level, Fin.val_castSucc, Fin.val_castSucc] at hlevel
    exact Fin.ext (Nat.add_left_cancel hlevel)
  have hcoord : MeasurePreserving (fun (w : Cube d n) i => w (e i))
      (cubeLaw d n f) (Measure.pi fun _ : Fin s.m.val => μf f) :=
    ⟨measurable_pi_iff.mpr fun i => measurable_pi_apply (e i), cube_coordinate_law he⟩
  have hQ : MeasurePreserving (Q f) (μf f) (volume.restrict (Ioo (0 : ℝ) 1)) :=
    ⟨measurable_Q, survival_uniform hf.out⟩
  exact ((measurePreserving_pi _ _ (fun _ : Fin s.m.val => hQ)).comp hcoord).comp
    cubePositive_inclusion

open Affine Affine.Simplex EuclideanGeometry WithLp
open scoped RealInnerProductSpace

private abbrev E (m : ℕ) := EuclideanSpace ℝ (Fin m)

private theorem smul_euclideanSingle {m : ℕ} (j : Fin m) (a b : ℝ) :
    a • EuclideanSpace.single j b = EuclideanSpace.single j (a * b) := by
  ext i
  simp [EuclideanSpace.single]

private def coordinateSimplex (m : ℕ) {a : ℝ} (ha : 0 < a) : Simplex ℝ (E m) m where
  points := Fin.cons 0 fun i => EuclideanSpace.single i a
  independent := by
    classical
    rw [affineIndependent_iff_linearIndependent_vsub ℝ _ 0]
    have hs : LinearIndependent ℝ (fun i : Fin m => EuclideanSpace.single i a) := by
      have h := (EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin m)).linearIndependent
      have hscaled := h.units_smul (fun _ => Units.mk0 a ha.ne')
      change LinearIndependent ℝ (fun i : Fin m => a • EuclideanSpace.single i 1) at hscaled
      simpa only [smul_euclideanSingle, mul_one] using hscaled
    let e (i : {x : Fin (m + 1) // x ≠ 0}) := i.val.pred i.property
    have he : Function.Injective e := by
      intro i j h
      apply Subtype.ext
      simpa [e] using congrArg Fin.succ h
    have hv (i : {x : Fin (m + 1) // x ≠ 0}) :
        (Fin.cons (α := fun _ : Fin (m + 1) => E m) 0 (fun j => EuclideanSpace.single j a) i.val) - 0 =
          EuclideanSpace.single (e i) a := by
      rw [sub_zero]
      exact congrArg (Fin.cons (α := fun _ : Fin (m + 1) => E m) 0 (fun j => EuclideanSpace.single j a))
        (Fin.succ_pred i.val i.property).symm
    simp_rw [vsub_eq_sub, Fin.cons_zero, hv]
    exact hs.comp e he

private theorem coordinateSimplex_zero (m : ℕ) {a : ℝ} (ha : 0 < a) :
    (coordinateSimplex m ha).points 0 = 0 := rfl

private theorem coordinateSimplex_succ (m : ℕ) {a : ℝ} (ha : 0 < a) (i : Fin m) :
    (coordinateSimplex m ha).points i.succ = EuclideanSpace.single i a := rfl

private def zeroPad (m : ℕ) : E m →ₗᵢ[ℝ] E (m + 1) := by
  let L : E m →ₗ[ℝ] E (m + 1) :=
    { toFun := fun v => toLp 2 (Fin.snoc (ofLp v) 0)
      map_add' := by
        intro u v
        ext j
        exact Fin.lastCases (by simp) (fun i => by simp) j
      map_smul' := by
        intro a u
        ext j
        exact Fin.lastCases (by simp) (fun i => by simp) j }
  refine L.isometryOfInner fun u v => ?_
  simp [L, PiLp.inner_apply, Fin.sum_univ_castSucc]

private theorem zeroPad_single (m : ℕ) (i : Fin m) (a : ℝ) :
    zeroPad m (EuclideanSpace.single i a) = EuclideanSpace.single i.castSucc a := by
  ext j
  change Fin.snoc (α := fun _ : Fin (m + 1) => ℝ) (Pi.single i a) 0 j =
    (Pi.single i.castSucc a : Fin (m + 1) → ℝ) j
  refine Fin.lastCases ?_ (fun k => ?_) j
  · simp
  · simp [Pi.single_apply]

private theorem coordinateSimplex_volume (m : ℕ) {a : ℝ} (ha : 0 < a) :
    (coordinateSimplex m ha).volume = a ^ m / m.factorial := by
  induction m with
  | zero => simp
  | succ m ih =>
    let s := coordinateSimplex (m + 1) ha
    let i := Fin.last (m + 1)
    let face := s.faceOpposite i
    let p := (zeroPad m).toAffineIsometry
    let base := (coordinateSimplex m ha).map p.toAffineMap p.injective
    -- The opposite face has the zero-padded vertices of the smaller simplex.
    have hrange : Set.range face.points = Set.range base.points := by
      change Set.range (s.faceOpposite i).points = Set.range base.points
      rw [range_faceOpposite_points]
      ext x
      constructor
      · rintro ⟨j, hj, rfl⟩
        have hj' : j ≠ Fin.last (m + 1) := by simpa [i] using hj
        obtain ⟨k, rfl⟩ := Fin.eq_castSucc_of_ne_last hj'
        refine ⟨k, ?_⟩
        refine Fin.cases ?_ (fun l => ?_) k
        · simp [base, s, p, coordinateSimplex_zero]
        · rw [Fin.castSucc_succ]
          simpa [base, s, p, coordinateSimplex_succ] using zeroPad_single m l a
      · rintro ⟨k, rfl⟩
        refine ⟨k.castSucc, by simp [i], ?_⟩
        refine Fin.cases ?_ (fun l => ?_) k
        · simp [base, s, p, coordinateSimplex_zero]
        · rw [Fin.castSucc_succ]
          simpa [base, s, p, coordinateSimplex_succ] using (zeroPad_single m l a).symm
    have hvolume : face.volume = (coordinateSimplex m ha).volume := by
      rw [← volume_map (coordinateSimplex m ha) p]
      simp only [volume_eq_euclideanHausdorffMeasure_real_closedInterior,
        ← convexHull_eq_closedInterior, hrange, base, Nat.add_sub_cancel]
    -- The last axis is perpendicular to the face through the origin.
    have hzero : (0 : E (m + 1)) ∈ affineSpan ℝ (Set.range face.points) := by
      apply subset_affineSpan ℝ
      rw [hrange]
      exact ⟨0, by simp [base, p, coordinateSimplex_zero]⟩
    let L := (EuclideanSpace.basisFun (Fin (m + 1)) ℝ).toBasis.coord (Fin.last m)
    have hL (v : E (m + 1)) : L v = v (Fin.last m) := rfl
    have hspan : affineSpan ℝ (Set.range face.points) ≤ L.ker.toAffineSubspace := by
      apply affineSpan_le.mpr
      change Set.range (s.faceOpposite i).points ⊆ _
      rw [range_faceOpposite_points]
      rintro _ ⟨j, hj, rfl⟩
      change L (s.points j) = 0
      rw [hL]
      revert hj
      refine Fin.cases ?_ (fun k => ?_) j
      · intro _
        simp [s, coordinateSimplex_zero]
      · intro hk
        rw [coordinateSimplex_succ]
        rw [EuclideanSpace.single, PiLp.single_apply, ite_eq_right]
        intro h
        exact (hk (by simp [i, h])).elim
    have htop : s.points i = EuclideanSpace.single (Fin.last m) a := by
      exact coordinateSimplex_succ (m + 1) ha (Fin.last m)
    have hfoot : s.altitudeFoot i = 0 := by
      rw [altitudeFoot, orthogonalProjectionSpan]
      apply coe_orthogonalProjection_eq_iff_mem.mpr
      refine ⟨hzero, ?_⟩
      rw [vsub_eq_sub, sub_zero, htop, Submodule.mem_orthogonal]
      intro v hv
      have hv' := AffineSubspace.direction_le hspan hv
      rw [Submodule.toAffineSubspace_direction] at hv'
      change L v = 0 at hv'
      rw [hL] at hv'
      simp [EuclideanSpace.inner_single_right, hv']
    have hheight : s.height i = a := by
      rw [height, hfoot, htop, dist_zero_right]
      simp [EuclideanSpace.single, PiLp.norm_single, abs_of_pos ha]
    rw [show coordinateSimplex (m + 1) ha = s from rfl, volume_eq s i, hheight,
      show s.faceOpposite i = face from rfl, hvolume, ih, Nat.factorial_succ, Nat.cast_mul,
      pow_succ]
    ring

private theorem mem_coordinateSimplex {m : ℕ} {a : ℝ} (ha : 0 < a)
    {u : Fin m → ℝ} (hu : ∀ i, 0 ≤ u i) (hs : ∑ i, u i ≤ a) :
    toLp 2 u ∈ (coordinateSimplex m ha).closedInterior := by
  let w : Fin (m + 1) → ℝ := Fin.cons (1 - ∑ i, u i / a) (fun i => u i / a)
  have hsum : ∑ i, u i / a ≤ 1 := by
    rw [← Finset.sum_div]
    exact (div_le_one ha).mpr hs
  have hnonneg : ∀ i, 0 ≤ w i :=
    Fin.cases (sub_nonneg.mpr hsum) (fun i => div_nonneg (hu i) ha.le)
  have hw : ∑ i, w i = 1 := by rw [Fin.sum_univ_succ]; simp [w]
  have hcomb : Finset.univ.affineCombination ℝ (coordinateSimplex m ha).points w =
      toLp 2 u := by
    rw [Finset.affineCombination_eq_linear_combination _ _ _ hw]
    ext i
    simp [Fin.sum_univ_succ, coordinateSimplex_zero, coordinateSimplex_succ,
      EuclideanSpace.single, Pi.single_apply, w, mul_ite,
      div_mul_cancel₀ _ ha.ne']
  rw [← hcomb, affineCombination_mem_closedInterior_iff hw]
  intro i
  exact ⟨hnonneg i, hw ▸ Finset.single_le_sum (fun j _ => hnonneg j) (Finset.mem_univ i)⟩

/-- The restricted-cube simplex estimate in `eq:Apriori`, using
`Affine.Simplex.volume_eq_volume_real_closedInterior`. -/
theorem uniform_sum_lt_le_simplex (m : ℕ) {a : ℝ} (ha : 0 < a) :
    (Measure.pi fun _ : Fin m => volume.restrict (Ioo (0 : ℝ) 1))
        {u : Fin m → ℝ | ∑ i, u i < a} ≤ ENNReal.ofReal (a ^ m / m.factorial) := by
  let s := coordinateSimplex m ha
  have hm : MeasurableSet {u : Fin m → ℝ | ∑ i, u i < a} :=
    measurableSet_lt (Finset.measurable_sum _ fun i _ => measurable_pi_apply i) measurable_const
  rw [← Measure.restrict_pi_pi, ← volume_pi, restrict_apply hm]
  -- Contain the intersection with the unit cube in the full coordinate simplex.
  have hsub : {u : Fin m → ℝ | ∑ i, u i < a} ∩ univ.pi (fun _ => Ioo 0 1) ⊆
      toLp 2 ⁻¹' s.closedInterior := by
    intro u hu
    exact mem_coordinateSimplex ha (fun j => ((mem_univ_pi.mp hu.2) j).1.le) hu.1.le
  refine (measure_mono hsub).trans_eq ?_
  rw [(PiLp.volume_preserving_toLp (Fin m)).measure_preimage
      s.measurableSet_closedInterior.nullMeasurableSet,
    ← coordinateSimplex_volume m ha,
    volume_eq_volume_real_closedInterior (by simp)]
  exact (ofReal_measureReal
    (s.isCompact_closedInterior.measure_lt_top.ne)).symm

end
end VarianceBound.Fluctuation
