module

public import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic.Lemma

@[expose] public section

open MeasureTheory
open scoped ENNReal

namespace VarianceBound

namespace OpenMathHelpers

/-- The interval between two points of
a convex set on the line has volume equal to their distance. -/
lemma convex_edist_le_volume {C : Set ℝ} (hC : Convex ℝ C)
    {x y : ℝ} (hx : x ∈ C) (hy : y ∈ C) :
    edist x y ≤ volume C := by
  -- The interval between the endpoints lies in C by convexity.
  have hsub : Set.uIcc x y ⊆ C := hC.ordConnected.uIcc_subset hx hy
  have hmono : volume (Set.uIcc x y) ≤ volume C := measure_mono hsub
  rw [edist_dist]
  calc
    ENNReal.ofReal (dist x y) = volume (Set.uIcc x y) := by
      rw [Real.volume_interval, Real.dist_eq, abs_sub_comm x y]
    _ ≤ volume C := hmono

/-- The distance between the two
interpolants is the weighted sum of the source distances. -/
lemma oriented_interpolation_edist_le_volume
    (A B C : Set ℝ) (a b : ℝ)
    (ha : 0 < a) (hb : 0 < b) (hC : Convex ℝ C)
    (h : ∀ x ∈ A, ∀ y ∈ B, a * x + b * y ∈ C)
    {x z y w : ℝ} (hx : x ∈ A) (hz : z ∈ A)
    (hy : y ∈ B) (hw : w ∈ B) (hxz : x ≤ z) (hyw : y ≤ w) :
    ENNReal.ofReal a * edist x z + ENNReal.ofReal b * edist y w ≤ volume C := by
  -- Interpolate the lower endpoints together and the upper endpoints together.
  have hp : a * x + b * y ∈ C := h x hx y hy
  have hq : a * z + b * w ∈ C := h z hz w hw
  have hd := OpenMathHelpers.convex_edist_le_volume hC hp hq
  -- Compute the distance between these interpolants using the endpoint order.
  have hdist :
      dist (a * x + b * y) (a * z + b * w) =
        a * dist x z + b * dist y w := by
    simp only [Real.dist_eq]
    rw [show a * x + b * y - (a * z + b * w) =
      -(a * (z - x) + b * (w - y)) by ring]
    have hzx : 0 ≤ z - x := sub_nonneg.mpr hxz
    have hwy : 0 ≤ w - y := sub_nonneg.mpr hyw
    have hsum : 0 ≤ a * (z - x) + b * (w - y) :=
      add_nonneg (mul_nonneg ha.le hzx) (mul_nonneg hb.le hwy)
    rw [abs_neg, abs_of_nonneg hsum,
      abs_of_nonpos (sub_nonpos.mpr hxz),
      abs_of_nonpos (sub_nonpos.mpr hyw)]
    ring
  rw [edist_dist, hdist] at hd
  rw [ENNReal.ofReal_add
      (mul_nonneg ha.le dist_nonneg) (mul_nonneg hb.le dist_nonneg),
    ENNReal.ofReal_mul ha.le, ENNReal.ofReal_mul hb.le] at hd
  simpa only [edist_dist] using hd

/-- The weighted distances of two source pairs
are bounded by the target volume. -/
lemma interpolation_edist_le_volume
    (A B C : Set ℝ) (a b : ℝ)
    (ha : 0 < a) (hb : 0 < b) (hC : Convex ℝ C)
    (h : ∀ x ∈ A, ∀ y ∈ B, a * x + b * y ∈ C)
    {x z y w : ℝ} (hx : x ∈ A) (hz : z ∈ A)
    (hy : y ∈ B) (hw : w ∈ B) :
    ENNReal.ofReal a * edist x z + ENNReal.ofReal b * edist y w ≤ volume C := by
  -- Order each source pair to select its minimum and maximum.
  rcases le_total x z with hxz | hzx
  · rcases le_total y w with hyw | hwy
    · exact OpenMathHelpers.oriented_interpolation_edist_le_volume
        A B C a b ha hb hC h hx hz hy hw hxz hyw
    · have H := OpenMathHelpers.oriented_interpolation_edist_le_volume
        A B C a b ha hb hC h hx hz hw hy hxz hwy
      rwa [edist_comm w y] at H
  · rcases le_total y w with hyw | hwy
    · have H := OpenMathHelpers.oriented_interpolation_edist_le_volume
        A B C a b ha hb hC h hz hx hy hw hzx hyw
      rwa [edist_comm z x] at H
    · have H := OpenMathHelpers.oriented_interpolation_edist_le_volume
        A B C a b ha hb hC h hz hx hw hy hzx hwy
      rwa [edist_comm z x, edist_comm w y] at H

/-- Lean reindexing for the supremum step. The extended
diameter is the supremum of distances indexed by pairs of points of the set. -/
lemma ediam_eq_pair_iSup (S : Set ℝ) :
    Metric.ediam S = ⨆ p : S × S, edist (p.1 : ℝ) (p.2 : ℝ) := by
  simp only [Metric.ediam, iSup_prod, iSup_subtype]

/-- Weighted supremum step. Move the weights inside the
suprema and apply the cited bound on the sum of two suprema. -/
lemma weighted_iSup_le {ι κ : Type*} (hι : Nonempty ι) (hκ : Nonempty κ)
    (c d k : ℝ≥0∞) (f : ι → ℝ≥0∞) (g : κ → ℝ≥0∞)
    (hfg : ∀ i j, c * f i + d * g j ≤ k) :
    c * (⨆ i, f i) + d * (⨆ j, g j) ≤ k := by
  let : Nonempty ι := hι
  let : Nonempty κ := hκ
  rw [ENNReal.mul_iSup, ENNReal.mul_iSup]
  exact ENNReal.iSup_add_iSup_le (f := fun i => c * f i) (g := fun j => d * g j) hfg

/-- Diameter step. Taking the two pairwise suprema in
equation (4) bounds the weighted diameters by the target volume. -/
lemma weighted_diam_le_volume
    (A B C : Set ℝ) (a b : ℝ)
    (ha : 0 < a) (hb : 0 < b)
    (hA : A.Nonempty) (hB : B.Nonempty) (hC : Convex ℝ C)
    (h : ∀ x ∈ A, ∀ y ∈ B, a * x + b * y ∈ C) :
    ENNReal.ofReal a * Metric.ediam A + ENNReal.ofReal b * Metric.ediam B ≤
      volume C := by
  have hAA : Nonempty (A × A) := by
    rcases hA with ⟨x, hx⟩
    exact ⟨(⟨x, hx⟩, ⟨x, hx⟩)⟩
  have hBB : Nonempty (B × B) := by
    rcases hB with ⟨y, hy⟩
    exact ⟨(⟨y, hy⟩, ⟨y, hy⟩)⟩
  -- Take the two independent suprema over the nonempty pair types.
  rw [OpenMathHelpers.ediam_eq_pair_iSup A,
    OpenMathHelpers.ediam_eq_pair_iSup B]
  apply OpenMathHelpers.weighted_iSup_le hAA hBB
  intro p q
  exact OpenMathHelpers.interpolation_edist_le_volume A B C a b ha hb hC h
    p.1.property p.2.property q.1.property q.2.property

end OpenMathHelpers

set_option linter.unusedVariables false in
/-- Convex interpolation bounds the
weighted volumes of two sets on the line. -/
theorem convex_target_volume (A B C : Set ℝ) (a b : ℝ)
    (ha : 0 < a) (hb : 0 < b) (hab : a + b = 1)
    (hA : A.Nonempty) (hB : B.Nonempty) (hC : Convex ℝ C)
    (h : ∀ x ∈ A, ∀ y ∈ B, a * x + b * y ∈ C) :
    ENNReal.ofReal a * volume A + ENNReal.ofReal b * volume B ≤ volume C := by
  -- Apply the cited real-line volume bound by diameter to each source set.
  calc
    ENNReal.ofReal a * volume A + ENNReal.ofReal b * volume B
        ≤ ENNReal.ofReal a * Metric.ediam A +
          ENNReal.ofReal b * Metric.ediam B := by
      exact add_le_add
        (mul_le_mul_of_nonneg_left (Real.volume_le_diam A) (by simp))
        (mul_le_mul_of_nonneg_left (Real.volume_le_diam B) (by simp))
    _ ≤ volume C :=
      OpenMathHelpers.weighted_diam_le_volume A B C a b ha hb hA hB hC h
