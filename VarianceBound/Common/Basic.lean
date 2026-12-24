module

public import VarianceBound.Fluctuation.Frozen.Setting.LogConcaveDensity
public import VarianceBound.Fluctuation.Frozen.Results.DensityNorm
public import Mathlib.Topology.Algebra.Module.Equiv.Prod
public import Mathlib.Topology.EMetricSpace.Weak

@[expose] public section

open MeasureTheory Measure Set
open scoped ENNReal NNReal

namespace VarianceBound

/-- Real coordinate fields, with finiteness
required by consumers that use their product Lebesgue measure. -/
abbrev V (I : Type*) := I → ℝ

/-- The real mass of an event of a finite measure. -/
abbrev mass {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsFiniteMeasure μ]
    (H : Set X) : ℝ :=
  (μ H).toReal

/-- The extended nonnegative Lebesgue integral. -/
noncomputable abbrev LInt {X : Type*} [MeasureSpace X] (p : X → ℝ≥0∞) : ℝ≥0∞ :=
  ∫⁻ x, p x

/-- The essential peak along the first coordinate. -/
noncomputable def Peak {Y : Type*} (p : ℝ × Y → ℝ≥0∞) (y : Y) : ℝ≥0∞ :=
  essSup (fun s : ℝ => p (s, y)) volume

/-- A strictly positive finite truncation height. -/
abbrev Height := {M : ℝ≥0∞ // 0 < M ∧ M < ⊤}

/-- Truncate at the height and rescale to the unit interval. -/
noncomputable def normLevel (f : ℝ → ℝ≥0∞) (M : Height) (x : ℝ) : ℝ :=
  (min (f x) M.val / M.val).toReal

/-- The strict superlevel set of a real function on the line. -/
def above (f : ℝ → ℝ) (t : ℝ) : Set ℝ :=
  {x | t < f x}

/-- The Lebesgue length of a strict superlevel set. -/
noncomputable def levelLength (f : ℝ → ℝ) (t : ℝ) : ℝ≥0∞ :=
  volume (above f t)

/-- The one-dimensional interpolation
hypotheses with convex target levels. -/
def PLHyp (f g h : ℝ → ℝ≥0∞) (a b : ℝ) : Prop :=
  Measurable f ∧ Measurable g ∧ Measurable h ∧
    0 < a ∧ 0 < b ∧ a + b = 1 ∧ (∀ c, Convex ℝ {x | c < h x}) ∧
    ∀ x y, f x ^ a * g y ^ b ≤ h (a * x + b * y)

/-- sec:comparison. A pointwise measurable density of unit
Lebesgue mass. Log-concavity is a separate premise. -/
structure PDF (X : Type*) [MeasureSpace X] where
  /-- sec:comparison. The pointwise extended nonnegative density. -/
  density : X → ℝ≥0∞
  /-- The representative is measurable. -/
  measurable_density : Measurable density
  /-- The Lebesgue integral of the density is one. -/
  unit_mass : LInt density = 1

/-- A PDF acts as its pointwise representative. -/
instance {X : Type*} [MeasureSpace X] : CoeFun (PDF X) (fun _ => X → ℝ≥0∞) :=
  ⟨PDF.density⟩

/-- The law of a Lebesgue density. -/
noncomputable def PDF.law {X : Type*} [MeasureSpace X] (p : PDF X) : Measure X :=
  volume.withDensity p.density

/-- The law of a unit-mass density is a probability measure. -/
instance {X : Type*} [MeasureSpace X] (p : PDF X) : IsProbabilityMeasure p.law where
  measure_univ := by simpa [PDF.law, withDensity_apply] using p.unit_mass

/-- sec:comparison. Squared Hellinger distance. -/
noncomputable def H2 {X : Type*} [MeasureSpace X] (p q : PDF X) : ℝ :=
  1 - (∫⁻ x, (p x * q x) ^ (1 / 2 : ℝ)).toReal

/-- sec:comparison. Half the full variation, expressed by
the extended distance of the density values before taking the real value. -/
noncomputable def TV {X : Type*} [MeasureSpace X] (p q : PDF X) : ℝ :=
  ((∫⁻ x, edist (p x) (q x)) / 2).toReal

/-- The density obtained by integrating
out the second coordinate against its Lebesgue measure. -/
noncomputable def marginalPDF {X Y : Type*} [MeasureSpace X] [MeasureSpace Y]
    [SFinite (volume : Measure Y)] (p : PDF (X × Y)) : PDF X where
  density x := ∫⁻ y, p (x, y)
  measurable_density := p.measurable_density.lintegral_prod_right'
  unit_mass := (lintegral_prod p.density p.measurable_density.aemeasurable).symm.trans p.unit_mass

/-- eq:A. The direction is normalized by the linear chart:
a unit change in its first coordinate is exactly the given vector. -/
structure Direction (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X] where
  /-- The number of residual coordinates in the translation chart. -/
  dim : ℕ
  /-- eq:A. The vector used for a unit shift. -/
  vec : X
  /-- eq:A. The chart splits the shift coordinate from the residual field. -/
  chart : X ≃L[ℝ] ℝ × V (Fin dim)
  /-- The unit shift becomes a unit increment in the first coordinate. -/
  chart_vec : chart vec = (1, 0)

/-- eq:peak. Translation in the first coordinate
of a sum and residual record. -/
noncomputable def sumDirection {I : Type*} [Fintype I] : Direction (ℝ × V I) where
  dim := Fintype.card I
  vec := (1, 0)
  chart := (ContinuousLinearEquiv.refl ℝ ℝ).prodCongr
    (ContinuousLinearEquiv.piCongrLeft ℝ (fun _ : Fin (Fintype.card I) => ℝ)
      (Fintype.equivFin I))
  chart_vec := by simp

section Translation

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [MeasureSpace X] [BorelSpace X] [IsAddHaarMeasure (volume : Measure X)]

/-- eq:A. A shift by v pulls the density back along x ↦ x - v. -/
noncomputable def translate (p : PDF X) (v : X) : PDF X where
  density x := p (x - v)
  measurable_density := p.measurable_density.comp (measurable_id.sub_const v)
  unit_mass := (MeasureTheory.lintegral_sub_right_eq_self p.density v).trans p.unit_mass

/-- eq:A. Variation after shifting by t in the given direction. -/
noncomputable def U (p : PDF X) (v : Direction X) (t : ℝ) : ℝ :=
  TV p (translate p (t • v.vec))

/-- eq:H. The extended smoothed translation distance.
The integration variable belongs to the positive half-line. -/
noncomputable def B (p : PDF X) (v : Direction X) : ℝ≥0∞ :=
  ∫⁻ t : Ioi (0 : ℝ), ENNReal.ofReal
    (H2 p (translate p (t.val • v.vec)) * t.val ^ (-3 / 2 : ℝ))
      ∂(volume.comap (Subtype.val : Ioi (0 : ℝ) → ℝ))

end Translation

end VarianceBound

namespace VarianceBound.Fluctuation

/-- sec:condition. A log-concave density with open positivity interval. -/
def OpenDensity (f : ℝ → ℝ) : Prop :=
  LogConcaveDensity f ∧ IsOpen {x | 0 < f x}

/-- thm:lc. An open-support density with Lebesgue essential bound one. -/
def Normalized (f : ℝ → ℝ) : Prop :=
  OpenDensity f ∧ densityNorm (ENNReal.ofReal ∘ f) = 1

/-- sec:setting. The one-site law of the lattice field. -/
noncomputable def μf (f : ℝ → ℝ) : Measure ℝ :=
  volume.withDensity (ENNReal.ofReal ∘ f)

/-- Log-concave probability densities induce probability laws. -/
instance {f : ℝ → ℝ} [hf : Fact (LogConcaveDensity f)] : IsProbabilityMeasure (μf f) where
  measure_univ := by
    rw [μf, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    exact (ofReal_integral_eq_lintegral_ofReal hf.out.2.2.1 (ae_of_all _ hf.out.2.1)).symm.trans
      (by rw [hf.out.2.2.2.1, ENNReal.ofReal_one])

/-- eq:small. The survival probability at a real threshold. -/
noncomputable def Q (f : ℝ → ℝ) [Fact (LogConcaveDensity f)] (x : ℝ) : ℝ :=
  mass (μf f) (Ioi x)

end VarianceBound.Fluctuation
