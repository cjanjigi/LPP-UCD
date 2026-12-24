module

public import VarianceBound.Fluctuation.Frozen.Results.HasDensityBound
public import VarianceBound.Fluctuation.Frozen.Setting.F
public import VarianceBound.Fluctuation.Frozen.Setting.IIDWeights
import Mathlib.MeasureTheory.Measure.RegularityCompacts
import Mathlib.Topology.UniformSpace.Uniformizable
import VarianceBound.Fluctuation.Model.PathFacts
import VarianceBound.Fluctuation.Model.ProductLaw
import VarianceBound.Proofs.Setting.PathFinite
import VarianceBound.Proofs.Setting.PathGeometry

@[expose] public section

open MeasureTheory Measure ProbabilityTheory Set
open scoped ENNReal BigOperators

namespace VarianceBound.Fluctuation

noncomputable section

private def originSite (d : ℕ) : Site d 1 := ⟨0, by simp [level]⟩

/-- In `F-reward`, the index-zero term is common to every path and the other
scored sites belong to the tail of the level-one cut. -/
private theorem Fbox_eq_origin_add {d k : ℕ} (b : Reward d (k + 1))
    (hb : ∃ z, b z ≠ ⊥) (hcut : 1 ≤ k + 1) :
    ∃ R : Tail d 1 (k + 1) → ℝ, Measurable R ∧
      ∀ w, Fbox b hb w = (Cut 1 (k + 1) hcut w).1 (originSite d) +
        R (Cut 1 (k + 1) hcut w).2 := by
  classical
  let Admitted := {π : Path (0 : Vertex d) (k + 1) // b π.endpoint ≠ ⊥}
  let : Finite (Path (0 : Vertex d) (k + 1)) := Path.finite_provider
  let : Fintype Admitted := Fintype.ofFinite _
  -- A finite-reward endpoint is reachable, so the maximum has a nonempty index set.
  let : Nonempty Admitted := by
    obtain ⟨z, hz⟩ := hb
    obtain ⟨π, hπ⟩ := path_exists (x := (0 : Vertex d)) (y := z.val)
      (fun i => Nat.zero_le (z.val i)) (by simpa [level] using z.property)
    exact ⟨⟨π, by rwa [show π.endpoint = z from Subtype.ext hπ]⟩⟩
  -- The level formula puts each positive scored index in the tail.
  let tailSite (π : Admitted) (i : Fin k) : {x : Site d (k + 1) // 1 ≤ level x.val} :=
    ⟨π.val.scoredSite i.succ, by
      change 1 ≤ level (π.val.vertex i.succ.castSucc)
      rw [path_level, show level (0 : Vertex d) = 0 by simp [level]]
      simp⟩
  let tailScore (π : Admitted) (v : Tail d 1 (k + 1)) : ℝ :=
    (∑ i, v (tailSite π i)) + (b π.val.endpoint).unbot π.property
  let R := Finset.univ.sup' Finset.univ_nonempty tailScore
  refine ⟨R, ?_, ?_⟩
  · -- Each tail score is measurable, and the maximum is finite.
    change Measurable (Finset.univ.sup' Finset.univ_nonempty tailScore)
    apply Finset.measurable_sup'
    intro π _
    exact (Finset.measurable_sum _ fun i _ =>
      measurable_pi_apply (tailSite π i)).add_const _
  · -- Split off the origin and move its common value outside the maximum.
    intro w
    have horigin (π : Admitted) : w (π.val.scoredSite 0) =
        (Cut 1 (k + 1) hcut w).1 (originSite d) := by
      change w (π.val.scoredSite 0) = w ⟨0, _⟩
      exact congrArg w (Subtype.ext π.val.start)
    change (⨆ π : Admitted, (∑ i, w (π.val.scoredSite i)) +
      (b π.val.endpoint).unbot π.property) = _
    dsimp only [R]
    rw [← Finset.sup'_univ_eq_ciSup, Finset.sup'_apply, Finset.add_sup']
    apply congrArg (Finset.univ.sup' Finset.univ_nonempty)
    funext π
    rw [Fin.sum_univ_succ, horigin, add_assoc]
    rfl

/-- The translated densities in the final step of `thm:lc` average to a density
of the sum, with the same essential cap. The remainder law may be a point mass. -/
private theorem add_law_density {g : ℝ → ℝ≥0∞} (hg : Measurable g)
    (ν : Measure ℝ) [IsProbabilityMeasure ν] :
    ∃ q : ℝ → ℝ≥0∞, Measurable q ∧
      ((volume.withDensity g).prod ν).map (fun z : ℝ × ℝ => z.1 + z.2) =
        volume.withDensity q ∧ densityNorm q ≤ densityNorm g := by
  let q (t : ℝ) : ℝ≥0∞ := ∫⁻ r, g (t - r) ∂ν
  have htranslate : Measurable (fun z : ℝ × ℝ => g (z.1 - z.2)) :=
    hg.comp (measurable_fst.sub measurable_snd)
  have hq : Measurable q := htranslate.lintegral_prod_right'
  refine ⟨q, hq, ?_, ?_⟩
  · -- Test the sum law on a Borel set and translate each section in the first coordinate.
    ext s hs
    let I : ℝ → ℝ≥0∞ := s.indicator 1
    have hI : Measurable I := measurable_const.indicator hs
    have hadd : Measurable (fun z : ℝ × ℝ => z.1 + z.2) :=
      measurable_fst.add measurable_snd
    let K (z : ℝ × ℝ) : ℝ≥0∞ := I z.1 * g (z.1 - z.2)
    have hK : Measurable K := (hI.comp measurable_fst).mul htranslate
    calc
      (((volume.withDensity g).prod ν).map (fun z : ℝ × ℝ => z.1 + z.2)) s =
          ∫⁻ z : ℝ × ℝ, I (z.1 + z.2) ∂(volume.withDensity g).prod ν := by
        rw [← lintegral_indicator_one hs]
        exact lintegral_map hI hadd
      _ = ∫⁻ r, ∫⁻ x, I (x + r) ∂volume.withDensity g ∂ν :=
        lintegral_prod_symm _ (hI.comp hadd).aemeasurable
      _ = ∫⁻ r, ∫⁻ t, K (t, r) ∂volume ∂ν := by
        apply lintegral_congr
        intro r
        have hshift : Measurable (fun x => I (x + r)) :=
          hI.comp (measurable_id.add_const r)
        calc
          (∫⁻ x, I (x + r) ∂volume.withDensity g) =
              ∫⁻ x, g x * I (x + r) := lintegral_withDensity_eq_lintegral_mul volume hg hshift
          _ = ∫⁻ t, g (t - r) * I ((t - r) + r) :=
            (lintegral_sub_right_eq_self (fun x => g x * I (x + r)) r).symm
          _ = ∫⁻ t, K (t, r) := by simp only [sub_add_cancel, K, mul_comm]
      _ = ∫⁻ t, ∫⁻ r, K (t, r) ∂ν := by
        rw [← lintegral_prod_symm K hK.aemeasurable, lintegral_prod K hK.aemeasurable]
      _ = volume.withDensity q s := by
        rw [withDensity_apply _ hs, ← lintegral_indicator hs]
        apply lintegral_congr
        intro t
        have hsection : Measurable (fun r => g (t - r)) :=
          hg.comp (measurable_const.sub measurable_id)
        rw [show (∫⁻ r, K (t, r) ∂ν) = I t * q t from
          lintegral_const_mul (I t) hsection]
        by_cases ht : t ∈ s <;> simp [I, ht]
  · -- Translate the a.e. cap in each section, then exchange the a.e. quantifiers.
    have hcapSet : MeasurableSet {z : ℝ × ℝ | g (z.1 - z.2) ≤ densityNorm g} :=
      measurableSet_le htranslate measurable_const
    have hsections : ∀ᵐ t ∂volume, ∀ᵐ r ∂ν, g (t - r) ≤ densityNorm g := by
      apply (Measure.ae_ae_comm hcapSet).2
      exact Filter.Eventually.of_forall fun r =>
        (measurePreserving_sub_right volume r).quasiMeasurePreserving.ae
          (ENNReal.ae_le_essSup g)
    have hqCap : ∀ᵐ t ∂volume, q t ≤ densityNorm g := by
      filter_upwards [hsections] with t ht
      calc
        q t ≤ ∫⁻ r, densityNorm g ∂ν := lintegral_mono_ae ht
        _ = densityNorm g := by simp
    exact essSup_le_of_ae_le _ hqCap

/-- At positive length the density cap in the final step of `thm:lc` follows
by factoring out the common origin weight from `F-reward` and averaging its translates. -/
theorem origin_cap {d n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {f : ℝ → ℝ}
    {hf : LogConcaveDensity f} {ω : Vertex d → Ω → ℝ}
    {b : Reward d n} {hb : ∃ z, b z ≠ ⊥}
    (hn : 1 ≤ n) (hω : IIDWeights P f hf ω) :
    HasDensityBound P (F ω b hb) (densityNorm (ENNReal.ofReal ∘ f)) := by
  cases n with
  | zero => omega
  | succ k =>
    let : Fact (LogConcaveDensity f) := ⟨hf⟩
    obtain ⟨R, hR, hF⟩ := Fbox_eq_origin_add b hb hn
    obtain ⟨hfield, hbox⟩ := box_law (b := b) (hb := hb) hω
    let evalOrigin (w : W d 1) := w (originSite d)
    have heval : Measurable evalOrigin := measurable_pi_apply _
    let cut := Cut (d := d) 1 (k + 1) hn
    let pair := Prod.map evalOrigin R
    let add (z : ℝ × ℝ) := z.1 + z.2
    have hpair : Measurable pair := heval.prodMap hR
    have hadd : Measurable add := measurable_fst.add measurable_snd
    -- The finite box law splits at level one, independently of the tail score.
    let tail : Measure (Tail d 1 (k + 1)) := tailLaw f hn
    let : IsProbabilityMeasure tail :=
      inferInstanceAs (IsProbabilityMeasure
        (Measure.pi fun _ : {x : Site d (k + 1) // 1 ≤ level x.val} => μf f))
    let : SFinite tail :=
      inferInstanceAs (SFinite
        (Measure.pi fun _ : {x : Site d (k + 1) // 1 ≤ level x.val} => μf f))
    let ν := tail.map R
    let : IsProbabilityMeasure ν := (Measure.isProbabilityMeasure_map_iff hR.aemeasurable).2
      (inferInstance : IsProbabilityMeasure tail)
    have horigin : (μ f).map evalOrigin = μf f :=
      (measurePreserving_eval (fun _ : Site d 1 => μf f) (originSite d)).map_eq
    have hjoint : (((μ f).map cut).map pair) = (μf f).prod ν := by
      rw [show (μ f).map cut = (μ f).prod tail from cut_law (f := f) hn]
      rw [← Measure.map_prod_map (μ f) tail heval hR, horigin]
    -- Push the product forward by addition and transfer it back to the original field.
    have hfactor : F ω b hb = add ∘ pair ∘ cut ∘ field ω := by
      funext a
      exact (congrFun hbox a).trans (hF (field ω a))
    have hmfield : Measurable (field (n := k + 1) ω) :=
      measurable_pi_iff.2 fun x => (hω.2 x.val).measurable
    have hm : Measurable (F ω b hb) := by
      rw [hfactor]
      exact hadd.comp (hpair.comp (cut.measurable.comp hmfield))
    have hlaw : P.map (F ω b hb) = ((μf f).prod ν).map add := by
      rw [hfactor, ← Measure.map_map hadd (hpair.comp (cut.measurable.comp hmfield)),
        ← Measure.map_map hpair (cut.measurable.comp hmfield),
        ← Measure.map_map cut.measurable hmfield, hfield.map_eq, hjoint]
    -- The averaged translates give the Radon–Nikodym density up to a null set.
    obtain ⟨q, hq, hqLaw, hcap⟩ := add_law_density hf.1.ennreal_ofReal ν
    have hqMap : P.map (F ω b hb) = volume.withDensity q := hlaw.trans hqLaw
    let := hasPDF_of_map_eq_withDensity hm.aemeasurable q hq.aemeasurable hqMap
    have hpdf := (pdf.eq_of_map_eq_withDensity' q hq.aemeasurable).1 hqMap
    exact ⟨hm, inferInstance, (essSup_congr_ae hpdf).trans_le hcap⟩

end
end VarianceBound.Fluctuation
