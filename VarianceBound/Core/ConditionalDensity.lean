module

public import VarianceBound.Analysis.AffineMarginal
public import VarianceBound.Analysis.FiberPeaks
public import VarianceBound.Comparison.CellAdapters
public import VarianceBound.Fluctuation.Frozen.Results.HasDensityBound

@[expose] public section

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology

namespace VarianceBound.Fluctuation

open RecordCoordinates

noncomputable section

variable {d n : ℕ} {b : Reward d n} {hn : 1 ≤ n} {f : ℝ → ℝ}

/-- In the one-block record of `sec:comparison`, regard the single sum
coordinate as a real number and leave the retained coordinates as a field. -/
private def oneBlockChart (π : Rep b hn) (D : Block n) :
    Rec π (oneBlock D) ≃L[ℝ] ℝ × V (Kept π (oneBlock D)) :=
  (ContinuousLinearEquiv.sumPiEquivProdPi ℝ
    (Fin 1) (Kept π (oneBlock D)) (fun _ => ℝ)).trans
    ((ContinuousLinearEquiv.piUnique ℝ (fun _ : Fin 1 => ℝ)).prodCongr
      (ContinuousLinearEquiv.refl ℝ _))

/-- The reorganization of the one-block record preserves Lebesgue measure. -/
private theorem oneBlockChart_volume (π : Rep b hn) (D : Block n) :
    MeasurePreserving (oneBlockChart π D) volume volume := by
  rw [Measure.volume_eq_prod]
  have hsplit := volume_measurePreserving_sumPiEquivProdPi
    (fun _ : Fin 1 ⊕ Kept π (oneBlock D) => ℝ)
  rw [Measure.volume_eq_prod] at hsplit
  exact ((volume_preserving_piUnique (fun _ : Fin 1 => ℝ)).prod
    (MeasurePreserving.id (volume : Measure (V (Kept π (oneBlock D)))))).comp hsplit

/-- In the real sum coordinate of the one-block record, the rate in `eq:A`
equals the integrated fiber peak by `eq:peak`. -/
private theorem oneBlock_rate_peak (p : PDF (W d n)) (hl : LogConcave₀ p)
    (π : Rep b hn) (D : Block n) :
    let e := oneBlockChart π D
    let q := chartPDF (recordPDF p π (oneBlock D)) e.toHomeomorph.toMeasurableEquiv
      (oneBlockChart_volume π D)
    ENNReal.ofReal (blockA p hl π D) = LInt (Peak q) := by
  let e := oneBlockChart π D
  let eM := e.toHomeomorph.toMeasurableEquiv
  let hvol : MeasurePreserving eM volume volume := oneBlockChart_volume π D
  let r := recordPDF p π (oneBlock D)
  let q := chartPDF r eM hvol
  let v := blockDir π D
  have hlr : LogConcave₀ r := (record_pdf p hl π (oneBlock D)).2.1
  have hlq : LogConcave₀ q :=
    lc_pull hlr e.symm.toLinearEquiv.toLinearMap.toAffineMap
  -- The block direction adds one to the sum and fixes all retained entries.
  have hvec : e v.vec = (sumDirection (I := Kept π (oneBlock D))).vec := by
    rw [show v.vec = sumVec π (oneBlock D) 0 from directionFor_vec _ _]
    change (sumVec π (oneBlock D) 0 (.inl 0),
      fun i => sumVec π (oneBlock D) 0 (.inr i)) = (1, 0)
    exact Prod.ext (by simp [sumVec]) (funext fun i => by simp [sumVec])
  -- Transport both densities in the variation through the same chart.
  have hU : U r v = U q sumDirection := by
    funext t
    have hshift (x : ℝ × V (Kept π (oneBlock D))) :
        e.symm (x - t • sumDirection.vec) = e.symm x - t • v.vec := by
      rw [← hvec, map_sub, map_smul, e.symm_apply_apply]
    have htranslate (x : ℝ × V (Kept π (oneBlock D))) :
        q (x - t • sumDirection.vec) = r (e.symm x - t • v.vec) :=
      congrArg r (hshift x)
    have hTV := (chartPDF_dist r (translate r (t • v.vec)) eM hvol).1
    change ((∫⁻ x, edist (q x) (r (e.symm x - t • v.vec))) / 2).toReal =
      TV r (translate r (t • v.vec)) at hTV
    simpa only [U, TV, translate, htranslate] using hTV.symm
  -- The right limit in the split chart is the real value of the finite peak integral.
  obtain ⟨_, hfinite, hpeak, _⟩ := rate_peak q hlq
  have hrate := (A_spec r hlr v).2.1
  rw [hU] at hrate
  have heq := tendsto_nhds_unique hrate ((tendsto_rightQuot_iff _ _).mpr hpeak)
  change ENNReal.ofReal (A r hlr v) = LInt (Peak q)
  rw [heq, ENNReal.ofReal_toReal hfinite.ne]

/-- The conditional passage-time density in `eq:condens` has essential
supremum bounded by the full-block translation rate on the same strict cell. -/
theorem conditional_cap {hb : ∃ z, b z ≠ ⊥} (hf : OpenDensity f) (c : Cell f b hn) :
    letI : Fact (LogConcaveDensity f) := ⟨hf.1⟩
    HasDensityBound (Pπ c) (fun w : Ωπ c => Fbox b hb w.val)
      (ENNReal.ofReal (A_D hf c (fullBlock hn))) := by
  let : Fact (LogConcaveDensity f) := ⟨hf.1⟩
  let D₀ := fullBlock hn
  let p := cellPDF hf c
  let R := record c.val (oneBlock D₀)
  let r := recordPDF p c.val (oneBlock D₀)
  let e := oneBlockChart c.val D₀
  let eM := e.toHomeomorph.toMeasurableEquiv
  let q := chartPDF r eM (oneBlockChart_volume c.val D₀)
  let g := marginalPDF q
  let reward := (b c.val.val.endpoint).unbot c.val.property.1
  obtain ⟨_, hcell, _, hscore⟩ := cell_law (hb := hb) hf c
  have hlevels : D₀.levels = Finset.univ := by
    simp [D₀, fullBlock, Block.levels, Fin.is_lt]
  -- On the cell the winning score is the first record coordinate plus its fixed reward.
  have hF : (fun w : Ωπ c => Fbox b hb w.val) =
      (fun s : ℝ => s + reward) ∘ Prod.fst ∘ eM ∘ R ∘ incl c := by
    funext w
    rw [hscore w]
    change score b c.val w.val = (∑ i ∈ D₀.levels, w.val (c.val.val.scoredSite i)) + reward
    rw [hlevels]
    rfl
  have hR : Measurable R := measurable_pi_iff.mpr fun j => by
    cases j with
    | inl i => exact Finset.measurable_sum _ fun k _ => measurable_pi_apply (c.val.val.scoredSite k)
    | inr i => exact measurable_pi_apply i.val
  have hrecord : p.law.map R = r.law := (record_pdf p (cell_pdf_lc hf c) c.val _).2.2.2
  have hsum : q.law.map Prod.fst = g.law := by
    rw [PDF.law, Measure.volume_eq_prod]
    exact map_marginal volume volume q q.measurable_density
  -- Project the record density to the sum and integrate the fiber essential peaks.
  have hpeak := oneBlock_rate_peak p (cell_pdf_lc hf c) c.val D₀
  have hcap : densityNorm g ≤ ENNReal.ofReal (A_D hf c D₀) :=
    (marginal_le_peak q.measurable_density).trans_eq hpeak.symm
  -- Translating by the endpoint reward carries the sum law and preserves its cap.
  let gF := translate g reward
  have hshift := measurePreserving_sub_right (volume : Measure ℝ) reward
  have hcapF : densityNorm gF ≤ ENNReal.ofReal (A_D hf c D₀) := by
    have heq := essSup_map_measure_of_measurable (μ := volume)
      g.measurable_density hshift.measurable.aemeasurable
    rw [hshift.map_eq] at heq
    exact heq.symm.trans_le hcap
  have hIncl : Measurable (incl c) := measurable_subtypeVal
  have hAdd : Measurable (fun s : ℝ => s + reward) := measurable_id.add_const _
  have hm : Measurable (fun w : Ωπ c => Fbox b hb w.val) := by
    rw [hF]
    exact hAdd.comp (measurable_fst.comp (eM.measurable.comp (hR.comp hIncl)))
  have hlaw : (Pπ c).map (fun w : Ωπ c => Fbox b hb w.val) = gF.law := by
    rw [hF, ← Measure.map_map hAdd (measurable_fst.comp (eM.measurable.comp (hR.comp hIncl))),
      ← Measure.map_map measurable_fst (eM.measurable.comp (hR.comp hIncl)),
      ← Measure.map_map eM.measurable (hR.comp hIncl), ← Measure.map_map hR hIncl,
      hcell, ← show p.law = volume.withDensity (pπ c) from rfl, hrecord,
      ← chartPDF_law r eM (oneBlockChart_volume c.val D₀), hsum, translate_law]
  -- The explicit translated density agrees almost everywhere with the law's PDF.
  let := hasPDF_of_map_eq_withDensity hm.aemeasurable gF gF.measurable_density.aemeasurable hlaw
  have hpdf := (pdf.eq_of_map_eq_withDensity' gF gF.measurable_density.aemeasurable).mp hlaw
  exact ⟨hm, inferInstance, (essSup_congr_ae hpdf).trans_le hcapF⟩

end
end VarianceBound.Fluctuation
