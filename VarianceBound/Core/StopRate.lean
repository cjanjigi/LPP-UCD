module

public import VarianceBound.Common.PlanDefs2
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.RegularityCompacts
import Mathlib.Topology.UniformSpace.Uniformizable
import VarianceBound.Core.AffineStrips
import VarianceBound.Core.DyadicGeometryAux
import VarianceBound.Core.Lift
import VarianceBound.Core.PressureAux
import VarianceBound.Core.QuantileChartLaw
import VarianceBound.Core.RegularScale
import VarianceBound.Core.StopRateAux
import VarianceBound.Core.StoppedTransportAux
import VarianceBound.Fluctuation.Model.Excursion
import VarianceBound.Fluctuation.Model.ExcursionAux

@[expose] public section

open Filter MeasureTheory Set
open scoped BigOperators Classical Topology
namespace VarianceBound.Fluctuation
noncomputable section
variable {d n : ℕ} {b : Reward d n} {hn : 1 ≤ n} {f : ℝ → ℝ}

private theorem stopQuot_limsup_of_nearTie (hf : Normalized f) (c : Cell f b hn)
    (G : PairGeometry n) (S : Finset (Exc c.val)) (C : ℝ) :
    letI : Fact (LogConcaveDensity f) := ⟨hf.1.1⟩
    (∀ᶠ h : PosTime in rightTime,
      mass (Pπ c) (U_success hf c G h.val)ᶜ + mass (Pπ c) (U_success hf c G (-h.val))ᶜ ≤
        2 * mass (Pπ c) (nearTie c S (2 * h.val)) + C * h.val ^ 2) →
    Filter.limsup (stopQuot hf c G) rightTime ≤ ((4 * ∑ g ∈ S, ν hf c g : ℝ) : EReal) := by
  let : Fact (LogConcaveDensity f) := ⟨hf.1.1⟩
  intro hbound
  -- Rescale the near-tie width and apply the union limit at the same fixed cell.
  let double (h : PosTime) : PosTime := ⟨2 * h.val, mul_pos two_pos h.property⟩
  have htime : Tendsto (fun h : PosTime => h.val) rightTime (𝓝 (0 : ℝ)) :=
    tendsto_comap.mono_right nhdsWithin_le_nhds
  have hdouble : Tendsto double rightTime rightTime := by
    apply tendsto_comap_iff.2
    apply tendsto_nhdsWithin_iff.2
    refine ⟨?_, Eventually.of_forall fun h => (double h).property⟩
    change Tendsto (fun h : PosTime => 2 * h.val) rightTime (𝓝 (0 : ℝ))
    simpa only [mul_zero] using htime.const_mul 2
  have hlimit := (near_tie_union hf c S).comp hdouble
  have hmajor : Tendsto (fun h : PosTime =>
      4 * rightQuot (fun t => mass (Pπ c) (nearTie c S t)) (double h) + C * h.val)
      rightTime (𝓝 (4 * ∑ g ∈ S, ν hf c g)) := by
    simpa only [mul_zero, add_zero, Function.comp_apply] using
      (hlimit.const_mul 4).add (htime.const_mul C)
  have hle : stopQuot hf c G ≤ᶠ[rightTime] fun h =>
      ((4 * rightQuot (fun t => mass (Pπ c) (nearTie c S t)) (double h) + C * h.val : ℝ) : EReal) := by
    filter_upwards [hbound] with h hh
    rw [stopQuot, EReal.coe_le_coe_iff, div_le_iff₀ h.property]
    simp only [rightQuot, double]
    calc
      _ ≤ 2 * mass (Pπ c) (nearTie c S (2 * h.val)) + C * h.val ^ 2 := hh
      _ = (4 * (mass (Pπ c) (nearTie c S (2 * h.val)) / (2 * h.val)) + C * h.val) * h.val := by
        field_simp [h.property.ne']; ring
  exact (limsup_le_limsup hle).trans_eq
    (continuous_coe_real_ereal.continuousAt.tendsto.comp hmajor).limsup_eq

private theorem excursion_interval {π : Rep b hn} (g : Exc π) :
    ∃ Q : Block n, I g = Q.levels := by
  obtain ⟨Q, hQ⟩ := g.property
  refine ⟨Q, Finset.ext fun i => ?_⟩
  simp only [I, Finset.mem_filter, Finset.mem_univ, true_and, hQ i]

private theorem short_excursion_local {π : Rep b hn} (D : LocalBlock π) (g : Exc π)
    (hlen : (I g).card < D.length) (hmeet : ¬ Disjoint (I g) D.levels) :
    g ∈ D.localExcursions := by
  classical
  obtain ⟨Q, hQ⟩ := excursion_interval g
  have hlt : Q.hi - Q.lo < D.hi - D.lo := by
    rw [hQ] at hlen
    change Q.length < D.toBlock.length at hlen
    simpa only [DyadicGeometry.length_eq] using hlen
  have hinside : I g ⊆ D.buffer.levels := by
    obtain ⟨i, hi⟩ := Finset.not_disjoint_iff_nonempty_inter.mp hmeet
    obtain ⟨hiQ, hiD⟩ := Finset.mem_inter.mp hi
    rw [hQ] at hiQ ⊢
    have h₁ := DyadicGeometry.mem_levels.mp hiQ
    have h₂ := DyadicGeometry.mem_levels.mp hiD
    apply DyadicGeometry.levels_subset
    · change D.lo - (D.hi - D.lo) ≤ Q.lo
      omega
    · change Q.hi ≤ D.hi + (D.hi - D.lo)
      omega
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hinside, hmeet⟩
open MeasureTheory.Measure StopRate

/-- With the exterior fixed as in `sec:lift`, splitting active and exterior coordinates
preserves the product law. This repeats the private `pressure_coordinates` (`Pressure.lean:307`). -/
private theorem block_product {π : Rep b hn} (hf : Normalized f) (D : LocalBlock π) :
    letI : Fact (LogConcaveDensity f) := ⟨hf.1.1⟩
    MeasurePreserving (fun w : W d n => (exterior D w, localWeights D w)) (μ f)
      ((Measure.pi fun _ : {x : Site d n // ∀ i : Fin D.length,
        π.val.scoredSite (D.toBlock.index i) ≠ x} => μf f).prod
        (Measure.pi fun _ : Fin D.length => μf f)) := by
  let : Fact (LogConcaveDensity f) := ⟨hf.1.1⟩
  classical
  let active (i : Fin D.length) := π.val.scoredSite (D.toBlock.index i)
  let : Fintype (range active) := Subtype.fintype _
  let ai := Equiv.ofInjective active (active_injective D)
  let ei := Equiv.subtypeEquivRight (show ∀ x : Site d n, (∀ i, active i ≠ x) ↔ x ∉ range active
    from fun _ => not_exists.symm)
  let split := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Site d n => ℝ) (· ∈ range active)
  let act := MeasurableEquiv.piCongrLeft (fun _ : range active => ℝ) ai
  let ext := MeasurableEquiv.piCongrLeft (fun _ : {x : Site d n // x ∉ range active} => ℝ) ei
  have hsplit := measurePreserving_piEquivPiSubtypeProd (fun _ : Site d n => μf f) (· ∈ range active)
  have hact := (measurePreserving_piCongrLeft (fun _ : range active => μf f) ai).symm act
  have hext := (measurePreserving_piCongrLeft (fun _ : {x : Site d n // x ∉ range active} => μf f) ei).symm ext
  exact Measure.measurePreserving_swap.comp ((hact.prod hext).comp hsplit)

private theorem cell_event_bound (hf : Normalized f) (c : Cell f b hn) (A : Set (W d n)) :
    letI : Fact (LogConcaveDensity f) := ⟨hf.1.1⟩
    mass (Pπ c) (Subtype.val ⁻¹' A) ≤ (μ f (Strict f b c.val))⁻¹.toReal * mass (μ f) A := by
  let : Fact (LogConcaveDensity f) := ⟨hf.1.1⟩
  have hb : ∃ z, b z ≠ ⊥ := ⟨c.val.val.endpoint, c.val.property.1⟩
  have hs := (cell_law (hb := hb) hf.1 c).1
  have hme := MeasurableEmbedding.subtypeVal hs
  change ((Pπ c) (Subtype.val ⁻¹' A)).toReal ≤ _ * (μ f A).toReal
  rw [Pπ, smul_apply, smul_eq_mul, hme.comap_apply, ENNReal.toReal_mul]
  exact mul_le_mul_of_nonneg_left
    (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono (Set.image_preimage_subset _ _)))
    ENNReal.toReal_nonneg

private def upperBox {π : Rep b hn} (D : LocalBlock π) (B h : ℝ) : Set (W d n) :=
  {w | ∀ i, localWeights D w i ∈ Icc (B - h) B}

private theorem upperBox_bound (hf : Normalized f) (c : Cell f b hn)
    (D : LocalBlock c.val) (B h : ℝ) (hh : 0 ≤ h) (h1 : h ≤ 1) :
    letI : Fact (LogConcaveDensity f) := ⟨hf.1.1⟩
    mass (Pπ c) (Subtype.val ⁻¹' upperBox D B h) ≤ (μ f (Strict f b c.val))⁻¹.toReal * h ^ 2 := by
  let : Fact (LogConcaveDensity f) := ⟨hf.1.1⟩
  let A : Set (V (Fin D.length)) := Set.pi univ fun _ => Icc (B-h) B
  have hA : MeasurableSet A := MeasurableSet.pi (Set.to_countable _) fun _ _ => measurableSet_Icc
  have hprod := block_product hf D
  have heq : upperBox D B h = (fun w : W d n => (exterior D w, localWeights D w)) ⁻¹' (univ ×ˢ A) := by
    ext w
    simp only [upperBox, A, mem_ofPred_eq, mem_preimage, mem_prod, Set.mem_pi, mem_univ, true_implies, true_and]
  refine (cell_event_bound hf c _).trans ?_
  apply mul_le_mul_of_nonneg_left _ ENNReal.toReal_nonneg
  change (μ f (upperBox D B h)).toReal ≤ h ^ 2
  rw [heq, hprod.measure_preimage (MeasurableSet.univ.prod hA).nullMeasurableSet,
    Measure.prod_prod, measure_univ, one_mul, Measure.pi_pi]
  have hsite : μf f (Icc (B-h) B) ≤ ENNReal.ofReal h := by
    have hle : μf f ≤ volume :=
      (withDensity_mono (Eventually.of_forall (normalized_site_cap hf))).trans_eq withDensity_one
    simpa only [Real.volume_Icc, sub_sub_cancel] using hle (Icc (B - h) B)
  have hle : (∏ _ : Fin D.length, μf f (Icc (B - h) B)) ≤ ENNReal.ofReal (h ^ D.length) := by
    rw [ENNReal.ofReal_pow hh]
    simpa only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] using
      (Finset.prod_le_prod (s := Finset.univ) (fun (_ : Fin D.length) _ => hsite))
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hle).trans (by
    rw [ENNReal.toReal_ofReal (pow_nonneg hh _)]
    exact pow_le_pow_of_le_one hh h1 D.two)

private def faceStrips {π : Rep b hn} (D : LocalBlock π) (p q : LocalFace f D) (h : ℝ) :
    Set (Ext D × V (Fin D.length)) :=
  {z | (∑ i, faceNormal D p i * z.2 i) ∈
        Icc (faceThreshold D z.1 p) (faceThreshold D z.1 p + (D.length : ℝ) * h) ∧
       (∑ i, faceNormal D q i * z.2 i) ∈
        Icc (faceThreshold D z.1 q) (faceThreshold D z.1 q + (D.length : ℝ) * h)}

private theorem measurable_face_threshold {π : Rep b hn} (D : LocalBlock π) (p : LocalFace f D) :
    Measurable fun e : Ext D => faceThreshold D e p := by
  classical
  cases p with
  | inl g =>
    apply Measurable.neg
    have hx (x : Site d n) : Measurable fun e : Ext D => assemble e 0 x := by
      by_cases he : ∃ i : Fin D.length, π.val.scoredSite (D.toBlock.index i) = x
      · simpa only [assemble, dite_eq_left he] using measurable_const
      · simp only [assemble, dite_eq_right he]
        exact measurable_pi_apply _
    simp_rw [(excursion_affine g.val).1 (assemble _ _)]
    exact measurable_const.add (Finset.measurable_sum _ fun x _ => (hx x).const_mul _)
  | inr p =>
    exact measurable_const

private theorem faceStrips_bound (hf : Normalized f) (c : Cell f b hn)
    (D : LocalBlock c.val) (p q : LocalFace f D)
    (hpq : LinearIndependent ℝ ![faceNormal D p, faceNormal D q]) :
    letI : Fact (LogConcaveDensity f) := ⟨hf.1.1⟩
    ∃ C : ℝ, 0 ≤ C ∧ ∀ h : ℝ, 0 ≤ h →
      mass (Pπ c) ((fun w : Ωπ c => (exterior D w.val, localWeights D w.val)) ⁻¹' faceStrips D p q h)
        ≤ C * h ^ 2 := by
  let : Fact (LogConcaveDensity f) := ⟨hf.1.1⟩
  have hpdf : LInt (ENNReal.ofReal ∘ f) = 1 := by
    simpa only [μf, withDensity_apply _ MeasurableSet.univ, restrict_univ] using
      (measure_univ (μ := μf f))
  obtain ⟨C, hC, hstrip⟩ := two_strips (ENNReal.ofReal ∘ f) hf.1.1.1.ennreal_ofReal hpdf
    (normalized_site_cap hf) _ _ hpq
  let a := (μ f (Strict f b c.val))⁻¹.toReal
  refine ⟨a * C * (D.length : ℝ)^2, by positivity, fun h hh => ?_⟩
  let m := (Measure.pi fun _ : Fin D.length => μf f)
  let A := faceStrips D p q h
  let wmap := fun w : W d n => (exterior D w, localWeights D w)
  have hm (z : LocalFace f D) :
      Measurable (fun w : Ext D × V (Fin D.length) => ∑ i, faceNormal D z i * w.2 i) :=
    Finset.measurable_sum _ fun i _ => ((measurable_pi_apply i).comp measurable_snd).const_mul _
  have hfam (z : LocalFace f D) : MeasurableSet {w : Ext D × V (Fin D.length) |
      (∑ i, faceNormal D z i * w.2 i) ∈
        Icc (faceThreshold D w.1 z) (faceThreshold D w.1 z + (D.length : ℝ)*h)} :=
    (measurableSet_le ((measurable_face_threshold D z).comp measurable_fst) (hm z)).inter
      (measurableSet_le (hm z) (((measurable_face_threshold D z).comp measurable_fst).add_const _))
  have hA : MeasurableSet A := (hfam p).inter (hfam q)
  have hprod := block_product hf D
  refine (cell_event_bound hf c (wmap ⁻¹' A)).trans ?_
  have hwhole : mass (μ f) (wmap ⁻¹' A) ≤ C * ((D.length : ℝ) * h) * ((D.length : ℝ) * h) := by
    change (μ f (wmap ⁻¹' A)).toReal ≤ _
    rw [hprod.measure_preimage hA.nullMeasurableSet, Measure.prod_apply hA]
    have hsection (e : Ext D) : m (Prod.mk e ⁻¹' A) ≤
        ENNReal.ofReal (C * ((D.length : ℝ) * h) * ((D.length : ℝ) * h)) := by
      rw [← ENNReal.ofReal_toReal (measure_ne_top _ _)]
      apply ENNReal.ofReal_le_ofReal
      exact hstrip (faceThreshold D e p) (faceThreshold D e q) ((D.length : ℝ)*h)
        ((D.length : ℝ)*h) (by positivity) (by positivity)
    have hle := lintegral_mono (μ := Measure.pi fun _ : {x : Site d n //
      ∀ i : Fin D.length, c.val.val.scoredSite (D.toBlock.index i) ≠ x} => μf f) hsection
    rw [lintegral_const, measure_univ, mul_one] at hle
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hle).trans_eq (ENNReal.toReal_ofReal (by positivity))
  calc
    _ ≤ a * (C * ((D.length : ℝ) * h) * ((D.length : ℝ) * h)) :=
      mul_le_mul_of_nonneg_left hwhole ENNReal.toReal_nonneg
    _ = _ := by ring

private theorem gap_disjoint {π : Rep b hn} (D : LocalBlock π) (g : Exc π)
    (hd : Disjoint (I g) D.levels) (e : Ext D) (v w : V (Fin D.length)) :
    gap g (assemble e v) = gap g (assemble e w) := by
  have he : Finset.univ.filter (fun i : Fin D.length => D.toBlock.index i ∈ I g) = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro i hi
    exact Finset.disjoint_left.mp hd (Finset.mem_filter.mp hi).2
      (D.levels.orderIsoOfFin rfl i).property
  apply sub_eq_zero.mp
  rw [gap_assemble_sub, he, Finset.sum_empty, Finset.sum_empty, sub_self]
private theorem gap_cover {π : Rep b hn} (D : LocalBlock π) (g : Exc π)
    (hc : D.levels ⊆ I g) (e : Ext D) (v w : V (Fin D.length)) :
    gap g (assemble e v) - gap g (assemble e w) = (∑ i, v i) - ∑ i, w i := by
  have he : Finset.univ.filter (fun i : Fin D.length => D.toBlock.index i ∈ I g) = Finset.univ :=
    Finset.filter_true_of_mem fun i _ => hc (D.levels.orderIsoOfFin rfl i).property
  rw [gap_assemble_sub, he]

private theorem covered_local_exceptional {π : Rep b hn} (G : PairGeometry n)
    (D : LocalBlock π) (g : Exc π) (hlen : D.length = G.m)
    (hdist : ∀ i ∈ D.buffer.levels, |(i.val : ℤ) - G.o.val| ≤ 5 * G.m)
    (hg : g ∈ D.localExcursions) (hc : D.levels ⊆ I g) : Exceptional G g := by
  classical
  have hcard : G.m ≤ (I g).card := hlen ▸ Finset.card_le_card hc
  have hn := Finset.not_disjoint_iff_nonempty_inter.mp (Finset.mem_filter.mp hg).2.2
  have hne := hn.mono Finset.inter_subset_left
  let i := (I g).min' hne
  have hi : i ∈ I g := (I g).min'_mem hne
  exact ⟨hcard, i, hi, Or.inl ⟨hi, fun _ hj => Finset.min'_le _ _ hj⟩,
    hdist i ((Finset.mem_filter.mp hg).2.1 hi)⟩
private theorem gap_change_bound {π : Rep b hn} (hf : Normalized f) (D : LocalBlock π)
    (g : Exc π) (hg : g ∉ D.localExcursions) (e e' : Ext D) :
    letI : Fact (LogConcaveDensity f) := ⟨hf.1.1⟩
    ∀ (τ : QuantileChart f D) (s s' : Sums f D e) (a : Quantiles D),
      |gap g (assemble e' (τ.weights e s' a)) - gap g (assemble e' (τ.weights e s a))|
        ≤ |s'.val - s.val| := by
  let : Fact (LogConcaveDensity f) := ⟨hf.1.1⟩
  intro τ s s' a
  classical
  by_cases hd : Disjoint (I g) D.levels
  · rw [gap_disjoint D g hd e' (τ.weights e s' a) (τ.weights e s a), sub_self, abs_zero]
    exact abs_nonneg _
  have hbuffer : ¬ I g ⊆ D.buffer.levels := fun h => hg (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h, hd⟩)
  -- The change only uses the active weights even when the other block was updated first.
  have he : gap g (assemble e' (τ.weights e s' a)) - gap g (assemble e' (τ.weights e s a)) =
      gap g (assemble e (τ.weights e s' a)) - gap g (assemble e (τ.weights e s a)) := by
    rw [gap_assemble_sub, gap_assemble_sub]
  rw [he]
  by_cases hs : s ≤ s'
  · have hp := exterior_gap_lift τ g hbuffer e s s' hs a
    rw [abs_of_nonneg hp.1, abs_of_nonneg (sub_nonneg.mpr (show s.val ≤ s'.val from hs))]
    exact hp.2
  · have hs' := (le_of_not_ge hs : s' ≤ s)
    have hp := exterior_gap_lift τ g hbuffer e s' s hs' a
    rw [abs_sub_comm, abs_of_nonneg hp.1, abs_sub_comm s'.val,
      abs_of_nonneg (sub_nonneg.mpr (show s'.val ≤ s.val from hs'))]
    exact hp.2

private theorem active_in_buffer {π : Rep b hn} (D : LocalBlock π) :
    D.levels ⊆ D.buffer.levels :=
  DyadicGeometry.levels_subset (Nat.sub_le _ _) (Nat.le_add_right _ _)

private theorem strict_gaps_after {π : Rep b hn} (G : PairGeometry n)
    (D E : LocalBlock π) (hD : D = onPath π G.D) (hE : E = onPath π G.E)
    (w : W d n) (vD : V (Fin D.length)) (vE : V (Fin E.length))
    (hDloc : vD ∈ Feasible f D (exterior D w)) (hEloc : vE ∈ Feasible f E (exterior E w))
    (t h : ℝ) (ht : |t| ≤ h)
    (hDsum : (∑ i, vD i) - blockSum D w = -t)
    (hEsum : (∑ i, vE i) - blockSum E w = t)
    (hw : ∀ g : Exc π, 0 < gap g w)
    (hnear : ∀ g : Exc π, Exceptional G g → 2*h < gap g w) :
    let wD := assemble (exterior D w) vD
    let wDE := assemble (exterior E wD) vE
    (∀ g : Exc π, g ∉ D.localExcursions → g ∉ E.localExcursions →
      |gap g wD - gap g w| ≤ |t| ∧ |gap g (assemble (exterior E w) vE) - gap g w| ≤ |t|) →
    ∀ g : Exc π, 0 < gap g wDE := by
  classical
  dsimp only
  intro hstep g
  let wD := assemble (exterior D w) vD
  let wDE := assemble (exterior E wD) vE
  have hbuf : Disjoint D.buffer.levels E.buffer.levels := by
    rw [hD, hE]
    exact (pair_geometry_properties G).1
  have hdist (i : Fin n) (hi : i ∈ D.levels ∪ E.levels) :
      |(i.val : ℤ) - G.o.val| ≤ 5 * G.m := by
    have hb : i ∈ D.buffer.levels ∪ E.buffer.levels :=
      (Finset.union_subset_union (active_in_buffer D) (active_in_buffer E)) hi
    rw [hD, hE] at hb
    exact (pair_geometry_properties G).2.2.2.2 i hb
  have hlocal_disjoint (A B : LocalBlock π) (hab : Disjoint A.buffer.levels B.buffer.levels)
      (hg : g ∈ A.localExcursions) : Disjoint (I g) B.levels :=
    hab.mono ((Finset.mem_filter.mp hg).2.1) (active_in_buffer B)
  have horigD : assemble (exterior D w) (localWeights D w) = w := assemble_local D w
  have horigE : assemble (exterior E wD) (localWeights E wD) = wD := assemble_local E wD
  have hweightsE : localWeights E wD = localWeights E w := by
    funext i
    let x := π.val.scoredSite (E.toBlock.index i)
    have he : ¬∃ j : Fin D.length, π.val.scoredSite (D.toBlock.index j) = x := by
      rintro ⟨j, hj⟩
      have hidx : D.toBlock.index j = E.toBlock.index i := Fin.ext (by
        rw [← scoredSite_level π.val, hj]; exact scoredSite_level π.val _)
      exact Finset.disjoint_left.mp (hbuf.mono (active_in_buffer D) (active_in_buffer E))
        (show D.toBlock.index j ∈ D.levels from (D.levels.orderIsoOfFin rfl j).property)
        (hidx.symm ▸ (show E.toBlock.index i ∈ E.levels from (E.levels.orderIsoOfFin rfl i).property))
    change assemble (exterior D w) vD x = w x
    simp only [assemble, dite_eq_right he, exterior]
  have hdiffE : gap g wDE - gap g wD =
      gap g (assemble (exterior E w) vE) - gap g w := by
    rw [show wDE = assemble (exterior E wD) vE from rfl,
      ← congrArg (gap g) horigE, ← congrArg (gap g) (assemble_local E w)]
    rw [gap_assemble_sub, gap_assemble_sub, hweightsE]
  -- A local gap is protected by one chart, and the other block does not touch its interval.
  by_cases hlocalD : g ∈ D.localExcursions
  · have hd := gap_disjoint E g (hlocal_disjoint D E hbuf hlocalD)
      (exterior E wD) vE (localWeights E wD)
    rw [horigE] at hd
    exact hd.symm ▸ hDloc.2 g hlocalD
  by_cases hlocalE : g ∈ E.localExcursions
  · have hd := gap_disjoint D g (hlocal_disjoint E D hbuf.symm hlocalE)
      (exterior D w) vD (localWeights D w)
    rw [horigD] at hd
    rw [hd] at hdiffE
    have he : gap g wDE = gap g (assemble (exterior E w) vE) :=
      sub_left_injective hdiffE
    exact he.symm ▸ hEloc.2 g hlocalE
  -- Each nonlocal gap changes by at most twice the time, so an exceptional gap stays strict.
  by_cases hex : Exceptional G g
  · obtain ⟨hl, hr⟩ := hstep g hlocalD hlocalE
    rw [← hdiffE] at hr
    change 0 < gap g wDE
    linarith only [hnear g hex, (abs_le.mp (hl.trans ht)).1, (abs_le.mp (hr.trans ht)).1]
  -- A remaining nonlocal interval misses both blocks or covers both and sees zero net shift.
  by_cases hd : Disjoint (I g) (D.levels ∪ E.levels)
  · have h₁ := gap_disjoint D g (hd.mono_right Finset.subset_union_left)
      (exterior D w) vD (localWeights D w)
    have h₂ := gap_disjoint E g (hd.mono_right Finset.subset_union_right)
      (exterior E wD) vE (localWeights E wD)
    rw [horigD] at h₁
    rw [horigE, h₁] at h₂
    exact h₂.symm ▸ hw g
  · obtain ⟨i, hi⟩ := Finset.not_disjoint_iff_nonempty_inter.mp hd
    obtain ⟨hiI, hiB⟩ := Finset.mem_inter.mp hi
    have hDlen : D.length = G.m := (DyadicGeometry.length_eq D.toBlock).trans (hD.symm ▸ G.D_length)
    have hElen : E.length = G.m := (DyadicGeometry.length_eq E.toBlock).trans (hE.symm ▸ G.E_length)
    have hlong : G.m ≤ (I g).card := by
      by_contra! hshort
      rcases Finset.mem_union.mp hiB with hiD | hiE
      · exact hlocalD (short_excursion_local D g (hDlen.symm ▸ hshort)
          (fun hd => Finset.disjoint_left.mp hd hiI hiD))
      · exact hlocalE (short_excursion_local E g (hElen.symm ▸ hshort)
          (fun hd => Finset.disjoint_left.mp hd hiI hiE))
    have hcover : D.levels ∪ E.levels ⊆ I g := by
      intro j hj
      by_contra hjI
      exact hex (exceptional_of_near_and_missing G g hlong hiI hjI (hdist i hiB) (hdist j hj))
    have h₁ := gap_cover D g (Finset.subset_union_left.trans hcover) (exterior D w) vD (localWeights D w)
    have h₂ := gap_cover E g (Finset.subset_union_right.trans hcover) (exterior E wD) vE (localWeights E wD)
    rw [horigD] at h₁
    rw [horigE, hweightsE] at h₂
    change gap g wD - gap g w = _ at h₁
    change gap g wDE - gap g wD = _ at h₂
    change (∑ i, vD i) - ∑ i, localWeights D w i = -t at hDsum
    change (∑ i, vE i) - ∑ i, localWeights E w i = t at hEsum
    change 0 < gap g wDE
    linarith only [h₁, h₂, hDsum, hEsum, hw g]

private def localStops (c : Cell f b hn) (D : LocalBlock c.val) (h : ℝ) : Set (Ωπ c) :=
  {w | ∃ B : ℝ, (B : EReal) = upperSupport f ∧ w.val ∈ upperBox D B h} ∪
    ⋃ pq : {pq : LocalFace f D × LocalFace f D //
        LinearIndependent ℝ ![faceNormal D pq.1, faceNormal D pq.2]},
      (fun w : Ωπ c => (exterior D w.val, localWeights D w.val)) ⁻¹' faceStrips D pq.val.1 pq.val.2 h
private theorem localStops_bound (hf : Normalized f) (c : Cell f b hn) (D : LocalBlock c.val) :
    letI : Fact (LogConcaveDensity f) := ⟨hf.1.1⟩
    ∃ C : ℝ, 0 ≤ C ∧ ∀ h ∈ Icc (0 : ℝ) 1, mass (Pπ c) (localStops c D h) ≤ C * h^2 := by
  let : Fact (LogConcaveDensity f) := ⟨hf.1.1⟩
  classical
  let K := {pq : LocalFace f D × LocalFace f D //
    LinearIndependent ℝ ![faceNormal D pq.1, faceNormal D pq.2]}
  let : Fintype K := Fintype.ofFinite _
  choose C hC hbound using fun k : K => faceStrips_bound hf c D k.val.1 k.val.2 k.property
  let a := (μ f (Strict f b c.val))⁻¹.toReal
  refine ⟨a + ∑ k, C k, add_nonneg ENNReal.toReal_nonneg (Finset.sum_nonneg fun k _ => hC k), ?_⟩
  intro h hh
  refine (measureReal_union_le _ _).trans ?_
  rw [add_mul, Finset.sum_mul]
  have hBox : {w : Ωπ c | ∃ B : ℝ, (B : EReal) = upperSupport f ∧ w.val ∈ upperBox D B h} ⊆
      Subtype.val ⁻¹' upperBox D (upperSupport f).toReal h := by
    rintro w ⟨B, hB, hw⟩
    rw [← hB, EReal.toReal_coe]
    exact hw
  exact add_le_add ((measureReal_mono hBox).trans (upperBox_bound hf c D _ _ hh.1 hh.2))
    ((measureReal_iUnion_fintype_le _).trans (Finset.sum_le_sum fun k _ => hbound k h hh.1))
private theorem local_failure (hf : Normalized f) (c : Cell f b hn) (G : PairGeometry n)
    (D : LocalBlock c.val) (hlen : D.length = G.m)
    (hdist : ∀ i ∈ D.buffer.levels, |(i.val : ℤ) - G.o.val| ≤ 5 * G.m)
    (w : Ωπ c) (v : localWeights D w.val ∈ Feasible f D (exterior D w.val))
    (h δ : ℝ) (hh : 0 ≤ h) (hδ : δ = h ∨ δ = -h)
    (hnear : ∀ g : Exc c.val, Exceptional G g → 2*h < gap g w.val)
    (hw : w ∉ localStops c D h) :
    letI : Fact (LogConcaveDensity f) := ⟨hf.1.1⟩
    ∀ _τ : QuantileChart f D, 0 < k f D (exterior D w.val) (blockSum D w.val + δ) := by
  let : Fact (LogConcaveDensity f) := ⟨hf.1.1⟩
  intro τ
  by_contra hstop
  rcases hδ with hδ | hδ <;> rw [hδ] at hstop
  · obtain ⟨B, hB, hb⟩ := upper_stop hf D (exterior D w.val) ⟨localWeights D w.val, v⟩ h hh hstop
    exact hw (Or.inl ⟨B, hB, hb⟩)
  · rw [← sub_eq_add_neg] at hstop
    cases lower_stop hf D (exterior D w.val) ⟨localWeights D w.val, v⟩ h hh τ hstop with
    | inl hg =>
      obtain ⟨g, hg, hc, hsmall⟩ := hg
      rw [assemble_local] at hsmall
      linarith only [hsmall, hnear g (covered_local_exceptional G D g hlen hdist hg hc), hh]
    | inr hpq =>
      obtain ⟨p, q, hi, hz⟩ := hpq
      exact hw (Or.inr (Set.mem_iUnion.mpr ⟨⟨(p,q), hi⟩, hz p (Or.inl rfl), hz q (Or.inr rfl)⟩))

/-- The two signs satisfy the uniform limsup estimate in `eq:stop`, using
`exceptional_flux`. For the coordinate updates in `eq:jac`,
apply `move_at_active_of_deps` to `quantile_chart`
and use `move_at_inactive` at the other sites. -/
theorem stop_rate {cH : Ioo (0 : ℝ) 1} (hB : Balance cH) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {d n : ℕ} {b : Reward d n} {hn : 1 ≤ n} {f : ℝ → ℝ}
        (hf : Normalized f) (c : Cell f b hn) (G : PairGeometry n) (ξ : ℝ),
        RegularAt hf.1 c G cH ξ →
        Filter.limsup (stopQuot hf c G) rightTime ≤ ((C*ξ*A_D hf.1 c G.P : ℝ) : EReal) := by
  classical
  refine ⟨4 * 512^2, by norm_num, ?_⟩
  intro d n b hn f hf c G ξ hreg
  let : Fact (LogConcaveDensity f) := ⟨hf.1.1⟩
  let S : Finset (Exc c.val) := Finset.univ.filter (Exceptional G)
  let D := onPath c.val G.D
  let E := onPath c.val G.E
  obtain ⟨CD, _, hCD⟩ := localStops_bound hf c D
  obtain ⟨CE, _, hCE⟩ := localStops_bound hf c E
  -- For either sign, a failure lies in the near-tie family or in one of the local residual events.
  have hfail (t h : ℝ) (hh : 0 ≤ h) (ht : |t| = h) :
      (U_success hf c G t)ᶜ ⊆ nearTie c S (2*h) ∪ (localStops c D h ∪ localStops c E h) := by
    intro w hw
    by_contra hout
    have hwG := (excursion_rule c.val w.val).mp w.property.2
    have hnear (g : Exc c.val) (hg : Exceptional G g) : 2*h < gap g w.val :=
      lt_of_not_ge fun he => hout (Or.inl ⟨g, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hg⟩, hwG g, he⟩)
    let M := pairMove c.val G t
    let B := M.block
    have hinit (j : Fin 2) : localWeights (B j) w.val ∈ Feasible f (B j) (exterior (B j) w.val) :=
      ⟨fun _ => w.property.1 _, fun g _ => by rw [assemble_local]; exact hwG g⟩
    let τ (j : Fin 2) := quantile hf (B j)
    have hlen (j : Fin 2) : (B j).length = G.m := by
      rw [DyadicGeometry.length_eq]
      fin_cases j
      · exact G.D_length
      · exact G.E_length
    have hd (j : Fin 2) (i : Fin n) (hi : i ∈ (B j).buffer.levels) :
        |(i.val : ℤ) - G.o.val| ≤ 5*G.m := by
      apply (pair_geometry_properties G).2.2.2.2 i
      fin_cases j
      · exact Finset.mem_union_left _ hi
      · exact Finset.mem_union_right _ hi
    have hδ (j : Fin 2) : M.shift j = h ∨ M.shift j = -h := by
      have he : |M.shift j| = h := by fin_cases j <;> simpa [M, pairMove, abs_neg] using ht
      by_cases hsgn : 0 ≤ M.shift j
      · exact Or.inl ((abs_of_nonneg hsgn).symm.trans he)
      · exact Or.inr (neg_eq_iff_eq_neg.mp ((abs_of_neg (lt_of_not_ge hsgn)).symm.trans he))
    -- Outside the stop events, both terminal sums are feasible.
    have hterminal (j : Fin 2) : 0 < k f (B j) (exterior (B j) w.val)
        (blockSum (B j) w.val + M.shift j) := by
      apply local_failure hf c G (B j) (hlen j) (hd j) w (hinit j) h (M.shift j) hh (hδ j) hnear _ (τ j)
      fin_cases j
      · exact fun he => hout (Or.inr (Or.inl he))
      · exact fun he => hout (Or.inr (Or.inr he))
    -- Convexity keeps every intervening sum feasible.
    have hwin : M.Window hf w.val := by
      refine ⟨hinit, fun u hu j => ?_⟩
      let s := blockSum (B j) w.val
      have hs : 0 < k f (B j) (exterior (B j) w.val) s := local_sum_pos hf _ _ ⟨_, hinit j⟩
      have hconv := (concave_log_local_sum hf (B j) (exterior (B j) w.val)).1
        hs (hterminal j) (sub_nonneg.mpr hu.2) hu.1 (sub_add_cancel 1 u)
      simp only [smul_eq_mul] at hconv
      have he : (1 - u) * s + u * (blockSum (B j) w.val + M.shift j) = s + u * M.shift j := by
        dsimp [s]
        ring
      rw [he] at hconv
      exact hconv
    refine hw ⟨hwin, fun u hu => ?_⟩
    let v (j : Fin 2) : Feasible f (B j) (exterior (B j) w.val) := ⟨_, hinit j⟩
    let a (j : Fin 2) := ((τ j).fiber _ (v j)).2
    let s (j : Fin 2) : Sums f (B j) (exterior (B j) w.val) :=
      ⟨blockSum (B j) w.val + u * M.shift j, hwin.2 u hu j⟩
    let q (j : Fin 2) := (τ j).weights _ (s j) (a j)
    let z := M.at hf ⟨w.val, hwin⟩ u hu
    -- Identify the updated coordinates using the same window and input quantiles.
    have hz (j : Fin 2) (i : Fin (B j).length) :
        z (c.val.val.scoredSite ((B j).toBlock.index i)) = q j i :=
      move_at_active_of_deps quantile_chart hf M ⟨w.val, hwin⟩ u hu j i
        (c.val.val.scoredSite ((B j).toBlock.index i)) rfl (τ j)
    have hzext (x : Site d n) (hx : ¬ ∃ j : Fin 2, ∃ i : Fin (B j).length,
        c.val.val.scoredSite ((B j).toBlock.index i) = x) : z x = w.val x :=
      move_at_inactive hf M ⟨w.val, hwin⟩ u hu x hx
    refine ⟨fun x => ?_, (excursion_rule c.val z).mpr ?_⟩
    · change 0 < f (z x)
      by_cases hex : ∃ j : Fin 2, ∃ i : Fin (B j).length, c.val.val.scoredSite ((B j).toBlock.index i) = x
      · obtain ⟨j, i, rfl⟩ := hex
        rw [hz]
        exact ((τ j).fiber _ |>.symm (s j, a j)).property.1 i
      · rw [hzext x hex]
        exact w.property.1 x
    have hpatch := reassemble_pair D E w.val z (q 0) (q 1) (hz 0) (hz 1)
      (fun x hD hE => hzext x (by rintro ⟨j, i, hi⟩; fin_cases j; exact hD ⟨i, hi⟩; exact hE ⟨i, hi⟩))
    rw [hpatch]
    have hsum (j : Fin 2) : (∑ i, q j i) - blockSum (B j) w.val = u * M.shift j :=
      (congrArg (· - blockSum (B j) w.val) (sum_weights (τ j) _ (s j) (a j))).trans (add_sub_cancel_left _ _)
    have htime : |u * t| ≤ h := by rw [abs_mul, abs_of_nonneg hu.1, ht]; nlinarith only [hu.2, hh]
    refine strict_gaps_after G D E rfl rfl w.val (q 0) (q 1)
      ((τ 0).fiber _ |>.symm (s 0, a 0)).property ((τ 1).fiber _ |>.symm (s 1, a 1)).property
      (u*t) h htime
      ((hsum 0).trans (by simp [M, pairMove]))
      ((hsum 1).trans (by simp [M, pairMove]))
      hwG hnear (fun g hgD hgE => ?_)
    have hchange (j : Fin 2) (hg : g ∉ (B j).localExcursions) :
        |gap g (assemble (exterior (B j) w.val) (q j)) - gap g w.val| ≤ |u*t| := by
      let s₀ := ((τ j).fiber _ (v j)).1
      have hs₀ : s₀.val = blockSum (B j) w.val :=
        (congrArg Prod.fst ((τ j).fiber_eq _ (v j))).trans ((τ j).sum_eq _)
      have hq₀ : (τ j).weights _ s₀ (a j) = localWeights (B j) w.val :=
        congrArg Subtype.val ((τ j).fiber _ |>.symm_apply_apply (v j))
      have hc := gap_change_bound hf (B j) g hg _ (exterior (B j) w.val) (τ j) s₀ (s j) (a j)
      rw [hq₀, hs₀, show (s j).val = blockSum (B j) w.val + u*M.shift j from rfl,
        add_sub_cancel_left, assemble_local] at hc
      fin_cases j <;> simpa [M, pairMove, mul_neg, abs_neg] using hc
    exact ⟨hchange 0 hgD, hchange 1 hgE⟩
  -- Sum the two estimates and let the cellwise quadratic contribution vanish.
  refine (stopQuot_limsup_of_nearTie hf c G S (2*(CD+CE)) ?_).trans ?_
  · have ht : Tendsto (fun h : PosTime => h.val) rightTime (𝓝 (0 : ℝ)) :=
      tendsto_comap.mono_right nhdsWithin_le_nhds
    filter_upwards [ht.eventually (eventually_lt_nhds zero_lt_one)] with h hh
    have h₁ := (measureReal_mono (μ := Pπ c) (hfail h.val h.val h.property.le (abs_of_pos h.property))).trans
      (measureReal_union_le _ _)
    have h₂ := (measureReal_mono (μ := Pπ c) (hfail (-h.val) h.val h.property.le (by rw [abs_neg, abs_of_pos h.property]))).trans
      (measureReal_union_le _ _)
    have h₃ := (measureReal_union_le (μ := Pπ c) (localStops c D h.val) (localStops c E h.val)).trans
      (add_le_add (hCD _ ⟨h.property.le, hh.le⟩) (hCE _ ⟨h.property.le, hh.le⟩))
    change (Pπ c).real _ + (Pπ c).real _ ≤ 2 * (Pπ c).real _ + _
    nlinarith only [h₁, h₂, h₃]
  · exact EReal.coe_le_coe_iff.mpr (by
      have hfam := exceptional_flux hB hf c G hreg
      change (∑ g ∈ S, ν hf c g) ≤ _ at hfam
      linarith only [hfam])

end
end VarianceBound.Fluctuation
