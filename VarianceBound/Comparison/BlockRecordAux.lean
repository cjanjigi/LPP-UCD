module

public import VarianceBound.Common.Basic
import Mathlib.Algebra.Order.Archimedean.Real.Hom
import Mathlib.MeasureTheory.Function.AEEqOfLIntegral
import VarianceBound.Analysis.AffineMarginal
import VarianceBound.Comparison.Distances

@[expose] public section

open MeasureTheory Measure
open scoped BigOperators ENNReal

namespace VarianceBound.Fluctuation.RecordCoordinates

noncomputable section

variable {I J K : Type*} [Fintype I] [Fintype J]

/-- The finite fiber sums used to implement the record projection in eq:monotone. -/
def fiberSum (dst : I → J) : V I →ₗ[ℝ] V J := by
  classical
  let f (x : V I) (a : J) := ∑ i, if dst i = a then x i else 0
  refine ⟨⟨f, ?_⟩, ?_⟩ <;> intros <;> ext a
  · simp only [f, Pi.add_apply, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by split <;> simp_all
  · simp only [f, Pi.smul_apply, Finset.smul_sum]
    exact Finset.sum_congr rfl fun i _ => by split <;> simp_all

omit [Fintype J] in
/-- The finite sum defining one destination coordinate in eq:monotone. -/
theorem fiberSum_apply [DecidableEq J] (dst : I → J) (w : V I) (a : J) :
    fiberSum dst w a = ∑ i, if dst i = a then w i else 0 := by
  unfold fiberSum
  exact Finset.sum_congr rfl fun i _ => by
    by_cases h : dst i = a <;> simp [h]

/-- In eq:monotone each fine coordinate has exactly one coarse destination.
Summing over the two successive fibers adds each input at that destination. -/
theorem fiberSum_comp (dst : I → J) (next : J → K) (w : V I) :
    fiberSum next (fiberSum dst w) = fiberSum (next ∘ dst) w := by
  classical
  funext a
  change (∑ j, if next j = a then (∑ i, if dst i = j then w i else 0) else 0) =
    ∑ i, if next (dst i) = a then w i else 0
  calc
    _ = ∑ j, ∑ i, if dst i = j then (if next j = a then w i else 0) else 0 := by
      apply Finset.sum_congr rfl
      intro j _
      by_cases hj : next j = a <;> simp [hj]
    _ = _ := by rw [Finset.sum_comm]; simp

variable [Fintype K]

/-- Reindex the distinguished and free coordinates,
then add to each distinguished coordinate the sum of its remaining fiber. -/
def sumChart (e : J ⊕ K ≃ I) (dst : K → J) : V I ≃ₗ[ℝ] V J × V K :=
  let reindex : V I ≃ₗ[ℝ] V J × V K :=
    (LinearEquiv.piCongrLeft ℝ (fun _ : J ⊕ K => ℝ) e.symm).trans
    (LinearEquiv.sumPiEquivProdPi ℝ J K (fun _ => ℝ))
  let C := fiberSum dst
  reindex.trans
    { toFun := fun x => (x.1 + C x.2, x.2)
      invFun := fun x => (x.1 - C x.2, x.2)
      left_inv := fun x => Prod.ext (add_sub_cancel_right _ _) rfl
      right_inv := fun x => Prod.ext (sub_add_cancel _ _) rfl
      map_add' := fun x y => by
        refine Prod.ext ?_ rfl
        change x.1 + y.1 + C (x.2 + y.2) = x.1 + C x.2 + (y.1 + C y.2)
        rw [map_add]
        abel
      map_smul' := fun t x => by
        refine Prod.ext ?_ rfl
        change t • x.1 + C (t • x.2) = t • (x.1 + C x.2)
        rw [map_smul, smul_add] }

omit [Fintype J] [Fintype K] in
private theorem add_coordinate_preserving [DecidableEq I] (a : I)
    (c : V {i : I // i ≠ a} →ᵃ[ℝ] ℝ) :
    MeasurePreserving (fun w : V I =>
      Function.update w a (w a + c (fun i => w i))) volume volume := by
  let R := {i : I // i ≠ a}
  let : Fintype {i : I // i = a} := Subtype.fintype (· = a)
  -- Separate the selected coordinate as the scalar factor of Lemma 34.
  let E : V I ≃ᵐ ℝ × V R :=
    (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : I => ℝ) (· = a)).trans
      ((MeasurableEquiv.piUnique (fun _ : {i : I // i = a} => ℝ)).prodCongr
        (MeasurableEquiv.refl (V R)))
  have hE : MeasurePreserving E volume volume := by
    rw [Measure.volume_eq_prod]
    have hSplit := volume_preserving_piEquivPiSubtypeProd (fun _ : I => ℝ) (· = a)
    rw [Measure.volume_eq_prod] at hSplit
    exact ((volume_preserving_piUnique (fun _ : {i : I // i = a} => ℝ)).prod
      (MeasurePreserving.id (volume : Measure (V R)))).comp hSplit
  let S : ℝ × V R → ℝ × V R := fun x => (x.1 + c x.2, x.2)
  have hc := c.continuous_of_finiteDimensional.measurable
  have hS : MeasurePreserving S volume volume := by
    refine ⟨(measurable_fst.add (hc.comp measurable_snd)).prodMk measurable_snd, ?_⟩
    have hMap := map_sum_coordinate (1 : ℝ × V R → ℝ≥0∞) measurable_const c
    change (volume.withDensity 1).map S = volume.withDensity 1 at hMap
    rwa [withDensity_one] at hMap
  -- Return to the original indexing after applying the scalar law to volume.
  have hUpdate : (fun w : V I => Function.update w a (w a + c (fun i => w i))) =
      E.symm ∘ S ∘ E := by
    funext w
    apply E.injective
    rw [Function.comp_apply, E.apply_symm_apply]
    refine Prod.ext ?_ (funext fun i => ?_)
    · change Function.update w a (w a + c (fun i => w i)) a = _
      rw [Function.update_self]
      rfl
    · change Function.update w a (w a + c (fun i => w i)) i = w i
      exact Function.update_of_ne i.property _ _
  rw [hUpdate]
  exact (hE.symm E).comp (hS.comp hE)

/-- Reindex the coordinates and compose the scalar
sum-coordinate laws over the distinguished sites to preserve volume. -/
theorem sumChart_preserving (e : J ⊕ K ≃ I) (dst : K → J) :
    MeasurePreserving (sumChart e dst) volume volume := by
  classical
  let shear (s : Finset J) (w : V (J ⊕ K)) : V (J ⊕ K) := fun i =>
    match i with
    | .inl j => if j ∈ s then w (.inl j) + fiberSum dst (fun k => w (.inr k)) j else w (.inl j)
    | .inr k => w (.inr k)
  -- Each scalar change sees the same free coordinates as the preceding changes.
  have hShear (s : Finset J) : MeasurePreserving (shear s) volume volume := by
    induction s using Finset.induction_on with
    | empty =>
        have hEmpty : shear ∅ = id := by
          funext w i
          cases i <;> simp [shear]
        rw [hEmpty]
        exact MeasurePreserving.id volume
    | @insert a s ha ih =>
        let R := {i : J ⊕ K // i ≠ .inl a}
        let free : V R →ₗ[ℝ] V K :=
          LinearMap.pi fun k => LinearMap.proj (⟨.inr k, by simp⟩ : R)
        let c := ((LinearMap.proj a).comp ((fiberSum dst).comp free)).toAffineMap
        have hInsert : shear (insert a s) =
            (fun w : V (J ⊕ K) => Function.update w (.inl a) (w (.inl a) + c (fun i => w i))) ∘
              shear s := by
          funext w i
          cases i with
          | inl j =>
              by_cases hj : j = a
              · subst j
                simp [shear, ha, c, free]
                rfl
              · simp [shear, hj, Function.update_of_ne]
          | inr k => simp [shear, Function.update_of_ne]
        rw [hInsert]
        exact (add_coordinate_preserving (.inl a) c).comp ih
  -- The full composition has the pointwise formula of the original chart.
  let split := MeasurableEquiv.sumPiEquivProdPi (fun _ : J ⊕ K => ℝ)
  let reindex := MeasurableEquiv.piCongrLeft (fun _ : J ⊕ K => ℝ) e.symm
  have hChart : (sumChart e dst : V I → V J × V K) = split ∘ shear Finset.univ ∘ reindex := by
    funext w
    refine Prod.ext (funext fun a => ?_) rfl
    change _ = shear Finset.univ (reindex w) (.inl a)
    simp only [shear, Finset.mem_univ, ite_true]
    rfl
  rw [hChart]
  exact (volume_measurePreserving_sumPiEquivProdPi _).comp
    ((hShear Finset.univ).comp (volume_measurePreserving_piCongrLeft _ e.symm))

omit [Fintype I] [Fintype J] in
/-- The distinguished coordinate of each fiber
is recovered by subtracting the free coordinates from its sum. -/
theorem sumChart_symm_inl (e : J ⊕ K ≃ I) (dst : K → J)
    (y : V J) (u : V K) (a : J) :
    (sumChart e dst).symm (y, u) (e (.inl a)) = y a - fiberSum dst u a := by
  simp [sumChart, LinearEquiv.piCongrLeft]

omit [Fintype I] [Fintype J] in
/-- The inverse chart copies each free coordinate. -/
theorem sumChart_symm_inr (e : J ⊕ K ≃ I) (dst : K → J)
    (y : V J) (u : V K) (i : K) :
    (sumChart e dst).symm (y, u) (e (.inr i)) = u i := by
  simp [sumChart, LinearEquiv.piCongrLeft]

/-- The first chart factor records the sums of the
whole fibers, when the distinguished coordinate lies in its designated fiber. -/
theorem sumChart_fst (e : J ⊕ K ≃ I) (dst : I → J) (h : ∀ a, dst (e (.inl a)) = a)
    (w : V I) :
    (sumChart e (dst ∘ e ∘ Sum.inr) w).1 = fiberSum dst w := by
  classical
  funext a
  let E := sumChart e (dst ∘ e ∘ Sum.inr)
  let y := (E w).1
  let u := (E w).2
  have hz : E w = (y, u) := (Prod.eta _).symm
  have hleft := sumChart_symm_inl e (dst ∘ e ∘ Sum.inr) y u a
  have hright := sumChart_symm_inr e (dst ∘ e ∘ Sum.inr) y u
  change E.symm (y, u) (e (.inl a)) = _ at hleft
  change ∀ i, E.symm (y, u) (e (.inr i)) = _ at hright
  rw [← hz, LinearEquiv.symm_apply_apply] at hleft hright
  change (E w).1 a = ∑ i, if dst i = a then w i else 0
  rw [hz, ← e.sum_comp (fun i => if dst i = a then w i else 0), Fintype.sum_sum_type]
  simp only [h, Finset.sum_ite_eq', Finset.mem_univ, ite_true, hright]
  exact eq_add_of_sub_eq hleft.symm

variable {X Y : Type*} [MeasureSpace X] [MeasureSpace Y]

/-- Transport a PDF through a volume-preserving
coordinate equivalence by pulling its density back through the inverse. -/
def chartPDF (p : PDF X) (e : X ≃ᵐ Y) (he : MeasurePreserving e volume volume) : PDF Y :=
  ⟨p ∘ e.symm, p.measurable_density.comp e.symm.measurable,
    ((he.symm e).lintegral_comp p.measurable_density).trans p.unit_mass⟩

/-- The transported PDF gives the pushed law. -/
theorem chartPDF_law (p : PDF X) (e : X ≃ᵐ Y) (he : MeasurePreserving e volume volume) :
    (chartPDF p e he).law = p.law.map e := by
  refine Measure.ext fun s hs => ?_
  rw [PDF.law, Measure.map_apply e.measurable hs, PDF.law, withDensity_apply _ hs,
    withDensity_apply _ (e.measurable hs), ← lintegral_indicator hs,
    ← lintegral_indicator (e.measurable hs)]
  have hm := (p.measurable_density.comp e.symm.measurable).indicator hs
  change (∫⁻ a, s.indicator (p.density ∘ e.symm) a) = _
  rw [← he.lintegral_comp hm]
  apply lintegral_congr
  intro x
  by_cases hx : e x ∈ s
  · simp [hx]
  · simp [hx]

/-- The distances in sec:comparison are invariant under a common change by a
volume-preserving equivalence. The distance measurability argument restates the
private `measurable_edist_density` in `VarianceBound.Comparison.Distances` and can
use that lemma if it is exported. -/
theorem chartPDF_dist (p q : PDF X) (e : X ≃ᵐ Y) (he : MeasurePreserving e volume volume) :
    TV (chartPDF p e he) (chartPDF q e he) = TV p q ∧
    H2 (chartPDF p e he) (chartPDF q e he) = H2 p q := by
  have hTV : Measurable (fun x => edist (p x) (q x)) :=
    by
      simp only [ENNReal.edist_eq_max]
      exact (p.measurable_density.sub q.measurable_density).max
        (q.measurable_density.sub p.measurable_density)
  have hH : Measurable (fun x => (p x * q x) ^ (1 / 2 : ℝ)) :=
    (p.measurable_density.mul q.measurable_density).pow_const _
  exact ⟨congrArg (fun a : ℝ≥0∞ => (a / 2).toReal) ((he.symm e).lintegral_comp hTV),
    congrArg (fun a : ℝ≥0∞ => 1 - a.toReal) ((he.symm e).lintegral_comp hH)⟩

/-- The distances in sec:comparison depend only on the laws of the two PDFs. -/
theorem pdf_dist_congr [SigmaFinite (volume : Measure X)] {p q p' q' : PDF X}
    (hp : p.law = p'.law) (hq : q.law = q'.law) :
    TV p q = TV p' q' ∧ H2 p q = H2 p' q' := by
  have hp' := (withDensity_eq_iff_of_sigmaFinite p.measurable_density.aemeasurable
    p'.measurable_density.aemeasurable).mp hp
  have hq' := (withDensity_eq_iff_of_sigmaFinite q.measurable_density.aemeasurable
    q'.measurable_density.aemeasurable).mp hq
  have hTV : (fun x => edist (p x) (q x)) =ᵐ[volume] fun x => edist (p' x) (q' x) := by
    filter_upwards [hp', hq'] with x hx hy
    rw [hx, hy]
  have hH : (fun x => (p x * q x) ^ (1 / 2 : ℝ)) =ᵐ[volume]
      fun x => (p' x * q' x) ^ (1 / 2 : ℝ) := by
    filter_upwards [hp', hq'] with x hx hy
    rw [hx, hy]
  exact ⟨congrArg (fun a : ℝ≥0∞ => (a / 2).toReal) (lintegral_congr_ae hTV),
    congrArg (fun a : ℝ≥0∞ => 1 - a.toReal) (lintegral_congr_ae hH)⟩

/-- The density translation of eq:A pushes the law forward by addition. -/
theorem translate_law {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [MeasureSpace X] [BorelSpace X] [IsAddHaarMeasure (volume : Measure X)]
    (p : PDF X) (v : X) :
    (translate p v).law = p.law.map (fun x => x + v) := by
  let e : X ≃ᵐ X :=
    { toEquiv := ⟨fun x => x + v, fun x => x - v,
        fun x => add_sub_cancel_right x v, fun x => sub_add_cancel x v⟩
      measurable_toFun := measurable_id.add_const v
      measurable_invFun := measurable_id.sub_const v }
  exact chartPDF_law p e (measurePreserving_add_right volume v)

/-- The projection inequalities of eq:monotone for a coarsening by finite
sums. Reindex by choosing a distinguished coordinate in each fiber. -/
theorem fiberSum_dist_contract (dst : I → J) (hdst : Function.Surjective dst)
    {p q : PDF (V I)} {p' q' : PDF (V J)}
    (hp : p.law.map (fiberSum dst) = p'.law) (hq : q.law.map (fiberSum dst) = q'.law) :
    TV p' q' ≤ TV p q ∧ H2 p' q' ≤ H2 p q := by
  classical
  -- Keep one coordinate in each fiber and use all remaining coordinates as free variables.
  let s : J → I := fun j => Classical.choose (hdst j)
  have hs : Function.RightInverse s dst := fun j => Classical.choose_spec (hdst j)
  let R := {i : I // i ∉ Set.range s}
  let : Fintype R := Fintype.ofFinite _
  let e : J ⊕ R ≃ I :=
    (Equiv.sumCongr (Equiv.ofInjective s hs.injective) (Equiv.refl R)).trans
      (Equiv.sumCompl (· ∈ Set.range s))
  let r := dst ∘ e ∘ Sum.inr
  let E := (sumChart e r).toContinuousLinearEquiv.toHomeomorph.toMeasurableEquiv
  have hE : MeasurePreserving E volume volume := sumChart_preserving e r
  have hfst : Prod.fst ∘ E = fiberSum dst :=
    funext (sumChart_fst e dst fun j => hs j)
  -- Marginalizing over the free coordinates gives the two designated coarse laws.
  have marginalLaw (a : PDF (V I)) :
      (marginalPDF (chartPDF a E hE)).law = a.law.map (fiberSum dst) := by
    rw [← hfst, ← Measure.map_map measurable_fst E.measurable, ← chartPDF_law a E hE]
    simp only [PDF.law]
    rw [Measure.volume_eq_prod, map_marginal _ _ _ (chartPDF a E hE).measurable_density]
    rfl
  have hd := dist_contract (chartPDF p E hE) (chartPDF q E hE)
  have hsource := chartPDF_dist p q E hE
  have htarget := pdf_dist_congr ((marginalLaw p).trans hp) ((marginalLaw q).trans hq)
  exact ⟨htarget.1.symm.le.trans (hd.1.trans_eq hsource.1),
    htarget.2.symm.le.trans (hd.2.trans_eq hsource.2)⟩

end

end VarianceBound.Fluctuation.RecordCoordinates
