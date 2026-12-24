module

public import VarianceBound.GrowthRoughness.Frozen.Setting.IsDensityConstant
public import VarianceBound.GrowthRoughness.Frozen.Setting.IsIndependentInitial
public import VarianceBound.GrowthRoughness.Proofs.GeometryDefs
import all VarianceBound.GrowthRoughness.Frozen.Setting.Hm
public import VarianceBound.GrowthRoughness.Frozen.Setting.Height
import Mathlib.MeasureTheory.Measure.RegularityCompacts
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Topology.UniformSpace.Uniformizable
import VarianceBound.GrowthRoughness.Frozen.Setting.HeightMeasurable
import VarianceBound.GrowthRoughness.Frozen.Stationary.NoiseLawIid
import VarianceBound.GrowthRoughness.Proofs.HeightWindow

@[expose] public section

namespace VarianceBound.GrowthRoughness

open VarianceBound.Fluctuation MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal

universe u

private theorem height_factors_through_prefix {Ω : Type*} {D : ℕ+} {S : Substrate}
    (η : ℕ × Sites D S → Ω → ℝ) (h₀ : Ω → Sites D S → ℝ) (r : ℕ) :
    ∃ F : (Sites D S → ℝ) × (Fin r × Sites D S → ℝ) → Sites D S → ℝ,
      Measurable F ∧ ∀ ω, F (h₀ ω, fun i => η (i.1.val, i.2) ω) = height η h₀ r ω := by
  induction r with
  | zero => exact ⟨Prod.fst, measurable_fst, fun _ => rfl⟩
  | succ r ih =>
    obtain ⟨F, hF, hrec⟩ := ih
    let restrict (z : Fin (r + 1) × Sites D S → ℝ) (i : Fin r × Sites D S) :=
      z (i.1.castSucc, i.2)
    let fresh (z : Fin (r + 1) × Sites D S → ℝ) (x : Sites D S) :=
      z (Fin.last r, x)
    refine ⟨fun p => update (D := D) (S := S) (F (p.1, restrict p.2)) (fresh p.2), ?_, ?_⟩
    · -- The previous prefix and the new layer are measurable coordinate restrictions.
      have hprefix : Measurable restrict := Measurable.of_eval fun _ => measurable_pi_apply _
      exact height_measurable (D := D) (S := S) (η := fun i p => fresh p.2 i.2)
        (fun i => (measurable_pi_apply (Fin.last r, i.2)).comp measurable_snd)
        (hF.comp (measurable_fst.prodMk (hprefix.comp measurable_snd))) 1
    · intro ω
      change update (D := D) (S := S) (F (h₀ ω, fun i => η (i.1.val, i.2) ω))
        (fun x => η (r, x) ω) = _
      rw [hrec]
      rfl

private theorem path_vertex_mem_scoredBall {D : ℕ+} {S : Substrate} {m : ℕ+}
    {x : Sites D S} (p : Paths m x) (j : Fin m.val) :
    p.val j.castSucc ∈ scoredBall m x := by
  classical
  -- Lift the prefix displacement to integer coordinates and count the steps.
  have hoff (n : ℕ) (hn : n ≤ m.val) :
      ∃ v : Fin D.val → ℤ, (∑ i, (v i).natAbs) ≤ n ∧
        p.val ⟨n, by omega⟩ = x + signedOffset D S v := by
    induction n with
    | zero =>
      refine ⟨0, by simp, p.property.1.trans ?_⟩
      cases S <;> simp [signedOffset, Pi.zero_def]
    | succ n ih =>
      obtain ⟨v, hv, hloc⟩ := ih (by omega)
      obtain ⟨a, ha, hstep⟩ := p.property.2 ⟨n, by omega⟩
      change p.val ⟨n + 1, by omega⟩ = p.val ⟨n, by omega⟩ + a at hstep
      rw [hloc] at hstep
      rw [Aplus, Finset.mem_insert, Finset.mem_image] at ha
      rcases ha with rfl | ⟨i, _, rfl⟩
      · refine ⟨v, hv.trans (Nat.le_succ n), hstep.trans ?_⟩
        cases S <;> exact add_zero (x + signedOffset D _ v)
      · let e : Fin D.val → ℤ := Pi.single i 1
        refine ⟨v + e, ?_, hstep.trans ?_⟩
        · have he : (∑ k, (e k).natAbs) = 1 := by
            simp only [e, Pi.single_apply, apply_ite Int.natAbs, Int.natAbs_one,
              Int.natAbs_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
          calc
            (∑ k, ((v + e) k).natAbs) ≤ ∑ k, ((v k).natAbs + (e k).natAbs) :=
              Finset.sum_le_sum fun k _ => Int.natAbs_add_le (v k) (e k)
            _ ≤ n + 1 := by rw [Finset.sum_add_distrib, he]; exact Nat.add_le_add_right hv 1
        · cases S with
          | infinite => exact add_assoc x v e
          | torus L =>
            change x + (fun k => (v k : ZMod L.val)) + basisStep D (.torus L) i =
              x + (fun k => ((v k + e k : ℤ) : ZMod L.val))
            funext k
            change x k + (v k : ZMod L.val) + basisStep D (.torus L) i k =
              x k + ((v k + e k : ℤ) : ZMod L.val)
            rw [Int.cast_add, add_assoc]
            simp only [basisStep, e, Pi.single_apply, apply_ite (Int.cast : ℤ → ZMod L.val),
              Int.cast_one, Int.cast_zero]
  obtain ⟨v, hv, hloc⟩ := hoff j.val j.isLt.le
  exact ⟨v, hv.trans (by omega), hloc⟩

private def scoredIndex {D : ℕ+} {S : Substrate} {m : ℕ+} {x : Sites D S}
    (pj : Paths m x × Fin m.val) : ℕ × Sites D S :=
  (m.val - 1 - pj.2.val, pj.1.val pj.2.castSucc)

private abbrev Scored {D : ℕ+} {S : Substrate} (m : ℕ+) (x : Sites D S) :=
  Set.range (scoredIndex (m := m) (x := x))

private theorem scored_finite {D : ℕ+} {S : Substrate} (m : ℕ+) (x : Sites D S) :
    Finite (Scored m x) := by
  let : Finite (Paths m x) := paths_finite
  exact Set.finite_range scoredIndex |>.to_subtype

private noncomputable def scoredMaximumOnPair {D : ℕ+} {S : Substrate} (m : ℕ+)
    (x : Sites D S) : (Sites D S → ℝ) × (Scored m x → ℝ) → ℝ := by
  classical
  let : Finite (Paths m x) := paths_finite
  let : Fintype (Paths m x) := Fintype.ofFinite _
  let stay : Paths m x := ⟨fun _ => x, rfl, fun _ => ⟨0, Finset.mem_insert_self .., by
    cases S <;> exact (add_zero x).symm⟩⟩
  exact Finset.univ.sup' ⟨stay, Finset.mem_univ stay⟩ fun q a =>
    (∑ j : Fin m.val, a.2 ⟨scoredIndex (q, j), ⟨(q, j), rfl⟩⟩) + a.1 (q.val (Fin.last m))

private noncomputable abbrev scoredMaximum {D : ℕ+} {S : Substrate} (m : ℕ+)
    (x : Sites D S) (p : Sites D S → ℝ) (z : Scored m x → ℝ) : ℝ :=
  scoredMaximumOnPair m x (p, z)

private theorem measurable_scoredMaximum {D : ℕ+} {S : Substrate} (m : ℕ+)
    (x : Sites D S) : Measurable (scoredMaximumOnPair m x) := by
  unfold scoredMaximumOnPair
  refine Finset.measurable_sup' _ fun q _ => ?_
  exact (Finset.measurable_sum _ fun j _ =>
    (measurable_pi_apply (⟨scoredIndex (q, j), ⟨(q, j), rfl⟩⟩ : Scored m x)).comp
      measurable_snd).add
    ((measurable_pi_apply (q.val (Fin.last m))).comp measurable_fst)

private theorem measurable_scoredMaximum_reward {D : ℕ+} {S : Substrate} (m : ℕ+)
    (x : Sites D S) (p : Sites D S → ℝ) : Measurable (scoredMaximum m x p) :=
  (measurable_scoredMaximum m x).comp (measurable_const.prodMk measurable_id)

private theorem scoredMaximum_eq_Hm {Ω : Type*} {D : ℕ+} {S : Substrate}
    (η : ℕ × Sites D S → Ω → ℝ) (m : ℕ+) (x : Sites D S)
    (p : Sites D S → ℝ) (ω : Ω) :
    scoredMaximum m x p (fun j => η j.val ω) = Hm η m x p ω := by
  unfold scoredMaximum scoredMaximumOnPair Hm
  exact Finset.sup'_apply (β := (Sites D S → ℝ) × (Scored m x → ℝ)) (C := fun _ => ℝ) _ _ _

private theorem map_iid_coords {Ω : Type*} [MeasurableSpace Ω] {D : ℕ+} {S : Substrate}
    (P : Measure Ω) [IsProbabilityMeasure P] {f : ℝ → ℝ} {hf : LogConcaveDensity f}
    {η : ℕ × Sites D S → Ω → ℝ} (hη : IIDNoise P f hf η)
    {ι : Type*} [Fintype ι] (e : ι → ℕ × Sites D S) (he : Function.Injective e) :
    P.map (fun ω i => η (e i) ω) = Measure.pi (fun _ : ι => (noiseMarginal f hf : Measure ℝ)) := by
  rw [(hη.1.precomp he).map_fun_eq_pi_map (fun i => (hη.2 (e i)).measurable.aemeasurable)]
  exact congrArg Measure.pi (funext fun i => (hη.2 (e i)).map_eq)

private noncomputable def heightKernel {D : ℕ+} {S : Substrate} (m : ℕ+) (x : Sites D S)
    (μ : Measure (Scored m x → ℝ)) [IsFiniteMeasure μ] : Kernel (Sites D S → ℝ) ℝ :=
  (Kernel.id ×ₖ Kernel.const (Sites D S → ℝ) μ).map (scoredMaximumOnPair m x)

private theorem heightKernel_apply {D : ℕ+} {S : Substrate} (m : ℕ+) (x : Sites D S)
    (μ : Measure (Scored m x → ℝ)) [IsFiniteMeasure μ] (p : Sites D S → ℝ) :
    heightKernel m x μ p = μ.map (scoredMaximum m x p) := by
  apply Measure.ext
  intro B hB
  rw [heightKernel, Kernel.map_apply' _ (measurable_scoredMaximum m x) _ hB,
    Kernel.id_prod_apply' _ _ (measurable_scoredMaximum m x hB), Kernel.const_apply,
    Measure.map_apply (measurable_scoredMaximum_reward m x p) hB]
  rfl

private theorem heightKernel_le {D : ℕ+} {S : Substrate} (c : ℝ)
    (hc : c ∈ Set.Ioc (0 : ℝ) 1) (C : ℝ≥0) (hC : 1 ≤ C)
    (hcap : IsDensityConstant.{u} c hc D C)
    (f : ℝ → ℝ) (hf : LogConcaveDensity f) (m : ℕ+) (hm : DensityWindow S m)
    (x : Sites D S) (p : Sites D S → ℝ) [Fintype (Scored m x)] :
    heightKernel m x (Measure.pi (fun _ : Scored m x => (noiseMarginal f hf : Measure ℝ))) p ≤
      kappa c hc D C hC f hf m • (volume : Measure ℝ) := by
  -- Lift the canonical field to the universe of the density premise.
  let ν := (noiseLaw D S f hf).val
  let : IsProbabilityMeasure ν := (noiseLaw D S f hf).prop
  let e : ULift.{u} (ℕ × Sites D S → ℝ) ≃ᵐ (ℕ × Sites D S → ℝ) := MeasurableEquiv.ulift
  let Q := ν.map e.symm
  have hdown : MeasurePreserving e Q ν := by
    refine ⟨e.measurable, ?_⟩
    exact (Measure.map_map e.measurable e.symm.measurable).trans (by simp [e])
  let : IsProbabilityMeasure Q := (Measure.isProbabilityMeasure_map_iff
    e.symm.measurable.aemeasurable).2 inferInstance
  have hcanonical := noiseLaw_iid D S f hf
  let ξ (j : ℕ × Sites D S) (z : ULift.{u} (ℕ × Sites D S → ℝ)) := e z j
  have hξ : IIDNoise Q f hf ξ := by
    have hcoord j : MeasurePreserving (ξ j) Q (noiseMarginal f hf : Measure ℝ) :=
      (hcanonical.2 j).comp hdown
    refine ⟨(iIndepFun_iff_map_fun_eq_infinitePi_map (fun j => (hcoord j).measurable)).2 ?_,
      hcoord⟩
    simp_rw [(hcoord _).map_eq]
    exact hdown.map_eq
  -- The finite projection has the kernel's reference law at every reward profile.
  obtain ⟨hC', hbound⟩ := hcap
  have hpdf := hbound _ Q S f hf ξ hξ m hm x p
  have hlaw : heightKernel m x (Measure.pi (fun _ : Scored m x => (noiseMarginal f hf : Measure ℝ))) p =
      Q.map (Hm ξ m x p) := by
    rw [heightKernel_apply, ← map_iid_coords Q hξ Subtype.val Subtype.val_injective,
      Measure.map_map (measurable_scoredMaximum_reward m x p)
        (Measurable.of_eval fun j => (hξ.2 j.val).measurable)]
    exact congrArg Q.map (funext (scoredMaximum_eq_Hm ξ m x p))
  rw [hlaw]
  let := hpdf.2.1
  rw [map_eq_withDensity_pdf (Hm ξ m x p) Q volume, ← withDensity_const]
  exact withDensity_mono ((ENNReal.ae_le_essSup _).mono fun _ h => h.trans hpdf.2.2)

private theorem past_future_product {Ω : Type*} [MeasurableSpace Ω] {D : ℕ+} {S : Substrate}
    (P : Measure Ω) [IsProbabilityMeasure P] {f : ℝ → ℝ} {hf : LogConcaveDensity f}
    {η : ℕ × Sites D S → Ω → ℝ} (hη : IIDNoise P f hf η)
    {h₀ : Ω → Sites D S → ℝ} (hh₀ : IsIndependentInitial P η h₀)
    (r : ℕ) {ι : Type*} {J : ι → Type*} (e : ((i : ι) × J i) → ℕ × Sites D S)
    (he : ∀ i, r ≤ (e i).1) :
    let past := fun ω => (h₀ ω, fun i : Fin r × Sites D S => η (i.1.val, i.2) ω)
    let future := fun ω i j => η (e ⟨i, j⟩) ω
    P.map (fun ω => (past ω, future ω)) = (P.map past).prod (P.map future) := by
  let before : Set (ℕ × Sites D S) := {i | i.1 < r}
  let after : Set (ℕ × Sites D S) := {i | r ≤ i.1}
  let restrictPast (z : ℕ × Sites D S → ℝ) (i : Fin r × Sites D S) := z (i.1.val, i.2)
  let restrictFuture (z : ℕ × Sites D S → ℝ) (i : ι) (j : J i) := z (e ⟨i, j⟩)
  let field (ω : Ω) (i : ℕ × Sites D S) := η i ω
  let Y := restrictPast ∘ field
  let Z := restrictFuture ∘ field
  have hηm i := (hη.2 i).measurable
  have hmY : Measurable Y := Measurable.of_eval fun _ => hηm _
  have hmZ : Measurable Z := Measurable.of_eval fun _ => Measurable.of_eval fun _ => hηm _
  have hmRestrictPast : Measurable restrictPast := Measurable.of_eval fun _ => measurable_pi_apply _
  have hmRestrictFuture : Measurable restrictFuture :=
    Measurable.of_eval fun _ => Measurable.of_eval fun _ => measurable_pi_apply _
  -- The two noise vectors use disjoint time ranges.
  have hdisj : Disjoint before after :=
    Set.disjoint_left.mpr fun _ hb ha => (Nat.not_lt_of_ge ha) hb
  have hindYZ : IndepFun Y Z P := (hη.1.indepFun_set before after hdisj hηm).comp
    (Measurable.of_eval fun i : Fin r × Sites D S =>
      measurable_pi_apply (⟨(i.1.val, i.2), i.1.isLt⟩ : before))
    (Measurable.of_eval fun i => Measurable.of_eval fun j =>
      measurable_pi_apply (⟨e ⟨i, j⟩, he ⟨i, j⟩⟩ : after))
  have hind₀ := hh₀.2.comp measurable_id (hmRestrictPast.prodMk hmRestrictFuture)
  have hnest := hind₀.map_prod_eq_prod_map_map hh₀.1.aemeasurable (hmY.prodMk hmZ).aemeasurable
  rw [hindYZ.map_prod_eq_prod_map_map hmY.aemeasurable hmZ.aemeasurable] at hnest
  -- Reassociate the three factors to keep the initial profile with the past.
  have hpair := (hh₀.2.comp measurable_id hmRestrictPast).map_prod_eq_prod_map_map
    hh₀.1.aemeasurable hmY.aemeasurable
  change P.map (fun ω => ((h₀ ω, Y ω), Z ω)) =
    (P.map (fun ω => (h₀ ω, Y ω))).prod (P.map Z)
  rw [hpair]
  let assoc : (((Sites D S → ℝ) × (Fin r × Sites D S → ℝ)) × ((i : ι) → J i → ℝ)) ≃ᵐ
      ((Sites D S → ℝ) × (Fin r × Sites D S → ℝ) × ((i : ι) → J i → ℝ)) :=
    MeasurableEquiv.prodAssoc
  let : IsProbabilityMeasure (P.map Z) :=
    (Measure.isProbabilityMeasure_map_iff hmZ.aemeasurable).2 inferInstance
  apply assoc.measurableEmbedding.map_injective
  rw [Measure.map_map assoc.measurable ((hh₀.1.prodMk hmY).prodMk hmZ), Measure.prodAssoc_prod]
  exact hnest

private theorem scored_tuple_injective {D : ℕ+} {S : Substrate} (r : ℕ) (m : ℕ+)
    {k : ℕ} (x : Fin k → Sites D S)
    (hdisj : Pairwise (fun i j => Disjoint (scoredBall m (x i)) (scoredBall m (x j)))) :
    Function.Injective (fun j : (i : Fin k) × Scored m (x i) =>
      (r + j.2.val.1, j.2.val.2)) := by
  intro a b hab
  change (r + a.2.val.1, a.2.val.2) = (r + b.2.val.1, b.2.val.2) at hab
  have hsite := congrArg (Prod.snd : ℕ × Sites D S → Sites D S) hab
  have htime := congrArg (Prod.fst : ℕ × Sites D S → ℕ) hab
  have hmem (j : (i : Fin k) × Scored m (x i)) :
      j.2.val.2 ∈ scoredBall m (x j.1) := by
    obtain ⟨q, hq⟩ := j.2.property
    rw [← hq]
    exact path_vertex_mem_scoredBall q.1 q.2
  have hi : a.1 = b.1 := by
    by_contra hne
    exact Set.disjoint_left.mp (hdisj hne) (hmem a) (hsite ▸ hmem b)
  obtain ⟨i, a⟩ := a
  obtain ⟨j, b⟩ := b
  change i = j at hi
  subst j
  have hab' : a = b := Subtype.ext (Prod.ext
    (Nat.add_left_cancel htime) hsite)
  exact congrArg (Sigma.mk i) hab'

private theorem map_iid_blocks {Ω : Type*} [MeasurableSpace Ω] {D : ℕ+} {S : Substrate}
    (P : Measure Ω) [IsProbabilityMeasure P] {f : ℝ → ℝ} {hf : LogConcaveDensity f}
    {η : ℕ × Sites D S → Ω → ℝ} (hη : IIDNoise P f hf η)
    {ι : Type*} [Fintype ι] {J : ι → Type*} [∀ i, Fintype (J i)]
    (e : ((i : ι) × J i) → ℕ × Sites D S) (he : Function.Injective e) :
    P.map (fun ω i j => η (e ⟨i, j⟩) ω) =
      Measure.pi (fun i => Measure.pi (fun _ : J i => (noiseMarginal f hf : Measure ℝ))) := by
  let curry := MeasurableEquiv.piCurry (fun (i : ι) (_ : J i) => ℝ)
  have hgroup := congrArg (Measure.map curry) (map_iid_coords P hη e he)
  have hflat : Measurable (fun ω j => η (e j) ω) :=
    Measurable.of_eval fun j => (hη.2 (e j)).measurable
  have hcurry : curry ∘ (fun ω j => η (e j) ω) = fun ω i j => η (e ⟨i, j⟩) ω := by
    funext ω i j
    rfl
  rw [Measure.map_map curry.measurable hflat, hcurry, ← Measure.infinitePi_eq_pi,
    Measure.infinitePi_map_piCurry (fun (i : ι) (_ : J i) => (noiseMarginal f hf : Measure ℝ))]
    at hgroup
  simpa only [Measure.infinitePi_eq_pi] using hgroup

private theorem product_past_test {Ω α β γ : Type*}
    [MeasurableSpace Ω] [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (Y : Ω → α) (Z : Ω → β) (hY : Measurable Y) (hZ : Measurable Z)
    (ν : Measure β) [IsFiniteMeasure ν]
    (hpair : P.map (fun ω => (Y ω, Z ω)) = (P.map Y).prod ν)
    (H : α × β → γ) (hH : Measurable H)
    (A : Set α) (hA : MeasurableSet A) (B : Set γ) (hB : MeasurableSet B) :
    P {ω | Y ω ∈ A ∧ H (Y ω, Z ω) ∈ B} =
      ∫⁻ ω in Y ⁻¹' A, (ν.map (fun z => H (Y ω, z))) B ∂P := by
  let E := H ⁻¹' B
  have hE : MeasurableSet E := hH hB
  let : IsProbabilityMeasure (P.map Y) :=
    (Measure.isProbabilityMeasure_map_iff hY.aemeasurable).2 inferInstance
  have hevent :
      {ω | Y ω ∈ A ∧ H (Y ω, Z ω) ∈ B} =
        (fun ω => (Y ω, Z ω)) ⁻¹' (E ∩ (A ×ˢ Set.univ)) := by
    ext ω
    exact ⟨fun ⟨ha, hb⟩ => ⟨hb, ha, Set.mem_univ _⟩, fun ⟨hb, ha, _⟩ => ⟨ha, hb⟩⟩
  rw [hevent, ← Measure.map_apply (hY.prodMk hZ) (hE.inter (hA.prod MeasurableSet.univ)),
    hpair, ← Measure.restrict_apply hE, ← Measure.restrict_prod_eq_prod_univ]
  -- Tonelli integrates future-section probabilities over the restricted past law.
  have hI : Measurable (E.indicator (1 : α × β → ℝ≥0∞)) := measurable_const.indicator hE
  rw [← lintegral_indicator_one hE, lintegral_prod _ hI.aemeasurable]
  let sectionProb (a : α) := ν (Prod.mk a ⁻¹' E)
  have hmSection : Measurable sectionProb := measurable_measure_prodMk_left_finite hE
  calc
    _ = ∫⁻ a in A, sectionProb a ∂P.map Y := by
      apply lintegral_congr
      intro a
      have hEa : MeasurableSet (Prod.mk a ⁻¹' E) :=
        hE.preimage (measurable_const.prodMk measurable_id)
      simp only [← Set.indicator_comp_right, Function.comp_def]
      exact lintegral_indicator_one hEa
    _ = ∫⁻ ω in Y ⁻¹' A, sectionProb (Y ω) ∂P := setLIntegral_map hA hmSection hY
    _ = _ := by
      apply lintegral_congr
      intro ω
      have hslice : Measurable (fun z : β => H (Y ω, z)) :=
        hH.comp (measurable_const.prodMk measurable_id)
      exact (Measure.map_apply hslice hB).symm

/-- The past-test identity in `lem:cond(a,b)` gives the product of the capped height kernels.
The measurable kernels and tests implement the conditioning in `Fr`. -/
theorem conditional_height_laws {Ω : Type u} [MeasurableSpace Ω]
    {D : ℕ+} {S : Substrate} (P : Measure Ω) [IsProbabilityMeasure P]
    (c : ℝ) (hc : c ∈ Set.Ioc (0 : ℝ) 1)
    (C : ℝ≥0) (hC : 1 ≤ C) (hcap : IsDensityConstant.{u} c hc D C)
    (f : ℝ → ℝ) (hf : LogConcaveDensity f)
    (η : ℕ × Sites D S → Ω → ℝ) (hη : IIDNoise P f hf η)
    (h₀ : Ω → Sites D S → ℝ) (hh₀ : IsIndependentInitial P η h₀)
    (t : ℕ) (m : ℕ+) (hmt : m.val ≤ t) (hm : DensityWindow S m)
    (k : ℕ) (x : Fin k → Sites D S)
    (hdisj : Pairwise (fun i j => Disjoint (scoredBall m (x i)) (scoredBall m (x j)))) :
    let past := fun ω => (h₀ ω, fun i : Fin (t - m.val) × Sites D S => η (i.1.val, i.2) ω)
    ∃ K : Fin k → Kernel (Sites D S → ℝ) ℝ,
      (∀ i, IsMarkovKernel (K i)) ∧
      (∀ i p, K i p ≤ kappa c hc D C hC f hf m • (volume : Measure ℝ)) ∧
      ∀ (A : Set ((Sites D S → ℝ) × (Fin (t - m.val) × Sites D S → ℝ)))
        (_hA : MeasurableSet A) (B : Set (Fin k → ℝ)) (_hB : MeasurableSet B),
        P {ω | past ω ∈ A ∧ (fun i => height η h₀ t ω (x i)) ∈ B} =
          ∫⁻ ω in past ⁻¹' A,
            Measure.pi (fun i => K i (height η h₀ (t - m.val) ω)) B ∂P := by
  classical
  let r := t - m.val
  let Past := (Sites D S → ℝ) × (Fin r × Sites D S → ℝ)
  let past (ω : Ω) : Past := (h₀ ω, fun i => η (i.1.val, i.2) ω)
  have hpast : Measurable past :=
    hh₀.1.prodMk (Measurable.of_eval fun i => (hη.2 (i.1.val, i.2)).measurable)
  let I (i : Fin k) : Type := Scored m (x i)
  let (i : Fin k) : Fintype (I i) :=
    let : Finite (I i) := scored_finite m (x i)
    Fintype.ofFinite (I i)
  let e (j : (i : Fin k) × I i) : ℕ × Sites D S := (r + j.2.val.1, j.2.val.2)
  let Z (ω : Ω) (i : Fin k) (j : I i) := η (e ⟨i, j⟩) ω
  have hZ : Measurable Z :=
    Measurable.of_eval fun i => Measurable.of_eval fun j => (hη.2 (e ⟨i, j⟩)).measurable
  obtain ⟨F, hF, hreward⟩ := height_factors_through_prefix η h₀ r
  let Φ (p : Sites D S → ℝ) (z : (i : Fin k) → I i → ℝ) (i : Fin k) :=
    scoredMaximum m (x i) p (z i)
  -- Apply the passage representation at the same window start used in the past tests.
  have hheight ω i : Φ (F (past ω)) (Z ω) i = height η h₀ t ω (x i) := by
    rw [height_eq_Hm η h₀ t m hmt ω (x i)]
    change scoredMaximum m (x i) (F (past ω)) (Z ω i) = _
    rw [hreward ω]
    exact scoredMaximum_eq_Hm (fun j => η (r + j.1, j.2)) m (x i) _ ω
  -- Each marginal kernel pushes forward the finite reference noise law.
  let μ (i : Fin k) := Measure.pi (fun _ : I i => (noiseMarginal f hf : Measure ℝ))
  let (i : Fin k) : IsProbabilityMeasure (μ i) := by dsimp [μ]; infer_instance
  let K (i : Fin k) := heightKernel m (x i) (μ i)
  refine ⟨K, ?_, fun i p => heightKernel_le c hc C hC hcap f hf m hm (x i) p, ?_⟩
  · intro i
    unfold K heightKernel
    exact Kernel.IsMarkovKernel.map _ (measurable_scoredMaximum m (x i))
  -- Disjoint scored sites give an injective tuple of noise indices.
  have hZlaw : P.map Z = Measure.pi μ :=
    map_iid_blocks P hη e (scored_tuple_injective r m x hdisj)
  -- The full past and the finite future have a product law.
  have hpair : P.map (fun ω => (past ω, Z ω)) = (P.map past).prod (Measure.pi μ) := by
    rw [← hZlaw]
    exact past_future_product P hη hh₀ r e (fun j => Nat.le_add_right r j.2.val.1)
  -- At each fixed reward the measurable maxima act separately on the future blocks.
  have hsection (p : Sites D S → ℝ) :
      (Measure.pi μ).map (Φ p) = Measure.pi (fun i => K i p) := by
    have hΦp i := measurable_scoredMaximum_reward m (x i) p
    let (i : Fin k) : IsProbabilityMeasure ((μ i).map (scoredMaximum m (x i) p)) :=
      (Measure.isProbabilityMeasure_map_iff (hΦp i).aemeasurable).2 inferInstance
    simp only [K, heightKernel_apply]
    exact Measure.pi_map_pi (fun i => (hΦp i).aemeasurable)
  -- Test the tuple law on an arbitrary measurable set of the full joint past.
  let H (a : Past × ((i : Fin k) → I i → ℝ)) := Φ (F a.1) a.2
  have hH : Measurable H :=
    Measurable.of_eval fun i => (measurable_scoredMaximum m (x i)).comp
      ((hF.comp measurable_fst).prodMk ((measurable_pi_apply i).comp measurable_snd))
  intro A hA B hB
  have htest := product_past_test P past Z hpast hZ (Measure.pi μ) hpair H hH A hA B hB
  have htuple (ω : Ω) : H (past ω, Z ω) = fun i => height η h₀ t ω (x i) :=
    funext (hheight ω)
  simp only [htuple] at htest
  refine htest.trans (lintegral_congr fun ω => ?_)
  change ((Measure.pi μ).map (Φ (F (past ω)))) B = _
  rw [hsection, hreward ω]

end VarianceBound.GrowthRoughness
