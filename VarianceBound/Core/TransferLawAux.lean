module

public import Mathlib.MeasureTheory.VectorMeasure.Variation.Defs
public import VarianceBound.Common.PlanDefs2
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.VectorMeasure.Variation.Basic

@[expose] public section

open Filter MeasureTheory Set
open scoped Classical ENNReal Function

namespace VarianceBound.Fluctuation

noncomputable section

namespace TransferLaw

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]

private def pullback (e : X → Y) (he : MeasurableEmbedding e) (μ : SignedMeasure Y) :
    SignedMeasure X where
  measureOf' H := if MeasurableSet H then μ (e '' H) else 0
  empty' := by simp
  not_measurable' _ hH := ite_eq_right hH
  m_iUnion' := by
    intro H hH hdisj
    have hdisjImage : Pairwise (Disjoint on fun i => e '' H i) := by
      intro i j hij
      change Disjoint (e '' H i) (e '' H j)
      rw [Set.disjoint_left]
      rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, hyx⟩
      exact Set.disjoint_left.1 (hdisj hij) hx (he.injective hyx ▸ hy)
    simpa only [hH, ite_true, MeasurableSet.iUnion hH, image_iUnion] using
      μ.m_iUnion (fun i => he.measurableSet_image.2 (hH i))
        hdisjImage

private theorem pullback_apply (e : X → Y) (he : MeasurableEmbedding e)
    (μ : SignedMeasure Y) {H : Set X} (hH : MeasurableSet H) :
    pullback e he μ H = μ (e '' H) := by
  change (if MeasurableSet H then μ (e '' H) else 0) = _
  rw [ite_eq_left hH]

variable {d n : ℕ} {b : Reward d n} {hn : 1 ≤ n} {f : ℝ → ℝ}
variable {hf : Normalized f} {c : Cell f b hn} {G : PairGeometry n}

private def endpoint (τ : Transport hf c G) (t : ℝ) :
    U_success hf c G t → Ωπ c :=
  fun w => (τ.T t w).val

private theorem measurable_endpoint (τ : Transport hf c G) (t : ℝ) :
    Measurable (endpoint τ t) :=
  measurable_subtypeVal.comp (τ.T t).measurable

/-- The operator in `eq:law` pushes the signed law on the strict success domain
through the stopped endpoint. -/
@[no_expose] def Φ (τ : Transport hf c G) (t : ℝ) (μ : SignedMeasure (Ωπ c)) :
    SignedMeasure (Ωπ c) :=
  (pullback Subtype.val (MeasurableEmbedding.subtypeVal (τ.measurable_U t)) μ).map
    (endpoint τ t)

/-- Testing the restricted pushforward in `eq:law` gives the mass of the successful inputs
whose endpoints lie in the test event. -/
theorem Φ_apply (τ : Transport hf c G) (t : ℝ) (μ : SignedMeasure (Ωπ c))
    {H : Set (Ωπ c)} (hH : MeasurableSet H) :
    Φ τ t μ H = μ (Subtype.val '' {w : U_success hf c G t | (τ.T t w).val ∈ H}) := by
  unfold Φ
  rw [VectorMeasure.map_apply _ (measurable_endpoint τ t) hH,
    pullback_apply _ _ _ ((measurable_endpoint τ t) hH)]
  rfl

private theorem measurable_success_event (τ : Transport hf c G) (t : ℝ)
    {H : Set (Ωπ c)} (hH : MeasurableSet H) :
    MeasurableSet (Subtype.val '' {w : U_success hf c G t | (τ.T t w).val ∈ H}) :=
  (MeasurableEmbedding.subtypeVal (τ.measurable_U t)).measurableSet_image.2
    ((measurable_endpoint τ t) hH)

/-- The restricted pushforward in `eq:law` preserves signed differences. -/
theorem Φ_sub (τ : Transport hf c G) (t : ℝ) (μ ν : SignedMeasure (Ωπ c)) :
    Φ τ t (μ - ν) = Φ τ t μ - Φ τ t ν := by
  apply VectorMeasure.ext
  intro H hH
  simp only [sub_apply, Φ_apply _ _ _ hH]

/-- Restriction to the success subtype and pushforward contract the full signed
variation in `eq:law`. -/
theorem Φ_contract (τ : Transport hf c G) (t : ℝ) (μ : SignedMeasure (Ωπ c)) :
    (Φ τ t μ).variation univ ≤ μ.variation univ := by
  let e := MeasurableEmbedding.subtypeVal (τ.measurable_U t)
  have hsub : (pullback Subtype.val e μ).variation ≤ μ.variation.comap Subtype.val := by
    apply VectorMeasure.variation_le_of_forall_eNorm_le
    intro H hH
    rw [pullback_apply _ _ _ hH, e.comap_apply]
    exact μ.eNorm_measure_le_variation _
  calc
    (Φ τ t μ).variation univ ≤ ((pullback Subtype.val e μ).variation.map
        (endpoint τ t)) univ :=
      VectorMeasure.variation_map_le univ
    _ = (pullback Subtype.val e μ).variation univ := by
      rw [Measure.map_apply (measurable_endpoint τ t) MeasurableSet.univ, preimage_univ]
    _ ≤ (μ.variation.comap Subtype.val) univ := hsub univ
    _ ≤ μ.variation univ := by
      rw [e.comap_apply]
      exact measure_mono (subset_univ _)

/-- Composition of partially defined maps, for arbitrary sets and maps. If `W` is the set where
`S` is defined and lands in `V`, and `R` is `T ∘ S` there, then the points that `S` and then `T`
send into `H` are the points that `R` sends into `H`.

`Φ_comp` applies this instead of arguing about `U_success` directly, which makes the kernel
unfold the construction of the moves. -/
private theorem image_preimage_comp {Ω : Type*} {U V W : Set Ω}
    (S : U → Ω) (T : V → Ω) (R : W → Ω)
    (hW : ∀ w, w ∈ W ↔ ∃ h : w ∈ U, S ⟨w, h⟩ ∈ V)
    (hR : ∀ (w : W) (h : w.val ∈ U) (h' : S ⟨w.val, h⟩ ∈ V), R w = T ⟨S ⟨w.val, h⟩, h'⟩)
    (H : Set Ω) :
    Subtype.val '' {a : U | S a ∈ Subtype.val '' {z : V | T z ∈ H}} =
      Subtype.val '' {w : W | R w ∈ H} := by
  ext w
  constructor
  · rintro ⟨a, ⟨z, hz, hza⟩, rfl⟩
    have hV : S a ∈ V := hza ▸ z.property
    refine ⟨⟨a.val, (hW a.val).2 ⟨a.property, hV⟩⟩, ?_, rfl⟩
    have hz' : (⟨S a, hV⟩ : V) = z := Subtype.ext hza.symm
    rw [mem_ofPred_eq, hR _ a.property hV, hz']
    exact hz
  · rintro ⟨a, ha, rfl⟩
    obtain ⟨hU, hV⟩ := (hW a.val).1 a.property
    refine ⟨⟨a.val, hU⟩, ⟨⟨S ⟨a.val, hU⟩, hV⟩, ?_, rfl⟩, rfl⟩
    rw [mem_ofPred_eq, ← hR a hU hV]
    exact ha

/-- Composing the restricted pushforwards in `eq:law` uses both strict
success-domain composition and agreement of the endpoints. -/
theorem Φ_comp (τ : Transport hf c G) (s t : ℝ) (hs : 0 ≤ s) (ht : 0 ≤ t)
    (μ : SignedMeasure (Ωπ c)) :
    Φ τ t (Φ τ s μ) = Φ τ (s + t) μ := by
  apply VectorMeasure.ext
  intro H hH
  rw [Φ_apply _ _ _ hH, Φ_apply _ _ _ (measurable_success_event τ t hH), Φ_apply _ _ _ hH]
  exact congrArg μ (image_preimage_comp (fun w => (τ.T s w).val) (fun w => (τ.T t w).val)
    (fun w => (τ.T (s + t) w).val) (fun w => Set.ext_iff.mp (τ.compose_U s t hs ht) w)
    (fun w _ _ => τ.compose_T s t hs ht w) H)

/-- The telescoping estimate of `eq:law` iterates the full variation
error at a fixed step size. -/
theorem Φ_iterate_error (τ : Transport hf c G) {h : ℝ} (hh : 0 ≤ h)
    (μ : SignedMeasure (Ωπ c)) {B : ℝ≥0∞} (hB : (Φ τ h μ - μ).variation univ ≤ B)
    (k : ℕ) (hk : 0 < k) :
    (Φ τ (k * h) μ - μ).variation univ ≤ (k : ℝ≥0∞) * B := by
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases hz : k = 0
    · simpa [hz] using hB
    have hk' : 0 < k := Nat.pos_of_ne_zero hz
    have hsplit : Φ τ ((↑(k + 1) : ℝ) * h) μ - μ =
        Φ τ h (Φ τ (k * h) μ - μ) + (Φ τ h μ - μ) := by
      rw [Nat.cast_succ, add_mul, one_mul, ← Φ_comp τ _ _ (by positivity) hh, Φ_sub]
      abel
    rw [hsplit, Nat.cast_succ, add_mul, one_mul]
    calc
      _ ≤ (Φ τ h (Φ τ (↑k * h) μ - μ)).variation univ +
          (Φ τ h μ - μ).variation univ := VectorMeasure.variation_add_le univ
      _ ≤ (k : ℝ≥0∞) * B + B :=
        add_le_add ((Φ_contract τ h _).trans (ih hk')) hB

/-- The ratio in `eq:jac` is measurable. The recording step specializes the private
`record_measurable` proof (VarianceBound/Comparison/BlockRecord.lean:436). -/
private theorem measurable_ratio (τ : Transport hf c G) (h : ℝ) :
    Measurable (R hf c G h) := by
  obtain ⟨r, hr, heq⟩ := τ.ratio_record h
  rw [funext heq]
  have hrecord : Measurable (pairRecord c.val G.D.toBlock G.E.toBlock G.disjoint) := by
    rw [← show Prod.fst ∘ recordChart c.val (twoBlocks G.D.toBlock G.E.toBlock G.disjoint) =
        pairRecord c.val G.D.toBlock G.E.toBlock G.disjoint from funext recordChart_fst]
    exact measurable_fst.comp (recordChart _ _).continuous_of_finiteDimensional.measurable
  exact hr.comp (hrecord.comp (measurable_subtypeVal.comp (measurable_endpoint τ h)))

private theorem endpoint_image (τ : Transport hf c G) (h : ℝ) (H : Set (Ωπ c)) :
    Subtype.val '' (τ.T h '' (endpoint τ h ⁻¹' H)) = H ∩ U_success hf c G (-h) := by
  ext z
  constructor
  · rintro ⟨_, ⟨w, hw, rfl⟩, rfl⟩
    exact ⟨hw, (τ.T h w).property⟩
  · rintro ⟨hz, hs⟩
    let z' : U_success hf c G (-h) := ⟨z, hs⟩
    have he := (τ.T h).apply_symm_apply z'
    refine ⟨z', ⟨(τ.T h).symm z', ?_, he⟩, rfl⟩
    change (τ.T h ((τ.T h).symm z')).val ∈ H
    rwa [he]

/-- The single-step estimate in `eq:law` uses the image law in `eq:jac`
and the input integral from `eq:small-jac`. -/
theorem Φ_step_error (τ : Transport hf c G) (h : ℝ)
    (hi : letI : Fact (LogConcaveDensity f) := ⟨hf.1.1⟩
      Integrable (fun w => |(R hf c G h w).toReal - 1|)
        (successMeasure c _ (τ.measurable_U h))) :
    letI : Fact (LogConcaveDensity f) := ⟨hf.1.1⟩
    (Φ τ h (Pπ c).toSignedMeasure - (Pπ c).toSignedMeasure).variation univ ≤
      ENNReal.ofReal ((∫ w, |(R hf c G h w).toReal - 1| ∂successMeasure c _ (τ.measurable_U h)) +
        mass (Pπ c) (U_success hf c G (-h))ᶜ) := by
  let : Fact (LogConcaveDensity f) := ⟨hf.1.1⟩
  let P := Pπ c
  let U := U_success hf c G (-h)
  let m := successMeasure c _ (τ.measurable_U h)
  let g := endpoint τ h
  let r := R hf c G h
  let a := fun w => |(r w).toReal - 1|
  let ρ := (m.withDensity (fun w => ENNReal.ofReal (a w))).map g
  have hg : Measurable g := measurable_endpoint τ h
  have hU : MeasurableSet U := τ.measurable_U (-h)
  have hr : Measurable r := measurable_ratio τ h
  change Integrable a m at hi
  -- The image law gives a finite integral of the ratio and identifies each tested image.
  have hlaw : ∀ H : Set (Ωπ c), MeasurableSet H → P (H ∩ U) = ∫⁻ w in g ⁻¹' H, r w ∂m := by
    intro H hH
    have he := τ.image_law h (g ⁻¹' H) (hg hH)
    rwa [endpoint_image] at he
  have hrfin : (∫⁻ w, r w ∂m) ≠ ∞ := by
    have htotal := hlaw univ MeasurableSet.univ
    rw [preimage_univ, Measure.restrict_univ] at htotal
    rw [← htotal]
    exact measure_ne_top P _
  have hri := integrable_toReal_of_lintegral_ne_top hr.aemeasurable hrfin
  have hrae := ae_lt_top' hr.aemeasurable hrfin
  have hm (A : Set (U_success hf c G h)) (hA : MeasurableSet A) :
      m A = P (Subtype.val '' A) := by
    have he := MeasurableEmbedding.subtypeVal (τ.measurable_U h)
    change ((P.restrict (U_success hf c G h)).comap Subtype.val) A = _
    rw [he.comap_apply, Measure.restrict_apply (he.measurableSet_image.2 hA)]
    exact congrArg P (inter_eq_left.mpr (fun _ ⟨w, _, heq⟩ => heq ▸ w.property))
  let : IsFiniteMeasure m := ⟨by rw [hm univ MeasurableSet.univ]; exact measure_lt_top P _⟩
  -- On the reverse success domain the error has integrand one minus the ratio.
  have hvar : (Φ τ h P.toSignedMeasure - (P.restrict U).toSignedMeasure).variation ≤ ρ := by
    apply VectorMeasure.variation_le_of_forall_eNorm_le
    intro H hH
    have hA : MeasurableSet (g ⁻¹' H) := hg hH
    rw [sub_apply, Φ_apply _ _ _ hH,
      Measure.toSignedMeasure_apply_measurable (measurable_success_event τ h hH),
      Measure.toSignedMeasure_apply_measurable hH]
    change ‖P.real (Subtype.val '' (g ⁻¹' H)) - (P.restrict U).real H‖ₑ ≤ ρ H
    rw [Measure.real_def, Measure.real_def, ← hm _ hA, Measure.restrict_apply hH,
      hlaw H hH, ← integral_toReal hr.aemeasurable (ae_restrict_of_ae hrae)]
    have hone : (∫ _ in g ⁻¹' H, (1 : ℝ) ∂m) = (m (g ⁻¹' H)).toReal := by
      rw [setIntegral_const, smul_eq_mul, mul_one, Measure.real_def]
    rw [← hone, ← integral_sub (integrable_const 1) hri.integrableOn,
      Real.eNorm_eq_ofReal_abs, Measure.map_apply hg hH, withDensity_apply _ hA,
      ← ofReal_integral_eq_lintegral_ofReal hi.integrableOn (Eventually.of_forall fun w => abs_nonneg _)]
    apply ENNReal.ofReal_le_ofReal
    simpa only [Real.norm_eq_abs, abs_sub_comm, a] using
      (norm_integral_le_integral_norm (μ := m.restrict (g ⁻¹' H)) (fun w => 1 - (r w).toReal))
  -- The remaining signed error is the negative of the reverse failure measure.
  have hsplit : Φ τ h P.toSignedMeasure - P.toSignedMeasure =
      (Φ τ h P.toSignedMeasure - (P.restrict U).toSignedMeasure) -
        (P.restrict Uᶜ).toSignedMeasure := by
    rw [sub_sub, ← Measure.toSignedMeasure_add,
      Measure.toSignedMeasure_congr (Measure.restrict_add_restrict_compl hU)]
  have hρ : ρ univ = ENNReal.ofReal (∫ w, a w ∂m) := by
    rw [Measure.map_apply hg MeasurableSet.univ, preimage_univ, withDensity_apply _ MeasurableSet.univ,
      Measure.restrict_univ, ofReal_integral_eq_lintegral_ofReal hi
        (Eventually.of_forall fun w => abs_nonneg _)]
  change (Φ τ h P.toSignedMeasure - P.toSignedMeasure).variation univ ≤
    ENNReal.ofReal ((∫ w, a w ∂m) + mass P Uᶜ)
  rw [hsplit]
  calc
    _ ≤ (Φ τ h P.toSignedMeasure - (P.restrict U).toSignedMeasure).variation univ +
        (P.restrict Uᶜ).toSignedMeasure.variation univ := VectorMeasure.variation_sub_le univ
    _ ≤ ρ univ + (P.restrict Uᶜ) univ := by
      rw [Measure.variation_toSignedMeasure]
      exact add_le_add (hvar univ) le_rfl
    _ = ENNReal.ofReal ((∫ w, a w ∂m) + mass P Uᶜ) := by
      rw [hρ, Measure.restrict_apply MeasurableSet.univ, univ_inter,
        ENNReal.ofReal_add (integral_nonneg fun _ => abs_nonneg _) ENNReal.toReal_nonneg,
        ENNReal.ofReal_toReal (measure_ne_top P _)]

/-- Evaluation of the full variation bound in `eq:law` on a measurable test event. -/
theorem Φ_event_error (τ : Transport hf c G) (t : ℝ) (P : Measure (Ωπ c)) [IsFiniteMeasure P]
    (H : Set (Ωπ c)) (hH : MeasurableSet H) {B : ℝ} (hB : 0 ≤ B)
    (hvar : (Φ τ t P.toSignedMeasure - P.toSignedMeasure).variation univ ≤ ENNReal.ofReal B) :
    |mass P (Subtype.val '' {w : U_success hf c G t | (τ.T t w).val ∈ H}) - mass P H| ≤ B := by
  have he := (Φ τ t P.toSignedMeasure - P.toSignedMeasure).eNorm_measure_le_variation H
  rw [sub_apply, Φ_apply _ _ _ hH,
    Measure.toSignedMeasure_apply_measurable (measurable_success_event τ t hH),
    Measure.toSignedMeasure_apply_measurable hH, Real.eNorm_eq_ofReal_abs] at he
  exact (ENNReal.ofReal_le_ofReal_iff hB).1
    (he.trans ((measure_mono (subset_univ H)).trans hvar))

end TransferLaw

end

end VarianceBound.Fluctuation
