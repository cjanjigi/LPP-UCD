module

public import VarianceBound.GrowthRoughness.Frozen.Stationary.DeterministicHeight
public import VarianceBound.GrowthRoughness.Proofs.GeometryDefs
import all VarianceBound.GrowthRoughness.Frozen.Setting.Hm
public import Mathlib.Probability.Independence.Basic
public import VarianceBound.GrowthRoughness.Frozen.Stationary.NoiseLaw
import Mathlib.MeasureTheory.Measure.RegularityCompacts
import Mathlib.Topology.UniformSpace.Uniformizable
import VarianceBound.GrowthRoughness.Frozen.Stationary.NoiseLawIid
import VarianceBound.GrowthRoughness.Proofs.FarGeometry
import VarianceBound.GrowthRoughness.Proofs.HeightWindow

@[expose] public section

open VarianceBound.Fluctuation MeasureTheory ProbabilityTheory

namespace VarianceBound.GrowthRoughness

variable {D : ℕ+} {L : TorusSize}

/-- Each step in `var` lifts to an integer displacement of total absolute size at most one. -/
private theorem step_signedOffset (a : Sites D (.torus L)) (ha : a ∈ Aplus D (.torus L)) :
    ∃ v : Fin D.val → ℤ, (∑ i, (v i).natAbs) ≤ 1 ∧ a = signedOffset D (.torus L) v := by
  classical
  simp only [Aplus, Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and] at ha
  rcases ha with rfl | ⟨i, rfl⟩
  · refine ⟨0, by simp, ?_⟩
    funext j
    change (0 : ZMod L.val) = ((0 : ℤ) : ZMod L.val)
    rw [Int.cast_zero]
  · refine ⟨Pi.single i 1, ?_, ?_⟩
    · simp only [Pi.single_apply, apply_ite Int.natAbs, Int.natAbs_one, Int.natAbs_zero,
        Finset.sum_ite_eq', Finset.mem_univ, ite_true, le_refl]
    · funext j
      by_cases h : j = i <;> simp [signedOffset, basisStep, h]

/-- The scored vertices of `var` lie in the envelope B_m of `lem:cond(b)`. -/
private theorem path_mem_scoredBall {m : ℕ+} {x : Sites D (.torus L)} (p : Paths m x)
    (j : Fin m.val) : p.val j.castSucc ∈ scoredBall m x := by
  -- Add the lifted steps along each prefix, bounding the sum of absolute displacements.
  have hprefix (k : Fin (m.val + 1)) :
      ∃ v : Fin D.val → ℤ, (∑ i, (v i).natAbs) ≤ k.val ∧
        p.val k = x + signedOffset D (.torus L) v := by
    induction k using Fin.induction with
    | zero =>
      refine ⟨0, by simp, ?_⟩
      rw [p.property.1]
      funext i
      change x i = x i + ((0 : ℤ) : ZMod L.val)
      simp
    | succ k ih =>
      obtain ⟨v, hv, hprefix⟩ := ih
      obtain ⟨a, ha, hstep⟩ := p.property.2 k
      obtain ⟨w, hw, rfl⟩ := step_signedOffset a ha
      refine ⟨v + w, ?_, ?_⟩
      · calc
          (∑ i, ((v + w) i).natAbs) ≤ ∑ i, ((v i).natAbs + (w i).natAbs) :=
            Finset.sum_le_sum fun i _ => Int.natAbs_add_le (v i) (w i)
          _ ≤ k.succ.val := by
            rw [Finset.sum_add_distrib]
            exact Nat.add_le_add hv hw
      · rw [hstep, hprefix]
        funext i
        change (x i + (v i : ZMod L.val)) + (w i : ZMod L.val) =
          x i + ((v i + w i : ℤ) : ZMod L.val)
        rw [Int.cast_add, add_assoc]
  obtain ⟨v, hv, hp⟩ := hprefix j.castSucc
  exact ⟨v, hv.trans (Nat.le_sub_one_of_lt j.isLt), hp⟩

/-- The coordinate subtraction in `far` gives radius 2m − 2 for any common scored site. -/
private theorem cyclicNear_of_common_scoredSite {m : ℕ+} {x y z : Sites D (.torus L)}
    (hx : z ∈ scoredBall m x) (hy : z ∈ scoredBall m y) (i : Fin D.val) :
    cyclicNear (L := L) (2 * m.val - 2) (x i) (y i) := by
  obtain ⟨v, hv, hzx⟩ := hx
  obtain ⟨w, hw, hzy⟩ := hy
  have coord_le (a : Fin D.val → ℤ) : (a i).natAbs ≤ ∑ j, (a j).natAbs :=
    Finset.single_le_sum (f := fun j => (a j).natAbs) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  have hv' := (coord_le v).trans hv
  have hw' := (coord_le w).trans hw
  -- Subtract the two offsets at this coordinate and apply the triangle inequality.
  have heq : x i + (v i : ZMod L.val) = y i + (w i : ZMod L.val) :=
    congrFun (hzx.symm.trans hzy) i
  refine ⟨v i - w i, (Int.natAbs_sub_le _ _).trans (by omega), ?_⟩
  rw [Int.cast_sub, ← add_sub_assoc, heq, add_sub_cancel_right]

/-- The time-site indices of the finite window in `thm:growth#locality`. -/
private abbrev ScoredNoise (m : ℕ+) (x : Sites D (.torus L)) :=
  Fin m.val × {y : Sites D (.torus L) // y ∈ scoredBall m x}

/-- Include a scored-window index in the full noise field of `thm:growth#locality`. -/
private def scoredNoiseIndex {m : ℕ+} {x : Sites D (.torus L)} :
    ScoredNoise m x → ℕ × Sites D (.torus L) :=
  fun i => (i.1.val, i.2.val)

/-- The representation `var` with zero terminal reward is a measurable function of the scored window. -/
private theorem flatHeight_factors (m : ℕ+) (x : Sites D (.torus L)) :
    ∃ H : (ScoredNoise m x → ℝ) → ℝ, Measurable H ∧
      (fun z => deterministicHeight (D := D) (S := .torus L) 0 m.val z x) =
        H ∘ (fun z i => z (scoredNoiseIndex i)) := by
  classical
  let : Finite (Paths m x) := paths_finite
  let : Fintype (Paths m x) := Fintype.ofFinite _
  have hzero : (0 : Sites D (.torus L)) ∈ Aplus D (.torus L) := by
    simp [Aplus]
  let stay : Paths m x :=
    ⟨fun _ => x, rfl, fun _ => ⟨0, hzero,
      (add_zero (M := Fin D.val → ZMod L.val) x).symm⟩⟩
  have hpaths : (Finset.univ : Finset (Paths m x)).Nonempty := ⟨stay, Finset.mem_univ stay⟩
  let index (p : Paths m x) (j : Fin m.val) : ScoredNoise m x :=
    (⟨m.val - 1 - j.val, by have := m.property; omega⟩, ⟨p.val j.castSucc, path_mem_scoredBall p j⟩)
  let score (p : Paths m x) (z : ScoredNoise m x → ℝ) : ℝ := ∑ j, z (index p j)
  -- A path score is a finite sum of coordinate evaluations and the maximum is finite.
  refine ⟨Finset.univ.sup' hpaths score, Finset.measurable_sup' hpaths ?_, ?_⟩
  · intro p _
    exact Finset.measurable_sum _ fun j _ => measurable_pi_apply (index p j)
  · funext z
    change height (fun i z => z i) (fun _ => 0) m.val z x = _
    rw [height_eq_Hm (D := D) (S := .torus L)
      (fun i (z : ℕ × Sites D (.torus L) → ℝ) => z i) (fun _ => 0) m.val m le_rfl]
    simp only [Nat.sub_self, Nat.zero_add, height, Hm, Pi.zero_apply, add_zero,
      Function.comp_apply, Finset.sup'_apply, score, index, scoredNoiseIndex]

/-- The finite joint law of two disjoint scored windows factors as in `thm:growth#locality`. -/
private theorem indepFun_disjoint_vectors {ι Ω α β : Type*} [MeasurableSpace Ω]
    [Fintype α] [Fintype β] {P : Measure Ω} [IsProbabilityMeasure P]
    {η : ι → Ω → ℝ} (hi : iIndepFun η P) (hm : ∀ i, Measurable (η i))
    (a : α → ι) (b : β → ι) (hab : Function.Injective (Sum.elim a b)) :
    IndepFun (fun ω i => η (a i) ω) (fun ω i => η (b i) ω) P := by
  let joined := Sum.elim a b
  let split := MeasurableEquiv.sumPiEquivProdPi (fun _ : α ⊕ β => ℝ)
  have ha : Function.Injective a := fun _ _ h => Sum.inl.inj (hab h)
  have hb : Function.Injective b := fun _ _ h => Sum.inr.inj (hab h)
  have hleft : Measurable fun ω i => η (a i) ω := .of_eval fun i => hm (a i)
  have hright : Measurable fun ω i => η (b i) ω := .of_eval fun i => hm (b i)
  -- The joint law of all selected coordinates is a finite product.
  have hjoint := (hi.precomp hab).map_fun_eq_pi_map (fun i => (hm (joined i)).aemeasurable)
  have hsplit := (measurePreserving_sumPiEquivProdPi (fun i => P.map (η (joined i)))).map_eq
  -- Splitting the product identifies its two factors with the two marginal vector laws.
  apply (indepFun_iff_map_prod_eq_prod_map_map hleft.aemeasurable hright.aemeasurable).2
  change P.map (split ∘ (fun ω i => η (joined i) ω)) = _
  rw [← Measure.map_map split.measurable
      (.of_eval fun i => hm (joined i)), hjoint, hsplit,
    (hi.precomp ha).map_fun_eq_pi_map (fun i => (hm (a i)).aemeasurable),
    (hi.precomp hb).map_fun_eq_pi_map (fun i => (hm (b i)).aemeasurable)]
  rfl

/-- Flat heights are independent outside the bounded neighborhood in `thm:growth#locality`.
The circular count is `cyclicNear_card`. -/
theorem flat_height_locality_of_deps
    (h_cyclicNear_card : ∀ (L : TorusSize) (r : ℕ) (x : ZMod L.val), Nat.card {y : ZMod L.val // cyclicNear r x y} ≤ 2 * r + 1)
    (D : ℕ+) (L : TorusSize)
    (f : ℝ → ℝ) (hf : LogConcaveDensity f) (t : ℕ) (ht : 1 ≤ t)
    (x : Sites D (.torus L)) :
    ∃ bad : Finset (Sites D (.torus L)), bad.card ≤ (4 * t) ^ D.val ∧
      ∀ y, y ∉ bad →
        IndepFun (fun z => deterministicHeight (D := D) (S := .torus L) 0 t z x)
          (fun z => deterministicHeight (D := D) (S := .torus L) 0 t z y)
          (noiseLaw D (.torus L) f hf).val := by
  classical
  let : NeZero L.val := ⟨by have := L.property; omega⟩
  let : Fintype (Sites D (.torus L)) := inferInstanceAs (Fintype (Fin D.val → ZMod L.val))
  let m : ℕ+ := ⟨t, ht⟩
  let r := 2 * t - 2
  let bad := Finset.univ.filter (fun y : Sites D (.torus L) =>
    ∀ i : Fin D.val, cyclicNear (L := L) r (x i) (y i))
  have hmem (y : Sites D (.torus L)) :
      y ∈ bad ↔ ∀ i : Fin D.val, cyclicNear (L := L) r (x i) (y i) := by
    simp only [bad, Finset.mem_filter, Finset.mem_univ, true_and]
  -- Count the product of circular neighborhoods one coordinate at a time.
  let toCoords (y : bad) (i : Fin D.val) :
      {v : ZMod L.val // cyclicNear (L := L) r (x i) v} :=
    ⟨y.val i, (hmem y.val).1 y.property i⟩
  have hinj : Function.Injective toCoords :=
    fun _ _ h => Subtype.ext (funext fun i => congrArg Subtype.val (congrFun h i))
  have hcard : bad.card ≤ (4 * t) ^ D.val := calc
    bad.card = Nat.card bad := by rw [Nat.card_eq_fintype_card, Fintype.card_coe]
    _ ≤ Nat.card (∀ i : Fin D.val, {v : ZMod L.val // cyclicNear (L := L) r (x i) v}) :=
      Nat.card_le_card_of_injective toCoords hinj
    _ = ∏ i : Fin D.val, Nat.card {v : ZMod L.val // cyclicNear (L := L) r (x i) v} := Nat.card_pi
    _ ≤ ∏ _ : Fin D.val, (4 * t) := by
      exact Finset.prod_le_prod fun i _ => (h_cyclicNear_card L r (x i)).trans (by dsimp [r]; omega)
    _ = (4 * t) ^ D.val := by simp
  refine ⟨bad, hcard, fun y hy => ?_⟩
  -- Any common scored site would put y inside all of x's circular neighborhoods.
  have hdisj : Disjoint (scoredBall m x) (scoredBall m y) := by
    refine Set.disjoint_left.2 fun z hz hz' => hy ((hmem y).2 fun i => ?_)
    exact cyclicNear_of_common_scoredSite hz hz' i
  let a := scoredNoiseIndex (m := m) (x := x)
  let b := scoredNoiseIndex (m := m) (x := y)
  have injectiveIndex (u : Sites D (.torus L)) : Function.Injective (scoredNoiseIndex (m := m) (x := u)) :=
    fun i j h => Prod.ext (Fin.ext (congrArg Prod.fst h)) (Subtype.ext (congrArg Prod.snd h))
  have hinjNoise : Function.Injective (Sum.elim a b) := by
    refine Sum.elim_injective.2 ⟨injectiveIndex x, injectiveIndex y, ?_⟩
    intro i j hij
    have hs : i.2.val = j.2.val := congrArg Prod.snd hij
    exact Set.disjoint_left.1 hdisj i.2.property (hs ▸ j.2.property)
  -- Apply the canonical i.i.d. law to the disjoint vectors, then use the height functions.
  obtain ⟨Hx, hHx, heqx⟩ := flatHeight_factors m x
  obtain ⟨Hy, hHy, heqy⟩ := flatHeight_factors m y
  have hiid := noiseLaw_iid D (.torus L) f hf
  let : Fintype (ScoredNoise m x) := Fintype.ofFinite _
  let : Fintype (ScoredNoise m y) := Fintype.ofFinite _
  have hvec := indepFun_disjoint_vectors hiid.1 (fun i => (hiid.2 i).measurable) a b hinjNoise
  change IndepFun (fun z => deterministicHeight 0 m.val z x)
    (fun z => deterministicHeight 0 m.val z y) (noiseLaw D (.torus L) f hf).val
  rw [heqx, heqy]
  exact hvec.comp hHx hHy

/-- Flat heights are independent outside the bounded neighborhood in `thm:growth#locality`. -/
theorem flat_height_locality (D : ℕ+) (L : TorusSize)
    (f : ℝ → ℝ) (hf : LogConcaveDensity f) (t : ℕ) (ht : 1 ≤ t)
    (x : Sites D (.torus L)) :
    ∃ bad : Finset (Sites D (.torus L)), bad.card ≤ (4 * t) ^ D.val ∧
      ∀ y, y ∉ bad →
        IndepFun (fun z => deterministicHeight (D := D) (S := .torus L) 0 t z x)
          (fun z => deterministicHeight (D := D) (S := .torus L) 0 t z y)
          (noiseLaw D (.torus L) f hf).val := by
  exact flat_height_locality_of_deps cyclicNear_card D L f hf t ht x

end VarianceBound.GrowthRoughness
