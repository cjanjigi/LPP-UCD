module

public import VarianceBound.GrowthRoughness.Frozen.Setting.Hm
public import VarianceBound.GrowthRoughness.Frozen.Setting.IIDNoise
public import VarianceBound.GrowthRoughness.Frozen.Setting.DensityWindow
public import VarianceBound.GrowthRoughness.Frozen.Stationary.NoiseMarginal
import all VarianceBound.GrowthRoughness.Frozen.Setting.Hm
public import Mathlib.Probability.IdentDistrib
public import Mathlib.Probability.ProductMeasure
public import VarianceBound.Fluctuation.Frozen.Setting.F
import Mathlib.Probability.Independence.InfinitePi
import VarianceBound.Fluctuation.Frozen.Setting.PathFinite
import VarianceBound.Fluctuation.Model.ProductLaw

@[expose] public section

open VarianceBound.Fluctuation MeasureTheory ProbabilityTheory Filter
open scoped BigOperators ENNReal NNReal Topology

namespace VarianceBound.GrowthRoughness

noncomputable section

variable {D : ℕ+} {S : Substrate} {m : ℕ+}

/-- Project the spatial coordinates of an orthant vertex and translate by the starting site. -/
private def projectVertex (x : Sites D S) (z : Vertex ((D : ℕ) + 1)) : Sites D S :=
  match S with
  | .infinite => fun i => x i + (z i.castSucc : ℤ)
  | .torus _ => fun i => x i + (z i.castSucc : ZMod _)

private theorem projectVertex_zero (x : Sites D S) :
    projectVertex x 0 = x := by
  cases S <;> funext i <;> simp [projectVertex]

/-- Keep the spatial axes of the orthant and send its last axis to the stay step. -/
private def orthantStep (D : ℕ+) (S : Substrate) : Fin ((D : ℕ) + 1) → Sites D S :=
  Fin.lastCases 0 (basisStep D S)

private theorem mem_Aplus_iff_axis (a : Sites D S) :
    a ∈ Aplus D S ↔ ∃ i, orthantStep D S i = a := by
  classical
  simp only [Aplus, Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro (rfl | ⟨i, rfl⟩)
    · exact ⟨Fin.last D, Fin.lastCases_last⟩
    · exact ⟨i.castSucc, Fin.lastCases_castSucc i⟩
  · rintro ⟨i, rfl⟩
    refine Fin.lastCases ?_ (fun j => ?_) i
    · left
      simp [orthantStep]
    · right
      exact ⟨j, by simp [orthantStep]⟩

private theorem projectVertex_step (x : Sites D S) (z : Vertex ((D : ℕ) + 1))
    (i : Fin ((D : ℕ) + 1)) :
    projectVertex x (z + Pi.single i 1) = projectVertex x z + orthantStep D S i := by
  classical
  refine Fin.lastCases ?_ (fun j => ?_) i
  · cases S <;> funext k <;>
      simp [projectVertex, orthantStep]
  · cases S <;> funext k <;> by_cases h : k = j <;>
      simp [projectVertex, orthantStep, basisStep, h, add_assoc]

/-- Reading the spatial positions of an up-right path gives an allowed substrate path. -/
private def projectPath (x : Sites D S) (π : Fluctuation.Path (0 : Vertex ((D : ℕ) + 1)) m.val) :
    Paths m x :=
  ⟨fun j => projectVertex x (π.vertex j),
    by simpa only [π.start] using projectVertex_zero x, fun j => by
      obtain ⟨i, hi⟩ := π.step j
      refine ⟨orthantStep D S i, (mem_Aplus_iff_axis _).2 ⟨i, rfl⟩, ?_⟩
      simpa only [← hi] using projectVertex_step x (π.vertex j.castSucc) i⟩

private theorem projectPath_surjective (x : Sites D S) :
    Function.Surjective (projectPath (m := m) x) := by
  intro p
  -- Lift each substrate increment to an axis and take successive partial sums.
  have haxis (j : Fin m.val) :
      ∃ i, p.val j.succ = p.val j.castSucc + orthantStep D S i := by
    obtain ⟨a, ha, hj⟩ := p.property.2 j
    obtain ⟨i, rfl⟩ := (mem_Aplus_iff_axis a).1 ha
    exact ⟨i, hj⟩
  choose axis hstep using haxis
  let δ (j : Fin m.val) : Vertex ((D : ℕ) + 1) := Pi.single (axis j) 1
  let π : Fluctuation.Path (0 : Vertex ((D : ℕ) + 1)) m.val :=
    ⟨Fin.partialSum δ, Fin.partialSum_zero δ, fun j => ⟨axis j, Fin.partialSum_succ δ j⟩⟩
  refine ⟨π, Subtype.ext (funext fun j => ?_)⟩
  change projectVertex x (Fin.partialSum δ j) = p.val j
  induction j using Fin.induction with
  | zero => rw [Fin.partialSum_zero, projectVertex_zero, p.property.1]
  | succ j ih =>
    rw [Fin.partialSum_succ]
    change projectVertex x (Fin.partialSum δ j.castSucc + Pi.single (axis j) 1) = _
    rw [projectVertex_step, ih, hstep]

/-- Associate each scored orthant vertex with the noise coordinate at its time and site. -/
private def scoredNoise (x : Sites D S) (z : Site ((D : ℕ) + 1) m.val) : ℕ × Sites D S :=
  (m.val - 1 - level z.val, projectVertex x z.val)

private theorem scoredNoise_injective (x : Sites D S) (hm : DensityWindow S m) :
    Function.Injective (scoredNoise (m := m) x) := by
  intro z z' h
  -- Time determines the level, and each spatial coordinate is less than m.
  have ht : m.val - 1 - level z.val = m.val - 1 - level z'.val := congrArg Prod.fst h
  have hj : level z.val = level z'.val := by
    have hz := z.property
    have hz' := z'.property
    omega
  have hsite : projectVertex x z.val = projectVertex x z'.val := congrArg Prod.snd h
  have hcoord (i : Fin D.val) : z.val i.castSucc = z'.val i.castSucc := by
    cases S with
    | infinite =>
      have hi : x i + (z.val i.castSucc : ℤ) = x i + (z'.val i.castSucc : ℤ) := congrFun hsite i
      exact Nat.cast_injective (add_left_cancel hi)
    | torus L =>
      have hL : m.val ≤ L.val := hm
      have hlt (u : Site ((D : ℕ) + 1) m.val) : u.val i.castSucc < L.val :=
        ((Finset.single_le_sum (f := u.val) (fun _ _ => Nat.zero_le _)
          (Finset.mem_univ i.castSucc)).trans_lt u.property).trans_le hL
      have hi : x i + (z.val i.castSucc : ZMod L.val) =
          x i + (z'.val i.castSucc : ZMod L.val) := congrFun hsite i
      have hval := congrArg ZMod.val (add_left_cancel hi)
      simpa only [ZMod.val_natCast_of_lt (hlt z), ZMod.val_natCast_of_lt (hlt z')] using hval
  -- The common level recovers the last coordinate.
  have hlast : z.val (Fin.last D) = z'.val (Fin.last D) := by
    simp only [level, Fin.sum_univ_castSucc] at hj
    rw [Finset.sum_congr rfl (fun i _ => hcoord i)] at hj
    exact Nat.add_left_cancel hj
  exact Subtype.ext (funext (fun i => Fin.lastCases hlast hcoord i))

private def orthantReward (x : Sites D S) (g : Sites D S → ℝ) :
    Reward ((D : ℕ) + 1) m.val :=
  fun z => (g (projectVertex x z.val) : WithBot ℝ)

private theorem orthantReward_ne_bot (x : Sites D S) (g : Sites D S → ℝ)
    (z : LevelVertex ((D : ℕ) + 1) m.val) : orthantReward x g z ≠ ⊥ :=
  WithBot.coe_ne_bot

private theorem orthantReward_exists (x : Sites D S) (g : Sites D S → ℝ) :
    ∃ z, orthantReward (m := m) x g z ≠ ⊥ := by
  classical
  let z : LevelVertex ((D : ℕ) + 1) m.val :=
    ⟨Pi.single (Fin.last D) m.val, by simp [level, Pi.single_apply]⟩
  exact ⟨z, orthantReward_ne_bot x g z⟩

private theorem Hm_eq_Fbox {Ω : Type*} (η : ℕ × Sites D S → Ω → ℝ)
    (x : Sites D S) (g : Sites D S → ℝ) :
    Hm η m x g =
      Fbox (orthantReward x g) (orthantReward_exists (m := m) x g) ∘
        (fun ω z => η (scoredNoise x z) ω) := by
  classical
  funext ω
  let score (p : Paths m x) : ℝ :=
    (∑ j : Fin m.val, η (m.val - 1 - j.val, p.val j.castSucc) ω) + g (p.val (Fin.last m.val))
  -- Every orthant path has exactly the score of its projected substrate path.
  have hscore (π : Fluctuation.Path (0 : Vertex ((D : ℕ) + 1)) m.val) :
      (∑ j : Fin m.val, η (scoredNoise x (π.scoredSite j)) ω) +
          g (projectVertex x π.endpoint.val) = score (projectPath x π) := by
    simp only [score, scoredNoise, Fluctuation.Path.scoredSite, Fluctuation.Path.level_eq, Fin.val_castSucc]
    rfl
  -- The lift gives the reverse inclusion of the sets of scores.
  simp only [Hm, Fbox, Function.comp_apply, iSup]
  erw [Finset.sup'_eq_csSup_image]
  let : Fintype (Paths m x) := @Fintype.ofFinite _ paths_finite
  rw [Finset.coe_univ, Set.image_univ]
  apply congrArg sSup
  ext a
  constructor
  · rintro ⟨p, rfl⟩
    obtain ⟨π, hπ⟩ := projectPath_surjective x p
    exact ⟨⟨π, orthantReward_ne_bot x g π.endpoint⟩, (hscore π).trans (congrArg score hπ)⟩
  · rintro ⟨π, rfl⟩
    exact ⟨projectPath x π.val, (hscore π.val).symm⟩

/-- The oriented height in `thm:density#transport` has the law of the rewarded orthant
passage time in `F-reward`. A constant substrate reward gives that same constant at
every terminal vertex. -/
theorem Hm_identDistrib_orthant {Ω : Type*} [MeasurableSpace Ω]
    {D : ℕ+} {S : Substrate} (P : Measure Ω) [IsProbabilityMeasure P]
    (f : ℝ → ℝ) (hf : LogConcaveDensity f)
    (η : ℕ × Sites D S → Ω → ℝ) (hη : IIDNoise P f hf η)
    (m : ℕ+) (hm : DensityWindow S m) (x : Sites D S) (g : Sites D S → ℝ) :
    ∃ (b : Reward ((D : ℕ) + 1) m.val) (hb : ∃ z, b z ≠ ⊥),
      (∀ z, b z ≠ ⊥) ∧
      (∀ a : ℝ, (∀ y, g y = a) → ∀ z, b z = (a : WithBot ℝ)) ∧
      IdentDistrib (Hm η m x g)
        (F (fun z (w : Vertex ((D : ℕ) + 1) → ℝ) => w z) b hb) P
        (Measure.infinitePi (fun _ : Vertex ((D : ℕ) + 1) => (noiseMarginal f hf).val)) := by
  -- Assign the terminal reward through the projection, even when endpoints share a site.
  refine ⟨orthantReward x g, orthantReward_exists x g, orthantReward_ne_bot x g,
    fun a ha z => congrArg (fun r : ℝ => (r : WithBot ℝ)) (ha (projectVertex x z.val)), ?_⟩
  let ν := Measure.infinitePi (fun _ : Vertex ((D : ℕ) + 1) => (noiseMarginal f hf : Measure ℝ))
  let : IsProbabilityMeasure ν := by
    dsimp [ν]
    infer_instance
  let ηbox (ω : Ω) (z : Site ((D : ℕ) + 1) m.val) : ℝ := η (scoredNoise x z) ω
  let eval (z : Vertex ((D : ℕ) + 1)) (w : Vertex ((D : ℕ) + 1) → ℝ) := w z
  -- The scored coordinates on the substrate are distinct and have the finite product law.
  have hηmeas (z : Site ((D : ℕ) + 1) m.val) : AEMeasurable (η (scoredNoise x z)) P :=
    (hη.2 (scoredNoise x z)).measurable.aemeasurable
  have hηbox : HasLaw ηbox (μ (d := (D : ℕ) + 1) (n := m.val) f) P := by
    refine ⟨AEMeasurable.of_eval hηmeas, ?_⟩
    change P.map ηbox = _
    rw [(hη.1.precomp (scoredNoise_injective x hm)).map_fun_eq_pi_map hηmeas]
    simp only [μ, μf, (hη.2 _).map_eq]
  -- Restrict the full orthant product to that same scored law.
  have heval : IIDWeights ν f hf eval :=
    ⟨iIndepFun_infinitePi (X := fun _ => id) (fun _ => measurable_id),
      measurePreserving_eval_infinitePi (fun _ => (noiseMarginal f hf : Measure ℝ))⟩
  obtain ⟨hortho, hF⟩ := box_law (b := orthantReward x g) (hb := orthantReward_exists x g) heval
  -- Push the common scored law through the measurable rewarded maximum.
  have hmeas : Measurable (Fbox (orthantReward x g) (orthantReward_exists (m := m) x g)) := by
    let : Finite (Fluctuation.Path (0 : Vertex ((D : ℕ) + 1)) m.val) := Fluctuation.Path.finite
    unfold Fbox
    exact Measurable.iSup fun π =>
      (Finset.measurable_sum _ fun j _ => measurable_pi_apply (π.val.scoredSite j)).add_const _
  have hbox : IdentDistrib ηbox (field eval) P ν :=
    ⟨hηbox.aemeasurable, hortho.aemeasurable, hηbox.map_eq.trans hortho.map_eq.symm⟩
  rw [Hm_eq_Fbox, show F (fun z (w : Vertex ((D : ℕ) + 1) → ℝ) => w z)
    (orthantReward x g) (orthantReward_exists x g) = _ from hF]
  exact hbox.comp hmeas

end

end VarianceBound.GrowthRoughness
