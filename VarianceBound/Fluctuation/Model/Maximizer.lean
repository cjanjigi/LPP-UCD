module

public import VarianceBound.Common.Lattice
import VarianceBound.Proofs.Setting.FIsGreatest
import VarianceBound.Proofs.Setting.PathFinite

@[expose] public section

open MeasureTheory Set

namespace VarianceBound.Fluctuation

variable {d n : ℕ} {b : Reward d n} {hn : 1 ≤ n}
variable {hb : ∃ z, b z ≠ ⊥}

private theorem exists_representative (π : Path (0 : Vertex d) n) (hπ : b π.endpoint ≠ ⊥) :
    ∃ ρ : Rep b hn, (∀ i, ρ.val.scoredSite i = π.scoredSite i) ∧
      b π.endpoint ≤ b ρ.val.endpoint := by
  classical
  let : Finite (Path (0 : Vertex d) n) := Path.finite_provider
  let lastScored : Fin n := ⟨n - 1, by omega⟩
  let candidates := {τ : Path (0 : Vertex d) n | τ.scoredSite lastScored = π.scoredSite lastScored}
  -- Take the largest reward among paths from the same last scored site.
  obtain ⟨τ, hτ, hmax⟩ := candidates.exists_max_image (fun τ => b τ.endpoint)
    (Set.toFinite _) ⟨π, rfl⟩
  -- Break reward ties by the terminal vertex in lexicographic order.
  let tied := {σ ∈ candidates | b σ.endpoint = b τ.endpoint}
  obtain ⟨σ, ⟨hσ, hreward⟩, hmin⟩ := tied.exists_min_image
    (fun σ => toLex σ.endpoint.val) (Set.toFinite _) ⟨τ, hτ, rfl⟩
  have hbest : ∀ η ∈ candidates, b η.endpoint ≤ b σ.endpoint := by
    intro η hη
    rw [hreward]
    exact hmax η hη
  have hfinite : b σ.endpoint ≠ ⊥ :=
    ne_bot_of_le_ne_bot hπ (hbest π rfl)
  -- Append the chosen terminal step to π without changing any scored site.
  have hlast : lastScored.succ = Fin.last n := by
    apply Fin.ext
    change n - 1 + 1 = n
    omega
  let vertices : Fin (n + 1) → Vertex d :=
    Fin.lastCases σ.endpoint.val (fun i => π.vertex i.castSucc)
  have hstep (j : Fin n) : ∃ k : Fin d,
      vertices j.succ = vertices j.castSucc + Pi.single k 1 := by
    by_cases hj : j = lastScored
    · subst j
      have hsite : σ.vertex lastScored.castSucc = π.vertex lastScored.castSucc :=
        congrArg Subtype.val (show σ.scoredSite lastScored = π.scoredSite lastScored from hσ)
      obtain ⟨k, hk⟩ := σ.step lastScored
      rw [hlast, hsite] at hk
      refine ⟨k, ?_⟩
      dsimp only [vertices]
      rw [hlast, Fin.lastCases_last, Fin.lastCases_castSucc]
      exact hk
    · have hne : j.succ ≠ Fin.last n := fun h => hj (Fin.succ_injective _ (h.trans hlast.symm))
      obtain ⟨i, hi⟩ := Fin.eq_castSucc_of_ne_last hne
      obtain ⟨k, hk⟩ := π.step j
      exact ⟨k, by simpa only [← hi, vertices, Fin.lastCases_castSucc] using hk⟩
  let ρ : Path (0 : Vertex d) n :=
    ⟨vertices, by
      dsimp only [vertices]
      have hzero : (⟨0, hn⟩ : Fin n).castSucc = 0 := Fin.ext rfl
      rw [← hzero, Fin.lastCases_castSucc, hzero, π.start],
      hstep⟩
  have hscored (i : Fin n) : ρ.scoredSite i = π.scoredSite i :=
    Subtype.ext (Fin.lastCases_castSucc (i := i))
  have hend : ρ.endpoint = σ.endpoint :=
    Subtype.ext Fin.lastCases_last
  -- The terminal rule depends only on the common last scored site.
  have hRep : b ρ.endpoint ≠ ⊥ ∧
      ∀ η : Path (0 : Vertex d) n, η.scoredSite lastScored = ρ.scoredSite lastScored →
        b η.endpoint ≤ b ρ.endpoint ∧
        (b η.endpoint = b ρ.endpoint → toLex ρ.endpoint.val ≤ toLex η.endpoint.val) := by
    rw [hend, hscored lastScored]
    exact ⟨hfinite, fun η hη => ⟨hbest η hη, fun h => hmin η ⟨hη, h.trans hreward⟩⟩⟩
  exact ⟨⟨ρ, hRep⟩, hscored, hend ▸ hbest π rfl⟩

/-- In `sec:condition`, the retained paths attain the same finite maximum as in
`F-reward`. -/
theorem representative_max (w : W d n) :
    ∃ π : Rep b hn, score b π w = Fbox b hb w ∧
      ∀ ρ : Rep b hn, score b ρ w ≤ score b π w := by
  -- Extend the box field by zero. Every scored vertex lies in the box.
  let ω (x : Vertex d) (_ : Unit) : ℝ :=
    if hx : level x < n then w ⟨x, hx⟩ else 0
  have hweight (π : Path (0 : Vertex d) n) :
      pathWeight ω π () = ∑ i : Fin n, w (π.scoredSite i) := by
    unfold pathWeight
    refine Finset.sum_congr rfl fun i _ => ?_
    exact dite_eq_left (π.scoredSite i).property
  have hF : F ω b hb () = Fbox b hb w := by
    simp only [F, Fbox, hweight]
  -- Transfer attainment and domination in F-reward to finite scores in the box.
  have hmax := F_isGreatest_provider ω b hb ()
  rw [hF] at hmax
  obtain ⟨π, hπ⟩ := hmax.1
  change (pathWeight ω π () : WithBot ℝ) + b π.endpoint = (Fbox b hb w : WithBot ℝ) at hπ
  have hfinite : b π.endpoint ≠ ⊥ := by
    intro hbot
    rw [hbot, WithBot.add_bot] at hπ
    exact WithBot.coe_ne_bot hπ.symm
  let pathScore (τ : Path (0 : Vertex d) n) (hτ : b τ.endpoint ≠ ⊥) : ℝ :=
    (∑ i : Fin n, w (τ.scoredSite i)) + (b τ.endpoint).unbot hτ
  have hscore_coe (τ : Path (0 : Vertex d) n) (hτ : b τ.endpoint ≠ ⊥) :
      (pathScore τ hτ : WithBot ℝ) = (pathWeight ω τ () : WithBot ℝ) + b τ.endpoint := by
    simp only [pathScore, WithBot.coe_add, WithBot.coe_unbot, hweight]
  have hattains : pathScore π hfinite = Fbox b hb w :=
    WithBot.coe_inj.mp ((hscore_coe π hfinite).trans hπ)
  have hrep_le (η : Rep b hn) : score b η w ≤ Fbox b hb w := by
    apply WithBot.coe_le_coe.mp
    change (pathScore η.val η.property.1 : WithBot ℝ) ≤ _
    rw [hscore_coe]
    exact hmax.2 (mem_range_self η.val)
  -- Replacing the maximizer's terminal step preserves its weight sum and improves its reward.
  obtain ⟨ρ, hscored, hreward⟩ := exists_representative (hn := hn) π hfinite
  have hle : pathScore π hfinite ≤ score b ρ w := by
    dsimp only [pathScore, score]
    simp_rw [hscored]
    exact add_le_add_right (WithBot.unbot_mono hfinite ρ.property.1 hreward) _
  have heq : score b ρ w = Fbox b hb w := le_antisymm (hrep_le ρ) (hattains ▸ hle)
  exact ⟨ρ, heq, fun η => heq ▸ hrep_le η⟩

/-- After the finite endpoint reduction in `sec:condition`, the least-code rule
supplies the omitted measurable selection of a representative attaining `F-reward`
at every field. The argument adapts
`LPPDifferentiability.exists_measurable_path_in_region_weight_gt_selector`. -/
theorem winner_spec :
    ∃ sel : W d n → Rep b hn, Measurable sel ∧
      ∀ w, score b (sel w) w = Fbox b hb w := by
  classical
  let code : Rep b hn → ℕ := fun π => (Fintype.equivFin (Rep b hn) π).val
  have hcode : Function.Injective code :=
    Fin.val_injective.comp (Fintype.equivFin (Rep b hn)).injective
  let eligible (w : W d n) (π : Rep b hn) := ∀ ρ : Rep b hn, score b ρ w ≤ score b π w
  -- Choose the least code among the maximizing representatives.
  have hleast (w : W d n) : ∃ π : Rep b hn, eligible w π ∧
      ∀ ρ : Rep b hn, eligible w ρ → code π ≤ code ρ := by
    obtain ⟨π, _, hπ⟩ := representative_max (b := b) (hb := hb) (hn := hn) w
    exact {ρ | eligible w ρ}.exists_min_image code (Set.toFinite _) ⟨π, hπ⟩
  choose sel hsel using hleast
  -- Eligibility is a finite intersection of measurable score comparisons.
  have hscore (π : Rep b hn) : Measurable (score b π) :=
    (Finset.measurable_sum _ fun i _ => measurable_pi_apply (π.val.scoredSite i)).add_const _
  have heligible (π : Rep b hn) : MeasurableSet {w | eligible w π} := by
    have heq : {w | eligible w π} = ⋂ ρ : Rep b hn, {w | score b ρ w ≤ score b π w} := by
      ext w
      simp [eligible]
    rw [heq]
    exact MeasurableSet.iInter fun ρ => measurableSet_le (hscore ρ) (hscore π)
  -- A selector fiber is the eligibility event with all lower-code candidates excluded.
  have hfiber (π : Rep b hn) : {w | sel w = π} =
      {w | eligible w π} ∩ ⋂ ρ : {ρ : Rep b hn // code ρ < code π}, {w | ¬ eligible w ρ.val} := by
    ext w
    simp only [mem_ofPred_eq, mem_inter_iff, mem_iInter]
    constructor
    · rintro rfl
      exact ⟨(hsel w).1, fun ρ hρ => (not_le_of_gt ρ.property) ((hsel w).2 ρ.val hρ)⟩
    · rintro ⟨hπ, hlow⟩
      apply hcode
      refine le_antisymm ((hsel w).2 π hπ) (le_of_not_gt fun hlt => ?_)
      exact hlow ⟨sel w, hlt⟩ (hsel w).1
  refine ⟨sel, measurable_to_countable' fun π => ?_, fun w => ?_⟩
  · change MeasurableSet {w | sel w = π}
    rw [hfiber]
    exact (heligible π).inter (MeasurableSet.iInter fun ρ => (heligible ρ.val).compl)
  · -- Every maximizing representative has the same score as the one attaining Fbox.
    obtain ⟨π, hπ, hmax⟩ := representative_max (hb := hb) w
    exact (le_antisymm (hmax (sel w)) ((hsel w).1 π)).trans hπ

end VarianceBound.Fluctuation
