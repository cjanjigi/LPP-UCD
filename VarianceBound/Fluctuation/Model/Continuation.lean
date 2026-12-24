module

public import VarianceBound.Common.Lattice
import VarianceBound.Fluctuation.Model.PathFacts
import VarianceBound.Proofs.Setting.PathFinite
import VarianceBound.Proofs.Setting.PathGeometry

@[expose] public section

open MeasureTheory
open scoped BigOperators

namespace VarianceBound.Fluctuation

noncomputable section

variable {d m n : ℕ}

-- The index maps retain the joining vertex in both segments.
private def prefixIndex (hm : m ≤ n) (i : Fin (m + 1)) : Fin (n + 1) :=
  ⟨i, by omega⟩

private def suffixIndex (hm : m ≤ n) (i : Fin (n - m + 1)) : Fin (n + 1) :=
  ⟨m + i, by omega⟩

private def prefixPath (hm : m ≤ n) (π : Path (0 : Vertex d) n) : Path (0 : Vertex d) m where
  vertex i := π.vertex (prefixIndex hm i)
  start := π.start
  step i := π.step ⟨i, i.isLt.trans_le hm⟩

private def suffixPath (hm : m ≤ n) (π : Path (0 : Vertex d) n) :
    Path (prefixPath hm π).endpoint.val (n - m) where
  vertex i := π.vertex (suffixIndex hm i)
  start := by simp only [suffixIndex, Fin.val_zero, Nat.add_zero]; rfl
  step i := π.step ⟨m + i, by omega⟩

private def concatVertex (hm : m ≤ n) (p : Path (0 : Vertex d) m)
    (q : Path p.endpoint.val (n - m)) (j : Fin (n + 1)) : Vertex d :=
  if h : j.val < m then p.vertex ⟨j, by omega⟩ else q.vertex ⟨j.val - m, by omega⟩

private theorem concatVertex_prefix (hm : m ≤ n) (p : Path (0 : Vertex d) m)
    (q : Path p.endpoint.val (n - m)) (i : Fin (m + 1)) :
    concatVertex hm p q (prefixIndex hm i) = p.vertex i := by
  by_cases hi : i.val < m
  · exact dite_eq_left hi
  · have he : i = Fin.last m := Fin.ext (by simp only [Fin.val_last]; omega)
    subst i
    change ¬ (prefixIndex hm (Fin.last m)).val < m at hi
    rw [concatVertex, dite_eq_right hi]
    exact (congrArg q.vertex (Fin.ext (Nat.sub_self m))).trans q.start

private theorem concatVertex_suffix (hm : m ≤ n) (p : Path (0 : Vertex d) m)
    (q : Path p.endpoint.val (n - m)) (i : Fin (n - m + 1)) :
    concatVertex hm p q (suffixIndex hm i) = q.vertex i := by
  have h : ¬ (suffixIndex hm i).val < m := Nat.not_lt_of_ge (Nat.le_add_right _ _)
  rw [concatVertex, dite_eq_right h]
  congr 1
  exact Fin.ext (by simp [suffixIndex])

private def concatPath (hm : m ≤ n) (p : Path (0 : Vertex d) m)
    (q : Path p.endpoint.val (n - m)) : Path (0 : Vertex d) n where
  vertex := concatVertex hm p q
  start := (concatVertex_prefix hm p q 0).trans p.start
  step j := by
    by_cases hj : j.val < m
    · -- A step entering the join still belongs to the prefix.
      let i : Fin m := ⟨j, hj⟩
      change ∃ a : Fin d, concatVertex hm p q (prefixIndex hm i.succ) =
        concatVertex hm p q (prefixIndex hm i.castSucc) + Pi.single a 1
      rw [concatVertex_prefix, concatVertex_prefix]
      exact p.step i
    · -- The first step leaving the join belongs to the suffix.
      let i : Fin (n - m) := ⟨j.val - m, by omega⟩
      have h₀ : suffixIndex hm i.castSucc = j.castSucc := Fin.ext (by
        simp only [suffixIndex, Fin.val_castSucc, i]
        omega)
      have h₁ : suffixIndex hm i.succ = j.succ := Fin.ext (by
        simp only [suffixIndex, Fin.val_succ, i]
        omega)
      rw [← h₀, ← h₁, concatVertex_suffix, concatVertex_suffix]
      exact q.step i

private def suffixSite (hm : m ≤ n) {y : LevelVertex d m}
    (q : Path y.val (n - m)) (i : Fin (n - m)) :
    {x : Site d n // m ≤ level x.val} :=
  ⟨⟨q.vertex i.castSucc, by
    rw [path_level, y.property, Fin.val_castSucc]
    omega⟩, by
    change m ≤ level (q.vertex i.castSucc)
    rw [path_level, y.property]
    exact Nat.le_add_right _ _⟩

private def suffixEndpoint (hm : m ≤ n) {y : LevelVertex d m}
    (q : Path y.val (n - m)) : LevelVertex d n :=
  ⟨q.vertex (Fin.last (n - m)), by
    rw [path_level, y.property]
    exact Nat.add_sub_of_le hm⟩

private theorem suffixPath_endpoint (hm : m ≤ n) (π : Path (0 : Vertex d) n) :
    suffixEndpoint hm (suffixPath hm π) = π.endpoint := by
  apply Subtype.ext
  change π.vertex (suffixIndex hm (Fin.last (n - m))) = π.vertex (Fin.last n)
  congr 1
  exact Fin.ext (Nat.add_sub_of_le hm)

private theorem concatPath_endpoint (hm : m ≤ n) (p : Path (0 : Vertex d) m)
    (q : Path p.endpoint.val (n - m)) :
    (concatPath hm p q).endpoint = suffixEndpoint hm q := by
  apply Subtype.ext
  have hi : suffixIndex hm (Fin.last (n - m)) = Fin.last n :=
    Fin.ext (Nat.add_sub_of_le hm)
  change concatVertex hm p q (Fin.last n) = q.vertex (Fin.last (n - m))
  rw [← hi, concatVertex_suffix]

-- Reindex the scored sum, using the head coordinate below the cut and the tail
-- coordinate from the cut onwards. At m = n the second index type is empty.
private theorem pathWeight_split (hm : m ≤ n) (w : W d n) (π : Path (0 : Vertex d) n)
    (p : Path (0 : Vertex d) m) (q : Path p.endpoint.val (n - m))
    (hp : ∀ i, π.vertex (prefixIndex hm i) = p.vertex i)
    (hq : ∀ i, π.vertex (suffixIndex hm i) = q.vertex i) :
    (∑ i, w (π.scoredSite i)) =
      (∑ i, (Cut m n hm w).1 (p.scoredSite i)) +
        ∑ i, (Cut m n hm w).2 (suffixSite hm q i) := by
  rw [← Fin.sum_congr' (fun i => w (π.scoredSite i)) (Nat.add_sub_of_le hm),
    Fin.sum_univ_add]
  congr 1
  · apply Finset.sum_congr rfl
    intro i _
    change w _ = w _
    congr 1
    exact Subtype.ext (hp i.castSucc)
  · apply Finset.sum_congr rfl
    intro i _
    change w _ = w _
    congr 1
    exact Subtype.ext (hq i.castSucc)

private def suffixScore (b : Reward d n) (hm : m ≤ n) (w' : Tail d m n)
    {y : LevelVertex d m} (q : Path y.val (n - m)) : WithBot ℝ :=
  (↑(∑ i, w' (suffixSite hm q i)) : WithBot ℝ) + b (suffixEndpoint hm q)

private theorem suffixScore_le (b : Reward d n) (hm : m ≤ n) (w' : Tail d m n)
    {y : LevelVertex d m} (q : Path y.val (n - m)) :
    suffixScore b hm w' q ≤ suffixReward b hm w' y := by
  let : Finite (Path y.val (n - m)) := Path.finite_provider
  let : Fintype (Path y.val (n - m)) := Fintype.ofFinite _
  unfold suffixReward
  exact Finset.le_sup (f := suffixScore b hm w') (Finset.mem_univ q)

private theorem suffixScore_eq_coe (b : Reward d n) (hm : m ≤ n) (w' : Tail d m n)
    {y : LevelVertex d m} (q : Path y.val (n - m)) (h : b (suffixEndpoint hm q) ≠ ⊥) :
    suffixScore b hm w' q =
      ((∑ i, w' (suffixSite hm q i)) + (b (suffixEndpoint hm q)).unbot h : ℝ) := by
  rw [WithBot.coe_add, WithBot.coe_unbot]
  rfl

private theorem suffixReward_attained (b : Reward d n) (hm : m ≤ n) (w' : Tail d m n)
    (y : LevelVertex d m) (hy : suffixReward b hm w' y ≠ ⊥) :
    ∃ q : Path y.val (n - m), b (suffixEndpoint hm q) ≠ ⊥ ∧
      suffixScore b hm w' q = suffixReward b hm w' y := by
  -- A supremum strictly above bottom is attained at a finite-reward endpoint.
  let : Finite (Path y.val (n - m)) := Path.finite_provider
  let : Fintype (Path y.val (n - m)) := Fintype.ofFinite _
  have hsup : suffixReward b hm w' y = Finset.univ.sup (suffixScore b hm w') := rfl
  obtain ⟨q, _, hq⟩ := (Finset.le_sup_iff (s := Finset.univ) (f := suffixScore b hm w')
    (bot_lt_iff_ne_bot.mpr hy)).mp hsup.le
  refine ⟨q, ?_, le_antisymm (suffixScore_le b hm w' q) hq⟩
  intro h
  have hbot : suffixScore b hm w' q = ⊥ := by simp [suffixScore, h]
  exact hy (le_bot_iff.mp (hq.trans_eq hbot))

private theorem measurable_suffixReward (b : Reward d n) (hm : m ≤ n) :
    letI : MeasurableSpace (WithBot ℝ) := borel _
    Measurable (suffixReward b hm) := by
  let : MeasurableSpace (WithBot ℝ) := borel _
  let : BorelSpace (WithBot ℝ) := ⟨rfl⟩
  apply measurable_pi_iff.mpr
  intro y
  let : Finite (Path y.val (n - m)) := Path.finite_provider
  let : Fintype (Path y.val (n - m)) := Fintype.ofFinite _
  -- Each path contributes a continuous finite sum or the constant bottom.
  have hscore (q : Path y.val (n - m)) : Continuous (fun w' => suffixScore b hm w' q) := by
    by_cases h : b (suffixEndpoint hm q) = ⊥
    · simpa only [suffixScore, h, WithBot.add_bot] using
        (continuous_const : Continuous (fun _ : Tail d m n => (⊥ : WithBot ℝ)))
    · simp only [suffixScore_eq_coe b hm _ q h]
      exact WithBot.continuous_coe.comp
        ((continuous_finsetSum _ fun i _ => continuous_apply (suffixSite hm q i)).add
          continuous_const)
  exact (Continuous.finset_sup_apply (s := Finset.univ) (fun q _ => hscore q)).measurable

private theorem finiteRewardPath (b : Reward d n) (hb : ∃ z, b z ≠ ⊥) :
    Nonempty {π : Path (0 : Vertex d) n // b π.endpoint ≠ ⊥} := by
  obtain ⟨z, hz⟩ := hb
  obtain ⟨π, hπ⟩ := path_exists (x := (0 : Vertex d)) (y := z.val) (fun _ => Nat.zero_le _)
    (by simpa only [show level (0 : Vertex d) = 0 by simp [level], zero_add] using z.property)
  exact ⟨⟨π, (Subtype.ext hπ : π.endpoint = z) ▸ hz⟩⟩

private theorem suffixReward_finite (b : Reward d n) (hb : ∃ z, b z ≠ ⊥) (hm : m ≤ n) :
    ∀ w' : Tail d m n, ∃ y, suffixReward b hm w' y ≠ ⊥ := by
  -- One path to a finite terminal reward provides a midpoint for every tail.
  obtain ⟨π, hπ⟩ := finiteRewardPath b hb
  intro w'
  let q := suffixPath hm π
  have hq : b (suffixEndpoint hm q) ≠ ⊥ := (suffixPath_endpoint hm π).symm ▸ hπ
  refine ⟨(prefixPath hm π).endpoint, ne_of_gt ?_⟩
  have hle := suffixScore_le b hm w' q
  rw [suffixScore_eq_coe b hm w' q hq] at hle
  exact (WithBot.bot_lt_coe _).trans_le hle

private def rewardedScore (b : Reward d n) (w : W d n)
    (π : {π : Path (0 : Vertex d) n // b π.endpoint ≠ ⊥}) : ℝ :=
  (∑ i, w (π.val.scoredSite i)) + (b π.val.endpoint).unbot π.property

private theorem fbox_max (b : Reward d n) (hb : ∃ z, b z ≠ ⊥) (w : W d n) :
    ∃ π, rewardedScore b w π = Fbox b hb w ∧ ∀ ρ, rewardedScore b w ρ ≤ rewardedScore b w π := by
  let : Finite (Path (0 : Vertex d) n) := Path.finite_provider
  let := finiteRewardPath b hb
  obtain ⟨π, hπ⟩ := exists_eq_ciSup_of_finite (f := rewardedScore b w)
  exact ⟨π, hπ, fun ρ => hπ ▸ le_ciSup (Set.finite_range _).bddAbove ρ⟩

private theorem fbox_split (b : Reward d n) (hb : ∃ z, b z ≠ ⊥) (hm : m ≤ n)
    (w : W d n) :
    Fbox b hb w = Fbox (suffixReward b hm (Cut m n hm w).2)
      (suffixReward_finite b hb hm _) (Cut m n hm w).1 := by
  let w₀ := (Cut m n hm w).1
  let w₁ := (Cut m n hm w).2
  let b' := suffixReward b hm w₁
  obtain ⟨π, hπ, hfull⟩ := fbox_max b hb w
  obtain ⟨ρ, hρ, hshort⟩ := fbox_max b' (suffixReward_finite b hb hm w₁) w₀
  rw [← hπ, ← hρ]
  apply le_antisymm
  · -- Split a full maximizer and bound its suffix by the best continuation.
    let p := prefixPath hm π.val
    let q := suffixPath hm π.val
    have hq : b (suffixEndpoint hm q) ≠ ⊥ :=
      (suffixPath_endpoint hm π.val).symm ▸ π.property
    have hle : suffixScore b hm w₁ q ≤ b' p.endpoint := suffixScore_le b hm w₁ q
    rw [suffixScore_eq_coe b hm w₁ q hq] at hle
    have hp : b' p.endpoint ≠ ⊥ := ne_of_gt ((WithBot.bot_lt_coe _).trans_le hle)
    have htail := (WithBot.le_unbot_iff hp).2 hle
    have hsum := pathWeight_split hm w π.val p q (fun _ => rfl) (fun _ => rfl)
    have hend := (WithBot.unbot_inj hq π.property).mpr
      (congrArg b (suffixPath_endpoint hm π.val))
    refine le_trans ?_ (hshort ⟨p, hp⟩)
    unfold rewardedScore
    rw [hsum, add_assoc, ← hend]
    exact add_le_add_right htail _
  · -- Attach an attaining continuation to a shortened maximizer.
    obtain ⟨q, hq, hbest⟩ := suffixReward_attained b hm w₁ ρ.val.endpoint ρ.property
    let p := concatPath hm ρ.val q
    have hend : p.endpoint = suffixEndpoint hm q := concatPath_endpoint hm ρ.val q
    have hp : b p.endpoint ≠ ⊥ := hend.symm ▸ hq
    have hsum := pathWeight_split hm w p ρ.val q
      (concatVertex_prefix hm ρ.val q) (concatVertex_suffix hm ρ.val q)
    have htail : (∑ i, w₁ (suffixSite hm q i)) + (b (suffixEndpoint hm q)).unbot hq =
        (b' ρ.val.endpoint).unbot ρ.property := by
      change suffixScore b hm w₁ q = b' ρ.val.endpoint at hbest
      rw [suffixScore_eq_coe b hm w₁ q hq, ← WithBot.coe_unbot _ ρ.property] at hbest
      exact WithBot.coe_eq_coe.mp hbest
    have hreward := (WithBot.unbot_inj hp hq).mpr (congrArg b hend)
    refine le_trans ?_ (hfull ⟨p, hp⟩)
    unfold rewardedScore
    rw [hsum, add_assoc, hreward, htail]

/-- In the dyadic reduction of `thm:lc`, the best continuation gives a Borel
terminal reward from the late field and leaves the early field unchanged. -/
theorem continuation_spec {b : Reward d n} {hb : ∃ z, b z ≠ ⊥} (hm : m ≤ n) :
    letI : MeasurableSpace (WithBot ℝ) := borel _
    ∃ b' : Tail d m n → Reward d m,
      Measurable b' ∧
      ∃ hb' : ∀ w', ∃ y, b' w' y ≠ ⊥,
        (∀ w, Fbox b hb w = Fbox (b' (Cut m n hm w).2) (hb' _) (Cut m n hm w).1) ∧
        (∀ w' y, b' w' y = suffixReward b hm w' y) :=
  ⟨suffixReward b hm, measurable_suffixReward b hm, suffixReward_finite b hb hm,
    fbox_split b hb hm, fun _ _ => rfl⟩

end

end VarianceBound.Fluctuation
