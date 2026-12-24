module

public import VarianceBound.Common.Lattice
import VarianceBound.Fluctuation.Model.PathFacts

@[expose] public section

open scoped BigOperators

namespace VarianceBound.Fluctuation

noncomputable section

variable {d n : ℕ} {b : Reward d n} {hn : 1 ≤ n}

private def lastScored (h : 1 ≤ n) : Fin n := ⟨n - 1, Nat.sub_lt h Nat.one_pos⟩

/-- In `sec:condition`, a scored site's lattice level is its index, by `path-level`. -/
theorem scoredSite_level (π : Path (0 : Vertex d) n) (i : Fin n) :
    level (π.scoredSite i).val = i.val := by
  change level (π.vertex i.castSucc) = i.val
  rw [path_level, show level (0 : Vertex d) = 0 by simp [level]]
  simp only [zero_add, Fin.val_castSucc]

private theorem endpoint_eq_of_lastScored {π ρ : Rep b hn}
    (h : π.val.scoredSite (lastScored hn) = ρ.val.scoredSite (lastScored hn)) :
    π.val.endpoint = ρ.val.endpoint := by
  -- The representative rule compares rewards, then compares endpoints at a tie.
  obtain ⟨hle, htie⟩ := π.property.2 ρ.val h.symm
  obtain ⟨hge, htie'⟩ := ρ.property.2 π.val h
  have hr := le_antisymm hle hge
  exact Subtype.ext (toLex.injective (le_antisymm (htie hr) (htie' hr.symm)))

/-- In `sec:condition`, the retained representative is determined by its scored vertices. -/
theorem rep_eq_of_scored {π ρ : Rep b hn}
    (h : ∀ i, π.val.scoredSite i = ρ.val.scoredSite i) : π = ρ := by
  have hend := endpoint_eq_of_lastScored (h (lastScored hn))
  have hv : π.val.vertex = ρ.val.vertex := by
    funext j
    induction j using Fin.lastCases with
    | last => exact congrArg Subtype.val hend
    | cast i => exact congrArg Subtype.val (h i)
  apply Subtype.ext
  obtain ⟨⟨_, _, _⟩, _⟩ := π
  obtain ⟨⟨_, _, _⟩, _⟩ := ρ
  congr

private theorem mem_block_levels {D : Block n} {i : Fin n} :
    i ∈ D.levels ↔ D.lo ≤ i.val ∧ i.val < D.hi := by
  simp [Block.levels]

private theorem lastScored_mem_block (h : 1 ≤ n) (D : Block n) :
    lastScored h ∈ D.levels ↔ D.hi = n := by
  rw [mem_block_levels]
  have := D.nonempty
  have := D.upper
  dsimp only [lastScored]
  omega

-- A maximal interval has agreement immediately outside either scored boundary.
private def Runs (p : Fin n → Prop) :=
  {D : Block n // (∀ i ∈ D.levels, p i) ∧
    (∀ i : Fin n, i.val + 1 = D.lo → ¬ p i) ∧
    (∀ i : Fin n, i.val = D.hi → ¬ p i)}

private theorem exists_run (p : Fin n → Prop) (i : Fin n) (hi : p i) :
    ∃ D : Runs p, i ∈ D.val.levels := by
  classical
  -- Extend the interval through i as far left and right as disagreement persists.
  have left : ∃ a : ℕ, a ≤ i.val ∧ ∀ j : Fin n, a ≤ j.val → j ≤ i → p j :=
    ⟨i.val, le_rfl, fun j h₁ h₂ => (le_antisymm h₂ h₁ : j = i) ▸ hi⟩
  have right : ∃ z : ℕ, i.val < z ∧ ∀ j : Fin n, j.val = z → ¬ p j :=
    ⟨n, i.isLt, fun j h => (j.isLt.ne h).elim⟩
  obtain ⟨ha, hleft⟩ := Nat.find_spec left
  obtain ⟨hz, hafter⟩ := Nat.find_spec right
  have hupper : Nat.find right ≤ n :=
    Nat.find_min' right ⟨i.isLt, fun j h => (j.isLt.ne h).elim⟩
  let D : Block n := ⟨Nat.find left, Nat.find right, ha.trans_lt hz, hupper⟩
  have hinside (j : Fin n) (hj : j ∈ D.levels) : p j := by
    obtain ⟨hlo, hhi⟩ := mem_block_levels.mp hj
    by_cases hji : j ≤ i
    · exact hleft j hlo hji
    · by_contra hpj
      exact Nat.find_min right hhi
        ⟨lt_of_not_ge hji, fun k hk => (Fin.ext hk : k = j) ▸ hpj⟩
  have hbefore (j : Fin n) (hj : j.val + 1 = D.lo) : ¬ p j := by
    intro hpj
    change j.val + 1 = Nat.find left at hj
    apply Nat.find_min left (show j.val < Nat.find left by omega)
    refine ⟨by omega, fun k hk hki => ?_⟩
    by_cases hkj : k.val = j.val
    · exact (Fin.ext hkj : k = j) ▸ hpj
    · apply hleft k _ hki
      omega
  exact ⟨⟨D, hinside, hbefore, hafter⟩, mem_block_levels.mpr ⟨ha, hz⟩⟩

private theorem block_eq {D E : Block n} (hlo : D.lo = E.lo) (hhi : D.hi = E.hi) :
    D = E := by
  cases D
  cases E
  cases hlo
  cases hhi
  rfl

private theorem run_eq_of_mem {p : Fin n → Prop} {D E : Runs p} {i : Fin n}
    (hD : i ∈ D.val.levels) (hE : i ∈ E.val.levels) : D = E := by
  obtain ⟨hDlo, hDhi⟩ := mem_block_levels.mp hD
  obtain ⟨hElo, hEhi⟩ := mem_block_levels.mp hE
  -- A boundary strictly inside the other interval would give an agreement there.
  have lo_le (A B : Runs p) (ha : A.val.lo ≤ i.val) (hb : i.val < B.val.hi) :
      A.val.lo ≤ B.val.lo := by
    by_contra! h
    let j : Fin n := ⟨A.val.lo - 1, by have := i.isLt; omega⟩
    exact A.property.2.1 j (by dsimp [j]; omega)
      (B.property.1 j (mem_block_levels.mpr (by dsimp [j]; omega)))
  have hi_le (A B : Runs p) (ha : A.val.lo ≤ i.val) (hb : i.val < B.val.hi) :
      A.val.hi ≤ B.val.hi := by
    by_contra! h
    let j : Fin n := ⟨B.val.hi, h.trans_le A.val.upper⟩
    exact B.property.2.2 j rfl
      (A.property.1 j (mem_block_levels.mpr ⟨ha.trans (Nat.le_of_lt hb), h⟩))
  exact Subtype.ext (block_eq (le_antisymm (lo_le D E hDlo hEhi) (lo_le E D hElo hDhi))
    (le_antisymm (hi_le D E hDlo hEhi) (hi_le E D hElo hDhi)))

private def runStart {p : Fin n → Prop} (D : Runs p) : Fin n :=
  ⟨D.val.lo, D.val.nonempty.trans_le D.val.upper⟩

private theorem runStart_mem {p : Fin n → Prop} (D : Runs p) : runStart D ∈ D.val.levels :=
  mem_block_levels.mpr ⟨le_rfl, D.val.nonempty⟩

private instance (p : Fin n → Prop) : Fintype (Runs p) :=
  Fintype.ofInjective runStart fun D E h =>
    run_eq_of_mem (runStart_mem D) (h.symm ▸ runStart_mem E)

private def disagrees (π ρ : Rep b hn) (i : Fin n) : Prop :=
  π.val.scoredSite i ≠ ρ.val.scoredSite i

-- Adapt the prefix and suffix index restrictions of a split path
-- to a replacement between two boundaries at the original path indices.
private theorem splice_exists (π ρ : Rep b hn) (D : Runs (disagrees π ρ)) :
    ∃ σ : Rep b hn,
      (∀ i : Fin n, σ.val.scoredSite i =
        if i ∈ D.val.levels then ρ.val.scoredSite i else π.val.scoredSite i) ∧
      (σ.val.endpoint = if D.val.hi = n then ρ.val.endpoint else π.val.endpoint) := by
  classical
  -- Read the original prefix and suffix and the competitor's middle at their original indices.
  let middle (t : ℕ) := D.val.lo ≤ t ∧ (t < D.val.hi ∨ D.val.hi = n)
  let v (j : Fin (n + 1)) := if middle j.val then ρ.val.vertex j else π.val.vertex j
  have hstep (j : Fin n) : ∃ k : Fin d, v j.succ = v j.castSucc + Pi.single k 1 := by
    by_cases h₀ : middle j.val <;> by_cases h₁ : middle (j.val + 1)
    · simpa only [v, Fin.val_castSucc, Fin.val_succ, ite_eq_left h₀, ite_eq_left h₁] using ρ.val.step j
    · -- Leaving the middle uses the competitor's step to the common right boundary.
      have hj : j.val + 1 = D.val.hi := by
        dsimp only [middle] at h₀ h₁
        omega
      have hlt : j.val + 1 < n := by
        dsimp only [middle] at h₀ h₁
        have := D.val.upper
        omega
      let i : Fin n := ⟨j.val + 1, hlt⟩
      have heq : π.val.vertex j.succ = ρ.val.vertex j.succ :=
        congrArg Subtype.val (not_not.mp (D.property.2.2 i hj))
      simpa only [v, Fin.val_castSucc, Fin.val_succ, ite_eq_left h₀, ite_eq_right h₁, heq]
        using ρ.val.step j
    · -- Entering the middle uses the competitor's step from the common left boundary.
      have hj : j.val + 1 = D.val.lo := by
        dsimp only [middle] at h₀ h₁
        omega
      have heq : π.val.vertex j.castSucc = ρ.val.vertex j.castSucc :=
        congrArg Subtype.val (not_not.mp (D.property.2.1 j hj))
      simpa only [v, Fin.val_castSucc, Fin.val_succ, ite_eq_right h₀, ite_eq_left h₁, heq]
        using ρ.val.step j
    · simpa only [v, Fin.val_castSucc, Fin.val_succ, ite_eq_right h₀, ite_eq_right h₁] using π.val.step j
  let σ : Path (0 : Vertex d) n := ⟨v, by simp [v, π.val.start, ρ.val.start], hstep⟩
  have hscored (i : Fin n) : σ.scoredSite i =
      if i ∈ D.val.levels then ρ.val.scoredSite i else π.val.scoredSite i := by
    have hm : middle i.val ↔ i ∈ D.val.levels := by
      rw [mem_block_levels]
      dsimp only [middle]
      have := i.isLt
      omega
    split_ifs with hi
    · exact Subtype.ext (ite_eq_left (hm.mpr hi))
    · exact Subtype.ext (ite_eq_right (fun h => hi (hm.mp h)))
  have hend : σ.endpoint = if D.val.hi = n then ρ.val.endpoint else π.val.endpoint := by
    have hm : middle n ↔ D.val.hi = n := by
      dsimp only [middle]
      have := D.val.nonempty
      have := D.val.upper
      omega
    split_ifs with he
    · exact Subtype.ext (ite_eq_left (hm.mpr he))
    · exact Subtype.ext (ite_eq_right (fun h => he (hm.mp h)))
  -- The last scored site and terminal vertex both come from the same representative.
  have hlast := lastScored_mem_block hn D.val
  have hRep (τ : Rep b hn) (he : σ.endpoint = τ.val.endpoint)
      (hs : σ.scoredSite (lastScored hn) = τ.val.scoredSite (lastScored hn)) :
      ∃ γ : Rep b hn, γ.val = σ := by
    refine ⟨⟨σ, he ▸ τ.property.1, ?_⟩, rfl⟩
    intro η hη
    rw [he]
    exact τ.property.2 η (hη.trans hs)
  obtain ⟨γ, hγ⟩ : ∃ γ : Rep b hn, γ.val = σ := by
    by_cases he : D.val.hi = n
    · exact hRep ρ (hend.trans (ite_eq_left he)) ((hscored _).trans (ite_eq_left (hlast.mpr he)))
    · exact hRep π (hend.trans (ite_eq_right he)) ((hscored _).trans (ite_eq_right (fun h => he (hlast.mp h))))
  exact ⟨γ, fun i => by rw [hγ, hscored], by rw [hγ, hend]⟩

/-- In `sec:condition`, an excursion interval records precisely the changed scored sites. -/
theorem mem_excursion_levels {π : Rep b hn} (g : Exc π) (i : Fin n) :
    i ∈ I g ↔ π.val.scoredSite i ≠ g.val.val.scoredSite i := by
  simp only [I, Finset.mem_filter, Finset.mem_univ, true_and, ne_eq]
  exact not_congr ⟨fun h => Subtype.ext h, congrArg Subtype.val⟩

/-- The single-block gap in `sec:condition` has a terminal reward difference
and a scored difference supported on the excursion interval. -/
theorem excursion_gap_sum {π : Rep b hn} (g : Exc π) (w : W d n) :
    gap g w = gap g 0 + ∑ i ∈ I g, (w (π.val.scoredSite i) - w (g.val.val.scoredSite i)) := by
  have hsum :
      (∑ i ∈ I g, (w (π.val.scoredSite i) - w (g.val.val.scoredSite i))) =
        ∑ i : Fin n, (w (π.val.scoredSite i) - w (g.val.val.scoredSite i)) := by
    apply Finset.sum_subset (Finset.subset_univ _)
    intro i _ hi
    have he := not_not.mp (fun h => hi ((mem_excursion_levels g i).mpr h))
    rw [he, sub_self]
  rw [hsum, Finset.sum_sub_distrib]
  simp only [gap, score, Pi.zero_apply, Finset.sum_const_zero, zero_add]
  ring

private theorem score_zero_eq_of_endpoint {π ρ : Rep b hn}
    (h : π.val.endpoint = ρ.val.endpoint) : score b π 0 = score b ρ 0 := by
  have hcoe (τ : Rep b hn) : (↑(score b τ 0) : WithBot ℝ) = b τ.val.endpoint := by
    simp [score, WithBot.coe_unbot]
  exact WithBot.coe_inj.mp ((hcoe π).trans ((congrArg b h).trans (hcoe ρ).symm))

private theorem excursion_of_run (π ρ : Rep b hn) (D : Runs (disagrees π ρ)) :
    ∃ g : Exc π, I g = D.val.levels ∧
      (∀ i ∈ D.val.levels, g.val.val.scoredSite i = ρ.val.scoredSite i) ∧
      (g.val.val.endpoint = if D.val.hi = n then ρ.val.endpoint else π.val.endpoint) := by
  classical
  obtain ⟨σ, hscored, hend⟩ := splice_exists π ρ D
  have hdiff (i : Fin n) : π.val.scoredSite i ≠ σ.val.scoredSite i ↔ i ∈ D.val.levels := by
    rw [hscored]
    by_cases hi : i ∈ D.val.levels
    · rw [ite_eq_left hi]; simp only [hi, iff_true]
      exact D.property.1 i hi
    · rw [ite_eq_right hi]; simp [hi]
  let g : Exc π := ⟨σ, D.val, fun i => (not_congr
    ⟨Subtype.ext, congrArg Subtype.val⟩).trans (hdiff i)⟩
  refine ⟨g, ?_, fun i hi => (hscored i).trans (ite_eq_left hi), hend⟩
  exact Finset.ext fun i => (mem_excursion_levels g i).trans (hdiff i)

/-- The splicing step of `sec:condition` partitions a competitor's score
difference over its maximal disagreement intervals. Every interval in that
partition omits each scored level shared by the two paths. -/
theorem excursion_decomposition (π ρ : Rep b hn) (hρ : ρ ≠ π) :
    ∃ s : Finset (Exc π), s.Nonempty ∧
      (∀ g ∈ s, ∀ i ∈ I g, π.val.scoredSite i ≠ ρ.val.scoredSite i) ∧
      ∀ w, score b π w - score b ρ w = ∑ g ∈ s, gap g w := by
  classical
  let R := Runs (disagrees π ρ)
  choose exc hexc using (excursion_of_run π ρ : ∀ D : R, _)
  have hI (D : R) : I (exc D) = D.val.levels := (hexc D).1
  have hinj : Function.Injective exc := by
    intro D E he
    apply run_eq_of_mem (runStart_mem D)
    rw [← hI E, ← he, hI D]
    exact runStart_mem D
  let s := Finset.univ.image exc
  have hsome : ∃ i, disagrees π ρ i := by
    by_contra! h
    exact hρ (rep_eq_of_scored (fun j => not_not.mp (h j))).symm
  obtain ⟨i, hi⟩ := hsome
  obtain ⟨D, _⟩ := exists_run (disagrees π ρ) i hi
  refine ⟨s, ⟨exc D, Finset.mem_image_of_mem exc (Finset.mem_univ D)⟩, ?_, ?_⟩
  · intro g hg j hj
    obtain ⟨A, _, rfl⟩ := Finset.mem_image.mp hg
    exact A.property.1 j (hI A ▸ hj)
  intro w
  rw [show s = Finset.univ.image exc from rfl,
    Finset.sum_image (fun A _ B _ he => hinj he)]
  simp_rw [fun A : R => excursion_gap_sum (exc A) w, Finset.sum_add_distrib]
  -- Split the scored difference over the disjoint intervals of the partition.
  let δ (j : Fin n) := w (π.val.scoredSite j) - w (ρ.val.scoredSite j)
  have hweights : (∑ A : R, ∑ j ∈ I (exc A),
      (w (π.val.scoredSite j) - w ((exc A).val.val.scoredSite j))) = ∑ j, δ j := by
    calc
      _ = ∑ A : R, ∑ j ∈ A.val.levels, δ j := by
        refine Finset.sum_congr rfl fun A _ => ?_
        rw [hI A]
        exact Finset.sum_congr rfl fun j hj => by rw [(hexc A).2.1 j hj]
      _ = ∑ j ∈ Finset.univ.biUnion (fun A : R => A.val.levels), δ j := by
        symm
        apply Finset.sum_biUnion
        intro A _ B _ hAB
        exact Finset.disjoint_left.mpr fun _ hA hB => hAB (run_eq_of_mem hA hB)
      _ = ∑ j, δ j := by
        apply Finset.sum_subset (Finset.subset_univ _)
        intro j _ hj
        have he : π.val.scoredSite j = ρ.val.scoredSite j := by
          by_contra hd
          obtain ⟨A, hA⟩ := exists_run (disagrees π ρ) j hd
          exact hj (Finset.mem_biUnion.mpr ⟨A, Finset.mem_univ A, hA⟩)
        dsimp only [δ]
        rw [he, sub_self]
  -- Only the interval containing the last scored level can contribute a reward difference.
  have hlast (A : R) := lastScored_mem_block hn A.val
  have hrewards : (∑ A : R, gap (exc A) 0) = score b π 0 - score b ρ 0 := by
    by_cases hd : disagrees π ρ (lastScored hn)
    · obtain ⟨A, hA⟩ := exists_run _ _ hd
      rw [Finset.sum_eq_single A]
      · exact congrArg (fun z => score b π 0 - z) (score_zero_eq_of_endpoint
          ((hexc A).2.2.trans (ite_eq_left ((hlast A).mp hA))))
      · intro B _ hBA
        have hB : B.val.hi ≠ n := fun h => hBA (run_eq_of_mem ((hlast B).mpr h) hA)
        exact sub_eq_zero.mpr (score_zero_eq_of_endpoint
          ((hexc B).2.2.trans (ite_eq_right hB))).symm
      · simp
    · have he := endpoint_eq_of_lastScored (not_not.mp hd)
      rw [score_zero_eq_of_endpoint he, sub_self]
      apply Finset.sum_eq_zero
      intro A _
      have hA : A.val.hi ≠ n := fun h => hd (A.property.1 _ ((hlast A).mpr h))
      exact sub_eq_zero.mpr (score_zero_eq_of_endpoint
        ((hexc A).2.2.trans (ite_eq_right hA))).symm
  rw [hweights, hrewards]
  simp only [δ, Finset.sum_sub_distrib, score, Pi.zero_apply, Finset.sum_const_zero, zero_add]
  ring

end

end VarianceBound.Fluctuation
