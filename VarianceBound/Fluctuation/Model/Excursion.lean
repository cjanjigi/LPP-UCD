module

public import VarianceBound.Fluctuation.Model.ExcursionAux
public import Mathlib.LinearAlgebra.LinearIndependent.Lemmas

@[expose] public section

open scoped BigOperators

namespace VarianceBound.Fluctuation

variable {d n : ℕ} {b : Reward d n} {hn : 1 ≤ n} {π : Rep b hn}

private theorem excursion_levels_nonempty (g : Exc π) : (I g).Nonempty := by
  obtain ⟨D, hD⟩ := g.property
  let i : Fin n := ⟨D.lo, D.nonempty.trans_le D.upper⟩
  have hi : i ∈ D.levels :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl, D.nonempty⟩
  exact ⟨i, (mem_excursion_levels g i).mpr
    (fun he => (hD i).mpr hi (congrArg Subtype.val he))⟩

private theorem excursion_ne (g : Exc π) : g.val ≠ π := by
  obtain ⟨i, hi⟩ := excursion_levels_nonempty g
  exact fun he => (mem_excursion_levels g i).mp hi
    (congrArg (fun τ : Rep b hn => τ.val.scoredSite i) he.symm)

/-- In `sec:condition`, a representative strictly wins exactly when all
single-excursion gaps are positive. -/
theorem excursion_rule (π : Rep b hn) (w : W d n) :
    (∀ ρ : Rep b hn, ρ ≠ π → score b ρ w < score b π w) ↔
      ∀ g : Exc π, 0 < gap g w := by
  constructor
  · intro h g
    exact sub_pos.mpr (h g.val (excursion_ne g))
  · intro h ρ hρ
    -- Every distinct competitor contributes at least one excursion to the sum.
    obtain ⟨s, hs, _, hsum⟩ := excursion_decomposition π ρ hρ
    apply sub_pos.mp
    rw [hsum]
    exact Finset.sum_pos (fun g _ => h g) hs

/-- With the compulsory vertex of `sub:finish`, the strict comparison in
`sec:condition` uses exactly the excursions that omit its scored level. -/
theorem excursion_rule_through (π : Rep b hn) (o : Fin n) (w : W d n) :
    strictThrough b π (π.val.vertex o.castSucc) w ↔
      ∀ g : Exc π, o ∉ I g → 0 < gap g w := by
  constructor
  · intro h g ho
    have hsite := not_not.mp (fun hd => ho ((mem_excursion_levels g o).mpr hd))
    have hvisit : g.val.val.vertex o.castSucc = π.val.vertex o.castSucc :=
      congrArg Subtype.val hsite.symm
    exact sub_pos.mpr (h.2 g.val (excursion_ne g) ⟨o, hvisit⟩)
  · refine fun h => ⟨⟨o, rfl⟩, fun ρ hρ hvisit => ?_⟩
    obtain ⟨i, hi⟩ := hvisit
    -- The lattice level identifies the index of the compulsory vertex on both paths.
    have hsites : ρ.val.scoredSite i = π.val.scoredSite o := Subtype.ext hi
    have hio : i = o := Fin.ext (by
      rw [← scoredSite_level ρ.val i, ← scoredSite_level π.val o, hsites])
    obtain ⟨s, hs, hdiff, hsum⟩ := excursion_decomposition π ρ hρ
    apply sub_pos.mp
    rw [hsum]
    exact Finset.sum_pos (fun g hg => h g fun ho => hdiff g hg o ho (hio ▸ hsites).symm) hs

private theorem coeff_at_level (g : Exc π) (x : Site d n) (i : Fin n)
    (hx : level x.val = i.val) :
    GapCoeff g x = if i ∈ I g then
      (if π.val.scoredSite i = x then 1 else 0) -
        (if g.val.val.scoredSite i = x then 1 else 0) else 0 := by
  classical
  unfold GapCoeff
  have hz (j : Fin n) (hji : j ≠ i) : ∀ τ : Rep b hn, τ.val.scoredSite j ≠ x := by
    intro τ he
    apply hji
    apply Fin.ext
    rw [← scoredSite_level τ.val j, he, hx]
  by_cases hi : i ∈ I g
  · rw [ite_eq_left hi]
    exact Finset.sum_eq_single_of_mem i hi fun j _ hji => by
      simp only [ite_eq_right (hz j hji π), ite_eq_right (hz j hji g.val), sub_self]
  · rw [ite_eq_right hi]
    exact Finset.sum_eq_zero fun j hj => by
      have hji : j ≠ i := fun h => hi (h ▸ hj)
      simp only [ite_eq_right (hz j hji π), ite_eq_right (hz j hji g.val), sub_self]

private theorem coeff_original (g : Exc π) (i : Fin n) :
    GapCoeff g (π.val.scoredSite i) = if i ∈ I g then 1 else 0 := by
  rw [coeff_at_level g _ i (scoredSite_level π.val i)]
  by_cases hi : i ∈ I g
  · have hd := (mem_excursion_levels g i).mp hi
    simp [hi, hd.symm]
  · simp only [ite_eq_right hi]

private theorem coeff_competitor (g : Exc π) (i : Fin n) (hi : i ∈ I g) :
    GapCoeff g (g.val.val.scoredSite i) = -1 := by
  rw [coeff_at_level g _ i (scoredSite_level g.val.val i)]
  simp [hi, (mem_excursion_levels g i).mp hi]

private theorem excursion_coeff_nonzero (g : Exc π) :
    ∃ i : Fin n, GapCoeff g (π.val.scoredSite i) = 1 := by
  obtain ⟨i, hi⟩ := excursion_levels_nonempty g
  exact ⟨i, (coeff_original g i).trans (ite_eq_left hi)⟩

private theorem gap_linear_part (g : Exc π) (w : W d n) :
    (∑ x, GapCoeff g x * w x) =
      ∑ i ∈ I g, (w (π.val.scoredSite i) - w (g.val.val.scoredSite i)) := by
  classical
  simp only [GapCoeff, Finset.sum_mul, sub_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_sub_distrib]
  simp only [ite_mul, one_mul, zero_mul, Fintype.sum_ite_eq]

/-- In `sec:condition` and the argument for `eq:cost`, the gap is affine.
Positive coefficients identify the interval, and negative coefficients
identify the competing sites there. Distinct excursions are nonproportional. -/
theorem excursion_affine (g : Exc π) :
    (∀ w, gap g w = gap g 0 + ∑ x, GapCoeff g x * w x) ∧ GapCoeff g ≠ 0 ∧
      ∀ g' : Exc π, g' ≠ g → LinearIndependent ℝ ![GapCoeff g, GapCoeff g'] := by
  obtain ⟨i, hi⟩ := excursion_coeff_nonzero g
  have hne : GapCoeff g ≠ 0 := fun he => one_ne_zero (hi.symm.trans
    (congrFun he (π.val.scoredSite i)))
  refine ⟨fun w => (excursion_gap_sum g w).trans (by rw [gap_linear_part]), hne, ?_⟩
  intro g' hdiff
  apply (LinearIndependent.pair_iff' hne).mpr
  intro a he
  -- At original sites every coefficient is 0 or 1, so the scalar must be 1.
  obtain ⟨j, hj⟩ := excursion_coeff_nonzero g'
  have ha₀ : a ≠ 0 := by
    intro ha
    have h := congrFun he (π.val.scoredSite j)
    change a * GapCoeff g (π.val.scoredSite j) = _ at h
    rw [ha, zero_mul, hj] at h
    exact zero_ne_one h
  have ha : a = 1 := by
    have h := congrFun he (π.val.scoredSite i)
    change a * GapCoeff g (π.val.scoredSite i) = _ at h
    rw [hi, mul_one, coeff_original] at h
    split_ifs at h
    · exact h
    · exact (ha₀ h).elim
  rw [ha, one_smul] at he
  have hI : I g = I g' := by
    ext k
    have h := congrFun he (π.val.scoredSite k)
    rw [coeff_original, coeff_original] at h
    by_cases hk : k ∈ I g <;> by_cases hk' : k ∈ I g' <;> simp_all
  -- Read each competing site from the negative coefficient at its level.
  apply hdiff
  apply Subtype.ext
  apply rep_eq_of_scored
  intro k
  by_cases hk : k ∈ I g
  · have hk' : k ∈ I g' := hI ▸ hk
    let x := g.val.val.scoredSite k
    have h := congrFun he x
    rw [show GapCoeff g x = -1 from coeff_competitor g k hk,
      coeff_at_level g' x k (scoredSite_level g.val.val k)] at h
    have hπ : π.val.scoredSite k ≠ x := (mem_excursion_levels g k).mp hk
    by_contra hx
    change g'.val.val.scoredSite k ≠ x at hx
    rw [ite_eq_left hk', ite_eq_right hπ, ite_eq_right hx, sub_self] at h
    exact neg_ne_zero.mpr one_ne_zero h
  · have hk' : k ∉ I g' := hI ▸ hk
    exact (not_not.mp (fun h => hk' ((mem_excursion_levels g' k).mpr h))).symm.trans
      (not_not.mp (fun h => hk ((mem_excursion_levels g k).mpr h)))

end VarianceBound.Fluctuation
