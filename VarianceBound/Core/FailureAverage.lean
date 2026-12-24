module

public import VarianceBound.Common.PlanDefs3
public import VarianceBound.Core.NearTie
import VarianceBound.Core.FailureAverageAux
import VarianceBound.Core.FirstHit
import VarianceBound.Core.Flux
import VarianceBound.Core.RegularScale
import VarianceBound.Core.TyingExcursion

@[expose] public section

open MeasureTheory Set
open scoped BigOperators Classical

namespace VarianceBound.Fluctuation

noncomputable section

open FailureAverage

variable {d J r : ℕ} {cH : Ioo (0 : ℝ) 1} {κ : PairConstants} {L : ℝ}

private theorem regularSubset_of_minimalFail {s : FixedScales d J r cH κ L}
    {o : Fin (2^J)} {w : Ωπ s.cell} {S : Finset (Fin s.K)}
    (h : MinimalFail s o w S) : RegularSubset s o S := by
  intro j hj
  obtain ⟨ho, hreg, _⟩ := (Finset.mem_filter.mp (h.1 hj)).2
  exact ⟨ho, hreg⟩

private theorem tyingFamily_union_rate (s : FixedScales d J r cH κ L)
    {i k : Fin s.K} (hik : i < k) (M : Finset (Fin (2^J)))
    {o₀ : Fin (2^J)} (ho₀ : s.setup.InMiddle k o₀)
    (hM : ∀ o ∈ M, s.setup.InMiddle k o ∧ parentBlock s.setup k o = parentBlock s.setup k o₀)
    (hrate : ∀ U (hU : U ∈ Children (scalePair s.setup k o₀ ho₀))
      U' (hU' : U' ∈ Children (scalePair s.setup k o₀ ho₀)) (hne : U ≠ U'),
      A_bal s.normalized.1 s.cell U U' (children_pairwise _ hU hU' hne) ≤
        s.params.xi * A_D s.normalized.1 s.cell (scalePair s.setup k o₀ ho₀).P) :
    ∑ g ∈ M.biUnion (fun o => tyingFamily s o i k), ν s.normalized s.cell g ≤
      (512 : ℝ)^2 * (s.params.xi * A_D s.normalized.1 s.cell (parentBlock s.setup k o₀)) := by
  let G := scalePair s.setup k o₀ ho₀
  let B := (Children G ×ˢ Children G).filter fun p => p.1 ≠ p.2
  let F (p : Block (2^J) × Block (2^J)) := Finset.univ.filter
    (fun g : Exc s.cell.val => p.1.levels ⊆ I g ∧ Disjoint (I g) p.2.levels)
  let v := ν s.normalized s.cell
  have hv (g : Exc s.cell.val) : 0 ≤ v g := (gap_rate s.normalized s.cell g).1
  -- The length bound lets us use the aligned children on the two sides of the left end.
  have hcover : M.biUnion (fun o => tyingFamily s o i k) ⊆ B.biUnion F := by
    intro g hg
    obtain ⟨o, ho, hg⟩ := Finset.mem_biUnion.mp hg
    obtain ⟨hm, hP⟩ := hM o ho
    obtain ⟨U, hU, U', hU', hne, hinc, hmiss⟩ :=
      exceptional_blocks (scalePair s.setup k o hm) g (tyingFamily_exceptional s hik o hm hg)
    have hchildren := scalePair_children_eq s.setup k hm ho₀ hP
    rw [hchildren] at hU hU'
    exact Finset.mem_biUnion.mpr ⟨(U, U'),
      Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hU, hU'⟩, hne⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hinc, hmiss⟩⟩
  -- Sum `eq:balflux` over the ordered pairs in this one regular parent's grid.
  have hflux : ∑ g ∈ B.biUnion F, v g ≤ ∑ p ∈ B, ∑ g ∈ F p, v g := by
    rw [← Finset.sup_eq_biUnion]
    apply Finset.apply_sup_le_sum (f := fun T => ∑ g ∈ T, v g) Finset.sum_empty
    intro A A'
    change ∑ g ∈ A ∪ A', v g ≤ _
    rw [← Finset.sum_union_inter]
    exact le_add_of_nonneg_right (Finset.sum_nonneg fun g _ => hv g)
  let «λk» := A_D s.normalized.1 s.cell (parentBlock s.setup k o₀)
  have hpair (p : Block (2^J) × Block (2^J)) (hp : p ∈ B) :
      ∑ g ∈ F p, v g ≤ s.params.xi * «λk» := by
    obtain ⟨hp, hne⟩ := Finset.mem_filter.mp hp
    obtain ⟨hU, hU'⟩ := Finset.mem_product.mp hp
    refine (balanced_gap_flux s.normalized s.cell p.1 p.2
      (children_pairwise G hU hU' hne)).trans ?_
    simpa only [scalePair_parentBlock, «λk»] using hrate p.1 hU p.2 hU' hne
  have hcard : B.card ≤ 512^2 := by
    refine (Finset.card_filter_le _ _).trans_eq ?_
    rw [Finset.card_product, (pair_geometry_properties G).2.2.2.1, pow_two]
  have hξ : 0 ≤ s.params.xi :=
    div_nonneg κ.cStar_pos.le (zero_le_one.trans s.one_le_L)
  calc
    _ ≤ ∑ g ∈ B.biUnion F, v g :=
      Finset.sum_le_sum_of_subset_of_nonneg hcover fun g _ _ => hv g
    _ ≤ ∑ p ∈ B, ∑ g ∈ F p, v g := hflux
    _ ≤ ∑ _p ∈ B, s.params.xi * «λk» := Finset.sum_le_sum hpair
    _ = (B.card : ℝ) * (s.params.xi * «λk») := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast hcard)
      (mul_nonneg hξ (A_D_pos s.normalized.1 s.cell _).le)

private theorem sum_tyingFamily_rates (s : FixedScales d J r cH κ L)
    (i k : Fin s.K) (M : Finset (Fin (2^J))) :
    ∑ o ∈ M, ∑ g ∈ tyingFamily s o i k, ν s.normalized s.cell g ≤
      (11 * (s.setup.m i : ℝ)) * ∑ g ∈ M.biUnion (fun o => tyingFamily s o i k),
        ν s.normalized s.cell g := by
  let T := M.biUnion (fun o => tyingFamily s o i k)
  let v := ν s.normalized s.cell
  -- Exchange the two finite sums so each excursion is charged only for its own levels.
  have hswap :
      ∑ o ∈ M, ∑ g ∈ tyingFamily s o i k, v g =
        ∑ g ∈ T, ((M.filter fun o => g ∈ tyingFamily s o i k).card : ℝ) * v g := by
    calc
      _ = ∑ o ∈ M, ∑ g ∈ T, if g ∈ tyingFamily s o i k then v g else 0 := by
        refine Finset.sum_congr rfl fun o ho => ?_
        rw [← Finset.sum_filter]
        congr 1
        ext g
        simp only [Finset.mem_filter]
        exact ⟨fun hg => ⟨Finset.mem_biUnion.mpr ⟨o, ho, hg⟩, hg⟩, And.right⟩
      _ = _ := by
        rw [Finset.sum_comm]
        simp only [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  rw [hswap, Finset.mul_sum]
  exact Finset.sum_le_sum fun g _ => mul_le_mul_of_nonneg_right
    (by exact_mod_cast tyingFamily_level_count s i k g M) (gap_rate s.normalized s.cell g).1

set_option linter.unusedVariables false in
/-- Average `eq:firsthit` over each largest parent and its middle half
to obtain the span bound of `lem:minimal`. The conditional inputs
are `first_hit_bound`, `minimal_fail_measurable`,
and `regular_rates`. -/
theorem minimal_set_probability_of_deps
    (h_first_hit_bound : ∀ {d J r : ℕ} {cH : Ioo (0 : ℝ) 1}
      {κ : PairConstants} {L : ℝ} {s : FixedScales d J r cH κ L} {o : Fin (2^J)}
      {S : Finset (Fin s.K)}, ∀ (hS : RegularSubset s o S)
      (i k : Fin s.K) (hi : IsLeast (↑S : Set (Fin s.K)) i)
      (hk : IsGreatest (↑S : Set (Fin s.K)) k) (hik : i < k),
      letI : Fact (LogConcaveDensity s.f) := ⟨s.normalized.1.1⟩
      mass (Pπ s.cell) {w | MinimalFail s o w S} ≤
        2 * Real.exp (s.params.eps*L*S.card) *
        (∑ j : S, s.time o j.val (Classical.choose (hS j.val j.property))) *
        ∑ g ∈ tyingFamily s o i k, ν s.normalized s.cell g)
    (h_minimal_fail_measurable : ∀ {d J r : ℕ} {cH : Ioo (0 : ℝ) 1} {κ : PairConstants}
      {L : ℝ} (s : FixedScales d J r cH κ L) (S : Finset (Fin s.K)),
      MeasurableSet {z : Fin (2^J) × Ωπ s.cell | MinimalFail s z.1 z.2 S})
    (h_regular_rates : ∀ {cH : Ioo (0 : ℝ) 1} (hB : Balance cH),
      ∃ C : ℝ, 0 < C ∧ ∀ {d n : ℕ} {b : Reward d n} {hn : 1 ≤ n} {f : ℝ → ℝ}
        (hf : Normalized f) (c : Cell f b hn) (G : PairGeometry n)
        (ξ : ℝ), RegularAt hf.1 c G cH ξ →
        (∀ U ∈ Children G, A_D hf.1 c U ≤ C * A_D hf.1 c G.P) ∧
        (∀ U (hU : U ∈ Children G) U' (hU' : U' ∈ Children G) (hne : U ≠ U'),
          A_bal hf.1 c U U' (children_pairwise G hU hU' hne) ≤ ξ * A_D hf.1 c G.P) ∧
        A_bal hf.1 c G.D.toBlock G.E.toBlock G.disjoint ≤ ξ * A_D hf.1 c G.P)
    {cH : Ioo (0 : ℝ) 1} (hB : Balance cH) :
    ∃ C : ℝ, 0 < C ∧ ∀ {d J r : ℕ} {κ : PairConstants} {L : ℝ} (s : FixedScales d J r cH κ L)
      (S : Finset (Fin s.K)) (i k : Fin s.K),
      IsLeast (↑S : Set (Fin s.K)) i → IsGreatest (↑S : Set (Fin s.K)) k → i < k →
      mass s.joint {z | MinimalFail s z.1 z.2 S} ≤
        C * L * s.params.xi * S.card * Real.exp (s.params.eps*L*S.card) *
          ((2 : ℝ)^r) ^ (-((k.val-i.val : ℕ) : ℝ)) := by
  let C : ℝ := 2 * 11 * 512^2 / 32
  refine ⟨C, by dsimp [C]; positivity, ?_⟩
  intro d J r κ L s S i k hi hk hik
  let : Fact (LogConcaveDensity s.f) := ⟨s.normalized.1.1⟩
  let p (o : Fin (2^J)) := mass (Pπ s.cell) {w | MinimalFail s o w S}
  let O := Finset.univ.filter fun o : Fin (2^J) => s.setup.InMiddle k o
  let P := parentBlock s.setup k
  let e := Real.exp (s.params.eps*L*S.card)
  let bound := C * L * s.params.xi * S.card * e * ((s.setup.m i : ℝ) / (s.setup.m k : ℝ))
  have hL : 0 < L := zero_lt_one.trans_le s.one_le_L
  have hξ : 0 < s.params.xi := div_pos κ.cStar_pos hL
  have hbound : 0 ≤ bound := by dsimp [bound, C]; positivity
  have hm : 0 < (s.setup.m k : ℝ) := by unfold ScaleSetup.m; positivity
  obtain ⟨_, _, hregular⟩ := h_regular_rates hB
  -- Minimal failures can occur only at levels where the entire subset is regular.
  have hzero (o : Fin (2^J)) (ho : ¬ RegularSubset s o S) : p o = 0 := by
    have hempty : {w : Ωπ s.cell | MinimalFail s o w S} = ∅ := by
      exact Set.eq_empty_iff_forall_notMem.mpr fun _ hw => ho (regularSubset_of_minimalFail hw)
    change ((Pπ s.cell) {w | MinimalFail s o w S}).toReal = 0
    rw [hempty, measure_empty, ENNReal.toReal_zero]
  -- Within one middle half, all terms have the same largest parent and the same rate.
  have hparent (Q : Block (2^J)) :
      ∑ o ∈ O.filter (fun o => P o = Q), p o ≤
        ((O.filter fun o => P o = Q).card : ℝ) * bound := by
    let M := O.filter fun o => P o = Q
    change ∑ o ∈ M, p o ≤ (M.card : ℝ) * bound
    have hM (o : Fin (2^J)) (ho : o ∈ M) : s.setup.InMiddle k o ∧ P o = Q := by
      obtain ⟨ho, hP⟩ := Finset.mem_filter.mp ho
      exact ⟨(Finset.mem_filter.mp ho).2, hP⟩
    by_cases hreg : ∃ o ∈ M, RegularSubset s o S
    · obtain ⟨o₀, ho₀, hr₀⟩ := hreg
      have hP₀ := (hM o₀ ho₀).2
      change parentBlock s.setup k o₀ = Q at hP₀
      obtain ⟨hm₀, hreg₀⟩ := hr₀ k hk.1
      let «λk» := A_D s.normalized.1 s.cell Q
      have hRatePos : 0 < «λk» := A_D_pos s.normalized.1 s.cell Q
      -- Apply the fixed-level bound and use nesting to bound the sum of transfer times.
      have hlevel (o : Fin (2^J)) (ho : o ∈ M) :
          p o ≤ (2 * e * ((S.card : ℝ) * (L/«λk»))) *
            ∑ g ∈ tyingFamily s o i k, ν s.normalized s.cell g := by
        have hν : 0 ≤ ∑ g ∈ tyingFamily s o i k, ν s.normalized s.cell g :=
          Finset.sum_nonneg fun g _ => (gap_rate s.normalized s.cell g).1
        by_cases hr : RegularSubset s o S
        · have htime :
              (∑ j : S, s.time o j.val (Classical.choose (hr j.val j.property))) ≤
                (S.card : ℝ) * (L/«λk») := by
            calc
              _ ≤ ∑ _j : S, L/«λk» := Finset.sum_le_sum fun j _ => by
                have ht := time_le_largest_parent s (hk.2 j.property) o
                  (Classical.choose (hr j.val j.property))
                change _ ≤ L / A_D s.normalized.1 s.cell (P o) at ht
                rw [(hM o ho).2] at ht
                exact ht
              _ = _ := by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul]
          exact (h_first_hit_bound hr i k hi hk hik).trans
            (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left htime (by positivity)) hν)
        · rw [hzero o hr]
          positivity
      -- Bound the union rate and charge an excursion for at most 11 m_i marked levels.
      have hflux : ∑ g ∈ M.biUnion (fun o => tyingFamily s o i k), ν s.normalized s.cell g ≤
          (512 : ℝ)^2 * (s.params.xi * «λk») := by
        simpa only [«λk», ← hP₀] using tyingFamily_union_rate s hik M hm₀
          (fun o ho => ⟨(hM o ho).1, (hM o ho).2.trans hP₀.symm⟩)
          (hregular s.normalized s.cell _ s.params.xi hreg₀).2.1
      have hcard : M.card = 32 * s.setup.m k := by
        simpa only [M, O, P, hP₀] using middle_parent_card s.setup k o₀
      -- Cancel the common parent rate before taking the middle-half average.
      calc
        _ ≤ (2 * e * ((S.card : ℝ) * (L/«λk»))) *
            ∑ o ∈ M, ∑ g ∈ tyingFamily s o i k, ν s.normalized s.cell g := by
          rw [Finset.mul_sum]
          exact Finset.sum_le_sum hlevel
        _ ≤ (2 * e * ((S.card : ℝ) * (L/«λk»))) *
            ((11 * (s.setup.m i : ℝ)) * ((512 : ℝ)^2 * (s.params.xi * «λk»))) :=
          mul_le_mul_of_nonneg_left
            ((sum_tyingFamily_rates s i k M).trans (mul_le_mul_of_nonneg_left hflux (by positivity)))
            (by dsimp [e]; positivity)
        _ = _ := by
          rw [hcard, Nat.cast_mul, Nat.cast_ofNat]
          dsimp only [bound, C]
          field_simp
    · have hz : ∑ o ∈ M, p o = 0 := Finset.sum_eq_zero fun o ho =>
        hzero o (fun hr => hreg ⟨o, ho, hr⟩)
      rw [hz]
      positivity
  -- Discard zero sections off the middle halves and remove the parent conditioning.
  have hmiddle : ∑ o, p o = ∑ o ∈ O, p o := by
    symm
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun o _ => ?_
    split_ifs with ho
    · rfl
    · exact (hzero o fun hr => ho (Classical.choose (hr k hk.1))).symm
  have hmaps (o : Fin (2^J)) (ho : o ∈ O) : P o ∈ O.image P := Finset.mem_image_of_mem P ho
  have hsum : ∑ o, p o ≤ ((2^J : ℕ) : ℝ) * bound := by
    rw [hmiddle, ← Finset.sum_fiberwise_of_maps_to hmaps p]
    calc
      _ ≤ ∑ Q ∈ O.image P, ((O.filter fun o => P o = Q).card : ℝ) * bound :=
        Finset.sum_le_sum fun Q _ => hparent Q
      _ = (O.card : ℝ) * bound := by
        rw [← Finset.sum_mul, ← Nat.cast_sum, ← Finset.card_eq_sum_card_image]
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (by exact_mod_cast card_finset_fin_le O) hbound
  rw [joint_mass_eq_average s _ (h_minimal_fail_measurable s S)]
  change (∑ o, p o) / ((2^J : ℕ) : ℝ) ≤ _
  have hn : 0 < ((2^J : ℕ) : ℝ) := by positivity
  have haverage : (∑ o, p o) / ((2^J : ℕ) : ℝ) ≤ bound :=
    (div_le_iff₀ hn).mpr (hsum.trans_eq (mul_comm _ _))
  refine haverage.trans_eq ?_
  dsimp only [bound, e]
  rw [scale_m_ratio s.setup hik.le]

/-- Averaging the fixed-level bound gives the span decay in the proof of `lem:minimal`. -/
theorem minimal_set_probability {cH : Ioo (0 : ℝ) 1} (hB : Balance cH) :
    ∃ C : ℝ, 0 < C ∧ ∀ {d J r : ℕ} {κ : PairConstants} {L : ℝ} (s : FixedScales d J r cH κ L)
      (S : Finset (Fin s.K)) (i k : Fin s.K),
      IsLeast (↑S : Set (Fin s.K)) i → IsGreatest (↑S : Set (Fin s.K)) k → i < k →
      mass s.joint {z | MinimalFail s z.1 z.2 S} ≤
        C * L * s.params.xi * S.card * Real.exp (s.params.eps*L*S.card) *
          ((2 : ℝ)^r) ^ (-((k.val-i.val : ℕ) : ℝ)) :=
  minimal_set_probability_of_deps first_hit_bound minimal_fail_measurable regular_rates hB

end

end VarianceBound.Fluctuation
