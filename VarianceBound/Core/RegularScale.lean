module

public import VarianceBound.Core.DyadicGeometry
public import VarianceBound.Common.PlanDefs
public import VarianceBound.Core.NearTie
import VarianceBound.Comparison.Overlap
import VarianceBound.Core.DyadicGeometryAux
import VarianceBound.Core.Flux

@[expose] public section

open Set
open scoped BigOperators ENNReal

namespace VarianceBound.Fluctuation

noncomputable section

section

variable {d n : ℕ} {b : Reward d n} {hn : 1 ≤ n} {f : ℝ → ℝ}
  {cH : Ioo (0 : ℝ) 1} {ξ : ℝ}

/-- Regularity in `eq:regular` bounds the child rates, the balanced rates of
distinct children, and the balanced rate of the active pair.

The child-rate comparison `hChildRate` is also proved by the private lemma
`blockA_le_of_B` in `VarianceBound/Comparison/Balance.lean:73–96`. -/
theorem regular_rates (hB : Balance cH) :
    ∃ C : ℝ, 0 < C ∧ ∀ {d n : ℕ} {b : Reward d n} {hn : 1 ≤ n} {f : ℝ → ℝ}
      (hf : Normalized f) (c : Cell f b hn) (G : PairGeometry n)
      (ξ : ℝ), RegularAt hf.1 c G cH ξ →
      (∀ U ∈ Children G, A_D hf.1 c U ≤ C * A_D hf.1 c G.P) ∧
      (∀ U (hU : U ∈ Children G) U' (hU' : U' ∈ Children G) (hne : U ≠ U'),
        A_bal hf.1 c U U' (children_pairwise G hU hU' hne) ≤ ξ * A_D hf.1 c G.P) ∧
      A_bal hf.1 c G.D.toBlock G.E.toBlock G.disjoint ≤ ξ * A_D hf.1 c G.P := by
  -- Choose the constant of eq:equiv before introducing the lattice and law.
  have ha := hellingerLowerConst_pos
  have hScale : 0 < 8 / hellingerLowerConst := div_pos (by norm_num) ha
  refine ⟨(8 / hellingerLowerConst)^2, pow_pos hScale _, ?_⟩
  intro d n b hn f hf c G ξ hreg
  let p := cellPDF hf.1 c
  have hl := cell_pdf_lc hf.1 c
  have hChild (U : Block n) (hU : U ∈ Children G) :
      U.levels ⊆ G.P.levels ∧
        B_D hf.1 c U ≤ ENNReal.ofReal (1 + cH.val * ξ^2) * B_D hf.1 c G.P := by
    rw [children_eq_childrenAt G] at hU
    exact ⟨(Finset.mem_filter.mp hU).2.2.2, hreg.2.2 U hU⟩
  -- Apply eq:equiv to both one-block records of the same cell law.
  have hEquiv (U : Block n) :
      ENNReal.ofReal (hellingerLowerConst * Real.sqrt (A_D hf.1 c U)) ≤ B_D hf.1 c U ∧
        B_D hf.1 c U ≤ ENNReal.ofReal (4 * Real.sqrt (A_D hf.1 c U)) :=
    hellinger_rate_explicit (recordPDF p c.val (oneBlock U))
      (record_pdf p hl c.val (oneBlock U)).2.1 (blockDir c.val U)
  have hGrowth : 1 + cH.val * ξ^2 ≤ 2 := by
    have hξ : ξ^2 ≤ 1 := pow_le_one₀ hreg.1.le hreg.2.1
    linarith [mul_le_of_le_one_right cH.property.1.le hξ, cH.property.2]
  have hChildRate (U : Block n) (hU : U ∈ Children G) :
      A_D hf.1 c U ≤ (8 / hellingerLowerConst)^2 * A_D hf.1 c G.P := by
    have hP : 0 ≤ A_D hf.1 c G.P := (A_D_pos hf.1 c G.P).le
    have hUpos : 0 ≤ A_D hf.1 c U := (A_D_pos hf.1 c U).le
    have hBound : ENNReal.ofReal (hellingerLowerConst * Real.sqrt (A_D hf.1 c U)) ≤
        ENNReal.ofReal (8 * Real.sqrt (A_D hf.1 c G.P)) := by
      calc
        _ ≤ B_D hf.1 c U := (hEquiv U).1
        _ ≤ ENNReal.ofReal (1 + cH.val * ξ^2) * B_D hf.1 c G.P := (hChild U hU).2
        _ ≤ ENNReal.ofReal 2 * ENNReal.ofReal (4 * Real.sqrt (A_D hf.1 c G.P)) :=
          mul_le_mul' (ENNReal.ofReal_le_ofReal hGrowth) (hEquiv G.P).2
        _ = _ := by rw [← ENNReal.ofReal_mul (by norm_num), ← mul_assoc]; norm_num
    have hRoot : Real.sqrt (A_D hf.1 c U) ≤
        (8 / hellingerLowerConst) * Real.sqrt (A_D hf.1 c G.P) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ ha, mul_comm (Real.sqrt (A_D hf.1 c U))]
      exact (ENNReal.ofReal_le_ofReal_iff
        (mul_nonneg (by norm_num) (Real.sqrt_nonneg _))).mp hBound
    have hSquare := (sq_le_sq₀ (Real.sqrt_nonneg (A_D hf.1 c U))
      (mul_nonneg hScale.le (Real.sqrt_nonneg (A_D hf.1 c G.P)))).2 hRoot
    rwa [mul_pow, Real.sq_sqrt hUpos, Real.sq_sqrt hP] at hSquare
  -- Apply lem:balance to each ordered pair of distinct children of this parent.
  have hPair (U : Block n) (hU : U ∈ Children G) (U' : Block n)
      (hU' : U' ∈ Children G) (hne : U ≠ U') :
      A_bal hf.1 c U U' (children_pairwise G hU hU' hne) ≤ ξ * A_D hf.1 c G.P := by
    have hAt : BalanceAt p c.val U U' G.P :=
      ⟨children_pairwise G hU hU' hne, (hChild U hU).1, (hChild U' hU').1⟩
    exact hB p hl c.val U U' G.P hAt ξ hreg.1 hreg.2.1 (hChild U hU).2 (hChild U' hU').2
  -- Select a child in each active block. Disjointness separates the two children.
  obtain ⟨⟨U, hU, hDU⟩, ⟨U', hU', hEU⟩⟩ := children_in_active_blocks G
  have hne : U ≠ U' := by
    intro hEq
    let i : Fin n := ⟨U.lo, U.nonempty.trans_le U.upper⟩
    have hi : i ∈ U.levels := DyadicGeometry.mem_levels.mpr ⟨le_rfl, U.nonempty⟩
    exact Finset.disjoint_left.mp G.disjoint (hDU hi) (hEU (hEq ▸ hi))
  have hDis := children_pairwise G hU hU' hne
  let ref := twoBlocks_refinement c.val hDis G.disjoint hDU hEU
  -- The two unit shifts project separately, preserving the signs of the balanced shift.
  have hLeft := ref.push_sumVec (j := 0) (a := 0) hDU
  have hRight := ref.push_sumVec (j := 1) (a := 1) hEU
  have hVec : ref.pushVec (balVec c.val U U' hDis) =
      balVec c.val G.D.toBlock G.E.toBlock G.disjoint := by
    simp only [balVec, RecordRefinement.pushVec, recordProj, map_sub] at hLeft hRight ⊢
    rw [hLeft, hRight]
  let v := balDir c.val U U' hDis
  have hProjected : ref.pushVec v.vec = balVec c.val G.D.toBlock G.E.toBlock G.disjoint :=
    (congrArg ref.pushVec (directionFor_vec _ _)).trans hVec
  have hv : ref.pushVec v.vec ≠ 0 := by
    rw [hProjected]
    exact balVec_ne_zero c.val G.D.toBlock G.E.toBlock G.disjoint
  have hDir : ref.push v hv = balDir c.val G.D.toBlock G.E.toBlock G.disjoint := by
    let x : {x : PairRecord c.val G.D.toBlock G.E.toBlock G.disjoint // x ≠ 0} :=
      ⟨ref.pushVec v.vec, hv⟩
    let y : {x : PairRecord c.val G.D.toBlock G.E.toBlock G.disjoint // x ≠ 0} :=
      ⟨balVec c.val G.D.toBlock G.E.toBlock G.disjoint,
        balVec_ne_zero c.val G.D.toBlock G.E.toBlock G.disjoint⟩
    have hxy : x = y := Subtype.ext hProjected
    exact congrArg (fun z => directionFor z.val z.property) hxy
  -- Contract the balanced rate by eq:monotone on the projection of the same cell law.
  have hContract := ((record_contract p hl ref).2.2.2 v hv).1
  rw [hDir] at hContract
  exact ⟨hChildRate, hPair, hContract.trans (hPair U hU U' hU' hne)⟩

open scoped Classical in
/-- The exceptional near-tie rates satisfy the bound in `eq:near`. -/
theorem exceptional_flux (hB : Balance cH) (hf : Normalized f)
    (c : Cell f b hn) (G : PairGeometry n) (hreg : RegularAt hf.1 c G cH ξ) :
    ∑ g ∈ Finset.univ.filter (Exceptional G), ν hf c g ≤ 512^2 * ξ * A_D hf.1 c G.P := by
  -- Use the balanced-rate bound for children of the common regular parent.
  obtain ⟨_, _, hRates⟩ := regular_rates hB
  have hChildPair := (hRates hf c G ξ hreg).2.1
  let pairs := ((Children G).product (Children G)).filter (fun p => p.1 ≠ p.2)
  let covered (p : Block n × Block n) : Finset (Exc c.val) :=
    Finset.univ.filter (fun g => p.1.levels ⊆ I g ∧ Disjoint (I g) p.2.levels)
  have hPair (p : Block n × Block n) (hp : p ∈ pairs) :
      ∑ g ∈ covered p, ν hf c g ≤ ξ * A_D hf.1 c G.P := by
    obtain ⟨hp, hne⟩ := Finset.mem_filter.mp hp
    obtain ⟨hU, hU'⟩ := Finset.mem_product.mp hp
    have hDis := children_pairwise G hU hU' hne
    have hBal := hChildPair p.1 hU p.2 hU' hne
    -- Use the balanced flux estimate for this ordered pair.
    exact (balanced_gap_flux hf c p.1 p.2 hDis).trans hBal
  -- Every exceptional excursion is counted by at least one ordered pair.
  let rate (g : Exc c.val) (p : Block n × Block n) : ℝ :=
    if g ∈ covered p then ν hf c g else 0
  have hν (g : Exc c.val) : 0 ≤ ν hf c g := (gap_rate hf c g).1
  have hRate (g : Exc c.val) (p : Block n × Block n) : 0 ≤ rate g p := by
    exact ite_nonneg (hν g) le_rfl
  have hCover (g : Exc c.val) (hg : g ∈ Finset.univ.filter (Exceptional G)) :
      ν hf c g ≤ ∑ p ∈ pairs, rate g p := by
    obtain ⟨U, hU, U', hU', hne, hIn, hOut⟩ :=
      exceptional_blocks G g (Finset.mem_filter.mp hg).2
    have hp : (U, U') ∈ pairs :=
      Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hU, hU'⟩, hne⟩
    have hg' : g ∈ covered (U, U') := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hIn, hOut⟩
    simpa [rate, hg'] using Finset.single_le_sum (fun p _ => hRate g p) hp
  -- Exchange the finite sums and count the pairs in the product of the child grid.
  have hCount : (pairs.card : ℝ) ≤ 512^2 := by
    have h := Finset.card_le_card
      (Finset.filter_subset (fun p : Block n × Block n => p.1 ≠ p.2)
        ((Children G).product (Children G)))
    change pairs.card ≤ _ at h
    have hGrid := Finset.card_product (Children G) (Children G)
    change ((Children G).product (Children G)).card = _ at hGrid
    rw [hGrid, (pair_geometry_properties G).2.2.2.1, ← pow_two] at h
    exact_mod_cast h
  have hNonneg : 0 ≤ ξ * A_D hf.1 c G.P :=
    mul_nonneg hreg.1.le (A_D_pos hf.1 c G.P).le
  calc
    ∑ g ∈ Finset.univ.filter (Exceptional G), ν hf c g
        ≤ ∑ g ∈ Finset.univ.filter (Exceptional G), ∑ p ∈ pairs, rate g p :=
          Finset.sum_le_sum hCover
    _ = ∑ p ∈ pairs, ∑ g ∈ Finset.univ.filter (Exceptional G), rate g p :=
          Finset.sum_comm
    _ ≤ ∑ p ∈ pairs, ∑ g : Exc c.val, rate g p :=
          Finset.sum_le_sum fun p _ =>
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
              (fun g _ _ => hRate g p)
    _ = ∑ p ∈ pairs, ∑ g ∈ covered p, ν hf c g := by
          apply Finset.sum_congr rfl
          intro p _
          simp only [rate, ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
    _ ≤ ∑ _p ∈ pairs, ξ * A_D hf.1 c G.P := Finset.sum_le_sum hPair
    _ = (pairs.card : ℝ) * (ξ * A_D hf.1 c G.P) := by
          rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ 512^2 * ξ * A_D hf.1 c G.P := by
          rw [mul_assoc]
          exact mul_le_mul_of_nonneg_right hCount hNonneg

end

end

end VarianceBound.Fluctuation
