module

public import VarianceBound.GrowthRoughness.Proofs.GeometryDefs
public import VarianceBound.GrowthRoughness.Frozen.Setting.Width
import VarianceBound.GrowthRoughness.Proofs.FarGeometry
import VarianceBound.GrowthRoughness.Proofs.SampleSitesAux
import Mathlib.Algebra.Order.Star.Basic
import Mathlib.Basic.Real.Star

@[expose] public section

namespace VarianceBound.GrowthRoughness

open Finset

private theorem sample_sites_card (D : ℕ+) (L : TorusSize) [NeZero L.val] :
    Fintype.card (Sites D (.torus L)) = L.val ^ D.val := by
  change Fintype.card (Fin D.val → ZMod L.val) = _
  rw [Fintype.card_pi_const, ZMod.card]

private theorem sample_good_card {D : ℕ+} {L : TorusSize} [NeZero L.val]
    (g : Sites D (.torus L) → ℝ) (u : ℝ) (hu : 0 < u) (hg : width g ≤ u)
    (B : Finset (Sites D (.torus L))) (hB : ∀ x, x ∈ B ↔ |g x - meanHeight g| ≤ 2 * u) :
    3 * (L.val : ℝ) ^ D.val / 4 ≤ (B.card : ℝ) := by
  classical
  let N : ℝ := (L.val : ℝ) ^ D.val
  have hN : 0 < N := by
    have : 0 < L.val := by have := L.property; omega
    dsimp [N]
    positivity
  let bad := univ.filter fun x : Sites D (.torus L) => ¬ |g x - meanHeight g| ≤ 2 * u
  -- Each site outside B contributes at least (2u)² to the sum of squares.
  have hbad : (bad.card : ℝ) * (2 * u) ^ 2 ≤ N * u ^ 2 := calc
    (bad.card : ℝ) * (2 * u) ^ 2 = ∑ _x ∈ bad, (2 * u) ^ 2 := by
      rw [sum_const, nsmul_eq_mul]
    _ ≤ ∑ x ∈ bad, (g x - meanHeight g) ^ 2 := by
      apply sum_le_sum
      intro x hx
      have hx' := le_of_lt (lt_of_not_ge (mem_filter.mp hx).2)
      rw [← sq_abs (g x - meanHeight g)]
      exact (sq_le_sq₀ (by positivity) (abs_nonneg _)).2 hx'
    _ ≤ ∑ x, (g x - meanHeight g) ^ 2 :=
      sum_le_sum_of_subset_of_nonneg (subset_univ _) fun x _ _ => sq_nonneg _
    _ = N * widthSq g := by
      change _ = N * ((∑ x, (g x - meanHeight g) ^ 2) / N)
      rw [mul_div_cancel₀ _ hN.ne']
    _ ≤ N * u ^ 2 := by
      rw [← sample_width_sq g]
      exact mul_le_mul_of_nonneg_left
        ((sq_le_sq₀ (Real.sqrt_nonneg _) hu.le).2 hg) hN.le
  have hquarter : (bad.card : ℝ) ≤ N / 4 := by
    have hu₂ : 0 < u ^ 2 := by positivity
    apply (mul_le_mul_iff_left₀ hu₂).mp
    calc
      (bad.card : ℝ) * u ^ 2 = (bad.card : ℝ) * (2 * u) ^ 2 / 4 := by ring
      _ ≤ N * u ^ 2 / 4 := by gcongr
      _ = N / 4 * u ^ 2 := by ring
  have hpartition : B.card + bad.card = L.val ^ D.val := by
    have hfilter : B = univ.filter fun x => |g x - meanHeight g| ≤ 2 * u := by
      ext x
      simp [hB x]
    rw [hfilter]
    exact (card_filter_add_card_filter_not _).trans
      (card_univ.trans (sample_sites_card D L))
  have htotal : (B.card : ℝ) + bad.card = N := by
    dsimp [N]
    exact_mod_cast hpartition
  change 3 * N / 4 ≤ (B.card : ℝ)
  linarith only [htotal, hquarter]

private theorem sample_not_far_card
    (h_cyclicNear_card : ∀ (L : TorusSize) (r : ℕ) (x : ZMod L.val),
      Nat.card {y : ZMod L.val // cyclicNear r x y} ≤ 2 * r + 1)
    {D : ℕ+} {L : TorusSize} [NeZero L.val] (m : ℕ+) (x : Sites D (.torus L)) :
    Nat.card {y : Sites D (.torus L) // ¬ far m x y} ≤ 4 * m.val * L.val ^ (D.val - 1) := by
  classical
  -- The first coordinate determines the cyclic neighborhood; the tail indexes its fibre.
  let r := 2 * m.val - 1
  let first : Fin D.val := ⟨0, D.property⟩
  have hD : (D.val - 1) + 1 = D.val := Nat.sub_add_cancel D.property
  let index : Fin ((D.val - 1) + 1) ≃ Fin D.val := finCongr hD
  have hfirst : index 0 = first := rfl
  let encode (y : {y : Sites D (.torus L) // ¬ far m x y}) :
      {a : ZMod L.val // cyclicNear r (x first) a} × (Fin (D.val - 1) → ZMod L.val) :=
    (⟨y.val first, not_not.mp y.property⟩, fun i => y.val (index i.succ))
  have hencode : Function.Injective encode := by
    intro y z h
    apply Subtype.ext
    funext j
    obtain ⟨i, rfl⟩ := index.surjective j
    refine Fin.cases ?_ (fun i => ?_) i
    · rw [hfirst]
      exact congrArg (fun a => a.1.val) h
    · exact congrArg (fun a => a.2 i) h
  refine (Nat.card_le_card_of_injective encode hencode).trans ?_
  rw [Nat.card_prod, Nat.card_eq_fintype_card (α := Fin (D.val - 1) → ZMod L.val),
    Fintype.card_pi_const, ZMod.card]
  apply Nat.mul_le_mul_right (L.val ^ (D.val - 1))
  have hr : r + 1 = 2 * m.val :=
    Nat.sub_add_cancel (Nat.mul_pos (by decide : 0 < 2) m.property)
  calc
    _ ≤ 2 * r + 1 := h_cyclicNear_card L r (x first)
    _ ≤ 2 * r + 2 := Nat.add_le_add_left (by decide) _
    _ = 2 * (r + 1) := by ring
    _ = 4 * m.val := by rw [hr]; ring

private theorem sample_far_symm {D : ℕ+} {L : TorusSize} (m : ℕ+)
    {x y : Sites D (.torus L)} (hxy : far m x y) : far m y x := by
  intro hyx
  obtain ⟨a, ha, heq⟩ := hyx
  refine hxy ⟨-a, by rwa [Int.natAbs_neg], ?_⟩
  rw [heq, Int.cast_neg, add_assoc, add_neg_cancel, add_zero]

private theorem sample_next_card
    (h_cyclicNear_card : ∀ (L : TorusSize) (r : ℕ) (x : ZMod L.val),
      Nat.card {y : ZMod L.val // cyclicNear r x y} ≤ 2 * r + 1)
    {D : ℕ+} {L : TorusSize} [NeZero L.val] (k : ℕ) (m : ℕ+)
    (hL : 16 * k * m.val ≤ L.val) (B : Finset (Sites D (.torus L)))
    (hB : 3 * (L.val : ℝ) ^ D.val / 4 ≤ (B.card : ℝ))
    {n : ℕ} (hn : n ≤ k) (x : Fin n → Sites D (.torus L)) :
    (L.val : ℝ) ^ D.val / 2 ≤
      (Nat.card {y : Sites D (.torus L) // y ∈ B ∧ ∀ i, far m (x i) y} : ℝ) := by
  classical
  let near (i : Fin n) := univ.filter fun y : Sites D (.torus L) => ¬ far m (x i) y
  let excluded := univ.biUnion near
  -- Take the union of the excluded fibres and charge each previous site once.
  have hnear (i : Fin n) : (near i).card ≤ 4 * m.val * L.val ^ (D.val - 1) := by
    dsimp [near]
    rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
    exact sample_not_far_card h_cyclicNear_card m (x i)
  have hexcluded : excluded.card ≤ n * (4 * m.val * L.val ^ (D.val - 1)) := by
    simpa only [card_univ, Fintype.card_fin] using
      (card_biUnion_le_card_mul univ near _ fun i _ => hnear i)
  have hbudget : 4 * excluded.card ≤ L.val ^ D.val := calc
    4 * excluded.card ≤ 4 * (n * (4 * m.val * L.val ^ (D.val - 1))) :=
      Nat.mul_le_mul_left _ hexcluded
    _ = (16 * n * m.val) * L.val ^ (D.val - 1) := by ring
    _ ≤ L.val * L.val ^ (D.val - 1) :=
      Nat.mul_le_mul_right _ ((Nat.mul_le_mul_right m.val (Nat.mul_le_mul_left 16 hn)).trans hL)
    _ = L.val ^ D.val := by
      have hD : (D.val - 1) + 1 = D.val := Nat.sub_add_cancel D.property
      rw [← pow_succ', hD]
  have hquarter : 4 * (excluded.card : ℝ) ≤ (L.val : ℝ) ^ D.val := by
    exact_mod_cast hbudget
  have hcount : Nat.card {y : Sites D (.torus L) // y ∈ B ∧ ∀ i, far m (x i) y} =
      (B \ excluded).card := by
    rw [Nat.card_eq_fintype_card, Fintype.card_of_subtype (B \ excluded)]
    intro y
    simp [excluded, near]
  have hbalance : (B \ excluded).card + (B ∩ excluded).card = B.card :=
    card_sdiff_add_card_inter _ _
  have hinter : (B ∩ excluded).card ≤ excluded.card := card_le_card inter_subset_right
  have hbalanceR : ((B \ excluded).card : ℝ) + (B ∩ excluded).card = B.card := by
    exact_mod_cast hbalance
  have hinterR : ((B ∩ excluded).card : ℝ) ≤ excluded.card := by exact_mod_cast hinter
  rw [hcount]
  linarith only [hB, hquarter, hbalanceR, hinterR]

private theorem sample_prefix_card {α : Type} [Finite α] (B : Finset α) (sep : α → α → Prop)
    (hsymm : ∀ ⦃x y⦄, sep x y → sep y x) (k : ℕ) (b : ℝ) (hb : 0 ≤ b)
    (hnext : ∀ (n : ℕ), n < k → ∀ x : Fin n → α,
      b ≤ (Nat.card {y : α // y ∈ B ∧ ∀ i, sep (x i) y} : ℝ)) :
    b ^ k ≤ (Nat.card {x : Fin k → α // (∀ i, x i ∈ B) ∧
      Pairwise (fun i j => sep (x i) (x j))} : ℝ) := by
  classical
  let Prefix (n : ℕ) := {x : Fin n → α // (∀ i, x i ∈ B) ∧
    Pairwise (fun i j => sep (x i) (x j))}
  change b ^ k ≤ (Nat.card (Prefix k) : ℝ)
  have hprefix : ∀ n ≤ k, b ^ n ≤ (Nat.card (Prefix n) : ℝ) := by
    intro n hn
    induction n with
    | zero =>
      let empty : Prefix 0 := ⟨Fin.elim0, fun i => Fin.elim0 i, fun {i} => Fin.elim0 i⟩
      let _ : Nonempty (Prefix 0) := ⟨empty⟩
      have hcard : 1 ≤ Nat.card (Prefix 0) := Nat.card_pos
      simpa only [pow_zero, Nat.cast_one] using (Nat.cast_le (α := ℝ)).2 hcard
    | succ n ih =>
      let Next (p : Prefix n) := {y : α // y ∈ B ∧ ∀ i, sep (p.val i) y}
      let _ : Fintype (Prefix n) := Fintype.ofFinite _
      let _ (p : Prefix n) : Fintype (Next p) := Fintype.ofFinite _
      -- Appending an admissible site to its prefix yields a distinct successful tuple.
      let append (s : Σ p : Prefix n, Next p) : Prefix (n + 1) := by
        obtain ⟨p, y⟩ := s
        refine ⟨Fin.snoc p.val y.val, ?_, ?_⟩
        · exact Fin.lastCases (by simpa only [Fin.snoc_last] using y.property.1)
            (fun i => by simpa only [Fin.snoc_castSucc] using p.property.1 i)
        · intro i j
          refine Fin.lastCases ?_ (fun a => ?_) i
          · refine Fin.lastCases (fun h => (h rfl).elim) (fun c _ => ?_) j
            simpa only [Fin.snoc_last, Fin.snoc_castSucc] using hsymm (y.property.2 c)
          · refine Fin.lastCases (fun _ => ?_) (fun c hac => ?_) j
            · simpa only [Fin.snoc_last, Fin.snoc_castSucc] using y.property.2 a
            · simpa only [Fin.snoc_castSucc] using
                p.property.2 (fun h => hac (congrArg Fin.castSucc h))
      have hinj : Function.Injective append := by
        rintro ⟨p, y⟩ ⟨q, z⟩ h
        have htuple := congrArg (fun t : Prefix (n + 1) => t.val) h
        change @Fin.snoc n (fun _ => α) p.val y.val = Fin.snoc (α := fun _ => α) q.val z.val
          at htuple
        obtain ⟨hp, hy⟩ := Fin.snoc_inj.mp htuple
        have hp : p = q := Subtype.ext hp
        subst q
        have hy : y = z := Subtype.ext hy
        subst z
        rfl
      have happend := Nat.card_le_card_of_injective append hinj
      -- Sum the uniform lower bound on choices over all successful prefixes.
      calc
        b ^ (n + 1) = b ^ n * b := pow_succ _ _
        _ ≤ (Nat.card (Prefix n) : ℝ) * b :=
          mul_le_mul_of_nonneg_right (ih (by omega)) hb
        _ = ∑ _p : Prefix n, b := by
          rw [sum_const, card_univ, nsmul_eq_mul, Nat.card_eq_fintype_card]
        _ ≤ ∑ p : Prefix n, (Nat.card (Next p) : ℝ) :=
          sum_le_sum fun p _ => hnext n (by omega) p.val
        _ = (Nat.card (Σ p : Prefix n, Next p) : ℝ) := by
          simp only [Nat.card_eq_fintype_card, Fintype.card_sigma, Nat.cast_sum]
        _ ≤ (Nat.card (Prefix (n + 1)) : ℝ) := by exact_mod_cast happend
  exact hprefix k le_rfl

/-- The normalized count of far tuples with close heights satisfies the lower bound in `lem:sample`.
The cyclic-neighborhood count `cyclicNear_card` in `far` is supplied separately. -/
theorem sample_far_close_of_deps
    (h_cyclicNear_card : ∀ (L : TorusSize) (r : ℕ) (x : ZMod L.val),
      Nat.card {y : ZMod L.val // cyclicNear r x y} ≤ 2 * r + 1)
    {D : ℕ+} {L : TorusSize}
    (k : ℕ) (hk : 2 ≤ k) (m : ℕ+) (hL : 16 * k * m.val ≤ L.val)
    (g : Sites D (.torus L) → ℝ) (u : ℝ) (hu : 0 < u) (hg : width g ≤ u) :
    (2 : ℝ)⁻¹ ^ k ≤
      (Nat.card {x : Fin k → Sites D (.torus L) //
        Pairwise (fun i j => far m (x i) (x j)) ∧
          ∀ i : Fin k, i.val ≠ 0 →
            abs (g (x i) - g (x ⟨0, by omega⟩)) ≤ 4 * u} : ℝ) /
        (L.val : ℝ) ^ (D.val * k) := by
  classical
  have hLpos : 0 < L.val := by have := L.property; omega
  let _ : NeZero L.val := ⟨hLpos.ne'⟩
  let B := univ.filter fun x : Sites D (.torus L) => |g x - meanHeight g| ≤ 2 * u
  have hB (x : Sites D (.torus L)) : x ∈ B ↔ |g x - meanHeight g| ≤ 2 * u := by
    simp [B]
  -- Finite Chebyshev leaves at least three quarters of the sites in B.
  have hgood := sample_good_card g u hu hg B hB
  -- The excluded fibres cost at most one quarter, so each prefix retains half the torus.
  have hprefix := sample_prefix_card B (far m) (fun ⦃_ _⦄ h => sample_far_symm m h) k
    ((L.val : ℝ) ^ D.val / 2) (by positivity)
    (fun n hn x => sample_next_card h_cyclicNear_card k m hL B hgood hn.le x)
  -- Two sites in B differ by at most 4u by the triangle inequality at the common mean.
  have hclose (x y : Sites D (.torus L)) (hx : x ∈ B) (hy : y ∈ B) :
      |g x - g y| ≤ 4 * u := calc
    |g x - g y| ≤ |g x - meanHeight g| + |g y - meanHeight g| := by
      rw [abs_sub_comm (g y) (meanHeight g)]
      exact abs_sub_le _ _ _
    _ ≤ 4 * u := by linarith only [(hB x).1 hx, (hB y).1 hy]
  let close (x : {x : Fin k → Sites D (.torus L) // (∀ i, x i ∈ B) ∧
      Pairwise (fun i j => far m (x i) (x j))}) :
      {x : Fin k → Sites D (.torus L) //
        Pairwise (fun i j => far m (x i) (x j)) ∧
          ∀ i : Fin k, i.val ≠ 0 → |g (x i) - g (x ⟨0, by omega⟩)| ≤ 4 * u} :=
    ⟨x.val, x.property.2, fun i _ => hclose _ _ (x.property.1 i) (x.property.1 ⟨0, by omega⟩)⟩
  have hclose_inj : Function.Injective close := by
    intro x y h
    apply Subtype.ext
    exact congrArg (fun t => t.val) h
  have hsuccess := Nat.card_le_card_of_injective close hclose_inj
  apply (le_div_iff₀ (by positivity)).2
  rw [pow_mul, ← mul_pow, inv_mul_eq_div]
  exact hprefix.trans (by exact_mod_cast hsuccess)

/-- The normalized count of far tuples with close heights satisfies the lower bound in `lem:sample`. -/
theorem sample_far_close {D : ℕ+} {L : TorusSize}
    (k : ℕ) (hk : 2 ≤ k) (m : ℕ+) (hL : 16 * k * m.val ≤ L.val)
    (g : Sites D (.torus L) → ℝ) (u : ℝ) (hu : 0 < u) (hg : width g ≤ u) :
    (2 : ℝ)⁻¹ ^ k ≤
      (Nat.card {x : Fin k → Sites D (.torus L) //
        Pairwise (fun i j => far m (x i) (x j)) ∧
          ∀ i : Fin k, i.val ≠ 0 →
            abs (g (x i) - g (x ⟨0, by omega⟩)) ≤ 4 * u} : ℝ) /
        (L.val : ℝ) ^ (D.val * k) := by
  exact sample_far_close_of_deps cyclicNear_card k hk m hL g u hu hg

end VarianceBound.GrowthRoughness
