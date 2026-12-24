module

public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Order.Bounds.Basic
public import Mathlib.Order.Interval.Finset.Fin

import Mathlib.Algebra.Order.BigOperators.Group.Finset

@[expose] public section

open scoped BigOperators Classical

namespace VarianceBound.Fluctuation

/-- In the `subset-count` step of `lem:minimal`, the number of scale subsets
with endpoint span `l ≥ 1` is at most `K * 2^(l-1)`. -/
theorem scale_subset_count (K l : ℕ) (hl : 1 ≤ l) :
    ((Finset.univ : Finset (Finset (Fin K))).filter
      (fun S : Finset (Fin K) => ∃ i k : Fin K, IsLeast (↑S : Set (Fin K)) i ∧
        IsGreatest (↑S : Set (Fin K)) k ∧ k.val - i.val = l)).card
      ≤ K * 2^(l-1) := by
  -- Group the subsets by their least index.
  let A (i : Fin K) : Finset (Finset (Fin K)) := Finset.univ.filter fun S =>
    ∃ k : Fin K, IsLeast (↑S : Set (Fin K)) i ∧
      IsGreatest (↑S : Set (Fin K)) k ∧ k.val - i.val = l
  have hcover : (Finset.univ.filter fun S : Finset (Fin K) =>
      ∃ i k : Fin K, IsLeast (↑S : Set (Fin K)) i ∧
        IsGreatest (↑S : Set (Fin K)) k ∧ k.val - i.val = l) ⊆
      Finset.univ.biUnion A := by
    intro S hS
    obtain ⟨i, hk⟩ := (Finset.mem_filter.mp hS).2
    exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i,
      Finset.mem_filter.mpr ⟨Finset.mem_univ S, hk⟩⟩
  have hcount (i : Fin K) : (A i).card ≤ 2 ^ (l - 1) := by
    by_cases h : (A i).Nonempty
    · -- Once the minimum and positive span are fixed, the maximum is fixed.
      obtain ⟨S, hS⟩ := h
      obtain ⟨k, _, _, hki⟩ := (Finset.mem_filter.mp hS).2
      have hendpoints (T : Finset (Fin K)) (hT : T ∈ A i) :
          IsLeast (↑T : Set (Fin K)) i ∧ IsGreatest (↑T : Set (Fin K)) k := by
        obtain ⟨j, hi, hj, hji⟩ := (Finset.mem_filter.mp hT).2
        have hjk : j = k := Fin.ext (by omega)
        exact ⟨hi, hjk ▸ hj⟩
      -- Reinsert the endpoints to recover the set from its interior.
      have hrecover (T : Finset (Fin K)) (hT : T ∈ A i) :
          insert i (insert k (T ∩ Finset.Ioo i k)) = T := by
        obtain ⟨hi, hk⟩ := hendpoints T hT
        ext x
        simp only [Finset.mem_insert, Finset.mem_inter, Finset.mem_Ioo]
        constructor
        · rintro (rfl | rfl | ⟨hx, _⟩)
          · exact hi.1
          · exact hk.1
          · exact hx
        · intro hx
          by_cases hxi : x = i
          · exact Or.inl hxi
          by_cases hxk : x = k
          · exact Or.inr (Or.inl hxk)
          exact Or.inr (Or.inr ⟨hx, lt_of_le_of_ne (hi.2 hx) (fun hix => hxi hix.symm),
            lt_of_le_of_ne (hk.2 hx) hxk⟩)
      -- Count the interior choices by injecting into the powerset.
      have hinject : (A i).card ≤ (Finset.Ioo i k).powerset.card := by
        refine Finset.card_le_card_of_injOn (fun T => T ∩ Finset.Ioo i k) ?_ ?_
        · intro T _
          exact Finset.mem_powerset.mpr Finset.inter_subset_right
        · intro T hT U hU hTU
          change T ∩ Finset.Ioo i k = U ∩ Finset.Ioo i k at hTU
          rw [← hrecover T hT, ← hrecover U hU, hTU]
      rw [Finset.card_powerset, Fin.card_Ioo, hki] at hinject
      exact hinject
    · rw [Finset.not_nonempty_iff_eq_empty.mp h, Finset.card_empty]
      exact Nat.zero_le _
  -- Sum the uniform bound over the K possible minima.
  calc
    _ ≤ (Finset.univ.biUnion A).card := Finset.card_le_card hcover
    _ ≤ ∑ i : Fin K, (A i).card := Finset.card_biUnion_le
    _ ≤ ∑ _i : Fin K, 2 ^ (l - 1) := Finset.sum_le_sum fun i _ => hcount i
    _ = K * 2 ^ (l - 1) := by
      rw [Finset.sum_const, Nat.nsmul_eq_mul, Finset.card_univ, Fintype.card_fin]

end VarianceBound.Fluctuation
