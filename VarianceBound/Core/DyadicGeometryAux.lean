module

public import VarianceBound.Common.Geometry

@[expose] public section

namespace VarianceBound.Fluctuation.DyadicGeometry

variable {n : ℕ}

/-- Membership in a scored half-open interval, as used in `sec:pair`. -/
theorem mem_levels {P : Block n} {i : Fin n} :
    i ∈ P.levels ↔ P.lo ≤ i.val ∧ i.val < P.hi := by
  simp [Block.levels]

/-- Endpoint bounds give containment of scored intervals in `sec:pair`. -/
theorem levels_subset {U P : Block n} (hl : P.lo ≤ U.lo) (hr : U.hi ≤ P.hi) :
    U.levels ⊆ P.levels := by
  intro i hi
  obtain ⟨hil, hir⟩ := mem_levels.mp hi
  exact mem_levels.mpr ⟨hl.trans hil, hir.trans_le hr⟩

/-- Containment of nonempty scored intervals gives both endpoint bounds in `sec:pair`. -/
theorem bounds_of_levels_subset {U P : Block n} (h : U.levels ⊆ P.levels) :
    P.lo ≤ U.lo ∧ U.hi ≤ P.hi := by
  have hn := U.nonempty
  have hu := U.upper
  let l : Fin n := ⟨U.lo, by omega⟩
  let r : Fin n := ⟨U.hi - 1, by omega⟩
  have hl := mem_levels.mp (h (x := l) (mem_levels.mpr ⟨le_rfl, hn⟩))
  have hr := mem_levels.mp (h (x := r) (mem_levels.mpr (by dsimp [r]; omega)))
  exact ⟨hl.1, by dsimp [r] at hr; omega⟩

/-- Ordered half-open intervals have disjoint scored levels, as for the buffers in `sec:pair`. -/
theorem levels_disjoint {U V : Block n} (h : U.hi ≤ V.lo) :
    Disjoint U.levels V.levels := by
  refine Finset.disjoint_left.mpr ?_
  intro i hi hj
  exact (mem_levels.mp hi).2.not_ge ((mem_levels.mp hj).1.trans' h)

/-- A scored interval has one level per integer from its lower endpoint to just
before its upper endpoint, as used in `sec:pair` and `eq:near`. -/
theorem length_eq (P : Block n) : P.length = P.hi - P.lo := by
  have hmap : P.levels.map Fin.valEmbedding = Finset.Ico P.lo P.hi := by
    ext i
    simp only [Finset.mem_map, Finset.mem_Ico]
    constructor
    · rintro ⟨j, hj, rfl⟩
      exact mem_levels.mp hj
    · intro hi
      exact ⟨⟨i, hi.2.trans_le P.upper⟩, mem_levels.mpr hi, rfl⟩
  rw [Block.length, ← Finset.card_map Fin.valEmbedding, hmap, Nat.card_Ico]

/-- Locate a level between the endpoints of its grid interval in `sec:pair`. -/
theorem grid_bounds (o k : ℕ) (hk : 0 < k) :
    o / k * k ≤ o ∧ o < o / k * k + k := by
  have hdecomp := Nat.mod_add_div o k
  have hrem := Nat.mod_lt o hk
  rw [Nat.mul_comm k (o / k)] at hdecomp
  omega

/-- Membership in the grid interval of a level is equality of grid indices
in `sec:pair` and `sec:many`. -/
theorem div_eq_iff_bounds {i k q : ℕ} (hk : 0 < k) :
    i / k = q ↔ q * k ≤ i ∧ i < q * k + k := by
  constructor
  · intro h
    simpa only [h] using grid_bounds i k hk
  · intro h
    exact Nat.div_eq_of_lt_le h.1 (by simpa only [Nat.add_mul, Nat.one_mul] using h.2)

/-- The outer endpoints of the buffers in `sec:pair` give the five-scale-length
bound used again in `sec:many`. Here `l` is the start of the marked grid cell. -/
theorem buffer_dist_le {l m o v : ℤ} (ho : l ≤ o ∧ o < l + m)
    (hv : l - 4 * m ≤ v ∧ v < l + 5 * m) : |v - o| ≤ 5 * m := by
  rw [abs_le]
  omega

/-- Active buffer levels in `sec:many` lie between one and five scale lengths
from the marked level. -/
theorem active_dist {J r : ℕ} (s : ScaleSetup J r) (j : Scale s) (o v : Fin (2 ^ J))
    (ho : s.InMiddle j o) (hv : v ∈ s.activeBuffers j o ho) :
    (s.m j : ℤ) ≤ |(v.val : ℤ) - o.val| ∧
      |(v.val : ℤ) - o.val| ≤ 5 * s.m j := by
  have hpos : 0 < s.m j := by rw [ScaleSetup.m]; positivity
  obtain ⟨hl, hr⟩ := grid_bounds o.val (s.m j) hpos
  have hl' : ((o.val / s.m j : ℕ) : ℤ) * s.m j ≤ o.val := by exact_mod_cast hl
  have hr' : (o.val : ℤ) < ((o.val / s.m j : ℕ) : ℤ) * s.m j + s.m j := by exact_mod_cast hr
  simp only [ScaleSetup.activeBuffers, Finset.mem_filter, Finset.mem_univ, true_and] at hv
  -- The buffer's side gives the lower bound, and the common outer endpoints give the upper bound.
  rcases hv with ⟨hvl, hvr⟩ | ⟨hvl, hvr⟩
  · rw [add_mul] at hvl hvr
    refine ⟨?_, buffer_dist_le ⟨hl', hr'⟩ (by omega)⟩
    rw [abs_of_nonneg (by omega)]
    omega
  · rw [sub_mul] at hvl hvr
    refine ⟨?_, buffer_dist_le ⟨hl', hr'⟩ (by omega)⟩
    rw [abs_of_nonpos (by omega)]
    omega

end VarianceBound.Fluctuation.DyadicGeometry
