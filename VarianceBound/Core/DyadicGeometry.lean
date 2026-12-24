module

public import VarianceBound.Core.DyadicGeometryAux
public import VarianceBound.Common.PlanDefsAux

@[expose] public section

namespace VarianceBound.Fluctuation

open DyadicGeometry

section Pair

variable {n d : ℕ} {b : Reward d n} {hn : 1 ≤ n} {π : Rep b hn}

private theorem parent_end (a : PairInput n) : a.P.hi = a.P.lo + 64 * a.m := by
  have hlen : a.P.hi - a.P.lo = 64 * a.m := a.parent_length
  have := a.P.nonempty
  omega

private theorem pair_grid_bounds (a : PairInput n) :
    let base : ℤ := (a.o.val / a.m : ℕ)
    base * a.m ≤ a.o.val ∧ (a.o.val : ℤ) < base * a.m + a.m ∧
    (a.P.lo : ℤ) ≤ (base - 4) * a.m ∧ (base + 5) * a.m ≤ a.P.hi := by
  dsimp only
  have hm : 8 ≤ a.m := a.a_min
  obtain ⟨hl, hr⟩ := grid_bounds a.o.val a.m (by omega)
  have hl' : ((a.o.val / a.m : ℕ) : ℤ) * a.m ≤ a.o.val := by exact_mod_cast hl
  have hr' : (a.o.val : ℤ) < ((a.o.val / a.m : ℕ) : ℤ) * a.m + a.m := by exact_mod_cast hr
  have hleft : (a.P.lo : ℤ) + 16 * a.m ≤ a.o.val := by exact_mod_cast a.middle_left
  have hright : (a.o.val : ℤ) < a.P.lo + 48 * a.m := by exact_mod_cast a.middle_right
  have hhi : (a.P.hi : ℤ) = a.P.lo + 64 * a.m := by exact_mod_cast parent_end a
  refine ⟨hl', hr', ?_, ?_⟩
  · rw [sub_mul]
    omega
  · rw [add_mul]
    omega

private def bufferedAt (m : ℕ) (l : ℤ) (hm : 8 ≤ m)
    (hl : (m : ℤ) ≤ l) (hr : l + 2 * m ≤ n) : BufferedBlock n := by
  have hcast : (l.toNat : ℤ) = l := Int.toNat_of_nonneg (by omega)
  have hr' : l.toNat + 2 * m ≤ n := by omega
  have hblock : l.toNat < l.toNat + m := by omega
  let D : Block n := ⟨l.toNat, l.toNat + m, hblock, by omega⟩
  exact ⟨D, by rw [length_eq]; dsimp [D]; omega, by dsimp [D]; omega,
    by dsimp [D]; omega⟩

private theorem buffer_bounds (D : BufferedBlock n) {m : ℕ} {l : ℤ}
    (hl : (D.lo : ℤ) = l) (hm : D.hi - D.lo = m) :
    (D.buffer.lo : ℤ) = l - m ∧ (D.buffer.hi : ℤ) = l + 2 * m := by
  have hpad := D.leftPadding
  have hne := D.nonempty
  rw [hm] at hpad
  change ((D.lo - (D.hi - D.lo) : ℕ) : ℤ) = l - m ∧
    ((D.hi + (D.hi - D.lo) : ℕ) : ℤ) = l + 2 * m
  omega

private theorem levels_subset_buffer (D : BufferedBlock n) :
    D.toBlock.levels ⊆ D.buffer.levels := by
  apply levels_subset
  · exact Nat.sub_le _ _
  · exact Nat.le_add_right _ _

/-- Restrict the disjoint padded buffers of `sec:pair` and `eq:ratio` to the active blocks. -/
theorem local_disjoint {D E : LocalBlock π}
    (h : Disjoint D.buffer.levels E.buffer.levels) :
    Disjoint D.toBlock.levels E.toBlock.levels :=
  h.mono (levels_subset_buffer D.toBufferedBlock) (levels_subset_buffer E.toBufferedBlock)

private theorem exists_pair (a : PairInput n) : ∃ G : PairGeometry n, G.input = a := by
  let base : ℤ := (a.o.val / a.m : ℕ)
  let lD : ℤ := (base + 3) * a.m
  let lE : ℤ := (base - 3) * a.m
  -- Locate both signed offsets, including their padding, before coercing endpoints.
  obtain ⟨_, _, hleft, hright⟩ := pair_grid_bounds a
  change (a.P.lo : ℤ) ≤ (base - 4) * a.m at hleft
  change (base + 5) * a.m ≤ (a.P.hi : ℤ) at hright
  have hm : 8 ≤ a.m := a.a_min
  have hu := a.P.upper
  rw [sub_mul] at hleft
  rw [add_mul] at hright
  have hlD : (a.m : ℤ) ≤ lD := by dsimp [lD]; rw [add_mul]; omega
  have hlE : (a.m : ℤ) ≤ lE := by dsimp [lE]; rw [sub_mul]; omega
  have hrD : lD + 2 * a.m ≤ (n : ℤ) := by dsimp [lD]; rw [add_mul]; omega
  have hrE : lE + 2 * a.m ≤ (n : ℤ) := by dsimp [lE]; rw [sub_mul]; omega
  let D := bufferedAt a.m lD hm hlD hrD
  let E := bufferedAt a.m lE hm hlE hrE
  have hDl : (D.lo : ℤ) = lD := by
    change (lD.toNat : ℤ) = lD
    exact Int.toNat_of_nonneg (by omega)
  have hEl : (E.lo : ℤ) = lE := by
    change (lE.toNat : ℤ) = lE
    exact Int.toNat_of_nonneg (by omega)
  have hDm : D.hi - D.lo = a.m := Nat.add_sub_cancel_left _ _
  have hEm : E.hi - E.lo = a.m := Nat.add_sub_cancel_left _ _
  -- The left buffer ends before the right buffer begins.
  have hdisj : Disjoint D.buffer.levels E.buffer.levels := by
    obtain ⟨hDl', _⟩ := buffer_bounds D hDl hDm
    obtain ⟨_, hEr'⟩ := buffer_bounds E hEl hEm
    dsimp [lD] at hDl'
    dsimp [lE] at hEr'
    rw [add_mul] at hDl'
    rw [sub_mul] at hEr'
    exact (levels_disjoint (U := E.buffer) (V := D.buffer) (by omega)).symm
  exact ⟨⟨a, D, E, hDl, hEl, hDm, hEm,
    hdisj.mono (levels_subset_buffer D) (levels_subset_buffer E)⟩, rfl⟩

private theorem pair_buffer_bounds (G : PairGeometry n) :
    let base : ℤ := (G.o.val / G.m : ℕ)
    (G.D.buffer.lo : ℤ) = (base + 2) * G.m ∧
    (G.D.buffer.hi : ℤ) = (base + 5) * G.m ∧
    (G.E.buffer.lo : ℤ) = (base - 4) * G.m ∧
    (G.E.buffer.hi : ℤ) = (base - 1) * G.m := by
  dsimp only
  obtain ⟨hDl, hDr⟩ := buffer_bounds G.D (m := G.m)
    (l := ((G.o.val / G.m : ℕ) + 3 : ℤ) * G.m) G.D_lo G.D_length
  obtain ⟨hEl, hEr⟩ := buffer_bounds G.E (m := G.m)
    (l := ((G.o.val / G.m : ℕ) - 3 : ℤ) * G.m) G.E_lo G.E_length
  rw [add_mul] at hDl hDr
  rw [sub_mul] at hEl hEr
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [add_mul]; omega
  · rw [add_mul]; omega
  · rw [sub_mul]; omega
  · rw [sub_mul]; omega

private theorem pair_buffer_properties (G : PairGeometry n) :
    Disjoint G.D.buffer.levels G.E.buffer.levels ∧
    G.D.buffer.levels ⊆ G.P.levels ∧ G.E.buffer.levels ⊆ G.P.levels ∧
    ∀ j ∈ G.D.buffer.levels ∪ G.E.buffer.levels,
      |(j.val : ℤ) - G.o.val| ≤ 5*G.m := by
  -- The two buffer intervals lie on opposite sides of the marked grid cell.
  obtain ⟨hDl, hDr, hEl, hEr⟩ := pair_buffer_bounds G
  obtain ⟨hol, hor, hPl, hPr⟩ := pair_grid_bounds G.input
  let base : ℤ := (G.o.val / G.m : ℕ)
  change (G.D.buffer.lo : ℤ) = (base + 2) * G.m at hDl
  change (G.D.buffer.hi : ℤ) = (base + 5) * G.m at hDr
  change (G.E.buffer.lo : ℤ) = (base - 4) * G.m at hEl
  change (G.E.buffer.hi : ℤ) = (base - 1) * G.m at hEr
  change base * G.m ≤ (G.o.val : ℤ) at hol
  change (G.o.val : ℤ) < base * G.m + G.m at hor
  change (G.P.lo : ℤ) ≤ (base - 4) * G.m at hPl
  change (base + 5) * G.m ≤ (G.P.hi : ℤ) at hPr
  rw [add_mul] at hDl hDr hPr
  rw [sub_mul] at hEl hEr hPl
  have hm : 8 ≤ G.m := G.input.a_min
  have hdisj : Disjoint G.D.buffer.levels G.E.buffer.levels :=
    (levels_disjoint (U := G.E.buffer) (V := G.D.buffer) (by omega)).symm
  refine ⟨hdisj, levels_subset (by omega) (by omega), levels_subset (by omega) (by omega), ?_⟩
  -- Bound the distance to the marked level using its position inside its grid cell.
  intro j hj
  apply buffer_dist_le ⟨hol, hor⟩
  rcases Finset.mem_union.mp hj with hj | hj
  · obtain ⟨hjl, hjr⟩ := mem_levels.mp hj
    omega
  · obtain ⟨hjl, hjr⟩ := mem_levels.mp hj
    omega

private theorem child_width (G : PairGeometry n) : G.m = 8 * (G.m / 8) := by
  have ha : 3 ≤ G.input.a := by
    by_contra! h
    have hm := G.input.a_min
    interval_cases G.input.a <;> contradiction
  exact (Nat.mul_div_cancel' (Nat.pow_dvd_pow 2 ha)).symm

private theorem parent_child_aligned (G : PairGeometry n) : G.m / 8 ∣ G.P.lo := by
  have hparent : 64 * G.m ∣ G.P.lo :=
    Nat.dvd_of_mod_eq_zero G.input.parent_dyadic
  have hm : G.m / 8 ∣ G.m := ⟨8, by
    rw [Nat.mul_comm (G.m / 8) 8]
    exact child_width G⟩
  exact hm.trans ((dvd_mul_left G.m 64).trans hparent)

private theorem mem_children {G : PairGeometry n} {U : Block n} :
    U ∈ Children G ↔
      U.hi - U.lo = G.m / 8 ∧ G.m / 8 ∣ U.lo ∧ U.levels ⊆ G.P.levels := by
  classical
  simp [Children, Nat.dvd_iff_mod_eq_zero]

/-- The children of `eq:regular` depend only on the parent and scale length. -/
theorem children_eq_childrenAt (G : PairGeometry n) : Children G = ChildrenAt G.P G.m := by
  classical
  ext U
  simp [Children, ChildrenAt]

private theorem block_eq {U V : Block n} (hl : U.lo = V.lo) (hr : U.hi = V.hi) : U = V := by
  cases U
  cases V
  congr

private theorem children_card (G : PairGeometry n) : (Children G).card = 512 := by
  classical
  let k := G.m / 8
  have hm : 8 ≤ G.m := G.input.a_min
  have hk : 0 < k := by dsimp [k]; omega
  have hPk : k ∣ G.P.lo := parent_child_aligned G
  have hwidth : G.P.hi = G.P.lo + 512 * k := by
    have hP : G.P.hi = G.P.lo + 64 * G.m := parent_end G.input
    have hm' : G.m = 8 * k := child_width G
    omega
  -- Enumerate the children from left to right, at offsets i * k from the parent start.
  let child (i : Fin 512) : Block n :=
    ⟨G.P.lo + i.val * k, G.P.lo + i.val * k + k, by omega, by
      have hle := Nat.mul_le_mul_right k (show i.val + 1 ≤ 512 from i.isLt)
      rw [Nat.add_mul, Nat.one_mul] at hle
      have := G.P.upper
      omega⟩
  let emb : Fin 512 ↪ Block n := ⟨child, by
    intro i j h
    have he := congrArg Block.lo h
    change G.P.lo + i.val * k = G.P.lo + j.val * k at he
    apply Fin.ext
    have h := Nat.add_left_cancel he
    rw [Nat.mul_comm i.val k, Nat.mul_comm j.val k] at h
    exact (Nat.mul_right_inj (Nat.ne_of_gt hk)).mp h⟩
  have henum : Children G = Finset.univ.map emb := by
    ext U
    simp only [mem_children, Finset.mem_map, Finset.mem_univ, true_and]
    constructor
    · -- An aligned block in the parent has an indexed offset on this grid.
      rintro ⟨hlen, halign, hsub⟩
      obtain ⟨hl, hr⟩ := bounds_of_levels_subset hsub
      obtain ⟨i, hi⟩ := Nat.dvd_sub halign hPk
      rw [Nat.mul_comm k i] at hi
      have hir : (i + 1) * k ≤ 512 * k := by
        rw [Nat.add_mul, Nat.one_mul]
        change U.hi - U.lo = k at hlen
        omega
      have hil := Nat.le_of_mul_le_mul_right hir hk
      refine ⟨⟨i, by omega⟩, block_eq ?_ ?_⟩
      · change G.P.lo + i * k = U.lo
        omega
      · change U.hi - U.lo = k at hlen
        change G.P.lo + i * k + k = U.hi
        omega
    · rintro ⟨i, rfl⟩
      change (G.P.lo + i.val * k + k) - (G.P.lo + i.val * k) = k ∧
        k ∣ G.P.lo + i.val * k ∧ (child i).levels ⊆ G.P.levels
      refine ⟨Nat.add_sub_cancel_left _ _, Nat.dvd_add hPk (dvd_mul_left k i.val),
        levels_subset (Nat.le_add_right _ _) ?_⟩
      have hle := Nat.mul_le_mul_right k (show i.val + 1 ≤ 512 from i.isLt)
      rw [Nat.add_mul, Nat.one_mul] at hle
      change G.P.lo + i.val * k + k ≤ G.P.hi
      omega
  rw [henum, Finset.card_map, Finset.card_univ, Fintype.card_fin]

/-- The two buffers of `sec:pair` are disjoint, inside the parent, and within
five scale lengths of the marked level. The parent has 512 children in `eq:regular`. -/
theorem pair_geometry_properties (G : PairGeometry n) :
    Disjoint G.D.buffer.levels G.E.buffer.levels ∧
    G.D.buffer.levels ⊆ G.P.levels ∧ G.E.buffer.levels ⊆ G.P.levels ∧
    (Children G).card = 512 ∧
    ∀ j ∈ G.D.buffer.levels ∪ G.E.buffer.levels,
      |(j.val : ℤ) - G.o.val| ≤ 5*G.m := by
  obtain ⟨hd, hD, hE, hdist⟩ := pair_buffer_properties G
  exact ⟨hd, hD, hE, children_card G, hdist⟩

/-- Construct the pair at the signed offsets of `sec:pair` and enumerate its
parent's children for `eq:regular`. -/
theorem pair_geometry (a : PairInput n) :
    ∃ G : PairGeometry n, G.input = a ∧
      Disjoint G.D.buffer.levels G.E.buffer.levels ∧
      G.D.buffer.levels ⊆ G.P.levels ∧ G.E.buffer.levels ⊆ G.P.levels ∧
      (Children G).card = 512 ∧
      ∀ j ∈ G.D.buffer.levels ∪ G.E.buffer.levels,
        |(j.val : ℤ) - G.o.val| ≤ 5*G.m := by
  obtain ⟨G, hG⟩ := exists_pair a
  exact ⟨G, hG, pair_geometry_properties G⟩

/-- Distinct children in `eq:regular` are disjoint cells of the same grid. -/
theorem children_pairwise (G : PairGeometry n) {U U' : Block n}
    (hU : U ∈ Children G) (hU' : U' ∈ Children G) (hne : U ≠ U') :
    Disjoint U.levels U'.levels := by
  obtain ⟨hUlen, ⟨i, hi⟩, _⟩ := mem_children.mp hU
  obtain ⟨hU'len, ⟨j, hj⟩, _⟩ := mem_children.mp hU'
  let k := G.m / 8
  have hUh := U.nonempty
  have hU'h := U'.nonempty
  change U.hi - U.lo = k at hUlen
  change U'.hi - U'.lo = k at hU'len
  change U.lo = k * i at hi
  change U'.lo = k * j at hj
  have hlo : i ≠ j := by
    rintro rfl
    exact hne (block_eq (by omega) (by omega))
  rcases lt_or_gt_of_ne hlo with hij | hji
  · have h := Nat.mul_le_mul_left k (show i + 1 ≤ j from hij)
    rw [Nat.mul_add, Nat.mul_one] at h
    exact levels_disjoint (by omega)
  · have h := Nat.mul_le_mul_left k (show j + 1 ≤ i from hji)
    rw [Nat.mul_add, Nat.mul_one] at h
    exact (levels_disjoint (U := U') (V := U) (by omega)).symm

/-- The disjointness witness for the child-pair rate in `eq:regular`. -/
abbrev children_disjoint (G : PairGeometry n) {U U' : Block n}
    (hU : U ∈ Children G) (hU' : U' ∈ Children G) (hne : U ≠ U') :
    Disjoint U.levels U'.levels :=
  children_pairwise G hU hU' hne

private theorem child_at (G : PairGeometry n) (l : ℕ) (ha : G.m / 8 ∣ l)
    (hl : G.P.lo ≤ l) (hr : l + G.m / 8 ≤ G.P.hi) :
    ∃ U ∈ Children G, U.lo = l ∧ U.hi = l + G.m / 8 := by
  have hm : 8 ≤ G.m := G.input.a_min
  let U : Block n := ⟨l, l + G.m / 8, by omega, hr.trans G.P.upper⟩
  exact ⟨U, mem_children.mpr ⟨Nat.add_sub_cancel_left _ _, ha, levels_subset hl hr⟩, rfl, rfl⟩

private theorem active_child (G : PairGeometry n) (D : BufferedBlock n)
    (hlo : ∃ q : ℤ, (D.lo : ℤ) = q * G.m) (hlen : D.hi - D.lo = G.m)
    (hsub : D.buffer.levels ⊆ G.P.levels) :
    ∃ U ∈ Children G, U.levels ⊆ D.toBlock.levels := by
  obtain ⟨q, hq⟩ := hlo
  have hm : 8 ≤ G.m := G.input.a_min
  have hq₀ : 0 ≤ q := by
    by_contra! h
    have hp := mul_neg_of_neg_of_pos h (show (0 : ℤ) < G.m by omega)
    omega
  have hlo' : D.lo = q.toNat * G.m := by
    exact_mod_cast hq.trans (congrArg (fun x : ℤ => x * G.m) (Int.toNat_of_nonneg hq₀).symm)
  have halign : G.m / 8 ∣ D.lo := by
    have hk : G.m / 8 ∣ G.m := ⟨8, by
      rw [Nat.mul_comm (G.m / 8) 8]
      exact child_width G⟩
    rw [hlo']
    exact hk.trans (dvd_mul_left _ _)
  have hle : D.lo + G.m / 8 ≤ D.hi := by omega
  obtain ⟨hPl, hPr⟩ := bounds_of_levels_subset ((levels_subset_buffer D).trans hsub)
  obtain ⟨U, hU, hl, hr⟩ := child_at G D.lo halign hPl (hle.trans hPr)
  exact ⟨U, hU, levels_subset (by omega) (by omega)⟩

/-- Each active block in `sec:pair` contains a full child of the regularity grid. -/
theorem children_in_active_blocks (G : PairGeometry n) :
    (∃ U ∈ Children G, U.levels ⊆ G.D.toBlock.levels) ∧
    (∃ U ∈ Children G, U.levels ⊆ G.E.toBlock.levels) := by
  obtain ⟨_, hD, hE, _⟩ := pair_buffer_properties G
  exact ⟨active_child G G.D ⟨_, G.D_lo⟩ G.D_length hD,
    active_child G G.E ⟨_, G.E_lo⟩ G.E_length hE⟩

private theorem blocks_beside (G : PairGeometry n) (i : Fin n)
    (hi : |(i.val : ℤ) - G.o.val| ≤ 5 * G.m) :
    ∃ U ∈ Children G, ∃ V ∈ Children G,
      i.val < U.lo ∧ U.hi ≤ i.val + 2 * (G.m / 8) ∧
      V.hi ≤ i.val ∧ i.val < V.lo + 2 * (G.m / 8) := by
  let k := G.m / 8
  let l := i.val / k * k
  have hm : 8 ≤ G.m := G.input.a_min
  have hk : 0 < k := by dsimp [k]; omega
  have hw : G.m = 8 * k := child_width G
  have hP : G.P.hi = G.P.lo + 64 * G.m := parent_end G.input
  have hol : G.P.lo + 16 * G.m ≤ G.o.val := G.input.middle_left
  have hor : G.o.val < G.P.lo + 48 * G.m := G.input.middle_right
  obtain ⟨hil, hir⟩ := abs_le.mp hi
  obtain ⟨hll, hlr⟩ := grid_bounds i.val k hk
  change l ≤ i.val at hll
  change i.val < l + k at hlr
  -- Use the grid cells immediately following and preceding the cell containing i.
  have hdiv : k ∣ l := dvd_mul_left _ _
  have hPl : G.P.lo ≤ l - k := by omega
  have hPr : l + k + k ≤ G.P.hi := by omega
  obtain ⟨U, hU, hUl, hUr⟩ := child_at G (l + k) (Nat.dvd_add hdiv (dvd_refl k))
    (by omega) hPr
  obtain ⟨V, hV, hVl, hVr⟩ := child_at G (l - k) (Nat.dvd_sub hdiv (dvd_refl k))
    hPl (by omega)
  exact ⟨U, hU, V, hV, by omega, by omega, by omega, by omega⟩

/-- An exceptional excursion in `eq:near` contains a full child on the inner
side of its nearby endpoint and misses a full child on the outer side. -/
theorem exceptional_blocks (G : PairGeometry n) (g : Exc π) (hg : Exceptional G g) :
    ∃ U ∈ Children G, ∃ U' ∈ Children G,
      U ≠ U' ∧ U.levels ⊆ I g ∧ Disjoint (I g) U'.levels := by
  classical
  -- Read the excursion interval and its length from the witness in Exc.
  obtain ⟨Q, hQ⟩ := g.property
  have hI : I g = Q.levels := by
    ext j
    simp only [I, Finset.mem_filter, Finset.mem_univ, true_and, hQ j]
  obtain ⟨hlen, i, hi, hend, hdist⟩ := hg
  rw [hI] at hlen hi hend ⊢
  change G.m ≤ Q.length at hlen
  rw [length_eq] at hlen
  obtain ⟨U, hU, V, hV, hUl, hUr, hVr, hVl⟩ := blocks_beside G i hdist
  have hU₀ := U.nonempty
  have hV₀ := V.nonempty
  have hQ₀ := Q.nonempty
  have hQn := Q.upper
  have hw := child_width G
  have hne : U ≠ V := by
    intro h
    rw [h] at hUl
    omega
  -- With a left endpoint the right child is included. With a right endpoint
  -- the roles are reversed.
  rcases hend with hmin | hmax
  · let q : Fin n := ⟨Q.lo, hQ₀.trans_le hQn⟩
    have hq := hmin.2 (show q ∈ Q.levels from mem_levels.mpr ⟨le_rfl, hQ₀⟩)
    change i.val ≤ Q.lo at hq
    have hel := (mem_levels.mp hi).1
    exact ⟨U, hU, V, hV, hne, levels_subset (by omega) (by omega),
      (levels_disjoint (U := V) (V := Q) (by omega)).symm⟩
  · let q : Fin n := ⟨Q.hi - 1, by omega⟩
    have hq := hmax.2 (show q ∈ Q.levels from mem_levels.mpr (by dsimp [q]; omega))
    change Q.hi - 1 ≤ i.val at hq
    have her := (mem_levels.mp hi).2
    exact ⟨V, hV, U, hU, hne.symm, levels_subset (by omega) (by omega),
      levels_disjoint (by omega)⟩

end Pair

variable {J r : ℕ}

private theorem scale_m_eq (s : ScaleSetup J r) (j : Scale s) :
    s.m j = 2 ^ (r * (j.val + 1)) := by
  rw [ScaleSetup.m, pow_mul]

private theorem scale_exp_min (s : ScaleSetup J r) (j : Scale s) :
    10 ≤ r * (j.val + 1) :=
  s.ten_le.trans (by rw [Nat.mul_add, Nat.mul_one]; omega)

private theorem scale_parent_exp (s : ScaleSetup J r) (j : Scale s) :
    6 + r * (j.val + 1) ≤ J := by
  have hj := j.isLt
  have hr : 0 < r := by have := s.ten_le; omega
  have hJ := s.six_le
  change j.val < (J - 6) / r at hj
  have h := (Nat.le_div_iff_mul_le hr).mp (show j.val + 1 ≤ (J - 6) / r from hj)
  rw [Nat.mul_comm (j.val + 1) r] at h
  omega

private theorem scale_exp_gap (s : ScaleSetup J r) {i j : Scale s} (hij : i < j) :
    r * (i.val + 1) + 10 ≤ r * (j.val + 1) := by
  have h := Nat.mul_le_mul_left r (show i.val + 1 + 1 ≤ j.val + 1 by
    change i.val < j.val at hij
    omega)
  rw [Nat.mul_add r (i.val + 1), Nat.mul_one] at h
  have := s.ten_le
  omega

private theorem scale_parent_length (s : ScaleSetup J r) (j : Scale s) :
    64 * s.m j = 2 ^ (6 + r * (j.val + 1)) := by
  rw [scale_m_eq, pow_add]
  rfl

private theorem scale_child_length (s : ScaleSetup J r) (j : Scale s) :
    s.m j / 8 = 2 ^ (r * (j.val + 1) - 3) := by
  have ha := scale_exp_min s j
  have hexp : r * (j.val + 1) = (r * (j.val + 1) - 3) + 3 := by omega
  conv_lhs => rw [scale_m_eq, hexp, pow_add]
  exact Nat.mul_div_cancel _ (by decide)

private theorem grid_nested {x y a b : ℕ} (hab : a ≤ b)
    (h : x / 2 ^ a = y / 2 ^ a) : x / 2 ^ b = y / 2 ^ b := by
  obtain ⟨q, hq⟩ := Nat.pow_dvd_pow 2 hab
  rw [hq, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul, h]

/-- The scales in `sec:many` fit in the dyadic box, nest even inside the
larger scale's marked child, and have disjoint active buffers across scales. -/
theorem scale_geometry (s : ScaleSetup J r) :
    (∀ j : Fin s.K, 64*s.m j ≤ 2^J) ∧
    (∀ o (i j : Fin s.K), i < j → s.parent i o ⊆ s.parent j o) ∧
    (∀ o (i j : Fin s.K), i < j → s.parent i o ⊆ s.child j o) ∧
    (∀ o (i j : Fin s.K) (_hij : i ≠ j)
      (hi : s.InMiddle i o) (hj : s.InMiddle j o),
      Disjoint (s.activeBuffers i o hi) (s.activeBuffers j o hj)) := by
  -- Bound the exponent of every parent by J.
  refine ⟨fun j => ?_, ?_, ?_, ?_⟩
  · rw [scale_parent_length]
    exact Nat.pow_le_pow_right Nat.zero_lt_two (scale_parent_exp s j)
  -- The smaller parent length divides each larger grid length.
  · intro o i j hij v hv
    have hgap := scale_exp_gap s hij
    simp only [ScaleSetup.parent, Finset.mem_filter, Finset.mem_univ, true_and,
      scale_parent_length] at hv ⊢
    exact grid_nested (by omega) hv
  · intro o i j hij v hv
    have hgap := scale_exp_gap s hij
    simp only [ScaleSetup.parent, ScaleSetup.child, Finset.mem_filter, Finset.mem_univ,
      true_and, scale_parent_length, scale_child_length] at hv ⊢
    exact grid_nested (by omega) hv
  -- A level on a smaller scale is strictly closer than any buffer level on a larger scale.
  · have hsep {i j : Scale s} (hij : i < j) : 5 * s.m i < s.m j := by
      have hgap := scale_exp_gap s hij
      have hm : 0 < s.m i := by rw [scale_m_eq]; positivity
      have hmul : 8 * s.m i ≤ s.m j := by
        rw [scale_m_eq s i, scale_m_eq s j, ← show (2 : ℕ)^3 = 8 by decide, ← pow_add]
        exact Nat.pow_le_pow_right Nat.zero_lt_two (by omega)
      omega
    intro o i j hij hi hj
    refine Finset.disjoint_left.mpr ?_
    intro v hvi hvj
    obtain ⟨hivl, hivr⟩ := active_dist s i o v hi hvi
    obtain ⟨hjvl, hjvr⟩ := active_dist s j o v hj hvj
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · have h := hsep hlt
      omega
    · have h := hsep hgt
      omega

/-- The canonical parent of `sec:many` has positive length. -/
theorem scale_parent_nonempty (ss : ScaleSetup J r) (j : Scale ss) (o : Fin (2^J)) :
    (o.val / (64*ss.m j)) * (64*ss.m j) <
      (o.val / (64*ss.m j)) * (64*ss.m j) + 64*ss.m j := by
  have h : 0 < 64 * ss.m j := by rw [scale_parent_length]; positivity
  omega

/-- The canonical parent's upper endpoint in `sec:many` stays inside the box. -/
theorem scale_parent_upper (ss : ScaleSetup J r) (j : Scale ss) (o : Fin (2^J)) :
    (o.val / (64*ss.m j)) * (64*ss.m j) + 64*ss.m j ≤ 2^J := by
  let k := 64 * ss.m j
  have hk : 0 < k := by dsimp [k]; rw [scale_parent_length]; positivity
  have hd : k ∣ 2 ^ J := by
    dsimp [k]
    rw [scale_parent_length]
    exact Nat.pow_dvd_pow 2 (scale_parent_exp ss j)
  have hj := (Nat.div_lt_iff_lt_mul hk).mpr
    (show o.val < 2 ^ J / k * k by rw [Nat.div_mul_cancel hd]; exact o.isLt)
  have hu := Nat.mul_le_mul_right k (show o.val / k + 1 ≤ 2 ^ J / k from hj)
  rw [Nat.add_mul, Nat.one_mul, Nat.div_mul_cancel hd] at hu
  exact hu

/-- The aligned parent containing the marked level in `sec:many`. -/
noncomputable def parentBlock (ss : ScaleSetup J r) (j : Scale ss)
    (o : Fin (2^J)) : Block (2^J) :=
  let len := 64 * ss.m j
  let lo := (o.val / len) * len
  ⟨lo, lo+len, scale_parent_nonempty ss j o, scale_parent_upper ss j o⟩

/-- The canonical parent block represents the quotient-defined parent of `sec:many`. -/
theorem parentBlock_levels (ss : ScaleSetup J r) (j : Scale ss) (o : Fin (2^J)) :
    (parentBlock ss j o).levels = ss.parent j o := by
  ext v
  simp only [mem_levels, parentBlock, ScaleSetup.parent, Finset.mem_filter, Finset.mem_univ,
    true_and]
  exact (div_eq_iff_bounds (by rw [scale_parent_length]; positivity)).symm

/-- The marked middle-half level of `sec:many` gives the pair input of `sec:pair`. -/
noncomputable def scale_pair_input (ss : ScaleSetup J r) (j : Scale ss)
    (o : Fin (2^J)) (ho : ss.InMiddle j o) : PairInput (2^J) := by
  let k := 64 * ss.m j
  have hm : ss.m j = 2 ^ (r * (j.val + 1)) := by rw [ScaleSetup.m, pow_mul]
  have hk : k = 64 * 2 ^ (r * (j.val + 1)) := congrArg (64 * ·) hm
  obtain ⟨hl, hr⟩ := ho
  change 16 * ss.m j ≤ o.val % k at hl
  change o.val % k < 48 * ss.m j at hr
  have h := Nat.mod_add_div o.val k
  rw [Nat.mul_comm k (o.val / k)] at h
  have ha : 3 ≤ r * (j.val + 1) := by
    have := ss.ten_le
    rw [Nat.mul_add, Nat.mul_one]
    omega
  refine ⟨r * (j.val + 1), Nat.pow_le_pow_right Nat.zero_lt_two ha,
    parentBlock ss j o, ?_, ?_, o, ?_, ?_⟩
  · change o.val / k * k + k - o.val / k * k = _
    rw [Nat.add_sub_cancel_left, hk]
  · change (o.val / k * k) % (64 * 2 ^ (r * (j.val + 1))) = 0
    rw [← hk, Nat.mul_mod_left]
  · change o.val / k * k + 16 * 2 ^ (r * (j.val + 1)) ≤ o.val
    rw [← hm]
    omega
  · change o.val < o.val / k * k + 48 * 2 ^ (r * (j.val + 1))
    rw [← hm]
    omega

/-- The pair of `sec:many` at the same marked level and on its middle-half domain. -/
noncomputable def scalePair (ss : ScaleSetup J r) (j : Scale ss)
    (o : Fin (2^J)) (ho : ss.InMiddle j o) : PairGeometry (2^J) :=
  Classical.choose (pair_geometry (scale_pair_input ss j o ho))

/-- The selected pair uses the canonical parent levels of `sec:many`. -/
theorem scalePair_parent (ss : ScaleSetup J r) (j : Scale ss)
    (o : Fin (2^J)) (ho : ss.InMiddle j o) :
    (scalePair ss j o ho).P.levels = ss.parent j o := by
  have h := (Classical.choose_spec (pair_geometry (scale_pair_input ss j o ho))).1
  change (scalePair ss j o ho).input = scale_pair_input ss j o ho at h
  change (scalePair ss j o ho).input.P.levels = ss.parent j o
  rw [h]
  exact parentBlock_levels ss j o

/-- The selected pair's buffers are exactly the active levels of `sec:many`. -/
theorem scalePair_activeBuffers (ss : ScaleSetup J r) (j : Scale ss)
    (o : Fin (2^J)) (ho : ss.InMiddle j o) :
    (scalePair ss j o ho).D.buffer.levels ∪ (scalePair ss j o ho).E.buffer.levels =
      ss.activeBuffers j o ho := by
  let G := scalePair ss j o ho
  have h := (Classical.choose_spec (pair_geometry (scale_pair_input ss j o ho))).1
  change G.input = scale_pair_input ss j o ho at h
  have ho' : G.o = o := congrArg PairInput.o h
  have hm' : G.m = ss.m j := (congrArg PairInput.m h).trans (scale_m_eq ss j).symm
  obtain ⟨hDl, hDr, hEl, hEr⟩ := pair_buffer_bounds G
  change (G.D.buffer.levels ∪ G.E.buffer.levels) = _
  rw [ho', hm'] at hDl hDr hEl hEr
  ext v
  simp only [Finset.mem_union, mem_levels, ScaleSetup.activeBuffers, Finset.mem_filter,
    Finset.mem_univ, true_and]
  have hvD : (G.D.buffer.lo ≤ v.val ∧ v.val < G.D.buffer.hi) ↔
      ((G.D.buffer.lo : ℤ) ≤ v.val ∧ (v.val : ℤ) < G.D.buffer.hi) := by omega
  have hvE : (G.E.buffer.lo ≤ v.val ∧ v.val < G.E.buffer.hi) ↔
      ((G.E.buffer.lo : ℤ) ≤ v.val ∧ (v.val : ℤ) < G.E.buffer.hi) := by omega
  rw [hvD, hvE, hDl, hDr, hEl, hEr]

end VarianceBound.Fluctuation
