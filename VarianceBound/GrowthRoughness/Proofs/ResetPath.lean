module

public import VarianceBound.GrowthRoughness.Proofs.GeometryDefs
public import VarianceBound.GrowthRoughness.Frozen.Stationary.DeterministicHeight
import all VarianceBound.GrowthRoughness.Proofs.HeightWindow
public import VarianceBound.GrowthRoughness.Frozen.Setting.Paths
public import VarianceBound.GrowthRoughness.Frozen.Stationary.CenterProfile
import Mathlib.Tactic.Bound
import VarianceBound.GrowthRoughness.Frozen.Stationary.CenterProfileEqIff
import VarianceBound.GrowthRoughness.Proofs.DirectedReachability

@[expose] public section

open scoped BigOperators

namespace VarianceBound.GrowthRoughness

private def blockSteps (q : ℕ+) : ℕ+ :=
  ⟨q.val + q.val, Nat.add_pos_left q.property _⟩

private theorem deterministicHeight_eq_Hm {D : ℕ+} {L : TorusSize} (m : ℕ+)
    (z : ℕ × Sites D (.torus L) → ℝ) (g : Sites D (.torus L) → ℝ)
    (x : Sites D (.torus L)) :
    deterministicHeight g m.val z x = Hm (fun i w => w i) m x g z := by
  change height (fun i w => w i) (fun _ => g) m.val z x = _
  rw [height_eq_Hm (fun i w => w i) (fun _ => g) m.val m le_rfl z x]
  simp only [Nat.sub_self, Nat.zero_add]
  rfl

private def pathNoise {D : ℕ+} {L : TorusSize}
    (z : ℕ × Sites D (.torus L) → ℝ) (m : ℕ) (p : Fin (m + 1) → Sites D (.torus L)) : ℝ :=
  ∑ j : Fin m, z (m - 1 - j.val, p j.castSucc)

private theorem score_le_Hm {D : ℕ+} {L : TorusSize}
    (z : ℕ × Sites D (.torus L) → ℝ) (g : Sites D (.torus L) → ℝ)
    {m : ℕ+} {x : Sites D (.torus L)} (p : Paths m x) :
    pathNoise z m.val p.val + g (p.val (Fin.last m.val)) ≤ Hm (fun i w => w i) m x g z := by
  change pathScore z g m.val p.val ≤ _
  exact pathScore_le_Hm (fun i w => w i) g z p

private theorem exists_maximizing_path {D : ℕ+} {L : TorusSize}
    (z : ℕ × Sites D (.torus L) → ℝ) (g : Sites D (.torus L) → ℝ)
    (m : ℕ+) (x : Sites D (.torus L)) :
    ∃ p : Paths m x,
      Hm (fun i w => w i) m x g z = pathNoise z m.val p.val + g (p.val (Fin.last m.val)) :=
  exists_pathScore_eq_Hm (fun i w => w i) g m z x

private def prefixIndex (q : ℕ+) : Fin (q.val + 1) → Fin ((blockSteps q).val + 1) :=
  Fin.castLE (Nat.add_le_add_right (Nat.le_add_right q.val q.val) 1)

private def suffixIndex (q : ℕ+) : Fin (q.val + 1) → Fin ((blockSteps q).val + 1) :=
  Fin.natAdd q.val

private def pathPrefix {D : ℕ+} {L : TorusSize} {q : ℕ+} {x : Sites D (.torus L)}
    (p : Paths (blockSteps q) x) : Paths q x :=
  ⟨fun i => p.val (prefixIndex q i), p.property.1, fun j =>
    p.property.2 (Fin.castAdd q.val j)⟩

private def pathSuffix {D : ℕ+} {L : TorusSize} {q : ℕ+} {x : Sites D (.torus L)}
    (p : Paths (blockSteps q) x) : Paths q (p.val (suffixIndex q 0)) :=
  ⟨fun i => p.val (suffixIndex q i), rfl, fun j => p.property.2 (Fin.natAdd q.val j)⟩

private def joinVertex {α : Type*} {q : ℕ+} (p r : Fin (q.val + 1) → α) :
    Fin ((blockSteps q).val + 1) → α :=
  Fin.addCases (m := q.val) (n := q.val + 1) (fun i => p i.castSucc) r

private theorem joinVertex_prefix {α : Type*} {q : ℕ+} {p r : Fin (q.val + 1) → α}
    (h : p (Fin.last q.val) = r 0) (i : Fin (q.val + 1)) :
    joinVertex p r (prefixIndex q i) = p i := by
  refine Fin.lastCases ?_ (fun j => ?_) i
  · have hindex : prefixIndex q (Fin.last q.val) = suffixIndex q 0 :=
      Fin.ext (Nat.add_zero _).symm
    rw [hindex, h]
    exact Fin.addCases_right _
  · exact Fin.addCases_left _

private theorem joinVertex_suffix {α : Type*} {q : ℕ+} (p r : Fin (q.val + 1) → α)
    (i : Fin (q.val + 1)) : joinVertex p r (suffixIndex q i) = r i :=
  Fin.addCases_right _

-- The two q-step paths agree at the cut, so their steps give a full path.
private def joinPaths {D : ℕ+} {L : TorusSize} {q : ℕ+} {x y : Sites D (.torus L)}
    (p : Paths q x) (r : Paths q y) (hp : p.val (Fin.last q.val) = y) :
    Paths (blockSteps q) x := by
  have hagree := hp.trans r.property.1.symm
  refine ⟨joinVertex p.val r.val, ?_, ?_⟩
  · exact (joinVertex_prefix hagree 0).trans p.property.1
  · refine Fin.addCases (m := q.val) (n := q.val) (fun i => ?_) (fun i => ?_)
    · change ∃ a ∈ Aplus D (.torus L),
        joinVertex p.val r.val (prefixIndex q i.succ) =
          joinVertex p.val r.val (prefixIndex q i.castSucc) + a
      rw [joinVertex_prefix hagree, joinVertex_prefix hagree]
      exact p.property.2 i
    · change ∃ a ∈ Aplus D (.torus L),
        joinVertex p.val r.val (suffixIndex q i.succ) =
          joinVertex p.val r.val (suffixIndex q i.castSucc) + a
      rw [joinVertex_suffix, joinVertex_suffix]
      exact r.property.2 i

private theorem pathNoise_split {D : ℕ+} {L : TorusSize} {q : ℕ+} {x : Sites D (.torus L)}
    (z : ℕ × Sites D (.torus L) → ℝ) (p : Paths (blockSteps q) x) :
    pathNoise z (blockSteps q).val p.val =
      pathNoise (fun i => z (q.val + i.1, i.2)) q.val (pathPrefix p).val +
        pathNoise z q.val (pathSuffix p).val := by
  unfold pathNoise
  change (∑ j : Fin (q.val + q.val), z (q.val + q.val - 1 - j.val, p.val j.castSucc)) = _
  rw [Fin.sum_univ_add]
  congr 1
  · apply Finset.sum_congr rfl
    intro j _
    have hj := j.isLt
    have htime : q.val + q.val - 1 - j.val = q.val + (q.val - 1 - j.val) := by omega
    exact congrArg (fun t => z (t, p.val (prefixIndex q j.castSucc))) htime
  · apply Finset.sum_congr rfl
    intro j _
    have htime : q.val + q.val - 1 - (q.val + j.val) = q.val - 1 - j.val := by omega
    exact congrArg (fun t => z (t, p.val (suffixIndex q j.castSucc))) htime

private theorem pathNoise_lt_of_misses_marker {D : ℕ+} {L : TorusSize} {q : ℕ+}
    (z : ℕ × Sites D (.torus L) → ℝ) (a b ε : ℝ) (hε : 0 < ε)
    (hgap : ((blockSteps q).val : ℝ) * ε < b - (a + ε))
    (hhigh : z (q.val - 1, 0) ∈ Set.Icc b (b + ε))
    (hlow : ∀ i : ℕ × Sites D (.torus L), i.1 < (blockSteps q).val →
      i ≠ (q.val - 1, 0) → z i ∈ Set.Icc a (a + ε))
    {x : Sites D (.torus L)} (p r : Paths (blockSteps q) x)
    (hp : p.val (suffixIndex q 0) ≠ 0) (hr : r.val (suffixIndex q 0) = 0) :
    pathNoise z (blockSteps q).val p.val < pathNoise z (blockSteps q).val r.val := by
  classical
  have hq := q.property
  let jmark : Fin (blockSteps q).val := ⟨q.val, Nat.lt_add_of_pos_right q.property⟩
  let site (v : Paths (blockSteps q) x) (j : Fin (blockSteps q).val) :=
    ((blockSteps q).val - 1 - j.val, v.val j.castSucc)
  -- The marked coordinate can occur only at scored index q.
  have htime : (blockSteps q).val - 1 - jmark.val = q.val - 1 := by
    change q.val + q.val - 1 - q.val = q.val - 1
    omega
  have hmiss (j : Fin (blockSteps q).val) (hj : j ≠ jmark) (v : Paths (blockSteps q) x) :
      site v j ≠ (q.val - 1, 0) := by
    intro heq
    apply hj
    apply Fin.ext
    have ht := congrArg Prod.fst heq
    change q.val + q.val - 1 - j.val = q.val - 1 at ht
    have hjlt : j.val < q.val + q.val := j.isLt
    change j.val = q.val
    omega
  have hbefore (j : Fin (blockSteps q).val) : (site p j).1 < (blockSteps q).val := by
    exact (Nat.sub_le _ _).trans_lt (Nat.sub_lt (blockSteps q).property Nat.one_pos)
  -- Each ordinary term loses at most ε, and the marked term gains the gap.
  have hterm (j : Fin (blockSteps q).val) :
      -ε + (if j = jmark then b - (a + ε) + ε else 0) ≤ z (site r j) - z (site p j) := by
    by_cases hj : j = jmark
    · subst j
      have hpmark : site p jmark = (q.val - 1, p.val (suffixIndex q 0)) :=
        Prod.ext htime rfl
      have hrmark : site r jmark = (q.val - 1, 0) := Prod.ext htime hr
      have hpupper := (hlow (site p jmark) (hbefore jmark) (by
        rw [hpmark]
        intro h
        exact hp (congrArg Prod.snd h))).2
      rw [hrmark, ite_eq_left rfl]
      linarith only [hpupper, hhigh.1]
    · have hpupper := (hlow (site p j) (hbefore j) (hmiss j hj p)).2
      have hrlower := (hlow (site r j) (hbefore j) (hmiss j hj r)).1
      rw [ite_eq_right hj, add_zero]
      linarith only [hpupper, hrlower]
  have hsum := Finset.sum_le_sum (s := Finset.univ) (fun j _ => hterm j)
  simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    Finset.sum_sub_distrib] at hsum
  change _ ≤ pathNoise z (blockSteps q).val r.val - pathNoise z (blockSteps q).val p.val at hsum
  linarith only [hsum, hgap, hε]

/-- The marked-site gap in `lem:reset` makes the centered final profile independent of
the starting profile, conditional on `exists_q_path`. -/
theorem centerProfile_eq_on_reset_block_of_deps
    (h_exists_q_path : ∀ (D : ℕ+) (L : TorusSize) (x y : Sites D (.torus L)),
      ∃ p : Paths (diameterSteps D L) x, p.val (Fin.last (diameterSteps D L).val) = y)
    (D : ℕ+) (L : TorusSize)
    (z : ℕ × Sites D (.torus L) → ℝ) (a b ε : ℝ) (hε : 0 < ε)
    (hgap : (2 * (diameterSteps D L).val : ℝ) * ε < b - (a + ε))
    (hhigh : z ((diameterSteps D L).val - 1, 0) ∈ Set.Icc b (b + ε))
    (hlow : ∀ i : ℕ × Sites D (.torus L), i.1 < 2 * (diameterSteps D L).val →
      i ≠ ((diameterSteps D L).val - 1, 0) → z i ∈ Set.Icc a (a + ε))
    (g g' : Sites D (.torus L) → ℝ) :
    centerProfile (deterministicHeight g (2 * (diameterSteps D L).val) z) =
      centerProfile (deterministicHeight g' (2 * (diameterSteps D L).val) z) := by
  classical
  let q := diameterSteps D L
  have hlength : 2 * (diameterSteps D L).val = (blockSteps q).val := two_mul _
  have hgap' : ((blockSteps q).val : ℝ) * ε < b - (a + ε) := by
    change ((q.val + q.val : ℕ) : ℝ) * ε < _
    rw [Nat.cast_add, ← two_mul]
    exact hgap
  rw [hlength] at hlow ⊢
  let upperNoise (i : ℕ × Sites D (.torus L)) := z (q.val + i.1, i.2)
  -- For each x, the prefix maximum over paths from x to the marker is independent
  -- of the initial profile.
  have splitAtMarker (x : Sites D (.torus L)) :
      ∃ A : ℝ, ∀ g₀ : Sites D (.torus L) → ℝ,
        deterministicHeight g₀ (blockSteps q).val z x =
          A + deterministicHeight g₀ q.val z 0 := by
    obtain ⟨r, hr⟩ := h_exists_q_path D L x 0
    let : Finite (Paths q x) := paths_finite
    let : Fintype (Paths q x) := Fintype.ofFinite _
    let toMarker := Finset.univ.filter (fun p : Paths q x => p.val (Fin.last q.val) = 0)
    have hnonempty : toMarker.Nonempty := ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ r, hr⟩⟩
    let A := toMarker.sup' hnonempty (fun p => pathNoise upperNoise q.val p.val)
    obtain ⟨u, hu, hA⟩ := Finset.exists_mem_eq_sup' hnonempty
      (fun p => pathNoise upperNoise q.val p.val)
    have huend := (Finset.mem_filter.mp hu).2
    refine ⟨A, fun g₀ => ?_⟩
    rw [deterministicHeight_eq_Hm (blockSteps q), deterministicHeight_eq_Hm q]
    obtain ⟨p, hp⟩ := exists_maximizing_path z g₀ (blockSteps q) x
    -- Replace a missed marker while keeping the original terminal reward.
    have hpmark : p.val (suffixIndex q 0) = 0 := by
      by_contra hmiss
      obtain ⟨v, hv⟩ := h_exists_q_path D L 0 (p.val (Fin.last (blockSteps q).val))
      let p' : Paths (blockSteps q) x := joinPaths r v hr
      have hp'mark : p'.val (suffixIndex q 0) = 0 :=
        (joinVertex_suffix r.val v.val 0).trans v.property.1
      have hp'end : p'.val (Fin.last (blockSteps q).val) = p.val (Fin.last (blockSteps q).val) :=
        (joinVertex_suffix r.val v.val (Fin.last q.val)).trans hv
      have hstrict := pathNoise_lt_of_misses_marker z a b ε hε hgap' hhigh hlow p p' hmiss hp'mark
      have hbound := score_le_Hm z g₀ p'
      rw [hp'end, hp] at hbound
      exact (not_le_of_gt (add_lt_add_of_lt_of_le hstrict le_rfl)) hbound
    apply le_antisymm
    · -- The two pieces of a full maximizer are bounded by their separate maxima.
      have hpref : pathPrefix p ∈ toMarker :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpmark⟩
      have hprefix : pathNoise upperNoise q.val (pathPrefix p).val ≤ A :=
        Finset.le_sup' (fun v => pathNoise upperNoise q.val v.val) hpref
      have hsuffix := score_le_Hm z g₀ (pathSuffix p)
      have hHmAtMarker := congrArg (fun y => Hm (fun i w => w i) q y g₀ z) hpmark
      rw [hp, pathNoise_split, add_assoc]
      exact add_le_add hprefix (hsuffix.trans_eq hHmAtMarker)
    · -- Concatenate attaining paths to realize the sum of the two maxima.
      obtain ⟨v, hv⟩ := exists_maximizing_path z g₀ q 0
      let joined : Paths (blockSteps q) x := joinPaths u v huend
      have hprefix : (pathPrefix joined).val = u.val :=
        funext (joinVertex_prefix (huend.trans v.property.1.symm))
      have hsuffix : (pathSuffix joined).val = v.val :=
        funext (joinVertex_suffix u.val v.val)
      have hbound := score_le_Hm z g₀ joined
      change _ + g₀ ((pathSuffix joined).val (Fin.last q.val)) ≤ _ at hbound
      change A = _ at hA
      rw [hA, hv]
      rw [pathNoise_split, hprefix, hsuffix, add_assoc] at hbound
      exact hbound
  -- Centering removes the scalar coming from the second half.
  apply (centerProfile_eq_iff _ _).2
  refine ⟨deterministicHeight g q.val z 0 - deterministicHeight g' q.val z 0, fun x => ?_⟩
  obtain ⟨A, hA⟩ := splitAtMarker x
  linarith only [hA g, hA g']

/-- The marked-site gap in `lem:reset` makes the centered final profile independent of the starting profile. -/
theorem centerProfile_eq_on_reset_block (D : ℕ+) (L : TorusSize)
    (z : ℕ × Sites D (.torus L) → ℝ) (a b ε : ℝ) (hε : 0 < ε)
    (hgap : (2 * (diameterSteps D L).val : ℝ) * ε < b - (a + ε))
    (hhigh : z ((diameterSteps D L).val - 1, 0) ∈ Set.Icc b (b + ε))
    (hlow : ∀ i : ℕ × Sites D (.torus L), i.1 < 2 * (diameterSteps D L).val →
      i ≠ ((diameterSteps D L).val - 1, 0) → z i ∈ Set.Icc a (a + ε))
    (g g' : Sites D (.torus L) → ℝ) :
    centerProfile (deterministicHeight g (2 * (diameterSteps D L).val) z) =
      centerProfile (deterministicHeight g' (2 * (diameterSteps D L).val) z) :=
  centerProfile_eq_on_reset_block_of_deps exists_q_path D L z a b ε hε hgap hhigh hlow g g'

end VarianceBound.GrowthRoughness
