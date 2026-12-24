module

public import VarianceBound.GrowthRoughness.Proofs.GeometryDefs
public import VarianceBound.GrowthRoughness.Frozen.Stationary.DeterministicHeight
import all VarianceBound.GrowthRoughness.Frozen.Setting.Hm
public import VarianceBound.GrowthRoughness.Frozen.Setting.Hm
public import VarianceBound.GrowthRoughness.Frozen.Setting.Paths
public import VarianceBound.GrowthRoughness.Frozen.Setting.Width
import VarianceBound.GrowthRoughness.Proofs.DirectedReachability
import VarianceBound.GrowthRoughness.Proofs.HeightWindow
import VarianceBound.GrowthRoughness.Proofs.SpanBoundAux

@[expose] public section

open scoped BigOperators

namespace VarianceBound.GrowthRoughness

/-- The upper path estimate in `lem:span` bounds the passage maximum by the
past maximum and the sum of the layer maxima. -/
theorem Hm_le_layer_sup {D : ℕ+} {L : TorusSize}
    (z : ℕ × Sites D (.torus L) → ℝ) (g : Sites D (.torus L) → ℝ)
    (m : ℕ+) (x : Sites D (.torus L)) :
    Hm (fun i (_ : Unit) => z i) m x g () ≤
      (⨆ y, g y) + ∑ j : Fin m.val, (⨆ y, z (m.val - 1 - j.val, y)) := by
  classical
  let _ : NeZero L.val := ⟨by have := L.property; omega⟩
  let _ : Finite (Paths m x) := paths_finite
  let _ : Fintype (Paths m x) := Fintype.ofFinite _
  -- Bound the score of each admissible path by the layer maxima.
  unfold Hm
  apply Finset.sup'_le
  intro p _
  have hs : (∑ j : Fin m.val, z (m.val - 1 - j.val, p.val j.castSucc)) ≤
      ∑ j : Fin m.val, (⨆ y, z (m.val - 1 - j.val, y)) := by
    apply Finset.sum_le_sum
    intro j _
    exact le_ciSup (Set.finite_range (fun y : Sites D (.torus L) => z (m.val - 1 - j.val, y))).bddAbove _
  have hg : g (p.val (Fin.last m.val)) ≤ ⨆ y, g y :=
    le_ciSup (Set.finite_range g).bddAbove _
  linarith

/-- A path ending at a past maximizer gives the lower layer estimate in `lem:span`. -/
theorem layer_inf_le_Hm {D : ℕ+} {L : TorusSize}
    (z : ℕ × Sites D (.torus L) → ℝ) (g : Sites D (.torus L) → ℝ)
    (m : ℕ+) (x y : Sites D (.torus L)) (p : Paths m x)
    (hp : p.val (Fin.last m.val) = y) :
    g y + (∑ j : Fin m.val, (⨅ v, z (m.val - 1 - j.val, v))) ≤
      Hm (fun i (_ : Unit) => z i) m x g () := by
  classical
  let _ : NeZero L.val := ⟨by have := L.property; omega⟩
  let _ : Finite (Paths m x) := paths_finite
  let _ : Fintype (Paths m x) := Fintype.ofFinite _
  -- Bound the score of the selected path below by the layer minima.
  have hs : (∑ j : Fin m.val, (⨅ v, z (m.val - 1 - j.val, v))) ≤
      ∑ j : Fin m.val, z (m.val - 1 - j.val, p.val j.castSucc) := by
    apply Finset.sum_le_sum
    intro j _
    exact ciInf_le (Set.finite_range (fun v : Sites D (.torus L) => z (m.val - 1 - j.val, v))).bddBelow _
  have hpath : (∑ j : Fin m.val, z (m.val - 1 - j.val, p.val j.castSucc)) +
      g (p.val (Fin.last m.val)) ≤ Hm (fun i (_ : Unit) => z i) m x g () := by
    -- The passage maximum dominates the score of this particular path.
    unfold Hm
    exact Finset.le_sup' (fun p : Paths m x => (∑ j : Fin m.val, z (m.val - 1 - j.val, p.val j.castSucc)) + g (p.val (Fin.last m.val))) (Finset.mem_univ p)
  rw [hp] at hpath
  linarith

private theorem sum_reverse_window (f : ℕ → ℝ) (t q : ℕ) (hq : q ≤ t) :
    (∑ j : Fin q, f (t - q + (q - 1 - j.val))) =
      ∑ i ∈ Finset.Ico (t - q) t, f i := by
  change (∑ j : Fin q, (fun i : ℕ => f (t - q + (q - 1 - i))) j.val) = _
  rw [Fin.sum_univ_eq_sum_range (fun i => f (t - q + (q - 1 - i))) q, Finset.sum_Ico_eq_sum_range]
  have heq : t - (t - q) = q := by omega
  rw [heq]
  exact Finset.sum_range_reflect (fun i => f (t - q + i)) q

/-- The spatial width is at most the profile oscillation, as used in `thm:stat(b)`.
The oscillation is at most the sum of the last `q` layer ranges, as in `lem:span`,
using the exact-length reachability statement `exists_q_path`. -/
theorem deterministicWidth_le_noiseRange_of_deps
    (h_exists_q_path : ∀ (D : ℕ+) (L : TorusSize) (x y : Sites D (.torus L)),
      ∃ p : Paths (diameterSteps D L) x,
        p.val (Fin.last (diameterSteps D L).val) = y)
    {D : ℕ+} {L : TorusSize}
    (g : Sites D (.torus L) → ℝ) (t : ℕ) (ht : (diameterSteps D L).val ≤ t)
    (z : ℕ × Sites D (.torus L) → ℝ) :
    let h := deterministicHeight g t z
    width h ≤ (⨆ x, h x) - (⨅ x, h x) ∧
      (⨆ x, h x) - (⨅ x, h x) ≤ noiseRange t ht z := by
  classical
  let _ : NeZero L.val := ⟨by have := L.property; omega⟩
  let q := diameterSteps D L
  let past := deterministicHeight g (t - q.val) z
  let zs : ℕ × Sites D (.torus L) → ℝ := fun i => z (t - q.val + i.1, i.2)
  have hwindow (x : Sites D (.torus L)) :
      deterministicHeight g t z x = Hm (fun i (_ : Unit) => zs i) q x past () := by
    simpa only [deterministicHeight, past, zs, Hm] using
      (height_eq_Hm (fun i (w : ℕ × Sites D (.torus L) → ℝ) => w i)
        (fun _ => g) t q ht z x)
  obtain ⟨y, hy⟩ := exists_eq_ciSup_of_finite (f := past)
  let upper : ℝ := ∑ j : Fin q.val, (⨆ v, zs (q.val - 1 - j.val, v))
  let lower : ℝ := ∑ j : Fin q.val, (⨅ v, zs (q.val - 1 - j.val, v))
  -- Bound every height above and below using the same past maximizer.
  have hub (x : Sites D (.torus L)) : deterministicHeight g t z x ≤ (⨆ y, past y) + upper := by
    rw [hwindow]
    exact Hm_le_layer_sup zs past q x
  have hlb (x : Sites D (.torus L)) : (⨆ y, past y) + lower ≤ deterministicHeight g t z x := by
    obtain ⟨p, hp⟩ := h_exists_q_path D L x y
    rw [hwindow, ← hy]
    exact layer_inf_le_Hm zs past q x y p hp
  have hsup : (⨆ x, deterministicHeight g t z x) ≤ (⨆ y, past y) + upper := ciSup_le hub
  have hinf : (⨆ y, past y) + lower ≤ (⨅ x, deterministicHeight g t z x) := le_ciInf hlb
  -- Reverse the path indices to recover the chronological noise range.
  have hrange : upper - lower = noiseRange t ht z := by
    dsimp [upper, lower, zs, noiseRange, q]
    rw [← Finset.sum_sub_distrib]
    exact sum_reverse_window (fun i => (⨆ x, z (i, x)) - (⨅ x, z (i, x))) t (diameterSteps D L).val ht
  constructor
  · exact width_le_oscillation _
  · linarith

/-- The width is at most the profile oscillation, as used in `thm:stat(b)`; the
oscillation is at most the sum of the last q layer ranges by `lem:span`. -/
theorem deterministicWidth_le_noiseRange {D : ℕ+} {L : TorusSize}
    (g : Sites D (.torus L) → ℝ) (t : ℕ) (ht : (diameterSteps D L).val ≤ t)
    (z : ℕ × Sites D (.torus L) → ℝ) :
    let h := deterministicHeight g t z
    width h ≤ (⨆ x, h x) - (⨅ x, h x) ∧
      (⨆ x, h x) - (⨅ x, h x) ≤ noiseRange t ht z :=
  deterministicWidth_le_noiseRange_of_deps exists_q_path g t ht z

end VarianceBound.GrowthRoughness
