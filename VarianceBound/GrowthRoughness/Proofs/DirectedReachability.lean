module

public import VarianceBound.GrowthRoughness.Proofs.GeometryDefs
public import VarianceBound.GrowthRoughness.Frozen.Setting.Paths
public import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Pi

@[expose] public section

open scoped BigOperators

namespace VarianceBound.GrowthRoughness

/-- Each coordinate residue uses at most L − 1 steps, as in `diam#reach`. -/
theorem reach_residue_le (L : TorusSize) (a : ZMod L.val) : a.val ≤ L.val - 1 := by
  let : NeZero L.val := ⟨by have := L.property; omega⟩
  have h := ZMod.val_lt a
  omega

/-- The radius in `diam` yields a path of exactly q steps between any two sites.
The length `diameterSteps` comes from the definitions. -/
theorem exists_q_path (D : ℕ+) (L : TorusSize) (x y : Sites D (.torus L)) :
    ∃ p : Paths (diameterSteps D L) x, p.val (Fin.last (diameterSteps D L).val) = y := by
  classical
  let : NeZero L.val := ⟨by have := L.property; omega⟩
  let q := (diameterSteps D L).val
  -- Take the nonnegative residue of the required displacement in each coordinate.
  let r (i : Fin D.val) := (y i - x i).val
  have hr (i : Fin D.val) : r i ≤ L.val - 1 := reach_residue_le L (y i - x i)
  -- Concatenate one block of positive unit steps for each coordinate.
  let block (i : Fin D.val) := List.replicate (r i) (basisStep D (.torus L) i)
  let moves := (List.finRange D.val).flatMap block
  have hmovesLength : moves.length ≤ q := by
    change ((List.finRange D.val).flatMap block).length ≤ D.val * (L.val - 1)
    simp only [List.length_flatMap, block, List.length_replicate, ← Fin.sum_univ_def]
    calc
      ∑ i, r i ≤ ∑ _i : Fin D.val, (L.val - 1) := Finset.sum_le_sum fun i _ => hr i
      _ = D.val * (L.val - 1) := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, Nat.nsmul_eq_mul]
  have hmovesSum : moves.sum = fun i => y i - x i := by
    change ((List.finRange D.val).flatMap block).sum = _
    simp only [List.flatMap_def, List.sum_flatten, List.map_map, Function.comp_def,
      block, List.sum_replicate, ← Fin.sum_univ_def]
    funext k
    rw [Fintype.sum_apply, Finset.sum_eq_single k]
    · change r k • (basisStep D (.torus L) k k) = _
      simp only [basisStep, Pi.single_eq_same, nsmul_eq_mul, mul_one, r,
        ZMod.natCast_zmod_val]
    · intro i _ hik
      change r i • (basisStep D (.torus L) i k) = 0
      simp only [basisStep, Pi.single_eq_of_ne hik.symm, nsmul_zero]
    · exact fun hk => (hk (Finset.mem_univ k)).elim
  -- Append exactly the number of stays needed to fill the q-step block.
  let steps := moves ++ List.replicate (q - moves.length) 0
  have hstepsLength : steps.length = q := by
    simp only [steps, List.length_append, List.length_replicate,
      Nat.add_sub_of_le hmovesLength]
  have hstepsSum : steps.sum = fun i => y i - x i := by
    simp only [steps, List.sum_append, List.sum_replicate, nsmul_zero, add_zero, hmovesSum]
  have hstepsAllowed (a : Sites D (.torus L)) (ha : a ∈ steps) : a ∈ Aplus D (.torus L) := by
    let : DecidableEq (Sites D (.torus L)) := Classical.decEq _
    rcases List.mem_append.mp ha with hmove | hstay
    · obtain ⟨i, _, hi⟩ := List.mem_flatMap.mp hmove
      rw [List.eq_of_mem_replicate hi, Aplus]
      exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ i))
    · rw [List.eq_of_mem_replicate hstay, Aplus]
      exact Finset.mem_insert_self _ _
  -- Each prefix gives the corresponding vertex, from x to y.
  let path (j : Fin (q + 1)) : Sites D (.torus L) := x + (steps.take j.val).sum
  have hstart : path 0 = x := by
    change x + (steps.take 0).sum = x
    simp only [List.take_zero, List.sum_nil, add_zero]
  have hadjacent (j : Fin q) :
      ∃ a ∈ Aplus D (.torus L), path j.succ = path j.castSucc + a := by
    have hj : j.val < steps.length := by rw [hstepsLength]; exact j.isLt
    refine ⟨steps[j.val], hstepsAllowed _ (List.getElem_mem hj), ?_⟩
    change x + (steps.take (j.val + 1)).sum = x + (steps.take j.val).sum + steps[j.val]
    rw [List.take_succ_eq_append_getElem hj, List.sum_append, List.sum_singleton, add_assoc]
  have hend : path (Fin.last q) = y := by
    change x + (steps.take q).sum = y
    rw [List.take_of_length_le hstepsLength.le, hstepsSum]
    funext i
    exact (add_comm (x i) (y i - x i)).trans (sub_add_cancel (y i) (x i))
  exact ⟨⟨path, hstart, hadjacent⟩, hend⟩

end VarianceBound.GrowthRoughness
