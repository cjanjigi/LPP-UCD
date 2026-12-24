module

public import VarianceBound.GrowthRoughness.Proofs.GeometryDefs
public import Mathlib.Order.CompletePartialOrder
public import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Int.Interval

@[expose] public section

namespace VarianceBound.GrowthRoughness

/-- The coordinate bound used in `far` holds for every coordinate of a scored displacement. -/
theorem scoredBall_coordinate_bound {D : ℕ+} {S : Substrate} (m : ℕ+)
    (x z : Sites D S) (hz : z ∈ scoredBall m x) :
    ∃ v : Fin (D : ℕ) → ℤ, (∀ i, (v i).natAbs ≤ m.val - 1) ∧
      z = x + signedOffset D S v := by
  obtain ⟨v, hv, rfl⟩ := hz
  refine ⟨v, ?_, rfl⟩
  intro i
  exact (Finset.single_le_sum (f := fun j : Fin (D : ℕ) => (v j).natAbs)
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)).trans hv

/-- The scored-site envelopes of a far pair in `far` are disjoint. -/
theorem far_disjoint {D : ℕ+} {L : TorusSize} (m : ℕ+) (x y : Sites D (.torus L))
    (hxy : far m x y) : Disjoint (scoredBall m x) (scoredBall m y) := by
  refine Set.disjoint_left.mpr ?_
  intro z hzx hzy
  -- A common scored site gives two offsets bounded in the first coordinate.
  obtain ⟨v, hv, hx⟩ := scoredBall_coordinate_bound m x z hzx
  obtain ⟨w, hw, hy⟩ := scoredBall_coordinate_bound m y z hzy
  let i : Fin (D : ℕ) := ⟨0, D.property⟩
  have hfirst : x i + (v i : ZMod L.val) = y i + (w i : ZMod L.val) :=
    congrFun (hx.symm.trans hy) i
  -- Subtract the offsets to obtain a short displacement from x to y.
  have hdiff : y i = x i + ((v i - w i : ℤ) : ZMod L.val) := by
    rw [Int.cast_sub, ← add_sub_assoc, hfirst, add_sub_cancel_right]
  have hbound : (v i - w i).natAbs ≤ 2 * m.val - 1 := calc
    (v i - w i).natAbs ≤ (v i).natAbs + (w i).natAbs := Int.natAbs_sub_le _ _
    _ ≤ (m.val - 1) + (m.val - 1) := Nat.add_le_add (hv i) (hw i)
    _ ≤ 2 * m.val - 1 := by omega
  exact hxy ⟨v i - w i, hbound, hdiff⟩

/-- The cyclic neighborhood count in `far` comes from reducing integer offsets modulo L. -/
theorem cyclicNear_card (L : TorusSize) (r : ℕ) (x : ZMod L.val) :
    Nat.card {y : ZMod L.val // cyclicNear r x y} ≤ 2 * r + 1 := by
  -- The offsets in [-r, r] map onto the cyclic neighborhood.
  let f : Set.Icc (-(r : ℤ)) (r : ℤ) → {y : ZMod L.val // cyclicNear r x y} :=
    fun a => ⟨x + (a.val : ZMod L.val), a.val, by
      have ha := Set.mem_Icc.mp a.property
      omega, rfl⟩
  have hf : Function.Surjective f := by
    intro y
    obtain ⟨a, ha, hya⟩ := y.property
    have haIcc : a ∈ Set.Icc (-(r : ℤ)) (r : ℤ) :=
      Set.mem_Icc.mpr ⟨by omega, by omega⟩
    exact ⟨⟨a, haIcc⟩, Subtype.ext hya.symm⟩
  -- The interval has 2r + 1 offsets, so its image has at most that many sites.
  have hcard : Nat.card (Set.Icc (-(r : ℤ)) (r : ℤ)) = 2 * r + 1 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_Icc, Int.card_Icc]
    omega
  exact (Nat.card_le_card_of_surjective f hf).trans_eq hcard

end VarianceBound.GrowthRoughness
