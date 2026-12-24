module

public import VarianceBound.GrowthRoughness.Frozen.Setting.Height
public import VarianceBound.GrowthRoughness.Frozen.Setting.Hm
import all VarianceBound.GrowthRoughness.Frozen.Setting.Hm
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.PNat.Basic

@[expose] public section

namespace VarianceBound.GrowthRoughness

/-- The first backward step of the passage representation, from `rec`. -/
theorem height_window_first_step {Ω : Type*} {D : ℕ+} {S : Substrate}
    (η : ℕ × Sites D S → Ω → ℝ) (h₀ : Ω → Sites D S → ℝ)
    (t : ℕ) (ω : Ω) (x : Sites D S) :
    height η h₀ (t + 1) ω x =
      η (t, x) ω + (Aplus D S).sup' (Aplus_nonempty D S)
        (fun a => height η h₀ t ω (x + a)) := by
  -- Unfold the recursion and its one-step update.
  rfl

private noncomputable def pathScore {D : ℕ+} {S : Substrate}
    (z : ℕ × Sites D S → ℝ) (g : Sites D S → ℝ)
    (m : ℕ) (p : Fin (m + 1) → Sites D S) : ℝ :=
  (∑ j : Fin m, z (m - 1 - j.val, p j.castSucc)) + g (p (Fin.last m))

private theorem pathScore_le_Hm {Ω : Type*} {D : ℕ+} {S : Substrate}
    (η : ℕ × Sites D S → Ω → ℝ) (g : Sites D S → ℝ) (ω : Ω)
    {m : ℕ+} {x : Sites D S} (p : Paths m x) :
    pathScore (fun i => η i ω) g m.val p.val ≤ Hm η m x g ω := by
  let : Finite (Paths m x) := paths_finite
  let : Fintype (Paths m x) := Fintype.ofFinite _
  unfold Hm
  exact Finset.le_sup' (fun p => pathScore (fun i => η i ω) g m.val p.val)
    (Finset.mem_univ p)

private theorem exists_pathScore_eq_Hm {Ω : Type*} {D : ℕ+} {S : Substrate}
    (η : ℕ × Sites D S → Ω → ℝ) (g : Sites D S → ℝ) (m : ℕ+) (ω : Ω) (x : Sites D S) :
    ∃ p : Paths m x, Hm η m x g ω = pathScore (fun i => η i ω) g m.val p.val := by
  unfold Hm
  generalize_proofs _ hnonempty
  obtain ⟨p, _, hp⟩ :=
    Finset.exists_mem_eq_sup' hnonempty
      (fun p : Paths m x => pathScore (fun i => η i ω) g m.val p.val)
  exact ⟨p, hp⟩

private theorem Hm_one {Ω : Type*} {D : ℕ+} {S : Substrate}
    (η : ℕ × Sites D S → Ω → ℝ) (g : Sites D S → ℝ) (ω : Ω) (x : Sites D S) :
    Hm η 1 x g ω =
      η (0, x) ω + (Aplus D S).sup' (Aplus_nonempty D S) (fun a => g (x + a)) := by
  have hscore (p : Paths 1 x) :
      pathScore (fun i => η i ω) g 1 p.val = η (0, x) ω + g (p.val (Fin.last 1)) := by
    let vertices : Fin (1 + 1) → Sites D S := p.val
    change pathScore (fun i => η i ω) g 1 vertices = η (0, x) ω + g (vertices (Fin.last 1))
    unfold pathScore
    rw [Fin.sum_univ_one]
    exact congrArg (fun y => η (0, y) ω + g (vertices (Fin.last 1))) p.property.1
  apply le_antisymm
  · -- Each one-step path ends at an allowed predecessor.
    unfold Hm
    apply Finset.sup'_le
    intro p _
    obtain ⟨a, ha, hstep⟩ := p.property.2 (0 : Fin 1)
    change p.val (Fin.last 1) = p.val 0 + a at hstep
    rw [p.property.1] at hstep
    change pathScore (fun i => η i ω) g 1 p.val ≤ _
    rw [hscore, hstep]
    exact add_le_add_right (Finset.le_sup' (fun a => g (x + a)) ha) _
  · -- A maximizing predecessor gives an allowed one-step path.
    obtain ⟨a, ha, hmax⟩ := Finset.exists_mem_eq_sup' (Aplus_nonempty D S)
      (fun a => g (x + a))
    let p : Paths 1 x :=
      ⟨Fin.cons x (fun _ => x + a), Fin.cons_zero _ _, fun j => by
        change Fin 1 at j
        rw [Subsingleton.elim j 0]
        exact ⟨a, ha, rfl⟩⟩
    rw [hmax, ← show p.val (Fin.last 1) = x + a from rfl, ← hscore p]
    exact pathScore_le_Hm η g ω p

private theorem pathScore_succ {D : ℕ+} {S : Substrate}
    (z : ℕ × Sites D S → ℝ) (g : Sites D S → ℝ)
    (m : ℕ) (p : Fin (m + 1 + 1) → Sites D S) :
    pathScore z g (m + 1) p = z (m, p 0) + pathScore z g m (Fin.tail p) := by
  unfold pathScore
  -- Separate the first summand, and keep the tail's final vertex for the reward.
  rw [Fin.sum_univ_succ]
  simp only [Nat.add_sub_cancel, Fin.val_zero, Nat.sub_zero, Fin.val_succ, Fin.castSucc_succ,
    Fin.castSucc_zero, Fin.tail, Fin.succ_last, add_assoc, Nat.sub_add_eq, Nat.sub_right_comm m]

private theorem Hm_succ {Ω : Type*} {D : ℕ+} {S : Substrate}
    (η : ℕ × Sites D S → Ω → ℝ) (g : Sites D S → ℝ)
    (m : ℕ+) (ω : Ω) (x : Sites D S) :
    Hm η (m + 1) x g ω =
      η (m.val, x) ω + (Aplus D S).sup' (Aplus_nonempty D S)
        (fun a => Hm η m (x + a) g ω) := by
  apply le_antisymm
  · -- Split a full path into its first step and the remaining path.
    conv_lhs => unfold Hm
    apply Finset.sup'_le
    intro p _
    obtain ⟨a, ha, hfirst⟩ := p.property.2 (0 : Fin (m.val + 1))
    change p.val (0 : Fin (m.val + 1)).succ = p.val 0 + a at hfirst
    rw [p.property.1] at hfirst
    let q : Paths m (x + a) := ⟨Fin.tail p.val, hfirst, fun j => p.property.2 j.succ⟩
    have hsplit : pathScore (fun i => η i ω) g (m.val + 1) p.val =
        η (m.val, x) ω + pathScore (fun i => η i ω) g m.val q.val := by
      refine (pathScore_succ (fun i => η i ω) g m.val p.val).trans ?_
      exact congrArg (fun y => η (m.val, y) ω + pathScore (fun i => η i ω) g m.val q.val)
        p.property.1
    have htail : pathScore (fun i => η i ω) g m.val q.val ≤ Hm η m (x + a) g ω :=
      pathScore_le_Hm η g ω q
    change pathScore (fun i => η i ω) g (m.val + 1) p.val ≤ _
    rw [hsplit]
    exact add_le_add_right (htail.trans (Finset.le_sup' (fun a => Hm η m (x + a) g ω) ha)) _
  · -- Prepend a maximizing first step to a maximizing tail.
    obtain ⟨a, ha, hmax⟩ := Finset.exists_mem_eq_sup' (Aplus_nonempty D S)
      (fun a => Hm η m (x + a) g ω)
    obtain ⟨q, hq⟩ := exists_pathScore_eq_Hm η g m ω (x + a)
    let p : Paths (m + 1) x :=
      ⟨Fin.cons x q.val, Fin.cons_zero _ _, Fin.cases
        ⟨a, ha, q.property.1⟩ (fun j => q.property.2 j)⟩
    have hsplit : pathScore (fun i => η i ω) g (m.val + 1) p.val =
        η (m.val, x) ω + pathScore (fun i => η i ω) g m.val q.val := by
      change pathScore (fun i => η i ω) g (m.val + 1) (Fin.cons x q.val) = _
      rw [pathScore_succ]
      simp only [Fin.cons_zero, Fin.tail_cons]
    rw [hmax, hq, ← hsplit]
    exact pathScore_le_Hm η g ω p

/-- The passage representation `var` gives the height at time t by scoring the
last m noise layers and using the height at time t − m as the terminal reward. -/
theorem height_eq_Hm {Ω : Type*} {D : ℕ+} {S : Substrate}
    (η : ℕ × Sites D S → Ω → ℝ) (h₀ : Ω → Sites D S → ℝ) (t : ℕ) (m : ℕ+)
    (hmt : m.val ≤ t) (ω : Ω) (x : Sites D S) :
    height η h₀ t ω x = Hm (fun i => η (t - m.val + i.1, i.2)) m x
      (height η h₀ (t - m.val) ω) ω := by
  induction m using PNat.recOn generalizing t x with
  | one =>
    -- For a single layer, the path maximum is exactly one update.
    change 1 ≤ t at hmt
    obtain ⟨t, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : t ≠ 0)
    rw [height_window_first_step, Hm_one]
    rfl
  | succ m ih =>
    -- The remaining m layers start at the same time as the full window.
    change m.val + 1 ≤ t at hmt
    obtain ⟨t, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : t ≠ 0)
    have hmt' : m.val ≤ t := by omega
    have hstart : t + 1 - (m + 1).val = t - m.val := Nat.succ_sub_succ_eq_sub _ _
    rw [height_window_first_step, Hm_succ, hstart, Nat.sub_add_cancel hmt']
    simp only [← ih t hmt']

end VarianceBound.GrowthRoughness
