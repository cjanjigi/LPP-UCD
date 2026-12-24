module

public import VarianceBound.Common.Lattice
import VarianceBound.Proofs.Setting.PathGeometry

@[expose] public section

namespace VarianceBound.Fluctuation

/-- The coordinate-step encoding determines a path, as in `path-finite`.
This parallels the private encoding in `VarianceBound.Proofs.Setting.PathFinite`. -/
theorem path_code {d : ℕ} (x : Vertex d) (n : ℕ) :
    ∃ code : Path x n → (Fin n → Fin d), Function.Injective code := by
  classical
  let code : Path x n → Fin n → Fin d := fun π j => Classical.choose (π.step j)
  refine ⟨code, ?_⟩
  intro π ρ h
  -- Recover each vertex from the start and the preceding step.
  have vertices (j : Fin (n + 1)) : π.vertex j = ρ.vertex j := by
    induction j using Fin.induction with
    | zero => rw [π.start, ρ.start]
    | succ j ih =>
      have hs := congrFun h j
      calc
        π.vertex j.succ = π.vertex j.castSucc + Pi.single (code π j) 1 :=
          Classical.choose_spec (π.step j)
        _ = ρ.vertex j.castSucc + Pi.single (code ρ j) 1 := by rw [ih, hs]
        _ = ρ.vertex j.succ := (Classical.choose_spec (ρ.step j)).symm
  cases π
  cases ρ
  congr
  exact funext vertices

/-- The level of a path vertex is its starting level plus its index (`path-level`). -/
theorem path_level {d n : ℕ} {x : Vertex d} (π : Path x n) (j : Fin (n+1)) :
    level (π.vertex j) = level x + j.val := level_vertex π j

/-- The coordinate box contains at most `(n+1)^d` vertices (`path-count`). -/
theorem vertex_count {d n : ℕ} : Nat.card (BoxVertex d n) ≤ (n+1)^d := by
  classical
  let f : BoxVertex d n → (Fin d → Fin (n+1)) :=
    fun x i => ⟨x.val i, Nat.lt_succ_of_le (x.property i)⟩
  have hf : Function.Injective f := by
    intro x y h
    exact Subtype.ext (funext fun i => congrArg Fin.val (congrFun h i))
  simpa using Nat.card_le_card_of_injective f hf

end VarianceBound.Fluctuation
