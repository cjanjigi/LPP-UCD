module

public import VarianceBound.Fluctuation.Frozen.Setting.Vertex
public import VarianceBound.Fluctuation.Frozen.Setting.Path
public import VarianceBound.Fluctuation.Frozen.Setting.PathEndpoint
public import VarianceBound.Fluctuation.Frozen.Setting.Reward
public import VarianceBound.Fluctuation.Frozen.Setting.PathWeight
public import VarianceBound.Fluctuation.Frozen.Setting.F
public import VarianceBound.Proofs.Setting.PathFinite
import all VarianceBound.Proofs.Setting.PathGeometry

@[expose] public section

open MeasureTheory ProbabilityTheory

namespace VarianceBound.Fluctuation

private theorem admitted_nonempty {d n : ℕ} (b : Reward d n) (hb : ∃ z, b z ≠ ⊥) :
    Nonempty {π : Path (0 : Vertex d) n // b π.endpoint ≠ ⊥} := by
  -- A finite-reward endpoint is reachable from the origin.
  obtain ⟨z, hz⟩ := hb
  obtain ⟨π, hπ⟩ := path_exists (x := (0 : Vertex d)) (y := z.val)
    (fun i => Nat.zero_le (z.val i)) (by simpa [level] using z.property)
  exact ⟨⟨π, by rwa [show π.endpoint = z from Subtype.ext hπ]⟩⟩

/-- The time F in `F-reward`, coerced to ℝ ∪ {−∞}, attains and dominates the scores
of all n-step paths from the origin. -/
theorem F_isGreatest_provider {Ω : Type*} {d n : ℕ} (ω : (_x : Vertex d) → (_a : Ω) → ℝ)
    (b : Reward d n) (hb : ∃ z, b z ≠ ⊥) (a : Ω) :
    IsGreatest (Set.range fun π : Path (0 : Vertex d) n =>
      (pathWeight ω π a : WithBot ℝ) + b π.endpoint) (F ω b hb a : WithBot ℝ) := by
  let Admitted := {π : Path (0 : Vertex d) n // b π.endpoint ≠ ⊥}
  let : Finite (Path (0 : Vertex d) n) := Path.finite_provider
  let : Nonempty Admitted := admitted_nonempty b hb
  let score (π : Admitted) := pathWeight ω π.val a + (b π.val.endpoint).unbot π.property
  have hmax : IsGreatest (Set.range score) (F ω b hb a) :=
    (Set.range_nonempty _).isGreatest_csSup (Set.finite_range _)
  constructor
  · -- An admitted path attains the real maximum and has the same score in WithBot ℝ.
    obtain ⟨π, hπ⟩ := hmax.1
    exact ⟨π.val, by rw [← hπ]; simp only [score, WithBot.coe_add, WithBot.coe_unbot]⟩
  · rintro _ ⟨π, rfl⟩
    change (pathWeight ω π a : WithBot ℝ) + b π.endpoint ≤ _
    by_cases h : b π.endpoint = ⊥
    · -- Excluded paths have bottom score.
      rw [h, WithBot.add_bot]
      exact bot_le
    · -- Compare the admitted path's real score with the real maximum.
      rw [← WithBot.coe_unbot (b π.endpoint) h, ← WithBot.coe_add, WithBot.coe_le_coe]
      exact hmax.2 (Set.mem_range_self (⟨π, h⟩ : Admitted))

end VarianceBound.Fluctuation
