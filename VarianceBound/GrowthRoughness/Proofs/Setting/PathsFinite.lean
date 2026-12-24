module

public import VarianceBound.GrowthRoughness.Frozen.Setting.Substrate
public import VarianceBound.GrowthRoughness.Frozen.Setting.Sites
public import VarianceBound.GrowthRoughness.Frozen.Setting.SitesAdd
public import VarianceBound.GrowthRoughness.Frozen.Setting.Aplus
public import VarianceBound.GrowthRoughness.Frozen.Setting.Paths

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace VarianceBound.GrowthRoughness

open VarianceBound.Fluctuation

/-- The path maximum in `Hm` is over finitely many length-m paths. -/
theorem paths_finite_provider {D : ℕ+} {S : Substrate} {m : ℕ+} {x : Sites D S} :
    Finite (Paths (D := D) (S := S) m x) := by
  classical
  -- The differences of successive sites determine the path because its start is fixed.
  exact Finite.of_injective
    (fun p (j : Fin (m : ℕ)) =>
      (⟨(p.property.2 j).choose, (p.property.2 j).choose_spec.1⟩ : {a // a ∈ Aplus D S}))
    (by
      intro p q heq
      apply Subtype.ext
      funext j
      induction j using Fin.induction with
      | zero => exact p.property.1.trans q.property.1.symm
      | succ j ih =>
        exact (p.property.2 j).choose_spec.2.trans
          ((congrArg₂ (· + ·) ih (congrArg Subtype.val (congrFun heq j))).trans
            (q.property.2 j).choose_spec.2.symm))

end VarianceBound.GrowthRoughness
