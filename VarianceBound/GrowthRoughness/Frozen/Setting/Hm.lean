module

public import VarianceBound.Fluctuation.Frozen.Results.DecayExponent
public import VarianceBound.Fluctuation.Frozen.Results.HasDensityBound
public import VarianceBound.Fluctuation.Frozen.Results.DensityNormPosFinite
public import VarianceBound.GrowthRoughness.Frozen.Setting.Substrate
public import VarianceBound.GrowthRoughness.Frozen.Setting.Sites
public import VarianceBound.GrowthRoughness.Frozen.Setting.SitesAdd
public import VarianceBound.GrowthRoughness.Frozen.Setting.SitesZero
public import VarianceBound.GrowthRoughness.Frozen.Setting.Aplus
public import VarianceBound.GrowthRoughness.Frozen.Setting.Paths
public import VarianceBound.GrowthRoughness.Frozen.Setting.PathsFinite

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace VarianceBound.GrowthRoughness

open VarianceBound.Fluctuation

/-- The passage height H_m^g(x) in `Hm`, with only j < m scored and g at the endpoint. -/
@[no_expose] noncomputable def Hm {Ω : Type*} {D : ℕ+} {S : Substrate}
    (η : (ℕ × Sites D S) → Ω → ℝ) (m : ℕ+) (x : Sites D S)
    (g : Sites D S → ℝ) : Ω → ℝ := by
  classical
  letI : Finite (Paths (D := D) (S := S) m x) := paths_finite (D := D) (S := S) (m := m) (x := x)
  letI := Fintype.ofFinite (Paths (D := D) (S := S) m x)
  -- The path staying at x witnesses that the maximum is over a nonempty set.
  let stay : Paths (D := D) (S := S) m x :=
    ⟨fun _ => x, rfl, fun _ => ⟨0, Finset.mem_insert_self .., by
      cases S with
      | infinite => exact (add_zero (M := Fin (D : ℕ) → ℤ) x).symm
      | torus L => exact (add_zero (M := Fin (D : ℕ) → ZMod (L : ℕ)) x).symm⟩⟩
  exact fun ω => Finset.univ.sup' ⟨stay, Finset.mem_univ stay⟩
    (fun p => (∑ j : Fin (m : ℕ), η ((m : ℕ) - 1 - j.val, p.val j.castSucc) ω) + g (p.val (Fin.last m)))

end VarianceBound.GrowthRoughness
