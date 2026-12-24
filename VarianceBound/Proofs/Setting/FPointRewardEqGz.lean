module

public import VarianceBound.Fluctuation.Frozen.Setting.Vertex
public import VarianceBound.Fluctuation.Frozen.Setting.LevelVertex
public import VarianceBound.Fluctuation.Frozen.Setting.F
public import VarianceBound.Fluctuation.Frozen.Setting.PointReward
public import VarianceBound.Proofs.Setting.PointRewardFinite
public import VarianceBound.Fluctuation.Frozen.Setting.Gz
public import VarianceBound.Proofs.Setting.FIsGreatest
public import VarianceBound.Proofs.Setting.GIsGreatest
public import VarianceBound.Fluctuation.Frozen.Setting.G
public import VarianceBound.Fluctuation.Frozen.Setting.PathEndpoint
public import VarianceBound.Fluctuation.Frozen.Setting.PathsTo
public import VarianceBound.Fluctuation.Frozen.Setting.PathWeight

@[expose] public section

open MeasureTheory ProbabilityTheory

namespace VarianceBound.Fluctuation

/-- The identification in `F-reward` of F for the single-endpoint reward with G_z of `G`. -/
theorem F_pointReward_eq_Gz_provider {Ω : Type*} {d n : ℕ} (ω : (_x : Vertex d) → (_a : Ω) → ℝ)
    (z : LevelVertex d n) :
    F ω (pointReward z) (pointReward_finite_provider z) = Gz ω z.val := by
  classical
  obtain ⟨z, rfl⟩ := z
  funext a
  have hF := F_isGreatest_provider ω (pointReward ⟨z, rfl⟩)
    ⟨⟨z, rfl⟩, by simp [pointReward]⟩ a
  have hG := G_isGreatest_provider ω 0 z (fun i => Nat.zero_le (z i)) a
  change _ = G ω 0 z (fun i => Nat.zero_le (z i)) a
  apply le_antisymm
  · -- An attaining reward path has finite score, so it ends at z and earns zero reward.
    obtain ⟨π, hπ⟩ := hF.1
    have he : π.endpoint = ⟨z, rfl⟩ := by
      by_contra hn
      simp [pointReward, hn] at hπ
    have hp : pathWeight ω π a = F ω (pointReward ⟨z, rfl⟩)
        ⟨⟨z, rfl⟩, by simp [pointReward]⟩ a := by
      simpa [pointReward, he] using hπ
    rw [← hp]
    let ρ : PathsTo 0 z (fun i => Nat.zero_le (z i)) := ⟨π, congrArg Subtype.val he⟩
    exact hG.2 (Set.mem_range_self ρ)
  · -- Every path to z earns zero reward in the all-path maximum.
    obtain ⟨π, hπ⟩ := hG.1
    change pathWeight ω π.val a = _ at hπ
    have he : π.val.endpoint = ⟨z, rfl⟩ := Subtype.ext π.property
    have hs := hF.2 (Set.mem_range_self π.val)
    change (pathWeight ω π.val a : WithBot ℝ) + pointReward ⟨z, rfl⟩ π.val.endpoint ≤ _ at hs
    rw [show pointReward ⟨z, rfl⟩ π.val.endpoint = ((0 : ℝ) : WithBot ℝ) by
      simp [pointReward, he], ← WithBot.coe_add, WithBot.coe_le_coe, add_zero, hπ] at hs
    exact hs

end VarianceBound.Fluctuation
