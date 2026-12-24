module

public import VarianceBound.GrowthRoughness.Frozen.Stationary.DeterministicHeight
public import Mathlib.Probability.IdentDistrib
public import VarianceBound.GrowthRoughness.Frozen.Stationary.NoiseLaw
import VarianceBound.GrowthRoughness.Frozen.Stationary.NoiseLawIid
import VarianceBound.GrowthRoughness.Proofs.HeightWindow
import VarianceBound.GrowthRoughness.Proofs.OrthantLaw

@[expose] public section

open VarianceBound.Fluctuation MeasureTheory ProbabilityTheory

namespace VarianceBound.GrowthRoughness

/-- In `thm:growth#flat-law`, the flat torus site has the law of the flat infinite origin. -/
theorem flat_height_identDistrib (D : ℕ+) (L : TorusSize)
    (f : ℝ → ℝ) (hf : LogConcaveDensity f) (t : ℕ) (ht : 1 ≤ t)
    (hL : 2 * t ≤ L.val) (x : Sites D (.torus L)) :
    IdentDistrib (fun z => deterministicHeight (D := D) (S := .torus L) 0 t z x)
      (fun z => deterministicHeight (D := D) (S := .infinite) 0 t z 0)
      (noiseLaw D (.torus L) f hf).val (noiseLaw D .infinite f hf).val := by
  let : IsProbabilityMeasure (noiseLaw D (.torus L) f hf).val := (noiseLaw D (.torus L) f hf).property
  let : IsProbabilityMeasure (noiseLaw D .infinite f hf).val := (noiseLaw D .infinite f hf).property
  -- A full time window is admissible on the torus.
  have hm : DensityWindow (.torus L) (⟨t, ht⟩ : ℕ+) := by
    change t ≤ L.val
    omega
  -- Compare each zero-reward passage time with its orthant representation.
  obtain ⟨b₁, hb₁, _, hzero₁, hlaw₁⟩ :=
    Hm_identDistrib_orthant (noiseLaw D (.torus L) f hf).val f hf
      (fun i z => z i) (noiseLaw_iid D (.torus L) f hf) ⟨t, ht⟩ hm x 0
  obtain ⟨b₂, hb₂, _, hzero₂, hlaw₂⟩ :=
    Hm_identDistrib_orthant (noiseLaw D .infinite f hf).val f hf
      (fun i z => z i) (noiseLaw_iid D .infinite f hf) ⟨t, ht⟩ trivial 0 0
  have hb : b₁ = b₂ := by
    funext z
    rw [hzero₁ 0 (by intro y; rfl), hzero₂ 0 (by intro y; rfl)]
  subst b₂
  -- The full-window representation identifies the heights with those passage times.
  have htor : (fun z => deterministicHeight (D := D) (S := .torus L) 0 t z x) =
      Hm (fun i z => z i) ⟨t, ht⟩ x 0 := by
    funext z
    simpa [deterministicHeight, height] using
      (height_eq_Hm (fun i z => z i) (fun _ => 0) t ⟨t, ht⟩ (le_refl t) z x)
  have hinf : (fun z => deterministicHeight (D := D) (S := .infinite) 0 t z 0) =
      Hm (fun i z => z i) ⟨t, ht⟩ 0 0 := by
    funext z
    simpa [deterministicHeight, height] using
      (height_eq_Hm (fun i z => z i) (fun _ => 0) t ⟨t, ht⟩ (le_refl t) z 0)
  rw [htor, hinf]
  exact hlaw₁.trans hlaw₂.symm

end VarianceBound.GrowthRoughness
