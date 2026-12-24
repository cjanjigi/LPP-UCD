module

public import VarianceBound.GrowthRoughness.Proofs.GeometryDefs
import VarianceBound.GrowthRoughness.Frozen.Stationary.NoiseLawIid
public import Mathlib.Probability.IdentDistrib
public import VarianceBound.GrowthRoughness.Frozen.Stationary.NoiseLaw
import VarianceBound.GrowthRoughness.Proofs.HeightMoments

@[expose] public section

open VarianceBound.Fluctuation MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal

namespace VarianceBound.GrowthRoughness

/-- The range in `thm:stat(b)` is square integrable, using the one-site moment
from `thm:growth#site-L2` and the finite layer oscillations. -/
theorem noiseRange_memLp (D : ℕ+) (L : TorusSize)
    (f : ℝ → ℝ) (hf : LogConcaveDensity f)
    (t : ℕ) (ht : (diameterSteps D L).val ≤ t) :
    MemLp (noiseRange t ht) 2 (noiseLaw D (.torus L) f hf).val := by
  classical
  let : NeZero L.val := ⟨by have := L.property; omega⟩
  let P := (noiseLaw D (.torus L) f hf).val
  -- Transfer the marginal moment to every time-site coordinate.
  have hη (i : ℕ × Sites D (.torus L)) : MemLp (fun z => z i) 2 P :=
    (noiseMarginal_memLp f hf).comp_measurePreserving ((noiseLaw_iid D (.torus L) f hf).2 i)
  -- Finite maxima and minima preserve square integrability.
  have hmax (i : ℕ) : MemLp (fun z => ⨆ x : Sites D (.torus L), z (i, x)) 2 P := by
    let F (x : Sites D (.torus L)) (z : ℕ × Sites D (.torus L) → ℝ) := z (i, x)
    have h : MemLp (Finset.univ.sup' Finset.univ_nonempty F) 2 P :=
      Finset.sup'_induction (p := fun X => MemLp X 2 P) Finset.univ_nonempty F
        (fun _ h _ h' => h.sup h') (fun x _ => hη (i, x))
    refine (memLp_congr_ae (ae_of_all P fun z => ?_)).1 h
    rw [Finset.sup'_apply, Finset.sup'_univ_eq_ciSup]
  have hmin (i : ℕ) : MemLp (fun z => ⨅ x : Sites D (.torus L), z (i, x)) 2 P := by
    let F (x : Sites D (.torus L)) (z : ℕ × Sites D (.torus L) → ℝ) := z (i, x)
    have h : MemLp (Finset.univ.inf' Finset.univ_nonempty F) 2 P :=
      Finset.inf'_induction (p := fun X => MemLp X 2 P) Finset.univ_nonempty F
        (fun _ h _ h' => h.inf h') (fun x _ => hη (i, x))
    refine (memLp_congr_ae (ae_of_all P fun z => ?_)).1 h
    rw [Finset.inf'_apply, Finset.inf'_univ_eq_ciInf]
  -- Sum the finitely many layer oscillations.
  exact memLp_finsetSum _ (fun i _ => (hmax i).sub (hmin i))

/-- The shifted range in `thm:stat(b)` is square integrable and has the reference block law. -/
theorem noiseRange_memLp_identDistrib (D : ℕ+) (L : TorusSize)
    (f : ℝ → ℝ) (hf : LogConcaveDensity f)
    (t : ℕ) (ht : (diameterSteps D L).val ≤ t) :
    let P := (noiseLaw D (.torus L) f hf).val
    MemLp (noiseRange t ht) 2 P ∧
      IdentDistrib (noiseRange t ht) (noiseRange (diameterSteps D L).val le_rfl) P P := by
  classical
  let : NeZero L.val := ⟨by have := L.property; omega⟩
  let P := (noiseLaw D (.torus L) f hf).val
  let q := (diameterSteps D L).val
  let B := Fin q × Sites D (.torus L)
  let idx (a : ℕ) (j : B) : ℕ × Sites D (.torus L) := (a + j.1.val, j.2)
  let V (a : ℕ) (z : ℕ × Sites D (.torus L) → ℝ) (j : B) := z (idx a j)
  have hinj (a : ℕ) : Function.Injective (idx a) := by
    intro ⟨i, x⟩ ⟨j, y⟩ h
    have hi : i = j := Fin.ext (Nat.add_left_cancel (congrArg Prod.fst h))
    have hx : x = y := congrArg Prod.snd h
    cases hi
    cases hx
    rfl
  have hind (a : ℕ) : iIndepFun (fun j z => V a z j) P :=
    (noiseLaw_iid D (.torus L) f hf).1.precomp (hinj a)
  have hmeas (a : ℕ) (j : B) : Measurable (fun z => V a z j) := measurable_pi_apply _
  -- Both blocks have the same finite product of one-site laws.
  have hlaw : IdentDistrib (V (t - q)) (V 0) P P := by
    refine ⟨(Measurable.of_eval fun j => hmeas _ j).aemeasurable,
      (Measurable.of_eval fun j => hmeas _ j).aemeasurable, ?_⟩
    rw [(hind (t - q)).map_fun_eq_pi_map (fun j => (hmeas _ j).aemeasurable),
      (hind 0).map_fun_eq_pi_map (fun j => (hmeas _ j).aemeasurable)]
    congr 1
    funext j
    exact ((noiseLaw_iid D (.torus L) f hf).2 (idx (t - q) j)).map_eq.trans
      (((noiseLaw_iid D (.torus L) f hf).2 (idx 0 j)).map_eq.symm)
  let R (v : B → ℝ) : ℝ :=
    ∑ i : Fin q, ((⨆ x : Sites D (.torus L), v (i, x)) -
      (⨅ x : Sites D (.torus L), v (i, x)))
  have hR : Measurable R := by
    apply Finset.measurable_sum
    intro i _
    exact (Measurable.iSup fun x => measurable_pi_apply (i, x)).sub
      (Measurable.iInf fun x => measurable_pi_apply (i, x))
  have hblock (a : ℕ) (z : ℕ × Sites D (.torus L) → ℝ) :
      R (V a z) = ∑ i ∈ Finset.Ico a (a + q),
        ((⨆ x : Sites D (.torus L), z (i, x)) -
          (⨅ x : Sites D (.torus L), z (i, x))) := by
    rw [Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel_left, ← Fin.sum_univ_eq_sum_range]
  refine ⟨noiseRange_memLp D L f hf t ht, ?_⟩
  have h := hlaw.comp hR
  convert h using 1 <;> funext z
  · simp only [Function.comp_def, hblock, q, noiseRange, Nat.sub_add_cancel ht]
  · simp only [Function.comp_def, hblock, q, noiseRange, Nat.zero_add, Nat.sub_self]

end VarianceBound.GrowthRoughness
