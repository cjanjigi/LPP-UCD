module

public import VarianceBound.Analysis.LogConcavity
public import VarianceBound.Common.Basic
import Mathlib.Analysis.Convex.Measure
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Topology.Separation.CompletelyRegular
import VarianceBound.Analysis.MarginalFinite

@[expose] public section

open MeasureTheory Set Filter Metric
open scoped ENNReal NNReal Topology

namespace VarianceBound

local notation "LC" => LogConcave₀

variable {I : Type*} [Fintype I]

/-- In the argument at `eq:peak`, a positive-volume strict superlevel contains
an interior ball, and its positive height bounds its volume by the total mass. -/
private theorem exists_superlevel_ball (p : PDF (V I)) (hl : LC p)
    (hfinite : ∀ x, p x < ⊤) :
    ∃ m : ℝ, 0 < m ∧ ∃ z : V I, ∃ r : ℝ, 0 < r ∧
      ball z r ⊆ {x | ENNReal.ofReal m < p x} ∧
      volume {x | ENNReal.ofReal m < p x} < ⊤ := by
  -- Countably many positive levels cover the positive-mass support.
  let S (n : ℕ) : Set (V I) := {x | ENNReal.ofReal (1 / (n + 1 : ℝ)) < p x}
  have hcover : (⋃ n, S n) = Function.support p.density := by
    ext x
    rw [Set.mem_iUnion, Function.mem_support]
    constructor
    · rintro ⟨n, hn⟩
      exact (zero_le.trans_lt hn).ne'
    · intro hx
      have hxpos := ENNReal.toReal_pos hx (hfinite x).ne
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt hxpos
      exact ⟨n, ((ENNReal.ofReal_lt_ofReal_iff hxpos).mpr hn).trans_eq
        (ENNReal.ofReal_toReal (hfinite x).ne)⟩
  have hsupport : 0 < volume (Function.support p.density) := by
    apply (lintegral_pos_iff_support p.measurable_density).mp
    rw [show (∫⁻ x, p.density x) = 1 from p.unit_mass]
    exact zero_lt_one
  have hunion : volume (⋃ n, S n) ≠ 0 := hcover.symm ▸ hsupport.ne'
  obtain ⟨n, hn⟩ := exists_measure_pos_of_not_measure_iUnion_null hunion
  let m : ℝ := 1 / (n + 1 : ℝ)
  have hm : 0 < m := by positivity
  have hconvex : Convex ℝ (S n) := lc_levels hl (ENNReal.ofReal m)
  -- The frontier of a convex set has volume zero, leaving an interior point.
  have hinterior : (interior (S n)).Nonempty := by
    by_contra! h
    have hsub : S n ⊆ frontier (S n) := by
      rw [frontier, h, sdiff_empty]
      exact subset_closure
    exact hn.ne' (measure_mono_null hsub (hconvex.addHaar_frontier volume))
  obtain ⟨z, hz⟩ := hinterior
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hz)
  -- Markov's inequality bounds the strict level by the mass divided by its height.
  have hvol : volume (S n) < ⊤ := calc
    _ ≤ LInt p.density / ENNReal.ofReal m :=
      (measure_mono (show S n ⊆ {x | ENNReal.ofReal m ≤ p x} from
        fun x hx => show ENNReal.ofReal m ≤ p x from le_of_lt hx)).trans
        (meas_ge_le_lintegral_div p.measurable_density.aemeasurable
          (ENNReal.ofReal_pos.mpr hm).ne' ENNReal.ofReal_ne_top)
    _ < ⊤ := by
      rw [p.unit_mass]
      exact ENNReal.div_lt_top ENNReal.one_ne_top (ENNReal.ofReal_pos.mpr hm).ne'
  exact ⟨m, hm, z, r, hr, hball, hvol⟩

/-- The finite-volume step at `eq:peak`. An unbounded convex set containing
a ball would also contain infinitely many disjoint midpoint balls of equal volume. -/
private theorem superlevel_subset_ball {S : Set (V I)} (hS : Convex ℝ S)
    {z : V I} {r : ℝ} (hr : 0 < r) (hball : ball z r ⊆ S) (hvol : volume S < ⊤) :
    ∃ R : ℝ, 0 < R ∧ S ⊆ ball z R := by
  have hz : z ∈ S := hball (mem_ball_self hr)
  by_contra! hbounded
  -- In an unbounded set, choose points with rapidly increasing radii about z.
  have hnext (x : V I) : ∃ y ∈ S, dist x z + 4 * r < dist y z := by
    have hR : 0 < dist x z + 5 * r := add_pos_of_nonneg_of_pos dist_nonneg (by positivity)
    obtain ⟨y, hy, hyout⟩ := Set.not_subset.mp (hbounded _ hR)
    exact ⟨y, hy, (by linarith : dist x z + 4 * r < dist x z + 5 * r).trans_le
      (le_of_not_gt hyout)⟩
  choose next hnext_mem hnext_dist using hnext
  let x : ℕ → V I := Nat.rec z (fun _ y => next y)
  have hx : ∀ n, x n ∈ S := by
    intro n
    cases n with
    | zero => exact hz
    | succ n => exact hnext_mem (x n)
  have hgrow (n : ℕ) : dist (x n) z + 4 * r < dist (x (n + 1)) z := hnext_dist (x n)
  have hmono : StrictMono (fun n => dist (x n) z) :=
    strictMono_nat_of_lt_succ fun n => (by linarith [hgrow n, hr])
  -- Convexity puts the entire ball about each midpoint into S.
  let c (n : ℕ) : V I := (1 / 2 : ℝ) • z + (1 / 2 : ℝ) • x n
  have hmidball (n : ℕ) : ball (c n) (r / 2) ⊆ S := by
    intro w hw
    let u := z + (2 : ℝ) • (w - c n)
    have hu : u ∈ ball z r := by
      rw [mem_ball, dist_eq_norm] at hw ⊢
      rw [show u - z = (2 : ℝ) • (w - c n) by dsimp [u]; abel, norm_smul,
        Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
      linarith
    have hmid := hS (hball hu) (hx n) (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) + 1 / 2 = 1)
    have heq : (1 / 2 : ℝ) • u + (1 / 2 : ℝ) • x n = w := by
      dsimp [u, c]
      module
    rwa [heq] at hmid
  -- The growth of the radii separates the midpoint balls.
  have hseparate (i j : ℕ) (hij : i < j) : r ≤ dist (c i) (c j) := by
    have hradial := (hgrow i).trans_le (hmono.monotone (Nat.succ_le_of_lt hij))
    have htriangle := dist_triangle (x j) (x i) z
    rw [dist_comm (x j) (x i)] at htriangle
    rw [dist_eq_norm, show c i - c j = (1 / 2 : ℝ) • (x i - x j) by dsimp [c]; module,
      norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2),
      ← dist_eq_norm]
    linarith
  have hdisjoint : Pairwise fun i j => Disjoint (ball (c i) (r / 2)) (ball (c j) (r / 2)) := by
    intro i j hij
    rcases lt_or_gt_of_ne hij with h | h
    · exact ball_disjoint_ball (by linarith [hseparate i j h])
    · exact (ball_disjoint_ball (by linarith [hseparate j i h])).symm
  -- Translation preserves the positive volume of each ball.
  have htranslate (n : ℕ) : volume (ball (c n) (r / 2)) = volume (ball z (r / 2)) := by
    have hpreimage : ball (c n) (r / 2) =
        (fun w => w + (z - c n)) ⁻¹' ball z (r / 2) := by
      ext w
      simp only [mem_ball, mem_preimage, dist_eq_norm]
      rw [show w + (z - c n) - z = w - c n by abel]
    rw [hpreimage, measure_preimage_add_right]
  have hpositive : 0 < volume (ball z (r / 2)) :=
    isOpen_ball.measure_pos _ ⟨z, mem_ball_self (by positivity)⟩
  have hunion : volume (⋃ n, ball (c n) (r / 2)) = ⊤ := by
    rw [measure_iUnion hdisjoint (fun _ => isOpen_ball.measurableSet)]
    simp only [htranslate, ENNReal.tsum_const_eq_top_of_ne_zero hpositive.ne']
  exact hvol.ne (top_unique (hunion ▸ measure_mono (iUnion_subset hmidball)))

/-- The exponential envelope used in `eq:peak`. A log-concave probability
density on a finite real coordinate space is bounded by a decaying radial exponential. -/
theorem lc_envelope (p : PDF (V I)) (hl : LC p) :
    ∃ C a : ℝ, 0 < C ∧ 0 < a ∧
      ∀ x, p x ≤ ENNReal.ofReal (C * Real.exp (-a * ‖x‖)) := by
  -- The peak bound gives a finite cap, so the real density recovers p pointwise.
  have hmass : LInt p.density = 1 := p.unit_mass
  obtain ⟨B, hB⟩ := lc_bounded p.density p.measurable_density hl
    (hmass.symm ▸ zero_lt_one) (hmass.symm ▸ ENNReal.one_lt_top)
  have hfinite (x : V I) : p x < ⊤ := (hB x).trans_lt ENNReal.coe_lt_top
  let q (x : V I) : ℝ := (p x).toReal
  have hq (x : V I) : ENNReal.ofReal (q x) = p x := ENNReal.ofReal_toReal (hfinite x).ne
  have hqB (x : V I) : q x ≤ (B : ℝ) := ENNReal.toReal_mono ENNReal.coe_ne_top (hB x)
  -- Choose an anchor in the bounded positive-height level.
  obtain ⟨m, hm, z, r, hr, hball, hvol⟩ := exists_superlevel_ball p hl hfinite
  obtain ⟨R, hR, hlevel⟩ := superlevel_subset_ball (lc_levels hl (ENNReal.ofReal m)) hr hball hvol
  have hzm : m < q z := by
    have hz : ENNReal.ofReal m < p z := hball (mem_ball_self hr)
    rw [← hq z] at hz
    exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg hm.le).mp hz
  have hzpos : 0 < q z := hm.trans hzm
  have hBpos : 0 < (B : ℝ) := hzpos.trans_le (hqB z)
  have hlq : LC (ENNReal.ofReal ∘ q) := by
    rw [show ENNReal.ofReal ∘ q = p.density from funext hq]
    exact hl
  obtain ⟨hconvex, hlog⟩ := (lc_log fun x => ENNReal.toReal_nonneg (a := p x)).mp hlq
  let a := (Real.log (q z) - Real.log m) / R
  have ha : 0 < a := div_pos (sub_pos.mpr (Real.log_lt_log hm hzm)) hR
  -- The secant controls the real density outside the ball of radius R.
  have htail (x : V I) (hx : 0 < q x) (hd : R < ‖x - z‖) :
      q x ≤ q z * Real.exp (-a * ‖x - z‖) := by
    let d := ‖x - z‖
    have hdpos : 0 < d := hR.trans hd
    let t := R / d
    have ht : 0 < t := div_pos hR hdpos
    have ht₁ : t < 1 := (div_lt_one hdpos).mpr hd
    let y := (1 - t) • z + t • x
    have hypos : 0 < q y := hconvex hzpos hx (sub_nonneg.mpr ht₁.le) ht.le (by ring)
    have hydist : dist y z = R := by
      rw [dist_eq_norm, show y - z = t • (x - z) by dsimp [y]; module,
        norm_smul, Real.norm_of_nonneg ht.le]
      exact div_mul_cancel₀ R hdpos.ne'
    have hym : q y ≤ m := by
      by_contra! hmy
      have hyLevel : ENNReal.ofReal m < p y := by
        rw [← hq y]
        exact (ENNReal.ofReal_lt_ofReal_iff hypos).mpr hmy
      have hyBall : dist y z < R := hlevel hyLevel
      exact (hydist.not_lt) hyBall
    have hsecant : (1 - t) * Real.log (q z) + t * Real.log (q x) ≤ Real.log m :=
      (hlog.2 hzpos hx (sub_nonneg.mpr ht₁.le) ht.le (by ring)).trans
        (Real.log_le_log hypos hym)
    have hscale : t * (a * d) = Real.log (q z) - Real.log m := by
      dsimp [t, a]
      field_simp
    have hlog_le : Real.log (q x) ≤ Real.log (q z) - a * d := by
      apply (mul_le_mul_iff_right₀ ht).mp
      rw [mul_sub, hscale]
      linarith only [hsecant]
    rw [← Real.exp_log hzpos, ← Real.exp_add]
    exact (Real.log_le_iff_le_exp hx).mp (by linarith only [hlog_le])
  -- One constant covers the bounded region and translates the tail to the origin.
  let C := (B : ℝ) * Real.exp (a * (R + ‖z‖))
  have hC : 0 < C := mul_pos hBpos (Real.exp_pos _)
  refine ⟨C, a, hC, ha, fun x => ?_⟩
  rw [← hq x, ENNReal.ofReal_le_ofReal_iff (mul_nonneg hC.le (Real.exp_pos _).le)]
  have htriangle : ‖x‖ ≤ ‖z‖ + ‖x - z‖ := norm_le_insert' x z
  have hexp : C * Real.exp (-a * ‖x‖) =
      (B : ℝ) * Real.exp (a * (R + ‖z‖ - ‖x‖)) := by
    dsimp [C]
    rw [mul_assoc, ← Real.exp_add]
    congr 2
    ring
  rw [hexp]
  by_cases hd : ‖x - z‖ ≤ R
  · have he : 1 ≤ Real.exp (a * (R + ‖z‖ - ‖x‖)) :=
      Real.one_le_exp (mul_nonneg ha.le (by linarith only [hd, htriangle]))
    exact (hqB x).trans (le_mul_of_one_le_right hBpos.le he)
  · by_cases hx : 0 < q x
    · have he : -a * ‖x - z‖ ≤ a * (R + ‖z‖ - ‖x‖) := by
        rw [neg_mul, ← mul_neg]
        exact mul_le_mul_of_nonneg_left (by linarith only [hR, htriangle]) ha.le
      exact (htail x hx (lt_of_not_ge hd)).trans
        (mul_le_mul (hqB z) (Real.exp_le_exp.mpr he) (Real.exp_pos _).le hBpos.le)
    · exact (le_of_not_gt hx).trans (mul_nonneg hBpos.le (Real.exp_pos _).le)

end VarianceBound

namespace VarianceBound.Fluctuation

variable {f : ℝ → ℝ}

/-- The real geometric-mean inequality in `thm:lc` agrees with
`LogConcave₀` on nonnegative densities. -/
private theorem lc_ofReal_iff (hn : ∀ x, 0 ≤ f x) :
    LogConcave₀ (ENNReal.ofReal ∘ f) ↔
      ∀ x y t : ℝ, 0 < t → t < 1 → f x ^ t * f y ^ (1 - t) ≤ f (t * x + (1 - t) * y) := by
  have hofReal (x y t : ℝ) (ht : 0 < t) (ht' : t < 1) :
      ENNReal.ofReal (f x) ^ t * ENNReal.ofReal (f y) ^ (1 - t) ≤
          ENNReal.ofReal (f (t * x + (1 - t) * y)) ↔
        f x ^ t * f y ^ (1 - t) ≤ f (t * x + (1 - t) * y) := by
    rw [ENNReal.ofReal_rpow_of_nonneg (hn x) ht.le,
      ENNReal.ofReal_rpow_of_nonneg (hn y) (sub_nonneg.mpr ht'.le),
      ← ENNReal.ofReal_mul (Real.rpow_nonneg (hn x) _), ENNReal.ofReal_le_ofReal_iff (hn _)]
  constructor
  · intro hl x y t ht ht'
    exact (hofReal x y t ht ht').mp (hl x y t (1 - t) ht (sub_pos.mpr ht') (by ring))
  · intro hl x y t u ht hu htu
    have heq : u = 1 - t := by linarith only [htu]
    subst u
    have ht' := sub_pos.mp hu
    exact (hofReal x y t ht ht').mpr (hl x y t ht ht')

/-- The mass-one convention in `thm:lc` expressed as a Lebesgue nonnegative integral. -/
private theorem density_lintegral (hf : LogConcaveDensity f) : LInt (ENNReal.ofReal ∘ f) = 1 := by
  rw [show LInt (ENNReal.ofReal ∘ f) = ∫⁻ x, ENNReal.ofReal (f x) from rfl,
    ← ofReal_integral_eq_lintegral_ofReal hf.2.2.1 (ae_of_all _ hf.2.1),
    hf.2.2.2.1, ENNReal.ofReal_one]

/-- The envelope at `eq:peak` in the one-coordinate case of the weight density. -/
private theorem real_density_envelope (hf : LogConcaveDensity f) :
    ∃ C a : ℝ, 0 < C ∧ 0 < a ∧ ∀ x, f x ≤ C * Real.exp (-a * |x|) := by
  -- Evaluation on the unique coordinate preserves Lebesgue mass.
  let e := MeasurableEquiv.funUnique (Fin 1) ℝ
  have he := volume_preserving_funUnique (Fin 1) ℝ
  let p : PDF (V (Fin 1)) :=
    ⟨(ENNReal.ofReal ∘ f) ∘ e, hf.1.ennreal_ofReal.comp e.measurable,
      (he.lintegral_comp hf.1.ennreal_ofReal).trans (density_lintegral hf)⟩
  -- Evaluation is linear, so the transported PDF is log-concave.
  have hl : LogConcave₀ p := lc_pull ((lc_ofReal_iff hf.2.1).mpr hf.2.2.2.2)
    (LinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 => ℝ) default).toAffineMap
  obtain ⟨C, a, hC, ha, hbound⟩ := lc_envelope p hl
  -- A constant one-coordinate vector has norm equal to the absolute value.
  refine ⟨C, a, hC, ha, fun x => ?_⟩
  have hx := hbound (fun _ => x)
  change ENNReal.ofReal (f x) ≤ ENNReal.ofReal (C * Real.exp (-a * ‖fun _ : Fin 1 => x‖)) at hx
  rw [pi_norm_const, Real.norm_eq_abs] at hx
  exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hC.le (Real.exp_pos _).le)).mp hx

/-- The open positivity interval used in `sec:lc` can be chosen without
changing the weight law or its positive finite essential density bound. -/
theorem density_support (hf : LogConcaveDensity f) :
    0 < densityNorm (ENNReal.ofReal ∘ f) ∧ densityNorm (ENNReal.ofReal ∘ f) < ⊤ ∧
    ∃ g : ℝ → ℝ, OpenDensity g ∧ μf g = μf f ∧
      densityNorm (ENNReal.ofReal ∘ g) = densityNorm (ENNReal.ofReal ∘ f) := by
  -- Unit mass forces the essential bound to be positive.
  have hpos : 0 < densityNorm (ENNReal.ofReal ∘ f) := by
    apply pos_iff_ne_zero.mpr
    intro hzero
    have hae := ENNReal.essSup_eq_zero_iff.mp hzero
    have hmass := (lintegral_eq_zero_iff hf.1.ennreal_ofReal).mpr hae
    exact one_ne_zero ((density_lintegral hf).symm.trans hmass)
  -- The envelope bounds the density uniformly because its exponential is at most one.
  obtain ⟨C, a, hC, ha, henv⟩ := real_density_envelope hf
  have hcap : densityNorm (ENNReal.ofReal ∘ f) < ⊤ := by
    refine (essSup_le_of_ae_le (ENNReal.ofReal C) (ae_of_all _ fun x => ?_)).trans_lt
      ENNReal.ofReal_lt_top
    have he : Real.exp (-a * |x|) ≤ 1 :=
      Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ha.le) (abs_nonneg x))
    exact ENNReal.ofReal_le_ofReal ((henv x).trans (mul_le_of_le_one_right hC.le he))
  let S : Set ℝ := {x | 0 < f x}
  let g := (interior S).indicator f
  have hl := (lc_ofReal_iff hf.2.1).mpr hf.2.2.2.2
  have hS : Convex ℝ S := ((lc_log hf.2.1).mp hl).1
  -- Only finite endpoints of the positivity interval can be removed.
  have hae : g =ᵐ[volume] f := by
    have hfrontier : ∀ᵐ x ∂(volume : Measure ℝ), x ∉ frontier S :=
      compl_mem_ae_iff.mpr (hS.addHaar_frontier volume)
    filter_upwards [hfrontier] with x hx
    by_cases hi : x ∈ interior S
    · exact indicator_of_mem hi f
    · have hnot : x ∉ S := fun h => hx ⟨subset_closure h, hi⟩
      have hzero : f x = 0 := le_antisymm (le_of_not_gt hnot) (hf.2.1 x)
      rw [show g x = 0 from indicator_of_notMem hi f, hzero]
  have hnonneg : ∀ x, 0 ≤ g x := fun x => indicator_nonneg (fun y _ => hf.2.1 y) x
  have hmeas : Measurable g := hf.1.indicator isOpen_interior.measurableSet
  -- Restricting to the convex interior preserves the geometric-mean inequality.
  have hcompose : ENNReal.ofReal ∘ g = (interior S).indicator (ENNReal.ofReal ∘ f) := by
    ext x
    by_cases hx : x ∈ interior S
    · simp only [Function.comp_apply, g, indicator_of_mem hx]
    · simp only [Function.comp_apply, g, indicator_of_notMem hx, ENNReal.ofReal_zero]
  have hlg : LogConcave₀ (ENNReal.ofReal ∘ g) := by
    rw [hcompose]
    exact lc_indicator hl hS.interior
  have hopen : {x | 0 < g x} = interior S := by
    ext x
    by_cases hx : x ∈ interior S
    · have hpos : 0 < f x := interior_subset hx
      simp only [mem_ofPred_eq, g, indicator_of_mem hx, hpos, hx]
    · simp only [mem_ofPred_eq, g, indicator_of_notMem hx, lt_irrefl, hx]
  -- The same representative preserves mass, the law, and its essential bound.
  have hpdf : LogConcaveDensity g :=
    ⟨hmeas, hnonneg, hf.2.2.1.congr hae.symm,
      (integral_congr_ae hae).trans hf.2.2.2.1, (lc_ofReal_iff hnonneg).mp hlg⟩
  have haeNN : ENNReal.ofReal ∘ g =ᵐ[volume] ENNReal.ofReal ∘ f := hae.fun_comp ENNReal.ofReal
  exact ⟨hpos, hcap, g, ⟨hpdf, hopen.symm ▸ isOpen_interior⟩,
    withDensity_congr_ae haeNN, essSup_congr_ae haeNN⟩

/-- The one-site second moment required in `cor:lcvar` follows by
integrating the exponential envelope from `eq:peak`. -/
theorem density_memLp_two (hf : LogConcaveDensity f) :
    MemLp (fun x : ℝ => x) 2 (μf f) := by
  obtain ⟨C, a, hC, ha, henv⟩ := real_density_envelope hf
  let g (x : ℝ) := x ^ 2 * (C * Real.exp (-a * |x|))
  -- The exponential majorant integrates against x² on the positive half-line.
  have hright : IntegrableOn g (Ioi 0) := by
    have hint := integrableOn_rpow_mul_exp_neg_mul_rpow
      (s := 2) (p := 1) (b := a) (by norm_num) one_pos ha
    have hscaled : IntegrableOn (fun x : ℝ => C * (x ^ (2 : ℝ) * Real.exp (-a * x ^ (1 : ℝ))))
        (Ioi 0) := hint.const_mul C
    refine hscaled.congr_fun ?_ measurableSet_Ioi
    intro x hx
    change C * (x ^ (2 : ℝ) * Real.exp (-a * x ^ (1 : ℝ))) = x ^ 2 * (C * Real.exp (-a * |x|))
    rw [Real.rpow_two, Real.rpow_one, abs_of_pos (mem_Ioi.mp hx), mul_left_comm C]
  -- Reflection gives the other half-line, and adding the origin preserves integrability.
  have hleft : IntegrableOn g (Iio 0) := by
    have hneg := Measure.measurePreserving_neg (volume : Measure ℝ)
    have hreflect := (hneg.integrableOn_comp_preimage (f := g) (s := Iio (0 : ℝ))
      (MeasurableEquiv.neg ℝ).measurableEmbedding).mp
    apply hreflect
    have heven : g ∘ Neg.neg = g := by
      ext x
      simp only [Function.comp_apply, g, neg_sq, abs_neg]
    simpa only [heven, neg_preimage, neg_Iio, neg_zero] using hright
  have hmajorant : Integrable g := by
    rw [← integrableOn_univ, ← Iic_union_Ici_of_le (a := (0 : ℝ)) le_rfl, integrableOn_union,
      integrableOn_Iic_iff_integrableOn_Iio, integrableOn_Ici_iff_integrableOn_Ioi]
    exact ⟨hleft, hright⟩
  have hmoment : Integrable (fun x => x ^ 2 * f x) := by
    refine hmajorant.mono' ((measurable_id.pow_const 2).mul hf.1).aestronglyMeasurable ?_
    exact ae_of_all _ fun x => by
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg x) (hf.2.1 x))]
      exact mul_le_mul_of_nonneg_left (henv x) (sq_nonneg x)
  -- On the weight law the square integrates exactly when its product with f does.
  apply (memLp_two_iff_integrable_sq measurable_id.aestronglyMeasurable).mpr
  apply (integrable_withDensity_iff_integrable_smul' (f := ENNReal.ofReal ∘ f)
    hf.1.ennreal_ofReal (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)).mpr
  simpa only [Function.comp_apply, id_eq, ENNReal.toReal_ofReal (hf.2.1 _), smul_eq_mul, mul_comm]
    using hmoment

end VarianceBound.Fluctuation
