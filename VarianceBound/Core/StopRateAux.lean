module

public import VarianceBound.Common.PlanDefsAux
public import VarianceBound.Core.LocalKernel
import VarianceBound.Core.DyadicGeometryAux
import VarianceBound.Core.Lift
import VarianceBound.Core.Pressure
import VarianceBound.Core.PressureAux
import VarianceBound.Fluctuation.Model.ExcursionAux
@[expose] public section

open Filter Set
open scoped BigOperators Classical Topology
namespace VarianceBound.Fluctuation

noncomputable section
namespace StopRate

private theorem dot_add_smul {J : Type*} [Fintype J]
    (a x v : V J) (t : ℝ) :
    (∑ j, a j * (x j + t * v j)) = (∑ j, a j * x j) + t * ∑ j, a j * v j := by
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ => by ring

private theorem strict_perturbation {J K : Type*} [Fintype J] [Finite K]
    (a : K → V J) (b : K → ℝ) (x v : V J)
    (hx : ∀ k, b k ≤ ∑ j, a k j * x j)
    (hv : ∀ k, b k = ∑ j, a k j * x j → 0 < ∑ j, a k j * v j) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ k, b k < ∑ j, a k j * (x j + t * v j) := by
  refine eventually_all.2 fun k => ?_
  by_cases hk : b k = ∑ j, a k j * x j
  · filter_upwards [self_mem_nhdsWithin] with t ht
    rw [dot_add_smul, ← hk]
    exact lt_add_of_pos_right _ (mul_pos ht (hv k hk))
  · have hlt := lt_of_le_of_ne (hx k) hk
    have hc : Continuous fun t : ℝ => (∑ j, a k j * x j) + t * ∑ j, a k j * v j :=
      continuous_const.add (continuous_id.mul_const _)
    have hopen : ∀ᶠ t : ℝ in 𝓝 0, b k < (∑ j, a k j * x j) + t * ∑ j, a k j * v j :=
      hc.continuousAt (Ioi_mem_nhds (show b k <
        (∑ j, a k j * x j) + (0 : ℝ) * ∑ j, a k j * v j by simpa using hlt))
    filter_upwards [hopen.filter_mono nhdsWithin_le_nhds] with t ht
    rwa [dot_add_smul]

/-- At the lower endpoint in `eq:stop`, a minimum over the closed feasible
polyhedron has a constant active normal or two independent active normals. -/
theorem active_normals_of_min {J K : Type*} [Fintype J] [Nonempty J] [Finite K]
    (a : K → V J) (b : K → ℝ) (x y : V J)
    (hx : ∀ k, b k ≤ ∑ j, a k j * x j)
    (hy : ∀ k, b k < ∑ j, a k j * y j)
    (hmin : ∀ z : V J, (∀ k, b k ≤ ∑ j, a k j * z j) → (∑ j, x j) ≤ ∑ j, z j) :
    (∃ k, b k = ∑ j, a k j * x j ∧ ∀ i j, a k i = a k j) ∨
      ∃ k l, b k = (∑ j, a k j * x j) ∧ b l = (∑ j, a l j * x j) ∧
        LinearIndependent ℝ ![a k, a l] := by
  classical
  have hnodescent (v : V J) (hsum : (∑ j, v j) < 0)
      (hv : ∀ k, b k = (∑ j, a k j * x j) → 0 < ∑ j, a k j * v j) : False := by
    obtain ⟨t, ht, htpos⟩ := ((strict_perturbation a b x v hx hv).and self_mem_nhdsWithin).exists
    have h := hmin _ fun k => (ht k).le
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at h
    exact (not_le_of_gt (add_lt_of_neg_right _ (mul_neg_of_pos_of_neg htpos hsum))) h
  by_contra! h
  by_cases hactive : ∃ k, b k = ∑ j, a k j * x j
  · obtain ⟨k, hk⟩ := hactive
    -- Use two unequal entries of the active normal to construct a descent direction.
    obtain ⟨i, j, hij⟩ := h.1 k hk
    have hk0 : a k ≠ 0 := by
      intro he
      exact hij (by rw [he]; rfl)
    let c := (1 + a k j) / (a k i - a k j)
    let v : V J := Pi.single i c + Pi.single j (-1 - c)
    have hv : (∑ p, v p) = -1 := by
      simp [v, Finset.sum_add_distrib]
    have hdot (l : K) : (∑ p, a l p * v p) = a l i * c + a l j * (-1 - c) := by
      simp [v, Pi.add_apply, mul_add, Finset.sum_add_distrib, Pi.single_apply, mul_ite]
    have hkv : (∑ p, a k p * v p) = 1 := by
      rw [hdot]
      dsimp [c]
      field_simp [sub_ne_zero.mpr hij]; ring
    refine hnodescent v (hv.symm ▸ neg_lt_zero.mpr zero_lt_one) fun l hl => ?_
    -- A proportional active normal points in the same direction by strict feasibility.
    have hkl := h.2 k l hk hl
    obtain ⟨r, hr⟩ := not_forall.mp (mt (LinearIndependent.pair_iff' hk0).2 hkl)
    have he : r • a k = a l := (not_imp.mp hr).1
    have hd (z : V J) : (∑ p, a l p * z p) = r * ∑ p, a k p * z p := by
      rw [← he, Finset.mul_sum]
      exact Finset.sum_congr rfl fun p _ => by simp only [Pi.smul_apply, smul_eq_mul, mul_assoc]
    have hpos : 0 < r := by
      have hyk := hy k
      have hyl := hy l
      rw [hk] at hyk
      rw [hl, hd, hd] at hyl
      have hrpos : 0 < r * ((∑ p, a k p * y p) - ∑ p, a k p * x p) := by
        rw [mul_sub]
        exact sub_pos.mpr hyl
      exact pos_of_mul_pos_left hrpos (sub_nonneg.mpr hyk.le)
    rwa [hd, hkv, mul_one]
  · refine hnodescent (fun _ => -1) (Finset.sum_neg ?_ Finset.univ_nonempty) ?_
    · intro j hj
      exact neg_lt_zero.mpr zero_lt_one
    exact fun k hk => (hactive ⟨k, hk⟩).elim
private theorem dot_continuous {J : Type*} [Fintype J] (a : V J) :
    Continuous (fun x : V J => ∑ j, a j * x j) :=
  continuous_finsetSum _ fun j _ => continuous_const.mul (continuous_apply j)

/-- At the lower endpoint in `eq:stop`, the fixed-quantile limit minimizes the
sum over the closed feasible region. The strict region is dense in that region
by interpolation with a strict input. -/
theorem lower_endpoint_min {J K : Type*} [Fintype J] [Finite K]
    (a : K → V J) (b : K → ℝ) (S : Set ℝ)
    (hS : Convex ℝ S)
    (hsums : ∀ s : ℝ, s ∈ S ↔ ∃ x : V J, (∀ k, b k < ∑ j, a k j * x j) ∧ ∑ j, x j = s)
    (q : S → V J) (hq : LipschitzWith 1 q)
    (hqfeas : ∀ s : S, ∀ k, b k < ∑ j, a k j * q s j)
    (hqsum : ∀ s : S, ∑ j, q s j = s.val)
    (s : S) {h : ℝ} (hh : 0 ≤ h) (hstop : s.val - h ∉ S) :
    ∃ x : V J, s.val - h ≤ (∑ j, x j) ∧ (∀ j, |q s j - x j| ≤ h) ∧
      (∀ k, b k ≤ ∑ j, a k j * x j) ∧
      ∀ z : V J, (∀ k, b k ≤ ∑ j, a k j * z j) → (∑ j, x j) ≤ ∑ j, z j := by
  classical
  -- The failed sum lies below the entire convex positive interval.
  have hbelow : ∀ v ∈ S, s.val - h ≤ v := by
    intro v hv
    by_contra! hn
    exact hstop (hS.ordConnected.out hv s.property ⟨hn.le, sub_le_self _ hh⟩)
  have hbdd : BddBelow S := ⟨s.val - h, hbelow⟩
  let l := sInf S
  have hl : l ∈ closure S := csInf_mem_closure ⟨s.val, s.property⟩ hbdd
  have hlsl : s.val - h ≤ l := le_csInf ⟨s.val, s.property⟩ hbelow
  have hls : l ≤ s.val := csInf_le hbdd s.property
  -- The coordinate Lipschitz bound gives a continuous extension to the endpoint.
  let v := Function.extend Subtype.val q (fun _ => q s)
  have hv (t : S) : v t.val = q t := Subtype.val_injective.extend_apply _ _ _
  have hvLip : LipschitzOnWith 1 v S := by
    intro u hu t ht
    rw [hv ⟨u, hu⟩, hv ⟨t, ht⟩]
    exact hq ⟨u, hu⟩ ⟨t, ht⟩
  obtain ⟨w, hw, hwv⟩ := hvLip.extend_pi
  have hwq (t : S) : w t.val = q t := (hwv t.property).symm.trans (hv t)
  have hsumw : ∑ j, w l j = l := by
    refine closure_minimal (t := {t | ∑ j, w t j = t}) ?_
      (isClosed_eq (continuous_finsetSum _ fun j _ =>
        (continuous_apply j).comp hw.continuous) continuous_id) hl
    intro t ht
    change ∑ j, w t j = t
    rw [hwq ⟨t, ht⟩]
    exact hqsum ⟨t, ht⟩
  refine ⟨w l, hsumw.symm ▸ hlsl, ?_, ?_, ?_⟩
  · intro j
    have hdist := (dist_le_pi_dist (w s.val) (w l) j).trans (hw.dist_le_mul s.val l)
    rw [hwq s, NNReal.coe_one, one_mul, Real.dist_eq, Real.dist_eq,
      abs_of_nonneg (sub_nonneg.mpr hls)] at hdist
    exact hdist.trans (by linarith only [hlsl])
  · intro k
    refine closure_minimal (t := {t | b k ≤ ∑ j, a k j * w t j}) ?_
      (isClosed_le continuous_const ((dot_continuous (a k)).comp hw.continuous)) hl
    intro t ht
    change b k ≤ ∑ j, a k j * w t j
    rw [hwq ⟨t, ht⟩]
    exact (hqfeas ⟨t, ht⟩ k).le
  · -- Any weakly feasible vector can be approached by strict ones.
    intro z hz
    rw [hsumw]
    have hnear := strict_perturbation a b z (q s - z) hz fun k hk => by
      simpa only [Pi.sub_apply, mul_sub, Finset.sum_sub_distrib, ← hk] using
        sub_pos.mpr (hqfeas s k)
    have hlower : ∀ᶠ t : ℝ in 𝓝[>] 0, l ≤ ∑ j, (z j + t * (q s j - z j)) :=
      hnear.mono fun t ht => csInf_le hbdd ((hsums _).mpr ⟨_, ht, rfl⟩)
    have hc : Continuous fun t : ℝ => ∑ j, (z j + t * (q s j - z j)) :=
      continuous_finsetSum _ fun j _ => continuous_const.add (continuous_id.mul_const _)
    have hlim := ge_of_tendsto
      (hc.continuousAt.continuousWithinAt (s := Ioi (0 : ℝ)) (x := 0)) hlower
    simpa only [zero_mul, add_zero] using hlim

variable {d n : ℕ} {b : Reward d n} {hn : 1 ≤ n} {π : Rep b hn} {f : ℝ → ℝ}

/-- The active weights of `lem:lift` occupy distinct scored sites.
This repeats the private `activeSite_injective` (`Pressure.lean:298`). -/
theorem active_injective (D : LocalBlock π) :
    Function.Injective (fun i => π.val.scoredSite (D.toBlock.index i)) := by
  intro i j hij
  change π.val.scoredSite (D.toBlock.index i) = π.val.scoredSite (D.toBlock.index j) at hij
  have hindex : D.toBlock.index i = D.toBlock.index j :=
    Fin.ext (by rw [← scoredSite_level π.val, hij, scoredSite_level])
  exact (D.levels.orderIsoOfFin rfl).injective (Subtype.ext hindex)

/-- The exterior and active coordinates in `sec:lift` reassemble the input field.
This repeats the private `assemble_pressure_coordinates` (`Pressure.lean:339`). -/
theorem assemble_local (D : LocalBlock π) (w : W d n) :
    assemble (exterior D w) (localWeights D w) = w := by
  classical
  ext x
  by_cases hx : ∃ i : Fin D.length, π.val.scoredSite (D.toBlock.index i) = x
  · simp only [assemble, dite_eq_left hx, localWeights, Classical.choose_spec hx]
  · simp only [assemble, dite_eq_right hx, exterior]

/-- In `lem:lift`, reassembly agrees with the supplied weight at each active site. -/
theorem assemble_at_active (D : LocalBlock π) (e : Ext D) (w : V (Fin D.length))
    (i : Fin D.length) :
    assemble e w (π.val.scoredSite (D.toBlock.index i)) = w i := by
  classical
  have hi : ∃ j : Fin D.length, π.val.scoredSite (D.toBlock.index j) =
      π.val.scoredSite (D.toBlock.index i) := ⟨i, rfl⟩
  rw [assemble, dite_eq_left hi, active_injective D (Classical.choose_spec hi)]

/-- With the exterior fixed, the `sec:condition` gap has unit coefficients at its active levels.
This repeats the private `active_gap_sum` (`LocalKernelAux.lean:68`). -/
theorem gap_assemble (D : LocalBlock π) (e : Ext D) (g : Exc π) (v : V (Fin D.length)) :
    gap g (assemble e v) = gap g (assemble e 0) +
      ∑ i ∈ Finset.univ.filter (fun i => D.toBlock.index i ∈ I g), v i := by
  classical
  have hcomp (j : Fin n) (hj : j ∈ I g) :
      assemble e v (g.val.val.scoredSite j) = assemble e 0 (g.val.val.scoredSite j) := by
    have hex : ¬ ∃ i, π.val.scoredSite (D.toBlock.index i) = g.val.val.scoredSite j := by
      rintro ⟨i, he⟩
      have hindex : D.toBlock.index i = j := Fin.ext (by
        rw [← scoredSite_level π.val, he, scoredSite_level])
      exact (mem_excursion_levels g j).mp hj (hindex ▸ he)
    simp only [assemble, dite_eq_right hex]
  let index := D.levels.orderIsoOfFin rfl
  have horig (j : Fin n) :
      assemble e v (π.val.scoredSite j) - assemble e 0 (π.val.scoredSite j) =
        if h : j ∈ D.levels then v (index.symm ⟨j, h⟩) else 0 := by
    by_cases hj : j ∈ D.levels
    · let i : Fin D.length := index.symm ⟨j, hj⟩
      have he : D.toBlock.index i = j := congrArg Subtype.val (index.apply_symm_apply ⟨j, hj⟩)
      rw [dite_eq_left hj]
      change assemble e v _ - assemble e 0 _ = v i
      rw [← he, assemble_at_active D e v i, assemble_at_active D e 0 i, Pi.zero_apply, sub_zero]
    · have hex : ¬ ∃ i, π.val.scoredSite (D.toBlock.index i) = π.val.scoredSite j := by
        rintro ⟨i, he⟩
        have hindex : D.toBlock.index i = j := Fin.ext (by
          rw [← scoredSite_level π.val, he, scoredSite_level])
        exact hj (hindex ▸ (index i).property)
      simp only [assemble, dite_eq_right hex, dite_eq_right hj, sub_self]
  rw [excursion_gap_sum, excursion_gap_sum g (assemble e 0), add_assoc]
  apply congrArg (gap g 0 + ·)
  apply sub_eq_iff_eq_add'.mp
  rw [← Finset.sum_sub_distrib]
  have hdiff (j : Fin n) (hj : j ∈ I g) :
    (assemble e v (π.val.scoredSite j) - assemble e v (g.val.val.scoredSite j)) -
          (assemble e 0 (π.val.scoredSite j) - assemble e 0 (g.val.val.scoredSite j)) =
        assemble e v (π.val.scoredSite j) - assemble e 0 (π.val.scoredSite j) := by
    rw [hcomp j hj, sub_sub_sub_cancel_right]
  rw [Finset.sum_congr rfl (fun j hj => (hdiff j hj).trans (horig j)), Finset.sum_dite]
  simp only [Finset.sum_const_zero, add_zero]
  let toActive (j : ↥((I g).filter (· ∈ D.levels))) : Fin D.length :=
    index.symm ⟨j.val, (Finset.mem_filter.mp j.property).2⟩
  change (∑ j, v (toActive j)) = ∑ i ∈ Finset.univ.filter (fun i => D.toBlock.index i ∈ I g), v i
  apply Finset.sum_nbij toActive
  · intro j _
    have he : D.toBlock.index (toActive j) = j.val := congrArg Subtype.val (index.apply_symm_apply _)
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, he.symm ▸ (Finset.mem_filter.mp j.property).1⟩
  · intro j _ k _ he
    exact Subtype.ext (congrArg (fun x : ↥D.levels => x.val) (index.symm.injective he))
  · intro i hi
    let j : ↥((I g).filter (· ∈ D.levels)) :=
      ⟨D.toBlock.index i, Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hi).2, (index i).property⟩⟩
    exact ⟨j, Finset.mem_univ _, index.symm_apply_apply i⟩
  · intro _ _
    rfl

/-- The lower endpoint of the open weight support used for the support faces in `eq:stop`. -/
def lowerSupport (f : ℝ → ℝ) : EReal :=
  sInf ((fun x : ℝ => (x : EReal)) '' {x | 0 < f x})
private theorem support_lt_ends (hf : OpenDensity f) {x : ℝ} (hx : 0 < f x) :
    lowerSupport f < (x : EReal) ∧ (x : EReal) < upperSupport f := by
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hf.2 x hx
  have hleft : 0 < f (x - r / 2) := hball (by
    rw [Metric.mem_ball, Real.dist_eq, sub_sub_cancel_left, abs_neg, abs_of_pos (half_pos hr)]
    linarith)
  have hright : 0 < f (x + r / 2) := hball (by
    rw [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left, abs_of_pos (half_pos hr)]
    linarith)
  exact ⟨sInf_lt_iff.mpr ⟨_, ⟨_, hleft, rfl⟩, EReal.coe_lt_coe_iff.mpr (by linarith)⟩,
    lt_sSup_iff.mpr ⟨_, ⟨_, hright, rfl⟩, EReal.coe_lt_coe_iff.mpr (by linarith)⟩⟩
private theorem support_iff (hf : OpenDensity f) (x : ℝ) :
    0 < f x ↔ lowerSupport f < (x : EReal) ∧ (x : EReal) < upperSupport f := by
  refine ⟨support_lt_ends hf, fun ⟨hl, hu⟩ => ?_⟩
  obtain ⟨_, ⟨a, ha, rfl⟩, hax⟩ := sInf_lt_iff.mp hl
  obtain ⟨_, ⟨c, hc, rfl⟩, hxc⟩ := lt_sSup_iff.mp hu
  have hs : Convex ℝ {x | 0 < f x} := by
    simpa only [Function.comp_apply, ENNReal.ofReal_pos] using lc_levels (local_site_lc hf.1) 0
  exact hs.ordConnected.out ha hc ⟨(EReal.coe_lt_coe_iff.mp hax).le, (EReal.coe_lt_coe_iff.mp hxc).le⟩

/-- The selected weight-support endpoint used in the local constraints of `eq:stop`. -/
def supportEnd (f : ℝ → ℝ) (lower : Bool) : EReal :=
  if lower then lowerSupport f else upperSupport f

/-- The closed local feasible domain in `eq:stop` uses its local excursion
constraints and a face at each finite support endpoint of each active site. -/
abbrev LocalFace (f : ℝ → ℝ) (D : LocalBlock π) :=
  ↥D.localExcursions ⊕ (Fin D.length × {s : Bool // supportEnd f s ∈ range ((↑) : ℝ → EReal)})

/-- The inward normals of the local faces in `eq:stop`, in active weight coordinates. -/
def faceNormal (D : LocalBlock π) : LocalFace f D → V (Fin D.length)
  | .inl g => fun i => if D.toBlock.index i ∈ I g.val then 1 else 0
  | .inr (j, s) => Pi.single j (if s.val then 1 else -1)

/-- The thresholds of the local faces in `eq:stop` after freezing the exterior. -/
def faceThreshold (D : LocalBlock π) (e : Ext D) : LocalFace f D → ℝ
  | .inl g => D.threshold e g.val
  | .inr (_, s) => if s.val then (supportEnd f s).toReal else -(supportEnd f s).toReal

private theorem dot_face_gap (D : LocalBlock π) (e : Ext D)
    (g : ↥D.localExcursions) (v : V (Fin D.length)) :
    (∑ i, faceNormal (f := f) D (.inl g) i * v i) - faceThreshold (f := f) D e (.inl g) =
      gap g.val (assemble e v) := by
  rw [gap_assemble, faceThreshold, LocalBlock.threshold, sub_neg_eq_add, add_comm]
  simp only [faceNormal, ite_mul, one_mul, zero_mul, Finset.sum_filter]

private theorem dot_face_support (D : LocalBlock π) (j : Fin D.length)
    (s : {s : Bool // supportEnd f s ∈ range ((↑) : ℝ → EReal)}) (v : V (Fin D.length)) :
    (∑ i, faceNormal (f := f) D (.inr (j, s)) i * v i) =
      (if s.val then v j else -v j) := by
  cases s with
  | mk s hs =>
    cases s <;> simp [faceNormal, Pi.single_apply, ite_mul]

/-- The feasible region from `sec:lift` is cut out by the strict versions of the
finite local face inequalities used in `eq:stop`. -/
theorem feasible_iff_faces (hf : OpenDensity f) (D : LocalBlock π) (e : Ext D)
    (v : V (Fin D.length)) (hpos : ∃ x, 0 < f x) :
    v ∈ Feasible f D e ↔ ∀ k : LocalFace f D, faceThreshold D e k < ∑ i, faceNormal D k i * v i := by
  classical
  constructor
  · intro hv k
    cases k with
    | inl g =>
      exact sub_pos.mp ((dot_face_gap D e g v).symm ▸ hv.2 g.val g.property)
    | inr p =>
      obtain ⟨j, s⟩ := p
      have he := (support_iff hf _).mp (hv.1 j)
      obtain ⟨t, ht⟩ := s.property
      rw [dot_face_support, faceThreshold, ← ht, EReal.toReal_coe]
      cases hs : s.val
      · have ht' : (t : EReal) = upperSupport f := by simpa only [supportEnd, hs, Bool.false_eq_true, ite_false] using ht
        exact neg_lt_neg (EReal.coe_lt_coe_iff.mp (ht'.symm ▸ he.2))
      · have ht' : (t : EReal) = lowerSupport f := by simpa only [supportEnd, hs, ite_true] using ht
        exact EReal.coe_lt_coe_iff.mp (ht'.symm ▸ he.1)
  · intro hv
    refine ⟨fun j => (support_iff hf _).2 ⟨?_, ?_⟩, fun g hg => ?_⟩
    · rcases hpos with ⟨x, hx⟩
      by_cases hbot : lowerSupport f = ⊥
      · rw [hbot]
        exact EReal.bot_lt_coe _
      have htop := ((support_lt_ends hf hx).1.trans (EReal.coe_lt_top x)).ne
      have ht := EReal.coe_toReal htop hbot
      let s : {s : Bool // supportEnd f s ∈ range ((↑) : ℝ → EReal)} :=
        ⟨true, (lowerSupport f).toReal, ht⟩
      rw [← ht, EReal.coe_lt_coe_iff]
      have h := hv (.inr (j, s))
      rwa [dot_face_support, faceThreshold] at h
    · rcases hpos with ⟨x, hx⟩
      by_cases htop : upperSupport f = ⊤
      · rw [htop]
        exact EReal.coe_lt_top _
      have hbot := ((EReal.bot_lt_coe x).trans (support_lt_ends hf hx).2).ne'
      have ht := EReal.coe_toReal htop hbot
      let s : {s : Bool // supportEnd f s ∈ range ((↑) : ℝ → EReal)} :=
        ⟨false, (upperSupport f).toReal, ht⟩
      rw [← ht, EReal.coe_lt_coe_iff]
      have h := hv (.inr (j, s))
      rw [dot_face_support, faceThreshold] at h
      exact neg_lt_neg_iff.mp h
    · rw [← dot_face_gap (f := f) D e ⟨g, hg⟩ v]
      exact sub_pos.mpr (hv (.inl ⟨g, hg⟩))

/-- An increasing block stopped at its upper sum endpoint in `eq:stop` has
all input weights within the proposed step size of the finite support endpoint. -/
theorem upper_stop (hf : Normalized f) (D : LocalBlock π) (e : Ext D)
    (v : Feasible f D e) (h : ℝ) (hh : 0 ≤ h) :
    letI : Fact (LogConcaveDensity f) := ⟨hf.1.1⟩
    ¬ 0 < k f D e ((∑ i, v.val i) + h) →
    ∃ B : ℝ, (B : EReal) = upperSupport f ∧ ∀ i, v.val i ∈ Icc (B - h) B := by
  let : Fact (LogConcaveDensity f) := ⟨hf.1.1⟩
  intro hstop
  let s : Sums f D e := ⟨∑ i, v.val i, local_sum_pos hf D e v⟩
  have hinterval := (concave_log_local_sum hf D e).1.ordConnected
  have hsup : upperSum f D e ≤ ((s.val + h : ℝ) : EReal) := by
    refine sSup_le ?_
    rintro _ ⟨t, ht, rfl⟩
    rw [EReal.coe_le_coe_iff]
    by_contra! hgt
    exact hstop (hinterval.out s.property ht ⟨le_add_of_nonneg_right hh, hgt.le⟩)
  have htop : upperSupport f ≠ ⊤ := by
    intro he
    rw [((pressure_kernel hf D e).2 ⟨s⟩).1, he, EReal.mul_top_of_pos (by
      have := D.two
      exact_mod_cast (show 0 < D.length by omega))] at hsup
    exact (EReal.coe_lt_top _).not_ge hsup
  let i₀ : Fin D.length := ⟨0, by have := D.two; omega⟩
  have hbot := ((EReal.bot_lt_coe (v.val i₀)).trans (support_lt_ends hf.1 (v.property.1 i₀)).2).ne'
  let B := (upperSupport f).toReal
  have hB : (B : EReal) = upperSupport f := EReal.coe_toReal htop hbot
  have hsum : (D.length : ℝ) * B ≤ (∑ i, v.val i) + h := by
    rw [((pressure_kernel hf D e).2 ⟨s⟩).1, ← hB] at hsup
    exact_mod_cast hsup
  have hlt (i : Fin D.length) : v.val i < B :=
    EReal.coe_lt_coe_iff.mp (hB.symm ▸ (support_lt_ends hf.1 (v.property.1 i)).2)
  have hdeficit : (∑ i, (B - v.val i)) ≤ h := by
    simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    linarith only [hsum]
  refine ⟨B, hB, fun i => ⟨?_, (hlt i).le⟩⟩
  have hle := (Finset.single_le_sum (fun j _ => sub_nonneg.mpr (hlt j).le)
    (Finset.mem_univ i)).trans hdeficit
  linarith only [hle]

private theorem faceNormal_abs_le (D : LocalBlock π) (k : LocalFace f D) (i : Fin D.length) :
    |faceNormal D k i| ≤ 1 := by
  cases k with
  | inl g => simp only [faceNormal]; split <;> norm_num
  | inr p =>
    simp only [faceNormal, Pi.single_apply]
    split
    · split <;> norm_num
    · norm_num

private theorem face_near_of_active (D : LocalBlock π) (e : Ext D) (k : LocalFace f D)
    (x y : V (Fin D.length)) (h : ℝ) (hxy : ∀ i, |y i - x i| ≤ h)
    (hk : faceThreshold D e k = ∑ i, faceNormal D k i * x i)
    (hy : faceThreshold D e k ≤ ∑ i, faceNormal D k i * y i) :
    (∑ i, faceNormal D k i * y i) ∈
      Icc (faceThreshold D e k) (faceThreshold D e k + (D.length : ℝ) * h) := by
  refine ⟨hy, ?_⟩
  have hle : (∑ i, faceNormal D k i * (y i - x i)) ≤ (D.length : ℝ) * h := by
    calc
      _ ≤ ∑ i, h := Finset.sum_le_sum fun i _ =>
        (le_abs_self _).trans (by
          rw [abs_mul]
          exact (mul_le_mul (faceNormal_abs_le D k i) (hxy i) (abs_nonneg _) zero_le_one).trans_eq
            (one_mul h))
      _ = _ := by simp
  simp only [mul_sub, Finset.sum_sub_distrib, ← hk] at hle
  exact sub_le_iff_le_add'.mp hle

/-- A decreasing block stopped at the lower sum endpoint in `eq:stop` has a
near tie covering the block or lies in two strips with independent local normals. -/
theorem lower_stop (hf : Normalized f) (D : LocalBlock π) (e : Ext D)
    (v : Feasible f D e) (h : ℝ) (hh : 0 ≤ h) :
    letI : Fact (LogConcaveDensity f) := ⟨hf.1.1⟩
    ∀ (_τ : QuantileChart f D), ¬ 0 < k f D e ((∑ i, v.val i) - h) →
    (∃ g ∈ D.localExcursions, D.levels ⊆ I g ∧ gap g (assemble e v.val) ≤ h) ∨
      ∃ p q : LocalFace f D, LinearIndependent ℝ ![faceNormal D p, faceNormal D q] ∧
        ∀ z ∈ ({p, q} : Set (LocalFace f D)),
          (∑ i, faceNormal D z i * v.val i) ∈
            Icc (faceThreshold D e z) (faceThreshold D e z + (D.length : ℝ) * h) := by
  let : Fact (LogConcaveDensity f) := ⟨hf.1.1⟩
  classical
  intro τ hstop
  let q := fun s => τ.weights e s (τ.fiber e v).2
  let s := (τ.fiber e v).1
  have hsum (v' : Feasible f D e) : (τ.fiber e v').1.val = ∑ i, v'.val i :=
    (congrArg Prod.fst (τ.fiber_eq e v')).trans (τ.sum_eq _)
  have hsq (t : Sums f D e) : ∑ i, q t i = t.val := by
    have ht := hsum ((τ.fiber e).symm (t, (τ.fiber e v).2))
    rw [(τ.fiber e).apply_symm_apply] at ht
    exact ht.symm
  have hqv : q s = v.val := congrArg Subtype.val ((τ.fiber e).symm_apply_apply v)
  have hLip : LipschitzWith 1 q := by
    refine LipschitzWith.of_dist_le_mul fun s t => ?_
    rw [NNReal.coe_one, one_mul]
    apply (dist_pi_le_iff dist_nonneg).2
    intro i
    by_cases hst : s ≤ t
    · change dist (q s i) (q t i) ≤ dist s.val t.val
      rw [dist_comm (q s i), Real.dist_eq (q t i) (q s i), dist_comm s.val t.val, Real.dist_eq t.val s.val]
      exact ((lift_bounds τ e s t hst _).2.2 i).trans_eq
        (abs_of_nonneg (sub_nonneg.mpr (show s.val ≤ t.val from hst))).symm
    · have hts := (le_of_not_ge hst : t ≤ s)
      change dist (q s i) (q t i) ≤ dist s.val t.val
      rw [Real.dist_eq (q s i) (q t i), Real.dist_eq s.val t.val]
      exact ((lift_bounds τ e t s hts _).2.2 i).trans_eq
        (abs_of_nonneg (sub_nonneg.mpr (show t.val ≤ s.val from hts))).symm
  let i₀ : Fin D.length := ⟨0, by have := D.two; omega⟩
  let i₁ : Fin D.length := ⟨1, by have := D.two; omega⟩
  have hpos : ∃ x, 0 < f x := ⟨v.val i₀, v.property.1 i₀⟩
  have hfaces := fun z => feasible_iff_faces hf.1 D e z hpos
  obtain ⟨x, hxsum, hxy, hx, hmin⟩ :=
    lower_endpoint_min (faceNormal D) (faceThreshold D e) {s | 0 < k f D e s}
      (concave_log_local_sum hf D e).1
      (fun t => (((local_kernel D hf).2 e).2.2.1 t).trans
        (exists_congr fun z => and_congr_left' (hfaces z)))
      q hLip (fun t => (hfaces _).mp ((τ.fiber e).symm (t, (τ.fiber e v).2)).property)
      hsq s hh (by change ¬ 0 < k f D e (s.val - h); rwa [hsum])
  let : Nonempty (Fin D.length) := ⟨i₀⟩
  rcases active_normals_of_min (faceNormal D) (faceThreshold D e) x v.val hx
    ((hfaces _).mp v.property) hmin with ⟨p, hp, hc⟩ | ⟨p, q', hp, hq, hi⟩
  · cases p with
    | inl g =>
      left
      obtain ⟨j, hj⟩ := Finset.not_disjoint_iff_nonempty_inter.mp
        (Finset.mem_filter.mp g.property).2.2
      let i := (D.levels.orderIsoOfFin rfl).symm ⟨j, (Finset.mem_inter.mp hj).2⟩
      have hidx : D.toBlock.index i = j :=
        congrArg Subtype.val ((D.levels.orderIsoOfFin rfl).apply_symm_apply _)
      have hcover (z : Fin D.length) : D.toBlock.index z ∈ I g.val := by
        have hz := hc z i
        simp only [faceNormal, hidx, (Finset.mem_inter.mp hj).1, ite_true] at hz
        by_contra hn
        simp [hn] at hz
      refine ⟨g.val, g.property, ?_, ?_⟩
      · intro j hj
        let z := (D.levels.orderIsoOfFin rfl).symm ⟨j, hj⟩
        have he : D.toBlock.index z = j :=
          congrArg Subtype.val ((D.levels.orderIsoOfFin rfl).apply_symm_apply ⟨j, hj⟩)
        exact he ▸ hcover z
      · rw [← dot_face_gap D e g, hp]
        simp only [faceNormal, hcover, ite_true, one_mul]
        linarith only [hxsum, hsum v]
    | inr p =>
      exfalso
      have hdiff : i₀ ≠ i₁ := fun he => Nat.zero_ne_one (congrArg Fin.val he)
      have hj : ∃ i : Fin D.length, i ≠ p.1 := by
        by_cases he : i₀ = p.1
        · exact ⟨i₁, fun h => hdiff (he.trans h.symm)⟩
        · exact ⟨i₀, he⟩
      obtain ⟨i, hi⟩ := hj
      have he := hc p.1 i
      simp only [faceNormal, Pi.single_apply, hi, ite_true, ite_false] at he
      split at he <;> norm_num at he
  · right
    rw [hqv] at hxy
    refine ⟨p, q', hi, fun z hz => face_near_of_active D e z x v.val h hxy ?_ ((hfaces _).mp v.property z).le⟩
    rcases hz with h | h
    · exact h ▸ hp
    · exact (Set.mem_singleton_iff.mp h) ▸ hq

/-- The fiber chart of `lem:lift` reconstructs weights with the specified sum. -/
theorem sum_weights [Fact (LogConcaveDensity f)] {D : LocalBlock π} (τ : QuantileChart f D)
    (e : Ext D) (s : Sums f D e) (a : Quantiles D) :
    (∑ i, τ.weights e s a i) = s.val := by
  let v := (τ.fiber e).symm (s, a)
  have hs := (congrArg Prod.fst (τ.fiber_eq e v)).trans (τ.sum_eq ⟨(e, v.val), v.property⟩)
  rw [show τ.fiber e v = (s,a) from (τ.fiber e).apply_symm_apply _] at hs
  exact hs.symm

/-- Two disjoint active replacements in `eq:jac` agree with reassembly of the
two blocks. The second replacement keeps the first block's new weights. -/
theorem reassemble_pair (D E : LocalBlock π)
    (w z : W d n) (vD : V (Fin D.length)) (vE : V (Fin E.length))
    (hD : ∀ i, z (π.val.scoredSite (D.toBlock.index i)) = vD i)
    (hE : ∀ i, z (π.val.scoredSite (E.toBlock.index i)) = vE i)
    (hext : ∀ x, (¬∃ i, π.val.scoredSite (D.toBlock.index i) = x) →
      (¬∃ i, π.val.scoredSite (E.toBlock.index i) = x) → z x = w x) :
    z = assemble (exterior E (assemble (exterior D w) vD)) vE := by
  classical
  funext x
  by_cases he : ∃ i, π.val.scoredSite (E.toBlock.index i) = x
  · obtain ⟨i, rfl⟩ := he
    rw [hE i, assemble_at_active E _ _ i]
  · rw [assemble, dite_eq_right he, exterior]
    by_cases hh : ∃ i, π.val.scoredSite (D.toBlock.index i) = x
    · obtain ⟨i, rfl⟩ := hh
      rw [hD i, assemble_at_active D _ _ i]
    · rw [assemble, dite_eq_right hh, exterior, hext x hh he]

/-- In `eq:stop`, a long excursion that contains one nearby level and omits another
has a nearby endpoint and therefore belongs to the exceptional family. -/
theorem exceptional_of_near_and_missing {π : Rep b hn} (G : PairGeometry n)
    (g : Exc π) (hlen : G.m ≤ (I g).card) {i j : Fin n}
    (hi : i ∈ I g) (hj : j ∉ I g)
    (hnearI : |(i.val : ℤ) - G.o.val| ≤ 5 * G.m)
    (hnearJ : |(j.val : ℤ) - G.o.val| ≤ 5 * G.m) : Exceptional G g := by
  obtain ⟨Q, hQ⟩ := g.property
  have he : I g = Q.levels := Finset.ext (fun i => by simpa only [I, Finset.mem_filter,
    Finset.mem_univ, true_and] using hQ i)
  refine ⟨hlen, ?_⟩
  rw [he] at hi hj ⊢
  have hI := DyadicGeometry.mem_levels.mp hi
  have hJ : j.val < Q.lo ∨ Q.hi ≤ j.val := by
    rw [DyadicGeometry.mem_levels] at hj
    omega
  rw [abs_le] at hnearI hnearJ
  rcases hJ with hJ | hJ
  · let left : Fin n := ⟨Q.lo, Q.nonempty.trans_le Q.upper⟩
    have hmem : left ∈ Q.levels := DyadicGeometry.mem_levels.mpr ⟨le_rfl, Q.nonempty⟩
    refine ⟨left, hmem, Or.inl ⟨hmem, fun k hk => (DyadicGeometry.mem_levels.mp hk).1⟩, ?_⟩
    rw [abs_le]
    dsimp [left]
    omega
  · let right : Fin n := ⟨Q.hi - 1, by have := Q.nonempty; have := Q.upper; omega⟩
    have hmem : right ∈ Q.levels := DyadicGeometry.mem_levels.mpr (by dsimp [right]; have := Q.nonempty; omega)
    refine ⟨right, hmem, Or.inr ⟨hmem, fun k hk => ?_⟩, ?_⟩
    · have hk' := (DyadicGeometry.mem_levels.mp hk).2
      change k.val ≤ Q.hi - 1
      omega
    · rw [abs_le]
      dsimp [right]
      omega

/-- Subtracting the two affine gaps gives the change in `lift-exterior`, equivalent to
the private `gap_change_sum` (`Lift.lean:138`) after distributing the sum. -/
theorem gap_assemble_sub (D : LocalBlock π) (e : Ext D) (g : Exc π) (v w : V (Fin D.length)) :
    gap g (assemble e v) - gap g (assemble e w) =
      (∑ i ∈ Finset.univ.filter (fun i => D.toBlock.index i ∈ I g), v i) -
        ∑ i ∈ Finset.univ.filter (fun i => D.toBlock.index i ∈ I g), w i := by
  rw [gap_assemble D e g v, gap_assemble D e g w, add_sub_add_left_eq_sub]

end StopRate
end

end VarianceBound.Fluctuation
