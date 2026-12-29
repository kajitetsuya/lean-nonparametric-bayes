/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.GaussianProcess.CovarianceBody

/-! # Dual characterization of Gaussian approximation costs
GV (2017), (11.11), p. 319 and Lemma I.28, pp. 589–590.
Upper bounds on the infimum are expressed by arbitrarily
small slack. A separating functional produces a contradiction
whenever no finite covariance direction realizes a strict budget.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set Real Metric
namespace NonparametricBayes

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem exists_norm_separation {S : Set E} (hs : Convex ℝ S) {w : E} {r : ℝ}
    (_hr : 0 < r) (h : ∀ y ∈ S, r ≤ dist w y) :
    ∃ L : StrongDual ℝ E, ‖L‖ ≤ 1 ∧ ∀ y ∈ S, r + L y ≤ L w := by
  let T := (fun y => w-y) '' S
  have ht : Convex ℝ T := by
    rintro _ ⟨y,hy,rfl⟩ _ ⟨z,hz,rfl⟩ a b ha hb hab
    refine ⟨_,hs hy hz ha hb hab,?_⟩
    change w-(a • y+b • z) = a • (w-y)+b • (w-z)
    rw [smul_sub,smul_sub,sub_add_sub_comm,← add_smul,hab,one_smul]
  have hd : ∀ z ∈ T, r ≤ ‖z‖ := by
    rintro _ ⟨y,hy,rfl⟩
    simpa only [dist_eq_norm] using h y hy
  obtain ⟨L,hL,hT⟩ := exists_uniform_separator ht continuous_norm (convexOn_norm (convex_univ))
    norm_nonneg (fun a ha y => by rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg ha]) hd
  refine ⟨L,L.opNorm_le_bound zero_le_one ?_,?_⟩
  · intro y
    have hneg := hL (-y)
    rw [norm_neg,map_neg] at hneg
    rw [Real.norm_eq_abs,one_mul]
    exact abs_le.mpr ⟨by linarith,hL _⟩
  intro y hy
  have he := hT _ ⟨y,hy,rfl⟩
  rw [map_sub] at he
  linarith

variable [MeasurableSpace E] [BorelSpace E] {μ : Measure E}

def DualShiftCost (μ : Measure E) (w : E) (r A : ℝ) :=
  ∀ L : StrongDual ℝ E, L w - r*‖L‖ - dualSize μ L ^ 2/2 ≤ A

def PrimalShiftCost (μ : Measure E) (w : E) (r A : ℝ) :=
  ∀ a : ℝ, A < a → ∃ b : ℝ, 0 ≤ b ∧ b^2/2 ≤ a ∧
    ∃ y ∈ closure (shiftBody μ b), dist w y ≤ r

variable [SecondCountableTopology E] [CompleteSpace E] [IsGaussian μ]
    {w : E} {r A b : ℝ}

theorem exists_shiftBody_separation (hc : (∫ x, x ∂μ) = 0) (hb : 0 ≤ b) (hr : 0 < r)
    (h : ∀ y ∈ shiftBody μ b, r ≤ dist w y) :
    ∃ L : StrongDual ℝ E, ‖L‖ ≤ 1 ∧ r+b*dualSize μ L ≤ L w := by
  obtain ⟨L,hl,he⟩ := exists_norm_separation (convex_shiftBody μ b) hr h
  obtain ⟨z,hz,hz'⟩ := exists_mem_shiftBody_and_eq_dualSize hc hb L
  exact ⟨L,hl,by rw [← hz']; exact he z hz⟩

theorem DualShiftCost.exists_dualSize_le_and_dist_covDirection_lt (h : DualShiftCost μ w r A)
    (hc : (∫ x, x ∂μ) = 0)
    (hw : w ∈ closure (range (covDirection μ))) (hr : 0 < r)
    (hb : 0 ≤ b) (ha : A < b^2/2) :
    ∃ L : StrongDual ℝ E, dualSize μ L ≤ b ∧ dist w (covDirection μ L) < r := by
  by_contra! hn
  have he : ∀ y ∈ shiftBody μ b, r ≤ dist w y := by
    rintro _ ⟨M,hM,rfl⟩
    exact hn M hM
  obtain ⟨L,hl,hs⟩ := exists_shiftBody_separation hc hb hr he
  by_cases hz : dualSize μ L = 0
  · rw [covariance_zero_annihilates hc hz hw,hz,mul_zero,add_zero] at hs
    exact hr.not_ge hs
  have hp := (dualSize_nonneg μ L).lt_of_ne (Ne.symm hz)
  let t := b/dualSize μ L
  have ht : 0 ≤ t := div_nonneg hb hp.le
  have he' : t*dualSize μ L = b := div_mul_cancel₀ _ hz
  have hu := h (t • L)
  rw [smul_apply,smul_eq_mul,norm_smul,Real.norm_eq_abs,
    dualSize_smul,abs_of_nonneg ht,he'] at hu
  have hv := mul_le_mul_of_nonneg_left hs ht
  have hi := mul_le_mul_of_nonneg_left hl (mul_nonneg hr.le ht)
  linarith [congrArg (fun z => b*z) he']

omit [SecondCountableTopology E] [CompleteSpace E] [IsGaussian μ] in
theorem DualShiftCost.nonneg (h : DualShiftCost μ w r A) : 0 ≤ A := by
  simpa [dualSize] using h 0

theorem dualShiftCost_iff (hc : (∫ x, x ∂μ) = 0)
    (hw : w ∈ closure (range (covDirection μ))) (hr : 0 < r) :
    DualShiftCost μ w r A ↔ PrimalShiftCost μ w r A := by
  constructor
  · intro h a ha
    have hp := h.nonneg.trans_lt ha
    have he : (√(2*a))^2/2 = a := by rw [sq_sqrt (by positivity)];ring
    obtain ⟨L,hL,hl⟩ :=
        h.exists_dualSize_le_and_dist_covDirection_lt hc hw hr (sqrt_nonneg _) (ha.trans_eq he.symm)
    exact ⟨_,sqrt_nonneg _,he.le,_,subset_closure ⟨L,hL,rfl⟩,hl.le⟩
  intro h L
  by_contra! hh
  obtain ⟨a,ha,hu⟩ := exists_between hh
  obtain ⟨b,hb,hc',y,hy,hd⟩ := h a ha
  have hv := (le_abs_self _).trans (shiftBody_dual_le hc hy L)
  have ht := (L.le_opNorm (w-y)).trans (mul_le_mul_of_nonneg_left
    (show ‖w-y‖ ≤ r by rwa [← dist_eq_norm]) (norm_nonneg _))
  rw [map_sub,Real.norm_eq_abs] at ht
  linarith [le_abs_self (L w-L y),sq_nonneg (dualSize μ L-b)]

end NonparametricBayes
