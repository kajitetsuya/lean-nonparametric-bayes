/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.PolyaTree.ProfileTail
public import NonparametricBayes.PolyaTree.UniformTruncation

/-! # Uniform empirical recentering on the sampling experiment
Castillo (2017), Theorem 3, p. 2081. Diverging cutoffs only
have to cross the shape profile up to fixed multiplicative
constants, and only eventually.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Filter Set
open scoped NNReal ENNReal Topology
namespace NonparametricBayes

variable {P : Measure (ℕ → Bool)} [IsProbabilityMeasure P] {a : ℕ → ℝ≥0}
    {n k : ℕ} {s : ℕ → ℝ} {b d c C H A B : ℝ}

def biasConstant (b d c C H A B : ℝ) :=
  max (2*(A*(4*H+2*C*A)/(1-d))*B) (B*meanScale b d c C H*(4*H+2*C*A))

theorem CenteredSplits.abs_centeringGap_le_biasConstant {y : TreeData n}
    (hu : CenteredSplits P a n H (posteriorSplit a y))
    (h : ProcessRegular P a b d c C) (hs : ShapeProfile a d A s)
    (hb : b ∈ Ioo (0:ℝ) 1) (hbd : b ≤ d) (hd : d ∈ Ioo (0:ℝ) 1)
    (hc : 0 < c) (hC : 0 ≤ C) (hh : 0 < H) (hn : 0 < n)
    (hB : 0 < B) (hk : ProfileCut d s B n k) (l : List Bool) :
    |centeringGap a k y l| ≤ biasConstant b d c C H A B * haarEnvelope l := by
  have h₀ : 0 ≤ biasConstant b d c C H A B := by
    have hA := hs.2.1
    have hv := sub_pos.mpr hd.2
    unfold biasConstant
    exact le_trans (by positivity) (le_max_left _ _)
  refine le_trans (b := biasConstant b d c C H A B * √(l.length+1:ℝ)) ?_
    (mul_le_mul_of_nonneg_left (sqrt_le_sqrt (by linarith)) h₀)
  rcases le_or_gt l.length k with hl|hl
  · exact (hu.abs_centeringGap_le h hs hb.1 hbd hd hc hC hh hn hk hl).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (sqrt_nonneg _))
  exact (hu.abs_centeringGap_le_meanScale h hs hb hbd hd hc hC hh hn hB hk hl).trans
    (mul_le_mul_of_nonneg_right (le_max_right _ _) (sqrt_nonneg _))

def GoodCenter (w : List Bool → ℝ) (ε : ℝ) (g : List Bool → ℝ) :=
  WeightedNull w g ∧ ∀ l, |g l| ≤ ε*w l

theorem ProcessRegular.tendsto_centering (h : ProcessRegular P a b d c C)
    (hs : ShapeProfile a d A s)
    (hb : b ∈ Ioo (0:ℝ) 1) (hbd : b ≤ d) (hd : d ∈ Ioo (0:ℝ) 1)
    (hc : 0 < c) (hC : 0 ≤ C) (hB : 0 < B)
    {L : ℕ → ℕ} (hL : Tendsto L atTop atTop)
    (hk : ∀ᶠ n in atTop, ProfileCut d s B n (L n))
    {w : List Bool → ℝ} (hw : ∀ l, 0 < w l) (hr : WeightedNull w haarEnvelope)
    {ε : ℝ} (he : 0 < ε) :
    Tendsto (fun n => sampleLaw P n
      {y | ¬ GoodCenter w ε (centeringGap a (L n) y)}) atTop (𝓝 0) := by
  refine tendsto_order.mpr ⟨fun u hu => (not_lt_of_ge bot_le hu).elim,?_⟩
  intro u hu
  obtain ⟨δ,hδ,hδ'⟩ := exists_between hu
  obtain ⟨H,hH,ht,he'⟩ := exists_haar_tail_choice hδ
  have ha := h.positive_shape hc
  have hf := eventually_weightedNull_and_abs_le (D := TreeData) (X := fun n => centeringGap a (L n))
    (tendsto_centeringGap ha hL) hw hr (biasConstant b d c C H A B) he
  filter_upwards [hf,hk,eventually_gt_atTop (0:ℕ)] with n hn hkn hn'
  have hh : ENNReal.ofReal (16*exp (-(H^2/256))) ≤ δ :=
    (ENNReal.ofReal_le_ofReal (by linarith [exp_pos (-(H^2/256))])).trans he'
  refine lt_of_le_of_lt ((measure_mono ?_).trans (sample_centered_splits_le P n ha hH ht))
    (hh.trans_lt hδ')
  intro y hy hsplit
  exact hy (hn y
      (CenteredSplits.abs_centeringGap_le_biasConstant hsplit h hs hb hbd hd hc hC hH hn' hB hkn))

end NonparametricBayes
