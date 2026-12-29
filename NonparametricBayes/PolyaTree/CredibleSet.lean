/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.PolyaTree.CredibleBall
public import NonparametricBayes.PolyaTree.CredibleDiameter
public import NonparametricBayes.PolyaTree.SelectedLaws

/-! # Credible sets for self-similar densities
Castillo and Mismer, arXiv:1911.12106v2, Theorem 4, p. 15 of the PDF, with its proof on pp. 24–27. The credible set intersects the multiscale ball with the regularity constraint. This file shows that the estimated regularity is accurate, uniformly over self-similar densities. Coverage, credibility, and the diameter are in `CredibleTheorem`.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Topology
namespace NonparametricBayes

variable {X : Type*} [mX : MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ] {code : X → ℕ → Bool} {α α₀ H c C κ ε p : ℝ}
  {w : ℕ → ℕ → unitInterval} {v u : ℕ → ℝ} {m L : ℕ → ℕ} {j₀ : ℕ} {Γ : ℕ → Measure (ProbabilityMeasure X)}
  [∀ n, IsProbabilityMeasure (Γ n)] {S : ∀ n : ℕ, Kernel (Fin n → X) (ProbabilityMeasure X)} [∀ n, IsMarkovKernel (S n)]

/-- The regularity estimate from the posterior medians of the splits. -/
def posteriorRegularity (code : X → ℕ → Bool) (n : ℕ) (R : Measure (ProbabilityMeasure X)) : ℝ :=
  regularityEstimate n (medianDepth R (lawSplit code))

/-- The laws with densities in the multiscale ball that satisfy the regularity constraint. The set contains laws with densities, and not arbitrary coefficient sequences as (39) of the source could be read. The constraints do not involve the constant coefficient, so its value must be fixed for the diameter to be finite. -/
def credibleSet (μ : Measure X) (code : X → ℕ → Bool) (v : ℕ → ℝ) (α₀ : ℝ) {n : ℕ} (L : ℕ) (p u : ℝ) (y : Fin n → X)
    (R : Measure (ProbabilityMeasure X)) : Set (ProbabilityMeasure X) :=
  {q | (q : Measure X) ≪ μ ∧ q ∈ credibleBall code v L p y R ∧
    HaarBounded (binaryMass ((q : Measure X).map code)) α₀ L (posteriorRegularity code n R) u}

/-- A split that is detectable at depth `k` below the cutoff. -/
theorem detectable_le {G K ζ z : ℝ} (hα : 0 < α) (hG : 0 < G) (hz : 0 < z) (hζ : 0 < ζ) {J b k : ℕ}
    (hJ : (2:ℝ)^J ≤ 2*cutSize α G z) (hb : K^2*(2^(1+2*α)*G)*(1/2)^b ≤ ζ^2) (hk : k+b ≤ J) :
    K*√(2^k*z) ≤ ζ*((2:ℝ)^(-α))^k := by
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [mul_pow,mul_pow,sq_sqrt (by positivity)]
  have hy : 0 ≤ cutSize α G z := rpow_nonneg (by positivity) _
  have e₁ : cutSize α G z^(1+2*α) = G/z := by
    rw [cutSize,← rpow_mul (by positivity),one_div_mul_cancel (by linarith),rpow_one]
  have h₁ : ((2:ℝ)^J)^(1+2*α) ≤ 2^(1+2*α)*(G/z) := by
    rw [← e₁,← mul_rpow two_pos.le hy]
    exact rpow_le_rpow (by positivity) hJ (by linarith)
  have h₂ : ((2:ℝ)^k)^(1+2*α)*2^b ≤ ((2:ℝ)^J)^(1+2*α) := by
    calc _ ≤ ((2:ℝ)^k)^(1+2*α)*((2:ℝ)^b)^(1+2*α) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          nth_rw 1 [← rpow_one ((2:ℝ)^b)]
          exact rpow_le_rpow_of_exponent_le (one_le_pow₀ one_le_two) (by linarith)
      _ = ((2:ℝ)^(k+b))^(1+2*α) := by rw [← mul_rpow (by positivity) (by positivity),pow_add]
      _ ≤ _ := rpow_le_rpow (by positivity) (pow_le_pow_right₀ one_le_two hk) (by linarith)
  have e₂ : ((2:ℝ)^k)^(1+2*α)*(((2:ℝ)^(-α))^k)^2 = 2^k := by
    rw [← rpow_natCast 2 k,← rpow_mul_natCast two_pos.le,← rpow_mul_natCast two_pos.le,← rpow_mul two_pos.le,← rpow_add two_pos]
    congr 1
    push_cast
    ring
  have h₃ : K^2*(((2:ℝ)^k)^(1+2*α)*z) ≤ ζ^2 := by
    refine le_trans ?_ hb
    have h₄ : ((2:ℝ)^k)^(1+2*α)*z ≤ 2^(1+2*α)*G*(1/2)^b := by
      rw [one_div,inv_pow,← div_eq_mul_inv,le_div_iff₀ (by positivity)]
      calc _ = ((2:ℝ)^k)^(1+2*α)*2^b*z := by ring
        _ ≤ 2^(1+2*α)*(G/z)*z := mul_le_mul_of_nonneg_right (h₂.trans h₁) hz.le
        _ = _ := by field_simp
    calc _ ≤ K^2*(2^(1+2*α)*G*(1/2)^b) := mul_le_mul_of_nonneg_left h₄ (sq_nonneg _)
      _ = _ := by ring
  calc _ = K^2*(((2:ℝ)^k)^(1+2*α)*z)*(((2:ℝ)^(-α))^k)^2 := by
        nth_rw 1 [← e₂]
        ring
    _ ≤ _ := mul_le_mul_of_nonneg_right h₃ (sq_nonneg _)

theorem average_le {Y Z : Type*} [MeasurableSpace Y] [MeasurableSpace Z] {P : Measure Y}
    {R : Kernel Y Z} {A : Set Z} (hA : MeasurableSet A)
    {δ e : ℝ} (hδ : 0 < δ) (h : (R ∘ₘ P) A ≤ ENNReal.ofReal (e*δ)) : P {y | ENNReal.ofReal δ ≤ R y A} ≤ ENNReal.ofReal e := by
  rw [Measure.bind_apply hA R.aemeasurable] at h
  have h₁ := mul_meas_ge_le_lintegral₀ (μ := P) (R.measurable_coe hA).aemeasurable (ENNReal.ofReal δ)
  have h₂ := h₁.trans h
  have hδ₁ : ENNReal.ofReal δ ≠ 0 := (ENNReal.ofReal_pos.mpr hδ).ne'
  rw [mul_comm e,ENNReal.ofReal_mul hδ.le] at h₂
  exact (ENNReal.mul_le_mul_iff_right hδ₁ ENNReal.ofReal_ne_top).mp h₂

theorem measurableSet_lawNear (hc : Measurable code) (P : Measure (ℕ → Bool)) (K x : ℝ) (n J : ℕ) :
    MeasurableSet {q | ¬NearSplits P K x n J (lawSplit code q)} :=
  (measurable_lawCode hc (measurableSet_near P K x n J)).compl

/-- With high probability the regularity estimate is accurate, and the constraint with a constant bound holds for the truth and with high posterior probability. -/
theorem exists_posterior_regularity {a : Bool → ℝ≥0} (ha : ∀ i, 0 < a i) (hc : Measurable code)
    (hg : mX = MeasurableSpace.pi.comap code) (hμ : μ.map code = uniformPaths Bool)
    (hα₀ : 0 < α₀) (hα₁ : α₀ ≤ α) (hc₀ : 0 < c) (hC : c ≤ C) (hε : 0 < ε) (hκ : 2*log 2 < κ) (hw : DecayingWeights w κ)
    (hm : ∀ᶠ n : ℕ in atTop, ∀ k ≤ m n, w n k = 1) (hw₁ : ∀ n, ∀ k, L n < k → w n k = 0)
    (hL : Tendsto (fun n : ℕ => (2:ℝ)^L n*(log n/n)) atTop (𝓝 0))
    (hΓ : ∀ n, (Γ n).map (lawCode code) = nodeLawPrior (spikeTree (w n) (dirichletLaw a)))
    (hS : ∀ n, IsPosterior (Γ n) (sampleIID X n) (S n)) :
    ∃ T > (0:ℝ), ∃ M > (0:ℝ), ∀ δ > (0:ℝ), ∀ᶠ n : ℕ in atTop, ∀ f : X → ℝ, HaarRegular μ code f α H c C → SelfSimilar μ code f α ε j₀ →
      sampleLaw (profileLaw μ f) n {y | ¬((∀ k : ℕ, (k:ℝ) ≤ L n/α₀ → k*|posteriorRegularity code n (S n y)-α| ≤ T) ∧
        HaarBounded (binaryMass ((profileLaw μ f).map code)) α₀ (L n) (posteriorRegularity code n (S n y)) M ∧
        S n y {q | ¬HaarBounded (binaryMass ((q : Measure X).map code)) α₀ (L n) (posteriorRegularity code n (S n y)) M} ≤
          ENNReal.ofReal δ)} ≤ ENNReal.ofReal δ := by
  have hα : 0 < α := hα₀.trans_le hα₁
  let C₁ := max C (H/(2*c))
  have hC₀ : 0 < C₁ := hc₀.trans_le (hC.trans (le_max_left _ _))
  obtain ⟨G,hG,K,hK,J,hJ,hJ₁,h⟩ :=
      exists_law_selection (H := H) ha hc hg hμ hα hc₀ hC hκ hw hm hw₁ hΓ hS
  have hG₀ : 0 < G := one_pos.trans_le hG
  obtain ⟨k₀,ζ,hζ,hs⟩ := SelfSimilar.exists_split hc hg hμ hα hc₀ hC₀.le hε
  obtain ⟨b,hb⟩ : ∃ b : ℕ, K^2*(2^(1+2*α)*G)*(1/2)^b < ζ^2 := by
    have h := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)).const_mul (K^2*(2^(1+2*α)*G))
    rw [mul_zero] at h
    exact (h.eventually (gt_mem_nhds (by positivity))).exists
  obtain ⟨T,hT,h₁⟩ := regularity_estimate_error hα hα₀ hG hJ₁ hL (k₀+b)
  have hb₁ : 0 < 1-(2:ℝ)^(-α) := by linarith [(dyadic_decay_mem_Ioo hα).2]
  have hH : 0 < haarConstant α C₁ K := by unfold haarConstant; positivity
  let M := 2^T*(2*C₁^2+haarConstant α C₁ K*√(2^(1+2*α)*G))
  refine ⟨T,hT,M,by positivity,fun δ hδ => ?_⟩
  let δ₁ := min δ (1/4)
  have hδ₁ : 0 < δ₁ := lt_min hδ (by norm_num)
  let η := min (c/(2*C₁)/K) (1/3)
  have hη : 0 < η := by positivity
  have hJ₂ : ∀ᶠ n : ℕ in atTop, √((2:ℝ)^J n*(log n/n)) < η := by
    have h := (continuous_sqrt.tendsto 0).comp hJ
    rw [sqrt_zero] at h
    exact h.eventually (gt_mem_nhds hη)
  have hJ₃ : Tendsto J atTop atTop := by
    refine tendsto_atTop.mpr fun N => ?_
    have h₂ : Tendsto (fun n : ℕ => log n/(n:ℝ)) atTop (𝓝 0) := tendsto_log_sample_ratio_zero
    have hy := (h₂.const_mul (((2:ℝ)^N)^(1+2*α)))
    rw [mul_zero] at hy
    filter_upwards [hJ₁,hy.eventually (gt_mem_nhds hG₀),eventually_ge_atTop 2] with n h₃ h₄ h₅
    have hn : (1:ℝ) < n := by exact_mod_cast h₅
    have hz : 0 < log n/(n:ℝ) := div_pos (log_pos hn) (by linarith)
    have h₆ : (2:ℝ)^N ≤ cutSize α G (log n/n) := by
      rw [cutSize]
      have h₇ : ((2:ℝ)^N)^(1+2*α) ≤ G/(log n/n) := (le_div_iff₀ hz).mpr h₄.le
      have h₈ := rpow_le_rpow (by positivity) h₇ (by positivity : 0 ≤ 1/(1+2*α))
      rwa [← rpow_mul (by positivity),mul_one_div_cancel (by linarith),rpow_one] at h₈
    exact (pow_le_pow_iff_right₀ one_lt_two).mp (h₆.trans h₃.1)
  filter_upwards [h (δ*δ₁) (by positivity),h₁,hJ₁,hJ₂,hJ₃.eventually_ge_atTop (j₀+k₀+b),eventually_ge_atTop 2]
    with n h₂ h₃ h₄ h₅ h₆ h₇ f hf hsim
  have hn : (1:ℝ) < n := by exact_mod_cast h₇
  have hn₀ : (0:ℝ) < n := by linarith
  have hz : 0 < log n/(n:ℝ) := div_pos (log_pos hn) hn₀
  have hi := hf.density.isProbabilityMeasure_profileLaw
  have hi₁ : IsProbabilityMeasure ((profileLaw μ f).map code) := ⟨by rw [Measure.map_apply hc .univ,preimage_univ,measure_univ]⟩
  have hP := hf.regularPathTruth_map_profileLaw hc hμ hc₀
  have h₈ :=
      average_le (measurableSet_lawNear hc ((profileLaw μ f).map code) K (log n) n (J n)) hδ₁
        (h₂ f hf)
  refine h₈.trans' (measure_mono fun y hy => ?_)
  by_contra hn'
  have h₉ : S n y {q | ¬NearSplits ((profileLaw μ f).map code) K (log n) n (J n) (lawSplit code q)} < ENNReal.ofReal δ₁ := not_le.mp hn'
  have h₁₀ : S n y {q | ¬NearSplits ((profileLaw μ f).map code) K (log n) n (J n) (lawSplit code q)} < 1/2 := by
    refine h₉.trans_le ((ENNReal.ofReal_le_ofReal (min_le_right _ _)).trans ?_)
    rw [show (1/2:ℝ≥0∞) = ENNReal.ofReal (1/2) by rw [ENNReal.ofReal_div_of_pos two_pos]; simp]
    exact ENNReal.ofReal_le_ofReal (by norm_num)
  obtain ⟨l,hl₁,hl₂,hl₃⟩ := hs f j₀ hf.density hP hsim (J n-(k₀+b)) (by lia)
  have hlJ : l.length < J n := by lia
  have hr (k : ℕ) (hk : k < J n) : √(2^k*log n/n) < η := by
    refine lt_of_le_of_lt (sqrt_le_sqrt ?_) h₅
    rw [mul_div_assoc]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ one_le_two hk.le) hz.le
  have hd := length_le_medianDepth_and_medianDepth_lt (measurable_lawSplit hc) h₁₀ (fun j hj => by
      have q₁ : K*√(2^j.length*log n/n) < c/(2*C₁) := by
        have := (hr _ hj).trans_le (min_le_left _ _)
        rwa [lt_div_iff₀ hK,mul_comm] at this
      have q₂ := hP.binaryTransition_mem_Icc_two_mul hc₀ j
      exact ⟨q₁.trans_le q₂.1,by linarith [q₂.2]⟩) hlJ (by
      refine lt_of_le_of_lt ?_ hl₃
      rw [mul_div_assoc]
      exact detectable_le hα hG₀ hz hζ h₄.2 hb.le (by lia))
  have he := h₃ (medianDepth (S n y) (lawSplit code)) (by lia) hd.2
  have hpow : (0:ℝ) < 2^T := by positivity
  refine hy ⟨he,fun j => (haarBounded_truth hP hC₀.le hα₁ hT.le he j).trans ?_,?_⟩
  · simp only [M]
    refine mul_le_mul_of_nonneg_left ?_ hpow.le
    have : 0 ≤ haarConstant α C₁ K*√(2^(1+2*α)*G) := by positivity
    linarith
  · refine (h₉.le.trans (ENNReal.ofReal_le_ofReal (min_le_left _ _))).trans' (measure_mono fun q hq hq₁ => hq ?_)
    have hi₂ : IsProbabilityMeasure ((q : Measure X).map code) := ⟨by rw [Measure.map_apply hc .univ,preimage_univ,measure_univ]⟩
    refine haarBounded_near hP hα hC₀.le hK.le hα₁ hT.le he hG₀ (by lia) h₄.2 ?_ hq₁
    have := h₅.le.trans (min_le_right _ _)
    linarith

end NonparametricBayes
