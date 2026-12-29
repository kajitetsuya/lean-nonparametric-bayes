/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Semiparametric.NonlinearModel

/-! # Bernstein–von Mises theorems for nonlinear regression
Monard, Nickl, and Paternain, Annals of Statistics, DOI 10.1214/21-AOS2082, Theorems 3.7 and 3.8, journal p. 3268 (PDF p. 14). All limits are under the law of the observations at a fixed truth, for every version of the posterior. The conditions concern the regression function divided by the noise level. They follow from the printed conditions, and at noise level one the limiting variance is the printed one.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter Metric
open scoped ENNReal NNReal Topology
namespace NonparametricBayes.NonlinearInverseProblem
open Chain FractionalPosterior InverseProblem

section Limits
variable {ι : Type*} {l : Filter ι} {Y : ι → Type*} [∀ i, MeasurableSpace (Y i)] {P : ∀ i, Measure (Y i)}

/-- Limits in outer probability can be computed before an invertible change of the observations. -/
theorem tendsto_outer_pullback {β : Type*} {Z : ι → Type*} [∀ i, MeasurableSpace (Z i)]
    {U : ∀ i, Y i → Z i}
    (hU : ∀ i, MeasurableEmbedding (U i)) {g : (Σ i, Z i) → β} {M : Filter β}
    (h : Tendsto g (outerLimit l fun i => (P i).map (U i)) M) :
    Tendsto (fun q : Σ i, Y i => g ⟨q.1,U q.1 q.2⟩) (outerLimit l P) M := by
  intro s hs
  have h₁ : Tendsto (fun i => (P i).map (U i) {y | g ⟨i,y⟩ ∉ s}) l (𝓝 0) := h hs
  exact h₁.congr fun i => (hU i).map_apply (P i) {y | g ⟨i,y⟩ ∉ s}

/-- Weak limits are stable under errors that vanish in probability, on changing sample spaces. -/
theorem tendsto_weak_stable [l.IsCountablyGenerated] [∀ i, IsProbabilityMeasure (P i)]
    {f g : ∀ i, Y i → ℝ}
    (hf : ∀ i, Measurable (f i)) (hg : ∀ i, Measurable (g i)) {Q : ProbabilityMeasure ℝ}
    (h : Tendsto (fun q : Σ i, Y i => f q.1 q.2-g q.1 q.2) (outerLimit l P) (𝓝 0))
    (h' : Tendsto (fun i => law (P i) (hg i)) l (𝓝 Q)) : Tendsto (fun i => law (P i) (hf i)) l (𝓝 Q) := by
  refine tendsto_iff_forall_lipschitz_integral_tendsto.mpr fun F hb hL => ?_
  have h₁ := tendsto_iff_forall_lipschitz_integral_tendsto.mp h' F hb hL
  obtain ⟨M,hM⟩ := hb
  obtain ⟨L,hL⟩ := hL
  have hM₀ : 0 ≤ M := dist_nonneg.trans (hM 0 0)
  have hc := hL.continuous
  have hi {u : ∀ i, Y i → ℝ} (hu : ∀ i, Measurable (u i)) (i : ι) : Integrable (fun y => F (u i y)) (P i) := by
    refine Integrable.of_bound (hc.measurable.comp (hu i)).aestronglyMeasurable (‖F 0‖+M) (ae_of_all _ fun y => ?_)
    have h₂ := hM (u i y) 0
    rw [dist_eq_norm] at h₂
    have h₃ := norm_le_norm_add_norm_sub' (F (u i y)) (F 0)
    linarith
  have he {u : ∀ i, Y i → ℝ} (hu : ∀ i, Measurable (u i)) (i : ι) :
      ∫ x, F x ∂(law (P i) (hu i) : Measure ℝ) = ∫ y, F (u i y) ∂P i :=
    integral_map (hu i).aemeasurable hc.aestronglyMeasurable
  have h₄ : Tendsto (fun i => (∫ y, F (f i y) ∂P i)-∫ y, F (g i y) ∂P i) l (𝓝 0) := by
    refine Metric.tendsto_nhds.mpr fun ε hε => ?_
    let r := ε/(2*(L+1))
    have hr : 0 < r := by positivity
    have h₅ := tendsto_outerLimit_iff.mp h (Ioo (-r) r) (Ioo_mem_nhds (neg_lt_zero.mpr hr) hr)
    have h₆ := ((ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h₅).const_mul M
    rw [ENNReal.toReal_zero,mul_zero] at h₆
    filter_upwards [h₆.eventually (gt_mem_nhds (half_pos hε))] with i h₇
    let A := {y | f i y-g i y ∉ Ioo (-r) r}
    have hA : MeasurableSet A := ((hf i).sub (hg i)) measurableSet_Ioo.compl
    have h₈ : ∀ y, ‖F (f i y)-F (g i y)‖ ≤ L*r+A.indicator (fun _ => M) y := fun y => by
      by_cases hy : y ∈ A
      · rw [indicator_of_mem hy]
        have := hM (f i y) (g i y)
        rw [dist_eq_norm] at this
        have : (0:ℝ) ≤ L*r := by positivity
        linarith
      · rw [indicator_of_notMem hy,add_zero]
        have h₉ : f i y-g i y ∈ Ioo (-r) r := not_not.mp hy
        have h₁₀ := hL.dist_le_mul (f i y) (g i y)
        rw [dist_eq_norm,Real.dist_eq] at h₁₀
        exact h₁₀.trans (mul_le_mul_of_nonneg_left (abs_le.mpr ⟨h₉.1.le,h₉.2.le⟩) L.2)
    rw [dist_zero_right,← integral_sub (hi hf i) (hi hg i)]
    have h₁₁ : Integrable (fun y => L*r+A.indicator (fun _ => M) y) (P i) :=
      (integrable_const _).add ((integrable_const M).indicator hA)
    refine (norm_integral_le_of_norm_le h₁₁ (ae_of_all _ h₈)).trans_lt ?_
    rw [integral_add (integrable_const _) ((integrable_const M).indicator hA),integral_indicator_const _ hA]
    have h₁₂ : L*r ≤ ε/2 := by
      simp only [r]
      rw [mul_div_assoc',div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith [L.2]
    have h₁₃ : M*(P i).real A < ε/2 := h₇
    simp only [integral_const,probReal_univ,smul_eq_mul,one_mul]
    linarith
  have h₅ := h₄.add h₁
  rw [zero_add] at h₅
  refine h₅.congr fun i => ?_
  rw [he hf i,he hg i,sub_add_cancel]

end Limits

variable {X V E : Type*} [MeasurableSpace X] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] {ι : Type*} {l : Filter ι} {T : E →ₗ[ℝ] X → V} {C : ℝ} {Λ : Measure X}
    [IsProbabilityMeasure Λ] {θ₀ h : E}

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] in
/-- The normalized noise sums of a bounded function are asymptotically normal. -/
theorem tendsto_noise_central {r : X → V} (hr : Measurable r) {B : ℝ} (hB : ∀ x, ‖r x‖ ≤ B)
    {n : ι → ℕ}
    (hn : Tendsto (fun i => (n i:ℝ)) l atTop) :
    Tendsto (fun i => law (noiseLaw V Λ (n i)) ((noiseSum_measurable (n := n i) hr).div_const √(n i))) l
      (𝓝 (centered (∫ x, ‖r x‖^2 ∂Λ).toNNReal)) := by
  refine tendsto_weak_gaussian fun t => ?_
  let v := ∫ x, ‖r x‖^2 ∂Λ
  have hv : 0 ≤ v := integral_nonneg fun _ => sq_nonneg _
  have hz (x) : ‖r x‖^2 ≤ B^2 := pow_le_pow_left₀ (norm_nonneg _) (hB x) 2
  have hi : Integrable (fun x => ‖r x‖^2) Λ := Integrable.of_bound (by fun_prop) (B^2)
    (ae_of_all _ fun x => by rw [norm_of_nonneg (sq_nonneg _)];exact hz x)
  have he (i : ι) : laplace (law (noiseLaw V Λ (n i)) ((noiseSum_measurable (n := n i) hr).div_const √(n i))) t =
      (∫⁻ x, ENNReal.ofReal (exp ((t/√(n i))^2*‖r x‖^2/2)) ∂Λ)^n i := by
    rw [laplace_eq_lintegral_expo,← noise_moment_eq hr]
    refine lintegral_congr fun ω => ?_
    rw [expo]
    congr 2
    ring
  simp_rw [he]
  rw [coe_toNNReal _ hv]
  have h₁ : Tendsto (fun i => v*t^2/2+t^4*B^4/4*(1/n i)) l (𝓝 (v*t^2/2)) := by
    have h := (tendsto_inv_atTop_zero.comp hn).const_mul (t^4*B^4/4)
    simpa using h.const_add (v*t^2/2)
  have h₂ : Tendsto (fun i => t^2*B^2/2*(1/n i)) l (𝓝 0) := by
    simpa using (tendsto_inv_atTop_zero.comp hn).const_mul (t^2*B^2/2)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (ENNReal.tendsto_ofReal h₁.rexp) ?_ ?_
  all_goals
    filter_upwards [hn.eventually_gt_atTop 0,h₂.eventually (gt_mem_nhds one_pos)] with i hi₀ hi₁
    let a := t^2/(2*n i)
    have ha : 0 ≤ a := by positivity
    have hy (x) : (t/√(n i))^2*‖r x‖^2/2 = a*‖r x‖^2 := by
      rw [div_pow,sq_sqrt hi₀.le]
      simp only [a]
      field_simp
    have hu (x) : a*‖r x‖^2 ≤ 1 := by
      refine (mul_le_mul_of_nonneg_left (hz x) ha).trans (le_of_eq_of_le ?_ hi₁.le)
      simp only [a]
      field_simp
    have hii : Integrable (fun x => exp (a*‖r x‖^2)) Λ := Integrable.of_bound (by fun_prop) (exp 1)
      (ae_of_all _ fun x => by rw [norm_of_nonneg (exp_pos _).le];exact exp_le_exp.mpr (hu x))
    simp_rw [hy]
    rw [← ofReal_integral_eq_lintegral_ofReal hii (ae_of_all _ fun _ => (exp_pos _).le),
      ← ENNReal.ofReal_pow (integral_nonneg fun _ => (exp_pos _).le)]
    refine ENNReal.ofReal_le_ofReal ?_
  · have h₃ : exp (a*v) ≤ ∫ x, exp (a*‖r x‖^2) ∂Λ := by
      have h₄ : ∫ x, exp (a*v)*(1-a*v+a*‖r x‖^2) ∂Λ = exp (a*v) := by
        rw [integral_const_mul,integral_add (integrable_const _) (hi.const_mul a),integral_const_mul]
        simp only [integral_const,probReal_univ,smul_eq_mul,one_mul]
        change exp (a*v)*(1-a*v+a*v) = _
        ring
      rw [← h₄]
      refine integral_mono (((integrable_const _).add (hi.const_mul a)).const_mul _) hii fun x => ?_
      have h₅ := mul_le_mul_of_nonneg_left (add_one_le_exp (a*‖r x‖^2-a*v)) (exp_pos (a*v)).le
      rw [← exp_add,add_sub_cancel] at h₅
      change exp (a*v)*(1-a*v+a*‖r x‖^2) ≤ exp (a*‖r x‖^2)
      linarith
    have h₄ := pow_le_pow_left₀ (exp_pos _).le h₃ (n i)
    rw [← exp_natCast_mul] at h₄
    refine le_of_eq_of_le ?_ h₄
    congr 1
    simp only [a]
    field_simp
  · have h₃ : ∫ x, exp (a*‖r x‖^2) ∂Λ ≤ exp (a*v+a^2*B^4) := by
      have h₄ : ∫ x, 1+a^2*B^4+a*‖r x‖^2 ∂Λ = 1+a^2*B^4+a*v := by
        rw [integral_add (integrable_const _) (hi.const_mul a),integral_const_mul]
        simp only [integral_const,probReal_univ,smul_eq_mul,one_mul]
        rfl
      refine (integral_mono hii ((integrable_const _).add (hi.const_mul a)) fun x => ?_).trans
        (h₄.trans_le (by linarith [add_one_le_exp (a*v+a^2*B^4)]))
      have h₅ : 0 ≤ a*‖r x‖^2 := by positivity
      have h₆ := abs_exp_sub_one_sub_id_le (abs_le.mpr ⟨by linarith,hu x⟩)
      have h₇ : (a*‖r x‖^2)^2 ≤ a^2*B^4 := by
        have h₈ : ‖r x‖^4 ≤ B^4 := pow_le_pow_left₀ (norm_nonneg _) (hB x) 4
        calc _ = a^2*‖r x‖^4 := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_left h₈ (sq_nonneg a)
      have h₈ := (abs_le.mp h₆).2
      change exp (a*‖r x‖^2) ≤ 1+a^2*B^4+a*‖r x‖^2
      linarith
    have h₄ := pow_le_pow_left₀ (integral_nonneg fun _ => (exp_pos _).le) h₃ (n i)
    rw [← exp_natCast_mul] at h₄
    refine h₄.trans_eq ?_
    congr 1
    simp only [a]
    field_simp
    ring

/-- The efficient statistic. It depends on the truth through the noise. -/
def efficientStatistic (G : E → X → V) (T : E →ₗ[ℝ] X → V) (J : E →ₗ[ℝ] ℝ) (s : ℝ) (θ₀ h : E) {k : ℕ}
    (y : Fin k → X × V) : ℝ := J θ₀+noiseSum (T h) (fun i => ((y i).1,s⁻¹ • ((y i).2-G θ₀ (y i).1)))/k

variable [BorelSpace E] {G : E → X → V} {J : E →ₗ[ℝ] ℝ} {s : ℝ} {n : ι → ℕ} {μ : ι → Measure E}
    [∀ i, IsProbabilityMeasure (μ i)] {δ b σ : ι → ℝ} {S : ι → Set E} {d D L K : ℝ}
    {R : ∀ i, Kernel (Fin (n i) → X × V) E} [∀ i, IsMarkovKernel (R i)]

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] [MeasurableSpace E] [IsProbabilityMeasure Λ]
  [BorelSpace E] in
theorem sqrt_eq_scoreGap (hs : s ≠ 0) (hJ : ∀ u, J u = pairing T Λ h u) {k : ℕ} (ω : Fin k → X × V)
    (θ : E) :
    √k*(J θ-efficientStatistic G T J s θ₀ h (regressionData G s θ₀ ω)) = scoreGap T Λ θ₀ h ω θ := by
  have h₁ : (fun i => ((regressionData G s θ₀ ω i).1,s⁻¹ • ((regressionData G s θ₀ ω i).2-
      G θ₀ (regressionData G s θ₀ ω i).1))) = ω := by
    funext i
    simp [regressionData,smul_smul,hs]
  rw [efficientStatistic,h₁,scoreGap,← hJ,map_sub]
  rcases Nat.eq_zero_or_pos k with hk | hk
  · simp [hk]
  have h₂ : (0:ℝ) < k := by exact_mod_cast hk
  have h₃ : 0 < √(k:ℝ) := sqrt_pos.mpr h₂
  have h₄ : (k:ℝ) = √(k:ℝ)^2 := (sq_sqrt h₂.le).symm
  set z := √(k:ℝ)
  rw [h₄]
  field_simp
  ring

theorem functional_measurable (hG : ForwardMap (whiten s G) T C) (hJ : ∀ u, J u = pairing T Λ h u) : Measurable J := by
  have : ⇑J = pairing T Λ h := funext hJ
  rw [this]
  exact hG.pairing_measurable h

/-- The posterior conditions for the observations at the truth. -/
structure RegressionRates (l : Filter ι) (G : E → X → V) (hG : Measurable (Function.uncurry G))
    (T : E →ₗ[ℝ] X → V) (J : E →ₗ[ℝ] ℝ) (Λ : Measure X) [IsProbabilityMeasure Λ] (s : ℝ) (θ₀ h : E) (n : ι → ℕ)
    (μ : ι → Measure E) [∀ i, IsProbabilityMeasure (μ i)] (R : ∀ i, Kernel (Fin (n i) → X × V) E)
    [∀ i, IsMarkovKernel (R i)] (S : ι → Set E) (δ b σ : ι → ℝ)
    (C K d D L : ℝ) : Prop where
  noise : 0 < s
  forward : ForwardMap (whiten s G) T C
  bounded : ∀ θ x, ‖whiten s G θ x-whiten s G θ₀ x‖ ≤ K
  represented : ∀ u, J u = pairing T Λ h u
  measurable : ∀ i, MeasurableSet (S i)
  local_rates : LocalRates l (whiten s G) T Λ θ₀ h n S b σ
  prior_rates : PriorRates l (whiten s G) T Λ θ₀ h n μ δ d D L
  posterior : ∀ i, IsPosterior (μ i) (regressionModel hG Λ s (n i)) (R i)
  excluded : Tendsto (fun q : Σ i, Fin (n i) → X × V => R q.1 q.2 (S q.1)ᶜ/
    ENNReal.ofReal (exp (-((L+1)*(n q.1*δ q.1^2))))) (outerLimit l fun i => regressionModel hG Λ s (n i) θ₀) (𝓝 0)

variable [∀ i, MeasurableSpace.CountableOrCountablyGenerated (Fin (n i) → X × V) E]
    {hG : Measurable (Function.uncurry G)}
    (hr : RegressionRates l G hG T J Λ s θ₀ h n μ R S δ b σ C K d D L)
include hr

omit [BorelSpace E] in
theorem RegressionRates.eventually_regressionData_eq_noisePosterior : ∀ᶠ q : Σ i, Fin (n i) →
    X × V in outerLimit l fun i => noiseLaw V Λ (n i),
    R q.1 (regressionData G s θ₀ q.2) =
      noisePosterior (whiten s G) θ₀ μ (fun q => R q.1 (regressionData G s θ₀ q.2)) q :=
  eventually_outerLimit (p := fun q : Σ i, Fin (n i) → X × V => R q.1 (regressionData G s θ₀ q.2) =
      noisePosterior (whiten s G) θ₀ μ (fun q => R q.1 (regressionData G s θ₀ q.2)) q)
    (.of_forall fun i =>
      (ae_regressionData_eq_weightedUpdate hG hr.noise.ne' θ₀ (hr.posterior i)).mono fun _ hω => hω
        _)

omit [BorelSpace E]
  [∀ i, MeasurableSpace.CountableOrCountablyGenerated (Fin (n i) → X × V) E] in
theorem RegressionRates.measurableEmbedding_regressionData (i : ι) :
    MeasurableEmbedding (regressionData (n := n i) G s θ₀) :=
  (dataEquiv hG hr.noise.ne' θ₀).measurableEmbedding

omit [BorelSpace E]
  [∀ i, MeasurableSpace.CountableOrCountablyGenerated (Fin (n i) → X × V) E] in
theorem RegressionRates.tendsto_to_data {β : Type*} {g : (Σ i, Fin (n i) → X × V) → β}
    {M : Filter β}
    (h₀ : Tendsto (fun q : Σ i, Fin (n i) → X × V => g ⟨q.1,regressionData G s θ₀ q.2⟩)
      (outerLimit l fun i => noiseLaw V Λ (n i)) M) :
    Tendsto g (outerLimit l fun i => regressionModel hG Λ s (n i) θ₀) M :=
  tendsto_outer_transfer (P := fun i => noiseLaw V Λ (n i)) (T := fun _ => regressionData G s θ₀)
    (.of_forall hr.measurableEmbedding_regressionData) h₀

omit [BorelSpace E] in
theorem RegressionRates.noise_excluded : Excluded l (whiten s G) Λ θ₀ n μ
    (fun q => R q.1 (regressionData G s θ₀ q.2)) δ L S := by
  have h₁ :=
      tendsto_outer_pullback (P := fun i => noiseLaw V Λ (n i))
        (U := fun _ => regressionData G s θ₀)
    hr.measurableEmbedding_regressionData hr.excluded
  refine h₁.congr' ?_
  filter_upwards [hr.eventually_regressionData_eq_noisePosterior] with q hq
  rw [← hq]

/-- Theorem 3.7: the posterior law of the functional around the efficient statistic. -/
theorem tendsto_regression_normal : Tendsto (fun q : Σ i, Fin (n i) → X × V => law (R q.1 q.2)
    (((functional_measurable hr.forward hr.represented).sub_const
      (efficientStatistic G T J s θ₀ h q.2)).const_mul √(n q.1)))
      (outerLimit l fun i => regressionModel hG Λ s (n i) θ₀) (𝓝 (centered (information T Λ h))) := by
  refine hr.tendsto_to_data ?_
  refine (tendsto_nonlinear_normal hr.forward hr.bounded hr.measurable hr.local_rates hr.prior_rates
      hr.noise_excluded).congr' ?_
  filter_upwards [hr.eventually_regressionData_eq_noisePosterior] with q hq
  exact (law_congr _ _ hq (funext fun θ => sqrt_eq_scoreGap hr.noise.ne' hr.represented q.2 θ)).symm

theorem RegressionRates.mean_identity : ∀ᶠ q : Σ i, Fin (n i) → X × V in outerLimit l fun i => noiseLaw V Λ (n i),
    Integrable J (R q.1 (regressionData G s θ₀ q.2)) ∧
    √(n q.1)*((∫ θ, J θ ∂R q.1 (regressionData G s θ₀ q.2))-
      efficientStatistic G T J s θ₀ h (regressionData G s θ₀ q.2)) =
        ∫ θ, scoreGap T Λ θ₀ h q.2 θ ∂noisePosterior (whiten s G) θ₀ μ
          (fun q => R q.1 (regressionData G s θ₀ q.2)) q := by
  have h₁ := (nonlinear_mean hr.forward hr.bounded hr.measurable hr.local_rates hr.prior_rates hr.noise_excluded).1
  filter_upwards
      [hr.eventually_regressionData_eq_noisePosterior,h₁,
        index_limit (P := fun i => noiseLaw V Λ (n i))
    (hr.prior_rates.size.eventually_gt_atTop 0)] with q hq hi hn
  have h₂ : 0 < √(n q.1:ℝ) := sqrt_pos.mpr hn
  rw [← hq] at hi ⊢
  have h₃ := funext fun θ => sqrt_eq_scoreGap (G := G) (θ₀ := θ₀) hr.noise.ne' hr.represented q.2 θ
  rw [← h₃] at hi ⊢
  have h₄ : Integrable J (R q.1 (regressionData G s θ₀ q.2)) := by
    have h₅ := (hi.const_mul (√(n q.1:ℝ))⁻¹).add (integrable_const
      (efficientStatistic G T J s θ₀ h (regressionData G s θ₀ q.2)))
    refine h₅.congr (ae_of_all _ fun θ => ?_)
    simp only [Pi.add_apply]
    rw [inv_mul_cancel_left₀ h₂.ne',sub_add_cancel]
  refine ⟨h₄,?_⟩
  rw [integral_const_mul,integral_sub h₄ (integrable_const _)]
  simp

/-- The functional has a posterior mean with probability tending to one. -/
theorem regression_integrable : ∀ᶠ q : Σ i, Fin (n i) → X × V in
    outerLimit l fun i => regressionModel hG Λ s (n i) θ₀, Integrable J (R q.1 q.2) :=
  hr.tendsto_to_data (M := 𝓟 {q | Integrable J (R q.1 q.2)}) (g := id)
    (tendsto_principal.mpr (hr.mean_identity.mono fun _ h => h.1)) (mem_principal_self _)

/-- The difference between the posterior mean and the efficient statistic, times the root of the sample size, vanishes, (35). -/
theorem tendsto_regression_gap : Tendsto (fun q : Σ i, Fin (n i) → X × V =>
    √(n q.1)*((∫ θ, J θ ∂R q.1 q.2)-efficientStatistic G T J s θ₀ h q.2))
      (outerLimit l fun i => regressionModel hG Λ s (n i) θ₀) (𝓝 0) := by
  refine hr.tendsto_to_data ?_
  refine (nonlinear_mean hr.forward hr.bounded hr.measurable hr.local_rates hr.prior_rates hr.noise_excluded).2.congr' ?_
  filter_upwards [hr.mean_identity] with q hq using hq.2.symm

/-- Theorem 3.8: the posterior law of the functional around its posterior mean. -/
theorem tendsto_regression_centered : Tendsto (fun q : Σ i, Fin (n i) → X × V => law (R q.1 q.2)
    (((functional_measurable hr.forward hr.represented).sub_const (∫ θ, J θ ∂R q.1 q.2)).const_mul √(n q.1)))
      (outerLimit l fun i => regressionModel hG Λ s (n i) θ₀) (𝓝 (centered (information T Λ h))) := by
  refine hr.tendsto_to_data ?_
  let F := fun q : Σ i, Fin (n i) → X × V => R q.1 (regressionData G s θ₀ q.2)
  let m := fun q : Σ i, Fin (n i) → X × V => ∫ θ, scoreGap T Λ θ₀ h q.2 θ ∂noisePosterior (whiten s G) θ₀ μ F q
  have hm : Tendsto m (outerLimit l fun i => noiseLaw V Λ (n i)) (𝓝 0) :=
    (nonlinear_mean hr.forward hr.bounded hr.measurable hr.local_rates hr.prior_rates hr.noise_excluded).2
  have hs (q : Σ i, Fin (n i) → X × V) : Measurable (scoreGap T Λ θ₀ h q.2) := hr.forward.score_measurable θ₀ h q.2
  have key : Tendsto (fun q : Σ i, Fin (n i) → X × V => law (noisePosterior (whiten s G) θ₀ μ F q)
      ((hs q).sub_const (m q))) (outerLimit l fun i => noiseLaw V Λ (n i)) (𝓝 (centered (information T Λ h))) := by
    refine tendsto_retained_gaussian (l := outerLimit l fun i => noiseLaw V Λ (n i))
        (X := fun _ => E)
      (P := fun q => noisePosterior (whiten s G) θ₀ μ F q) (S := fun q => S q.1)
      (f := fun q θ => scoreGap T Λ θ₀ h q.2 θ-m q) (v := information T Λ h)
      (fun q => (hs q).sub_const (m q)) (fun q => hr.measurable q.1)
      (hr.noise_excluded.tendsto_measure_noisePosterior_compl hr.prior_rates.exponent_nonneg) fun t
        => ?_
    have h₁ :=
        tendsto_retained_laplace hr.forward hr.bounded hr.measurable hr.local_rates hr.prior_rates
          hr.noise_excluded t
    have h₂ : Tendsto (fun q => ENNReal.ofReal (exp (-(t*m q)))) (outerLimit l fun i => noiseLaw V Λ (n i)) (𝓝 1) := by
      simpa using ENNReal.tendsto_ofReal (hm.const_mul t).neg.rexp
    have h₃ := ENNReal.Tendsto.mul h₂ (Or.inr ENNReal.ofReal_ne_top) h₁ (Or.inr ENNReal.one_ne_top)
    rw [one_mul] at h₃
    refine h₃.congr fun q => ?_
    rw [← lintegral_const_mul (f := fun θ => expo t (scoreGap T Λ θ₀ h q.2 θ)) _ ((expo_measurable t).comp (hs q))]
    refine lintegral_congr fun θ => ?_
    simp only [expo]
    rw [← ENNReal.ofReal_mul (exp_pos _).le,← exp_add]
    congr 2
    ring
  refine key.congr' ?_
  filter_upwards [hr.eventually_regressionData_eq_noisePosterior,hr.mean_identity] with q hq hm'
  refine (law_congr _ _ hq (funext fun θ => ?_)).symm
  have h₁ := sqrt_eq_scoreGap (G := G) (θ₀ := θ₀) hr.noise.ne' hr.represented q.2 θ
  change _ = scoreGap T Λ θ₀ h q.2 θ-m q
  have h₂ : m q = √(n q.1)*((∫ θ, J θ ∂R q.1 (regressionData G s θ₀ q.2))-
      efficientStatistic G T J s θ₀ h (regressionData G s θ₀ q.2)) := hm'.2.symm
  rw [← h₁,h₂]
  ring

omit [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [BorelSpace V] [BorelSpace E]
  [∀ i, IsProbabilityMeasure (μ i)] [∀ i, IsMarkovKernel (R i)] hr
  [∀ i, MeasurableSpace.CountableOrCountablyGenerated (Fin (n i) → X × V) E] in
theorem regression_mean_measurable (hJ : Measurable J) (θ₀ : E) (i : ι) :
    Measurable fun y : Fin (n i) → X × V => √(n i)*((∫ θ, J θ ∂R i y)-J θ₀) := by
  have h₁ : StronglyMeasurable fun y => ∫ θ, J θ ∂R i y := StronglyMeasurable.integral_kernel hJ.stronglyMeasurable
  exact (h₁.measurable.sub_const _).const_mul _

/-- Theorem 3.8: the sampling law of the posterior mean of the functional. -/
theorem tendsto_regression_sampling [l.IsCountablyGenerated] :
    Tendsto (fun i => law (regressionModel hG Λ s (n i) θ₀)
    (regression_mean_measurable (n := n) (R := R) (functional_measurable hr.forward hr.represented) θ₀ i)) l
      (𝓝 (centered (information T Λ h))) := by
  have hJ := functional_measurable hr.forward hr.represented
  have hd (i : ι) : Measurable (regressionData (n := n i) G s θ₀) :=
      (hr.measurableEmbedding_regressionData i).measurable
  have h₁ :=
      tendsto_noise_central (Λ := Λ) (hr.forward.linear_measurable h) (hr.forward.linear_bound h)
        hr.prior_rates.size
  have h₂ := tendsto_weak_stable (l := l) (P := fun i => noiseLaw V Λ (n i))
    (f := fun i ω => √(n i)*((∫ θ, J θ ∂R i (regressionData G s θ₀ ω))-J θ₀))
    (g := fun i ω => noiseSum (T h) ω/√(n i))
    (fun i => (regression_mean_measurable (n := n) (R := R) hJ θ₀ i).comp (hd i))
    (fun i => (noiseSum_measurable (hr.forward.linear_measurable h)).div_const _) ?_ h₁
  · refine h₂.congr fun i => Subtype.ext ?_
    change (noiseLaw V Λ (n i)).map _ = ((noiseLaw V Λ (n i)).map (regressionData G s θ₀)).map _
    rw [Measure.map_map (regression_mean_measurable (n := n) (R := R) hJ θ₀ i) (hd i)]
    rfl
  have h₃ := (nonlinear_mean hr.forward hr.bounded hr.measurable hr.local_rates hr.prior_rates hr.noise_excluded).2
  refine h₃.congr' ?_
  filter_upwards [hr.mean_identity] with q hq
  rw [← hq.2]
  have h₄ := sqrt_eq_scoreGap (G := G) (θ₀ := θ₀) hr.noise.ne' hr.represented q.2 θ₀
  rw [scoreGap,sub_self,← hr.represented,map_zero] at h₄
  linarith

end NonparametricBayes.NonlinearInverseProblem
