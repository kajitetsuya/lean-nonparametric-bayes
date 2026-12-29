/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import NonparametricBayes.SpeciesSampling.PosteriorOscillation

/-! # Asymptotic equicontinuity for the Pitman–Yor posterior
Used for GV (2017), Lemma 14.39, p. 471, and Franssen and van der Vaart (2022), Theorem 1. The bounds for the parts of the scaled sum are combined. All bounds are for outer probabilities, and the supremum over the class is not assumed measurable.
-/
open MeasureTheory ProbabilityTheory EmpiricalProcess Set Filter
open scoped ENNReal NNReal Topology
noncomputable section
namespace NonparametricBayes.PosteriorArray
open SpeciesSampling DistinctAverages DirichletAverages RandomMixture OuterTest GammaMoments GammaDomination

variable {S : Type*} [MeasurableSpace S] {s : StickParameters} {G : Measure S} [hG : IsProbabilityMeasure G] {ω : ℕ → S} {T : Type*} {f : T → S → ℝ} {F : S → ℝ} {P₀ : Measure S}

/-- The sum over the random measures after the first one. -/
def processSup (s : StickParameters) (G : Measure S) [IsProbabilityMeasure G] (P₀ : Measure S) (F : S → ℝ) (f : T → S → ℝ) (δ : ℝ) (K : ℕ) (z : (Fin K → ProbabilityMeasure S) × (Fin K → ℝ)) : ℝ≥0∞ :=
  ⨆ p : {p : T × T // Close s G P₀ F f δ p.1 p.2}, ‖∑ i, z.2 i*(cutMean F (f p.1.1) (z.1 i)-cutMean F (f p.1.2) (z.1 i)-(∫ x, f p.1.1 x ∂G-∫ x, f p.1.2 x ∂G))‖ₑ

/-- The mean of the bound for the first random measure. -/
def firstMean (s : StickParameters) (G : Measure S) [IsProbabilityMeasure G] (F : S → ℝ) : ℝ≥0∞ :=
  ∫⁻ z : ℝ × ProbabilityMeasure S, ‖z.1*(2*(cutMean F F z.2+∫ x, F x ∂G))‖ₑ ∂(gammaCell (s.concentration+s.discount).toNNReal).prod ((withConcentration s (s.concentration+s.discount)).law G)

theorem Envelope.abs_cutMean_le (hf : Envelope F f G) (P : ProbabilityMeasure S) (t u : T) :
    abs (cutMean F (f t) P-cutMean F (f u) P-meanGap G f t u) ≤ 2*(cutMean F F P+∫ x, F x ∂G) := by
  have h₁ (t : T) := SpeciesSampling.abs_cutMean_le (hf.bound t) P
  have h₂ (t : T) : abs (∫ x, f t x ∂G) ≤ ∫ x, F x ∂G := norm_integral_le_of_norm_le (f := f t) (hf.square.integrable one_le_two) (ae_of_all _ (hf.bound t))
  have a₁ := abs_le.mp (h₁ t)
  have a₂ := abs_le.mp (h₁ u)
  have a₃ := abs_le.mp (h₂ t)
  have a₄ := abs_le.mp (h₂ u)
  unfold meanGap
  rw [abs_le]
  constructor <;> linarith [a₁.1,a₁.2,a₂.1,a₂.2,a₃.1,a₃.2,a₄.1,a₄.2]

/-- The outer probability of a large difference for close functions, for one number of observations. -/
theorem deviation_le [StandardBorelSpace S] (hf : Envelope F f G) {n : ℕ} (hn : 0 < n)
    {δ ε U₁ U₂ : ℝ}
    (h₁ : ∀ t u, Close s G P₀ F f δ t u → abs (∫ x, f t x ∂P₀-∫ x, f u x ∂P₀-centerGap s G F f ω n t u) ≤ U₁)
    (h₂ : ∀ t u, Close s G P₀ F f δ t u → abs (meanGap G f t u-centerGap s G F f ω n t u) ≤ U₂) :
    ENNReal.ofReal (√(n : ℝ)*ε)*rowLaw (shapes s ω) (laws s G ω) n {x | ∃ t u, Close s G P₀ F f δ t u ∧ ε < abs (scaledSum (shapes s ω) (laws s G ω) (fun P t => cutMean F (f t) P) n x t-scaledSum (shapes s ω) (laws s G ω) (fun P t => cutMean F (f t) P) n x u)} ≤
      ∫⁻ x, supSum (pointValue P₀ f ω δ n) (fun i => x i-1) ∂(Measure.pi fun _ : Fin n => gammaCell 1)+firstMean s G F
      +outerLIntegral ((Measure.pi fun _ : Fin (distinctCount (prefixSample n ω)-1) => baseLaw s G).prod (Measure.pi fun _ : Fin (distinctCount (prefixSample n ω)-1) => gammaCell s.discount.toNNReal)) (processSup s G P₀ F f δ (distinctCount (prefixSample n ω)-1))
      +ENNReal.ofReal U₁*ENNReal.ofReal √n+ENNReal.ofReal U₂*ENNReal.ofReal √(abs s.concentration+n*s.discount) := by
  have hn' : (0 : ℝ) < √(n : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast hn)
  let K := distinctCount (prefixSample n ω)
  have hK : 0 < K := distinctCount_pos hn _
  let μ := rowLaw (shapes s ω) (laws s G ω) n
  let ν := (Measure.pi fun _ : Fin (K-1) => baseLaw s G).prod (Measure.pi fun _ : Fin (K-1) => gammaCell s.discount.toNNReal)
  let a (i : Fin n) := observationShape s (prefixSample n ω) i
  let b (k : Fin K) := processShape s k
  let A₁ (w : Fin n → ℝ) : ℝ≥0∞ := supSum (pointValue P₀ f ω δ n) fun i => w i-a i
  let A₂ (z : ℝ × ProbabilityMeasure S) : ℝ≥0∞ := ‖z.1*(2*(cutMean F F z.2+∫ x, F x ∂G))‖ₑ
  let A₃ := measurableCover ν (processSup s G P₀ F f δ (K-1))
  let A₄ (w : Fin n → ℝ) : ℝ≥0∞ := ‖∑ i, w i-∑ i, (a i : ℝ)‖ₑ
  let A₅ (w : Fin K → ℝ) : ℝ≥0∞ := ‖∑ i, w i-∑ i, (b i : ℝ)‖ₑ
  have m₁ : Measurable A₁ := (measurable_supSum _).comp (by fun_prop)
  have hF := measurable_cutMean hf.envelope_measurable hf.envelope_measurable
  have m₂ : Measurable A₂ := by unfold A₂; fun_prop
  have m₃ : Measurable A₃ := measurable_measurableCover _ _
  have m₄ : Measurable A₄ := by unfold A₄; fun_prop
  have m₅ : Measurable A₅ := by unfold A₅; fun_prop
  have q₁ := measurePreserving_point_weights s G ω n
  have q₂ := measurePreserving_rowLaw s G ω hK
  have q₃ := measurePreserving_other_processes s G ω n
  have q₅ := measurePreserving_process_weights s G ω n
  let r₁ (x : Fin (size ω n) → ℝ × ProbabilityMeasure S) (i : Fin n) := (x (pointIndex ω n i)).1
  let r₂ (x : Fin (size ω n) → ℝ × ProbabilityMeasure S) := x (processIndex ω n ⟨0,hK⟩)
  let r₃ (x : Fin (size ω n) → ℝ × ProbabilityMeasure S) := (fun j : Fin (K-1) => (x (processIndex ω n ⟨j+1,by omega⟩)).2,fun j : Fin (K-1) => (x (processIndex ω n ⟨j+1,by omega⟩)).1)
  let r₅ (x : Fin (size ω n) → ℝ × ProbabilityMeasure S) (k : Fin K) := (x (processIndex ω n k)).1
  let M (x : Fin (size ω n) → ℝ × ProbabilityMeasure S) : ℝ≥0∞ := A₁ (r₁ x)+A₂ (r₂ x)+A₃ (r₃ x)+ENNReal.ofReal U₁*A₄ (r₁ x)+ENNReal.ofReal U₂*A₅ (r₅ x)
  have c₁ : Measurable fun x => A₁ (r₁ x) := m₁.comp q₁.measurable
  have c₂ : Measurable fun x => A₂ (r₂ x) := m₂.comp q₂.measurable
  have c₃ : Measurable fun x => A₃ (r₃ x) := m₃.comp q₃.measurable
  have c₄ : Measurable fun x => ENNReal.ofReal U₁*A₄ (r₁ x) := (m₄.comp q₁.measurable).const_mul _
  have c₅ : Measurable fun x => ENNReal.ofReal U₂*A₅ (r₅ x) := (m₅.comp q₅.measurable).const_mul _
  have hM : ∫⁻ x, M x ∂μ = ∫⁻ x, A₁ (r₁ x) ∂μ+∫⁻ x, A₂ (r₂ x) ∂μ+∫⁻ x, A₃ (r₃ x) ∂μ+ENNReal.ofReal U₁*∫⁻ x, A₄ (r₁ x) ∂μ+ENNReal.ofReal U₂*∫⁻ x, A₅ (r₅ x) ∂μ := by
    unfold M
    rw [lintegral_add_right _ c₅,lintegral_add_right _ c₄,lintegral_add_right _ c₃,lintegral_add_right _ c₂,lintegral_const_mul (ENNReal.ofReal U₁) (show Measurable fun x => A₄ (r₁ x) from m₄.comp q₁.measurable),lintegral_const_mul (ENNReal.ofReal U₂) (show Measurable fun x => A₅ (r₅ x) from m₅.comp q₅.measurable)]
  have h₃ : rowLaw (shapes s ω) (laws s G ω) n {x | ∃ t u, Close s G P₀ F f δ t u ∧ ε < abs (scaledSum (shapes s ω) (laws s G ω) (fun P t => cutMean F (f t) P) n x t-scaledSum (shapes s ω) (laws s G ω) (fun P t => cutMean F (f t) P) n x u)} ≤ μ {x | ENNReal.ofReal (√(n : ℝ)*ε) ≤ M x} := by
    refine measure_mono_ae ?_
    filter_upwards [ae_snd_eq_pointMass s G ω n] with x hx hx'
    obtain ⟨t,u,h₄,h₅⟩ := hx'
    have h₆ := sqrt_mul_scaledSum_eq (P₀ := P₀) (s := s) hf hn hx t u
    change ENNReal.ofReal (√(n : ℝ)*ε) ≤ M x
    refine (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left h₅.le hn'.le)).trans ?_
    rw [← abs_of_pos hn',← abs_mul,h₆,← Real.eNorm_eq_ofReal_abs]
    refine (eNorm_add_le _ _).trans (add_le_add ((eNorm_add_le _ _).trans (add_le_add ((eNorm_add_le _ _).trans (add_le_add ((eNorm_add_le _ _).trans (add_le_add ?_ ?_)) ?_)) ?_)) ?_)
    · exact le_iSup (fun p : {p : T × T // pointGap P₀ f p.1 p.2 < δ} => ‖∑ i, (r₁ x i-a i)*pointValue P₀ f ω δ n p i‖ₑ) ⟨(t,u),h₄.1⟩
    · unfold A₂
      rw [eNorm_mul,eNorm_mul]
      refine mul_le_mul_right ?_ _
      rw [Real.eNorm_eq_ofReal_abs,Real.eNorm_eq_ofReal_abs]
      exact ENNReal.ofReal_le_ofReal ((hf.abs_cutMean_le _ t u).trans (le_abs_self _))
    · refine le_trans ?_ (le_measurableCover ν (processSup s G P₀ F f δ (K-1)) (r₃ x))
      exact le_iSup (fun p : {p : T × T // Close s G P₀ F f δ p.1 p.2} => ‖∑ i, (r₃ x).2 i*(cutMean F (f p.1.1) ((r₃ x).1 i)-cutMean F (f p.1.2) ((r₃ x).1 i)-(∫ x, f p.1.1 x ∂G-∫ x, f p.1.2 x ∂G))‖ₑ) ⟨(t,u),h₄⟩
    · rw [eNorm_mul,Real.eNorm_eq_ofReal_abs]
      exact mul_le_mul_left (ENNReal.ofReal_le_ofReal (h₁ t u h₄)) _
    · rw [eNorm_mul,Real.eNorm_eq_ofReal_abs]
      exact mul_le_mul_left (ENNReal.ofReal_le_ofReal (h₂ t u h₄)) _
  refine (mul_le_mul_right h₃ _).trans ((mul_meas_ge_le_lintegral₀ (((((c₁.add c₂).add c₃).add c₄).add c₅).aemeasurable) _).trans ?_)
  refine hM.le.trans ?_
  refine add_le_add (add_le_add (add_le_add (add_le_add ?_ ?_) ?_) (mul_le_mul_right ?_ _)) (mul_le_mul_right ?_ _)
  · refine (q₁.lintegral_comp m₁).trans_le ?_
    have h₄ := supSum_mono (pointValue P₀ f ω δ n) (a := a) (b := fun _ => 1) fun i => point_shape_le s n i
    simpa only [NNReal.coe_one] using h₄
  · exact (q₂.lintegral_comp m₂).le
  · refine (q₃.lintegral_comp m₃).trans_le ?_
    rw [outerLIntegral_eq_lintegral_measurableCover]
  · refine (q₁.lintegral_comp m₄).trans_le
      ((lintegral_pi_gammaCell_le a).trans (ENNReal.ofReal_le_ofReal (Real.sqrt_le_sqrt ?_)))
    refine (Finset.sum_le_sum fun i _ => (show (a i : ℝ) ≤ 1 by exact_mod_cast point_shape_le s n i)).trans ?_
    simp
  · exact (q₅.lintegral_comp m₅).trans_le
      ((lintegral_pi_gammaCell_le b).trans
        (ENNReal.ofReal_le_ofReal (Real.sqrt_le_sqrt (sum_nonneg_and_sum_le s hn).2)))

theorem Envelope.abs_meanGap_le (hf : Envelope F f G) (t u : T) : abs (meanGap G f t u) ≤ 2*∫ x,
    F x ∂G := by
  have h₂ (t : T) : abs (∫ x, f t x ∂G) ≤ ∫ x, F x ∂G := norm_integral_le_of_norm_le (f := f t) (hf.square.integrable one_le_two) (ae_of_all _ (hf.bound t))
  exact (abs_sub _ _).trans ((add_le_add (h₂ t) (h₂ u)).trans_eq (two_mul _).symm)

/-- A uniform bound for the differences of the means. -/
theorem Envelope.exists_uniform_gap (hf : Envelope F f G) (P₀ : Measure S) {δ : ℝ} (hδ : 0 < δ) :
    ∃ g : ℝ, 0 ≤ g ∧ g ≤ 2*∫ x, F x ∂G ∧ √s.discount*g ≤ δ ∧ ∀ t u, Close s G P₀ F f δ t u →
      abs (meanGap G f t u) ≤ g := by
  have h₀ : 0 ≤ 2*∫ x, F x ∂G := mul_nonneg (by norm_num) (integral_nonneg hf.nonneg)
  rcases (Real.sqrt_nonneg s.discount).eq_or_lt with h | h
  · refine ⟨_,h₀,le_rfl,?_,fun t u _ => hf.abs_meanGap_le t u⟩
    rw [← h,zero_mul]
    exact hδ.le
  · refine ⟨min (2*∫ x, F x ∂G) (δ/√s.discount),le_min h₀ (by positivity),min_le_left _ _,?_,
      fun t u h₁ => le_min (hf.abs_meanGap_le t u) ?_⟩
    · exact (mul_le_mul_of_nonneg_left (min_le_right _ _) h.le).trans_eq (mul_div_cancel₀ _ h.ne')
    · rw [le_div_iff₀' h]
      exact (hf.sqrt_discount_le_processGap t u).trans h₁.2.le

theorem ofReal_parts_eq {z e a b u v r : ℝ} (hz : 0 ≤ z) (he : 0 ≤ e) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hr : 0 ≤ r) :
    ENNReal.ofReal (z*e+a+(b+z*e)+u*z+v*r) = ENNReal.ofReal z*ENNReal.ofReal e+ENNReal.ofReal a+(ENNReal.ofReal b+ENNReal.ofReal z*ENNReal.ofReal e)+ENNReal.ofReal u*ENNReal.ofReal z+ENNReal.ofReal v*ENNReal.ofReal r := by
  rw [ENNReal.ofReal_add (by positivity) (by positivity),ENNReal.ofReal_add (by positivity) (by positivity),ENNReal.ofReal_add (by positivity) (by positivity),ENNReal.ofReal_add (by positivity) (by positivity),ENNReal.ofReal_add (by positivity) (by positivity),
    ENNReal.ofReal_mul hz,ENNReal.ofReal_mul hu,ENNReal.ofReal_mul hv]

/-- Along a uniform data sequence, the oscillation is small in outer probability. -/
theorem UniformPath.exists_eventually_measure_rowLaw_le [StandardBorelSpace S]
    [IsProbabilityMeasure P₀] (hf : Envelope F f G) (hF : MemLp F 2 P₀)
      (hd : ProcessDonsker s G F f) (h : UniformPath P₀ f ω) {ε κ : ℝ} (hε : 0 < ε) (hκ : 0 < κ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n in atTop, rowLaw (shapes s ω) (laws s G ω) n {x | ∃ t u, Close s G P₀ F f δ t u ∧ ε < abs (scaledSum (shapes s ω) (laws s G ω) (fun P t => cutMean F (f t) P) n x t-scaledSum (shapes s ω) (laws s G ω) (fun P t => cutMean F (f t) P) n x u)} ≤ ENNReal.ofReal κ := by
  let e := ε*κ/20
  have he : 0 < e := by positivity
  obtain ⟨δ₁,hδ₁,h₁⟩ := h.weights e he
  obtain ⟨δ₂,hδ₂,B,hB,h₂⟩ := exists_process hf hd P₀ he
  let δ := min e (min δ₁ δ₂)
  have hδ : 0 < δ := lt_min he (lt_min hδ₁ hδ₂)
  have d₀ : δ ≤ e := min_le_left _ _
  have d₁ : δ ≤ δ₁ := (min_le_right _ _).trans (min_le_left _ _)
  have d₂ : δ ≤ δ₂ := (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨g,hg,hg₁,hg₂,hg₃⟩ := hf.exists_uniform_gap (s := s) P₀ hδ
  let I := ∫ x, F x ∂G
  let m := abs s.concentration
  let c := (firstMean s G F).toReal+B.toReal
  have hm₀ : 0 ≤ m := abs_nonneg _
  have hI : 0 ≤ I := integral_nonneg hf.nonneg
  have hσ : √s.discount ≤ 1 := Real.sqrt_le_one.mpr s.range.2.le
  have hσ₀ := s.range.1
  let q (n : ℕ) := 4*e+2*(g*(m/n))+2*δ
  have hq (n : ℕ) : 0 ≤ q n := by unfold q; positivity
  refine ⟨δ,hδ,?_⟩
  have h₃ : Tendsto (fun n : ℕ => 2*e+c*(√(n : ℝ))⁻¹+(δ+q n)+((g+q n)*(√m*(√(n : ℝ))⁻¹)+(δ+q n))) atTop (𝓝 (2*e+c*0+(δ+(4*e+2*(g*0)+2*δ))+((g+(4*e+2*(g*0)+2*δ))*(√m*0)+(δ+(4*e+2*(g*0)+2*δ))))) := by
    have i₁ : Tendsto (fun n : ℕ => (√(n : ℝ))⁻¹) atTop (𝓝 0) := (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).inv_tendsto_atTop
    have i₂ : Tendsto (fun n : ℕ => m/(n : ℝ)) atTop (𝓝 0) := tendsto_const_div_atTop_nhds_zero_nat _
    have i₃ : Tendsto q atTop (𝓝 (4*e+2*(g*0)+2*δ)) := ((((i₂.const_mul g).const_mul 2).const_add _).add_const _)
    exact (((i₁.const_mul c).const_add _).add (i₃.const_add _)).add (((i₃.const_add _).mul (i₁.const_mul _)).add (i₃.const_add _))
  have h₄ : 2*e+c*0+(δ+(4*e+2*(g*0)+2*δ))+((g+(4*e+2*(g*0)+2*δ))*(√m*0)+(δ+(4*e+2*(g*0)+2*δ))) < ε*κ := by
    have : ε*κ = 20*e := by unfold e; ring
    rw [this]
    nlinarith
  filter_upwards [h₁,h.average e he,h₃.eventually (gt_mem_nhds h₄),eventually_gt_atTop 0,eventually_ge_atTop ⌈2*m⌉₊] with n k₁ k₂ k₃ hn hn₂
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hz : (0 : ℝ) < √(n : ℝ) := Real.sqrt_pos.mpr hn'
  have hM : 2*abs s.concentration ≤ n := (Nat.le_ceil _).trans (by exact_mod_cast hn₂)
  have h₅ (t u : T) (hc : Close s G P₀ F f δ t u) : abs (∫ x, f t x ∂P₀-∫ x, f u x ∂P₀) ≤ δ ∧ ∫ x, abs (f t x-f u x) ∂P₀ ≤ δ := by
    have hl (t : T) : MemLp (f t) 2 P₀ := hF.of_le (hf.measurable t).aestronglyMeasurable (ae_of_all _ fun x => by
      rw [Real.norm_eq_abs,Real.norm_eq_abs]
      exact (hf.bound t x).trans (le_abs_self _))
    have h₆ : ∫ x, abs (f t x-f u x) ∂P₀ ≤ δ := (mean_le_gap (hl t) (hl u)).trans hc.1.le
    refine ⟨?_,h₆⟩
    rw [← integral_sub ((hl t).integrable one_le_two) ((hl u).integrable one_le_two)]
    exact abs_integral_le_integral_abs.trans h₆
  have h₆ (t u : T) (hc : Close s G P₀ F f δ t u) : abs (centerGap s G F f ω n t u) ≤ q n := by
    refine (hf.centerGap_le hn hM t u).trans ?_
    have j₁ := (k₂ t u).trans (add_le_add (h₅ t u hc).2 le_rfl)
    have j₂ := hg₃ t u hc
    have j₃ : g*s.discount ≤ δ := by
      have : g*s.discount = √s.discount*(√s.discount*g) := by rw [← mul_assoc,Real.mul_self_sqrt hσ₀,mul_comm]
      rw [this]
      exact (mul_le_of_le_one_left (mul_nonneg (Real.sqrt_nonneg _) hg) hσ).trans hg₂
    have j₄ : abs (meanGap G f t u)*(m/n+s.discount) ≤ g*(m/n)+δ := (mul_le_mul_of_nonneg_right j₂ (by positivity)).trans (by rw [mul_add]; exact add_le_add le_rfl j₃)
    unfold q
    change 2*_+2*(abs (meanGap G f t u)*(m/n+s.discount)) ≤ _
    linarith
  have h₇ := deviation_le (s := s) (P₀ := P₀) (ω := ω) (ε := ε) (U₁ := δ+q n) (U₂ := g+q n) hf hn
    (fun t u hc => (abs_sub _ _).trans (add_le_add (h₅ t u hc).1 (h₆ t u hc))) (fun t u hc => (abs_sub _ _).trans (add_le_add (hg₃ t u hc) (h₆ t u hc)))
  have h₈ : ∫⁻ x, supSum (pointValue P₀ f ω δ n) (fun i => x i-1) ∂(Measure.pi fun _ : Fin n => gammaCell 1) ≤ ENNReal.ofReal √n*ENNReal.ofReal e :=
    (lintegral_mono fun x => iSup_le fun p => le_iSup (fun p : {p : T × T // pointGap P₀ f p.1 p.2 < δ₁} => ‖∑ i, (x i-1)*pointValue P₀ f ω δ₁ n p i‖ₑ) ⟨p.1,p.2.trans_le d₁⟩).trans k₁
  have h₉ := h₂ δ d₂ (distinctCount (prefixSample n ω)-1)
  have hC : firstMean s G F ≠ ⊤ := lintegral_prod_gammaCell_ne_top hf _ _
  have hK : √((distinctCount (prefixSample n ω)-1 : ℕ) : ℝ) ≤ √(n : ℝ) := by
    refine Real.sqrt_le_sqrt ?_
    have hK₁ := distinctSum_abs_le (fun _ => (1 : ℝ)) ω n
    rw [← sum_distinct] at hK₁
    have hK₂ : (distinctCount (prefixSample n ω) : ℝ) ≤ n := by simpa using hK₁
    exact (by exact_mod_cast Nat.sub_le _ _ : ((distinctCount (prefixSample n ω)-1 : ℕ) : ℝ) ≤ distinctCount (prefixSample n ω)).trans hK₂
  have hr : √(abs s.concentration+n*s.discount) ≤ √m+√(n : ℝ)*√s.discount := by
    rw [← Real.sqrt_mul hn'.le]
    refine Real.sqrt_le_iff.mpr ⟨by positivity,?_⟩
    have w₁ := Real.sq_sqrt hm₀
    have w₂ := Real.sq_sqrt (show 0 ≤ (n : ℝ)*s.discount by positivity)
    have w₃ : 0 ≤ √m*√((n : ℝ)*s.discount) := by positivity
    change m+_ ≤ _
    nlinarith
  let z := √(n : ℝ)
  have hR : ENNReal.ofReal (z*ε)*rowLaw (shapes s ω) (laws s G ω) n {x | ∃ t u, Close s G P₀ F f δ t u ∧ ε < abs (scaledSum (shapes s ω) (laws s G ω) (fun P t => cutMean F (f t) P) n x t-scaledSum (shapes s ω) (laws s G ω) (fun P t => cutMean F (f t) P) n x u)} ≤
      ENNReal.ofReal (z*e+(firstMean s G F).toReal+(B.toReal+z*e)+(δ+q n)*z+(g+q n)*(√m+z*√s.discount)) := by
    refine h₇.trans ?_
    rw [ofReal_parts_eq hz.le he.le ENNReal.toReal_nonneg ENNReal.toReal_nonneg
        (add_nonneg hδ.le (hq n)) (add_nonneg hg (hq n))
          (show 0 ≤ √m+z*√s.discount by positivity),ENNReal.ofReal_toReal hC,ENNReal.ofReal_toReal
            hB]
    exact add_le_add (add_le_add (add_le_add (add_le_add h₈ le_rfl) (h₉.trans (add_le_add le_rfl (mul_le_mul_left (ENNReal.ofReal_le_ofReal hK) _)))) le_rfl) (mul_le_mul_right (ENNReal.ofReal_le_ofReal hr) _)
  have hS : z*e+(firstMean s G F).toReal+(B.toReal+z*e)+(δ+q n)*z+(g+q n)*(√m+z*√s.discount) ≤ z*(ε*κ) := by
    have l₁ : z*(2*e+c*z⁻¹+(δ+q n)+((g+q n)*(√m*z⁻¹)+(δ+q n))) = 2*(z*e)+c+(δ+q n)*z+(g+q n)*√m+z*(δ+q n) := by
      have : z*z⁻¹ = 1 := mul_inv_cancel₀ hz.ne'
      linear_combination (c+(g+q n)*√m)*this
    have l₂ := mul_le_mul_of_nonneg_left k₃.le hz.le
    have l₃ : (g+q n)*√s.discount ≤ δ+q n := by
      rw [add_mul,mul_comm g]
      exact add_le_add hg₂ (mul_le_of_le_one_right (hq n) hσ)
    have l₄ := mul_le_mul_of_nonneg_left l₃ hz.le
    change z*(2*e+c*z⁻¹+(δ+q n)+((g+q n)*(√m*z⁻¹)+(δ+q n))) ≤ z*(ε*κ) at l₂
    rw [l₁] at l₂
    unfold c at l₂
    linarith
  have hT := hR.trans (ENNReal.ofReal_le_ofReal hS)
  rw [← mul_assoc,ENNReal.ofReal_mul (show 0 ≤ z*ε by positivity)] at hT
  exact (ENNReal.mul_le_mul_iff_right (ENNReal.ofReal_pos.mpr (by positivity)).ne' ENNReal.ofReal_ne_top).mp hT

end NonparametricBayes.PosteriorArray
end
