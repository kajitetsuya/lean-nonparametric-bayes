/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import NonparametricBayes.SpeciesSampling.MeanEnvelope

/-! # Oscillation of the Pitman–Yor posterior for one number of observations
Used for Franssen and van der Vaart (2022), Theorem 1. The bounds hold for every data sequence that satisfies three bounds for the given number of observations. The center is the center of the paper. Outer probabilities are used.
-/
open MeasureTheory ProbabilityTheory EmpiricalProcess Set Filter
open scoped ENNReal NNReal Topology
noncomputable section
namespace NonparametricBayes.MeanPosterior
open PosteriorArray SpeciesSampling DistinctAverages DirichletAverages RandomMixture OuterTest GammaMoments GammaDomination EmpiricalProcess.CubeRoot
open BridgeLimit (atMeasure)

variable {S : Type*} [MeasurableSpace S] {s : StickParameters} {G : Measure S} [hG : IsProbabilityMeasure G] {ω : ℕ → S} {T : Type*} {f : T → S → ℝ} {F : S → ℝ} {P₀ : Measure S}

omit [MeasurableSpace S] in
theorem shapes_sum (s : StickParameters) {n : ℕ} (hn : 0 < n) : ∑ i, (shapes s ω n i : ℝ) = s.concentration+n := by
  have h := cellShape_sum s hn (prefixSample n ω)
  rw [NNReal.coe_sum] at h
  exact (Equiv.sum_comp finSumFinEquiv.symm fun i => (cellShape s (prefixSample n ω) i : ℝ)).trans h

/-- The total weight is at least half of the number of observations with large probability, uniformly over the data. -/
theorem eventually_measure_rowLaw_le [StandardBorelSpace S] (s : StickParameters) (G : Measure S)
    [IsProbabilityMeasure G] {κ : ℝ} (hκ : 0 < κ) : ∀ᶠ n : ℕ in atTop, ∀ ω : ℕ → S,
      rowLaw (shapes s ω) (laws s G ω) n {x | ∑ i, (x i).1 < (n : ℝ)/2} ≤ ENNReal.ofReal κ := by
  have h₁ : Tendsto (fun n : ℕ => 20/(n : ℝ)) atTop (𝓝 0) := tendsto_const_div_atTop_nhds_zero_nat _
  filter_upwards [h₁.eventually (gt_mem_nhds hκ),eventually_gt_atTop 0,eventually_ge_atTop ⌈4*abs s.concentration⌉₊] with n h₂ hn hn₂ ω
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hM : 4*abs s.concentration ≤ n := (Nat.le_ceil _).trans (by exact_mod_cast hn₂)
  let b : ℝ≥0 := ∑ i, shapes s ω n i
  have hb : (b : ℝ) = s.concentration+n := (NNReal.coe_sum _ _).trans (shapes_sum s hn)
  have hb₁ := neg_abs_le s.concentration
  have hb₂ := le_abs_self s.concentration
  have hm : Measurable fun x : Fin (size ω n) → ℝ × ProbabilityMeasure S => ∑ i, (x i).1 := Finset.measurable_fun_sum _ fun i _ => measurable_fst.comp (measurable_pi_apply i)
  have h₃ : rowLaw (shapes s ω) (laws s G ω) n {x | ∑ i, (x i).1 < (n : ℝ)/2} = gammaCell b (Iio ((n : ℝ)/2)) := by
    rw [← DirichletAverages.map_sum_eq_gammaCell (shapes s ω) (laws s G ω) n,
        Measure.map_apply hm measurableSet_Iio]
    rfl
  have h₄ : Integrable (fun y : ℝ => (y-b)^2) (gammaCell b) := ((gamma_memLp b).sub (memLp_const _)).integrable_sq
  have h₅ := mul_meas_ge_le_integral_of_nonneg (ae_of_all _ fun y => sq_nonneg (y-(b : ℝ))) h₄ (((n : ℝ)/4)^2)
  rw [DirichletAverages.integral_gammaCell_eq] at h₅
  have h₆ : (gammaCell b).real (Iio ((n : ℝ)/2)) ≤ (gammaCell b).real {y | ((n : ℝ)/4)^2 ≤ (y-b)^2} := by
    refine measureReal_mono fun y hy => ?_
    have hy' : y < (n : ℝ)/2 := hy
    change ((n : ℝ)/4)^2 ≤ (y-b)^2
    rw [← sq_abs (y-b),abs_sub_comm]
    refine pow_le_pow_left₀ (by positivity) (le_trans ?_ (le_abs_self _)) 2
    rw [hb]
    linarith
  rw [h₃,← ofReal_measureReal]
  refine ENNReal.ofReal_le_ofReal (h₆.trans (le_trans ?_ h₂.le))
  rw [le_div_iff₀ hn']
  have h₇ : ((n : ℝ)/4)^2*(gammaCell b).real {y | ((n : ℝ)/4)^2 ≤ (y-b)^2} ≤ 5/4*n := h₅.trans (by rw [hb]; linarith)
  have h₈ : (n : ℝ)*((gammaCell b).real {y | ((n : ℝ)/4)^2 ≤ (y-b)^2}*n) ≤ n*20 := by nlinarith
  exact le_of_mul_le_mul_left h₈ hn'

omit hG in
/-- The center of the paper is bounded by the average of the envelope. -/
theorem abs_sampleCenter_le_sum_range (s : StickParameters) (hf : MeanEnvelope F f G) {n : ℕ}
    (hn : 0 < n) (ω : ℕ → S) (t : T) : abs (sampleCenter s G (f t) ω n) ≤
      (∑ i ∈ Finset.range n, F (ω i))/n+∫ x, F x ∂G := by
  have h₁ : abs (∫ x, f t x ∂G) ≤ ∫ x, F x ∂G := norm_integral_le_of_norm_le (f := f t) hf.integrable (ae_of_all _ (hf.bound t))
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have h₂ : (distinctCount (prefixSample n ω) : ℝ) ≤ n := by
    have h := distinctSum_abs_le (fun _ => (1 : ℝ)) ω n
    rw [← sum_distinct] at h
    simpa using h
  have h₃ : (distinctCount (prefixSample n ω) : ℝ)/n ≤ 1 := (div_le_one hn').mpr h₂
  have h₄ : 0 ≤ s.discount*((distinctCount (prefixSample n ω) : ℝ)/n) := mul_nonneg s.range.1 (by positivity)
  rw [sampleCenter_eq _ hn]
  refine (abs_add_le _ _).trans (add_le_add ((abs_pointAverage_le (hf.bound t) n).trans (pointAverage_le hf.nonneg n)) ?_)
  rw [abs_mul,abs_of_nonneg h₄]
  exact (mul_le_of_le_one_left (abs_nonneg _) ((mul_le_of_le_one_left (by positivity) s.range.2.le).trans h₃)).trans h₁

omit hG in
/-- The values of the process. -/
theorem bridgeProcess_eq_sqrt (hf : MeanEnvelope F f G) {n : ℕ} (hn : 0 < n)
    {P : ProbabilityMeasure S} (hP : Integrable F (P : Measure S)) (t : T) :
      bridgeProcess s G f ω n P t = √(n : ℝ)*(atMeasure (f t) P-sampleCenter s G (f t) ω n) := by
  refine toLInf_apply ⟨√(n : ℝ)*(∫ x, F x ∂(P : Measure S)+((∑ i ∈ Finset.range n, F (ω i))/n+∫ x, F x ∂G)),?_⟩ t
  rintro _ ⟨t,rfl⟩
  change ‖√(n : ℝ)*(atMeasure (f t) P-sampleCenter s G (f t) ω n)‖ ≤ _
  rw [norm_mul,Real.norm_of_nonneg (Real.sqrt_nonneg _),Real.norm_eq_abs]
  refine mul_le_mul_of_nonneg_left
      ((abs_sub _ _).trans (add_le_add ?_ (abs_sampleCenter_le_sum_range s hf hn ω t)))
        (Real.sqrt_nonneg _)
  exact norm_integral_le_of_norm_le (f := f t) hP (ae_of_all _ (hf.bound t))

omit hG in
/-- The two centers are close, uniformly over the class. -/
theorem eventually_center_close_le (s : StickParameters) (hf : MeanEnvelope F f G) (J : ℝ) {ε : ℝ}
    (hε : 0 < ε) : ∀ᶠ n : ℕ in atTop, ∀ ω : ℕ → S, (∑ i ∈ Finset.range n, F (ω i))/n ≤ J → ∀ t,
      √(n : ℝ)*abs (posteriorCenter s G (f t) (prefixSample n ω)-sampleCenter s G (f t) ω n) ≤
        ε := by
  let I := ∫ x, F x ∂G
  let C := abs s.concentration*(2*I+abs J)
  have hI : 0 ≤ I := integral_nonneg hf.nonneg
  have hC : 0 ≤ C := by positivity
  have h₁ : Tendsto (fun n : ℕ => 2*C*(√(n : ℝ))⁻¹) atTop (𝓝 (2*C*0)) := ((Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).inv_tendsto_atTop).const_mul _
  rw [mul_zero] at h₁
  filter_upwards [h₁.eventually (gt_mem_nhds hε),eventually_gt_atTop 0,eventually_ge_atTop ⌈2*abs s.concentration⌉₊] with n h₂ hn hn₂ ω hJ t
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hz : 0 < √(n : ℝ) := Real.sqrt_pos.mpr hn'
  have hM : 2*abs s.concentration ≤ n := (Nat.le_ceil _).trans (by exact_mod_cast hn₂)
  have h₃ : (n : ℝ)/2 ≤ s.concentration+n := by linarith [neg_abs_le s.concentration]
  have h₄ : abs (∫ x, f t x ∂G) ≤ I := norm_integral_le_of_norm_le (f := f t) hf.integrable (ae_of_all _ (hf.bound t))
  have h₅ : abs (∫ x, f t x ∂G-sampleCenter s G (f t) ω n) ≤ 2*I+abs J := by
    refine (abs_sub _ _).trans ?_
    have := abs_sampleCenter_le_sum_range s hf hn ω t
    have := le_abs_self J
    linarith
  rw [posteriorCenter_sub_sampleCenter_eq_concentration _ hn,abs_div,abs_mul,
      abs_of_pos (total_pos s hn)]
  have h₆ : abs s.concentration*abs (∫ x, f t x ∂G-sampleCenter s G (f t) ω n)/(s.concentration+n) ≤ C/((n : ℝ)/2) := div_le_div₀ hC (mul_le_mul_of_nonneg_left h₅ (abs_nonneg _)) (by positivity) h₃
  refine (mul_le_mul_of_nonneg_left h₆ hz.le).trans (le_trans (le_of_eq ?_) h₂.le)
  have h₇ : √(n : ℝ)*√(n : ℝ) = n := Real.mul_self_sqrt hn'.le
  field_simp
  nlinarith

/-- The oscillation of the posterior is small for every data sequence with three bounds. -/
theorem exists_eventually_measure_speciesPosterior_prefixSample_le [StandardBorelSpace S]
    [IsProbabilityMeasure P₀] (hf : MeanEnvelope F f G) (hl : ∀ t, MemLp (f t) 2 P₀)
      (hd : ProcessDonsker s G F f) (J : ℝ) {ε κ δ₁ : ℝ} (hε : 0 < ε) (hκ : 0 < κ) (hδ₁ : 0 < δ₁) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n in atTop, ∀ ω : ℕ → S, AverageBound P₀ f ω n (ε*κ/240) → WeightBound P₀ f ω δ₁ n (ε*κ/240) → (∑ i ∈ Finset.range n, F (ω i))/n ≤ J →
      speciesPosterior (pitmanYorWeights s) G n (prefixSample n ω) {P | ∃ t u, Close s G P₀ F f δ t u ∧ ε < abs (bridgeProcess s G f ω n P t-bridgeProcess s G f ω n P u)} ≤ ENNReal.ofReal κ := by
  obtain ⟨δ,hδ,h₁⟩ :=
      exists_eventually_measure_rowLaw_le (s := s) hf hl hd (show 0 < ε/6 by positivity)
        (half_pos hκ) hδ₁
  obtain ⟨o,o₁,o₂⟩ := StandardBorelSpace.polish (α := ProbabilityMeasure S)
  have he : ε/6*(κ/2)/20 = ε*κ/240 := by ring
  rw [he] at h₁
  refine ⟨δ,hδ,?_⟩
  filter_upwards
      [h₁,eventually_measure_rowLaw_le (S := S) s G (half_pos hκ),
        eventually_center_close_le s hf J (show 0 < ε/3 by positivity),eventually_gt_atTop 0] with n
          k₁ k₂ k₃ hn ω j₁ j₂ j₃
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hz : 0 ≤ √(n : ℝ) := Real.sqrt_nonneg _
  have hs : 0 < ∑ i, (shapes s ω n i : ℝ) := by rw [shapes_sum s hn]; exact total_pos s hn
  rw [← map_assemble_eq_speciesPosterior_prefixSample s G ω hn,
      PerfectMaps.map_outer (measurable_assemble G ω n)]
  let A := {x : Fin (size ω n) → ℝ × ProbabilityMeasure S | ∃ t u, Close s G P₀ F f δ t u ∧ ε/6 < abs (scaledSum (shapes s ω) (laws s G ω) (fun P t => cutMean F (f t) P) n x t-scaledSum (shapes s ω) (laws s G ω) (fun P t => cutMean F (f t) P) n x u)}
  let B := {x : Fin (size ω n) → ℝ × ProbabilityMeasure S | ∑ i, (x i).1 < (n : ℝ)/2}
  have h₂ : rowLaw (shapes s ω) (laws s G ω) n (assemble G ω n ⁻¹' {P | ∃ t u, Close s G P₀ F f δ t u ∧ ε < abs (bridgeProcess s G f ω n P t-bridgeProcess s G f ω n P u)}) ≤ rowLaw (shapes s ω) (laws s G ω) n (A ∪ B) := by
    have hr : ∀ᵐ x ∂rowLaw (shapes s ω) (laws s G ω) n, Integrable F (assemble G ω n x : Measure S) := by
      refine ae_of_ae_map (p := fun P : ProbabilityMeasure S => Integrable F (P : Measure S)) (measurable_assemble G ω n).aemeasurable ?_
      rw [map_assemble_eq_speciesPosterior_prefixSample s G ω hn]
      exact ae_integrable_posterior_regular hf hn
    refine measure_mono_ae ?_
    filter_upwards
      [ae_fst_nonneg_and_integrable_snd (s := s) (ω := ω) hf n,total_positive (ρ := laws s G ω) hs,
        hr] with x hx hx₁ hx₂ hx₃
    obtain ⟨t,u,hc,h₃⟩ := hx₃
    by_contra hc'
    have h₄ : ¬(x ∈ A) ∧ ¬(x ∈ B) := not_or.mp hc'
    have h₅ : abs (scaledSum (shapes s ω) (laws s G ω) (fun P t => cutMean F (f t) P) n x t-scaledSum (shapes s ω) (laws s G ω) (fun P t => cutMean F (f t) P) n x u) ≤ ε/6 := not_lt.mp fun h => h₄.1 ⟨t,u,hc,h⟩
    have h₆ : (n : ℝ)/2 ≤ ∑ i, (x i).1 := not_lt.mp h₄.2
    have h₇ : (n : ℝ)/(∑ i, (x i).1) ≤ 2 := (div_le_iff₀ hx₁).mpr (by linarith)
    have h₈ (t : T) : bridgeProcess s G f ω n (assemble G ω n x) t = (n : ℝ)/(∑ i, (x i).1)*scaledSum (shapes s ω) (laws s G ω) (fun P t => cutMean F (f t) P) n x t+√(n : ℝ)*(posteriorCenter s G (f t) (prefixSample n ω)-sampleCenter s G (f t) ω n) := by
      have a₁ :=
          average_identity_eq hn x (fun P => cutMean F (f t) P)
            (DirichletAverages.center (shapes s ω) (laws s G ω) (fun P t => cutMean F (f t) P) n t)
              hx₁.ne'
      rw [← cutMean_eq hf hn hx hx₁ t,center_eq hf hn t,cutMean_eq_atMeasure hx₂] at a₁
      rw [bridgeProcess_eq_sqrt hf hn hx₂]
      unfold scaledSum
      rw [center_eq hf hn t,← a₁]
      ring
    have h₉ (t : T) : abs (√(n : ℝ)*(posteriorCenter s G (f t) (prefixSample n ω)-sampleCenter s G (f t) ω n)) ≤ ε/3 := by
      rw [abs_mul,abs_of_nonneg hz]
      exact k₃ ω j₃ t
    have l₁ : abs ((n : ℝ)/(∑ i, (x i).1)*(scaledSum (shapes s ω) (laws s G ω) (fun P t => cutMean F (f t) P) n x t-scaledSum (shapes s ω) (laws s G ω) (fun P t => cutMean F (f t) P) n x u)) ≤ 2*(ε/6) := by
      rw [abs_mul,abs_of_nonneg (div_nonneg hn'.le hx₁.le)]
      exact mul_le_mul h₇ h₅ (abs_nonneg _) zero_le_two
    have l₂ := abs_le.mp (h₉ t)
    have l₃ := abs_le.mp (h₉ u)
    rw [mul_sub] at l₁
    have l₄ := abs_le.mp l₁
    refine h₃.not_ge ?_
    rw [h₈,h₈,abs_le]
    constructor <;> linarith [l₂.1,l₂.2,l₃.1,l₃.2,l₄.1,l₄.2]
  refine h₂.trans ((measure_union_le A B).trans ((add_le_add (k₁ ω j₁ j₂) (k₂ ω)).trans_eq ?_))
  rw [← ENNReal.ofReal_add (by positivity) (by positivity),add_halves]

end NonparametricBayes.MeanPosterior
end
