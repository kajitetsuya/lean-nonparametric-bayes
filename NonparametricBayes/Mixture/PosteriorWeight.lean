/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Mixture.ExtraRate
public import NonparametricBayes.Mixture.MeanTests
public import NonparametricBayes.Mixture.ProcessEvidence

/-! # The posterior law of the extra weight
Used for Ascolani (2026), arXiv:2606.29109v1, Theorem 2, PDF p. 6. The data come from a mixture with `K+1` atoms, and the prior is a Dirichlet process mixture. Under the posterior, the weight after the first `K+1` sticks is at most `n^(-1/2+γ)` with a probability that converges to one, for every positive `γ`. The result holds in mean, and so in probability.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology
namespace NonparametricBayes.PosteriorWeight
open StickMixture AtomicMixture ProcessEvidence MixtureGeometry CellMasses ExtraWeight LogRate MeanTests

universe v
variable {E : Type v} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- The conditions for the mixture model. The true mixing measure `Q` has the atoms `a 0`, …, `a K`. The prior is the Dirichlet process with the mass `m` and the center `G`. The noise has the density `f`. The number `D` is the dimension of the center near the true atoms. -/
structure Setting (ρ : Measure E) (f : E → ℝ) (μ : Measure E) (Θ : Set E) (Q : Measure E) (K : ℕ) (w : ℕ → ℝ) (a : ℕ → E) (m : ℝ≥0) (G : Measure E) (D : ℕ) : Prop where
  envelope : ∃ l u L, Envelope ρ f Θ l u L
  noise : μ = DensityRatio.law ρ f
  compact : IsCompact Θ
  truth : Truth Q K w a
  location : ∀ k ≤ K, a k ∈ Θ
  distinct : ∀ j ≤ K, ∀ k ≤ K, j ≠ k → a j ≠ a k
  mass_pos : 0 < m
  support : ∀ᵐ x ∂G, x ∈ Θ
  lower : ∀ k ≤ K, ∃ c > 0, ∃ s₀ > 0, ∀ s ∈ Ioc 0 s₀, ENNReal.ofReal (c*s^D) ≤ G (Metric.closedBall (a k) s)
  upper : ∃ M > 0, ∀ u r, 0 < r → G (Metric.closedBall u r) ≤ ENNReal.ofReal (M*r^D)
  dimension : 1 ≤ D

variable {ρ : Measure E} [ρ.IsAddHaarMeasure] {f : E → ℝ} {μ : Measure E} [IsProbabilityMeasure μ] {Θ : Set E} {Q : Measure E} [IsProbabilityMeasure Q] {K : ℕ} {w : ℕ → ℝ} {a : ℕ → E} {m : ℝ≥0} {G : Measure E} [IsProbabilityMeasure G] {D : ℕ}

/-- The law of the data. -/
abbrev data (Q μ : Measure E) (n : ℕ) : Measure (Fin n → E) := Measure.pi fun _ : Fin n => Q ∗ μ

/-- The exponent of the lower bound for the evidence. -/
abbrev exponent (K : ℕ) (m : ℝ≥0) (D : ℕ) : ℝ := ((K : ℝ)+m+(K+1)*D)/2

/-- **From tests and prior masses to the posterior.** -/
theorem posterior_tendsto (h : Setting ρ f μ Θ Q K w a m G D) {R : ∀ n, Kernel (Fin n → E) (ℕ → ℝ × E)} [∀ n, IsMarkovKernel (R n)] (hs : IsProbabilityMeasure (sticks m G)) (hR : ∀ n, IsPosterior (sticks m G) (model μ n) (R n))
    {V : ℕ → Set (ℕ → ℝ × E)} (mV : ∀ n, MeasurableSet (V n)) {S : ∀ n, Set (Fin n → E)} (mS : ∀ n, MeasurableSet (S n)) (h₁ : Tendsto (fun n => data Q μ n (S n)) atTop (𝓝 0))
    (h₂ : Tendsto (fun n : ℕ => ENNReal.ofReal ((n : ℝ)^exponent K m D)*∫⁻ z in V n, model μ n z (S n)ᶜ ∂sticks m G) atTop (𝓝 0)) :
    Tendsto (fun n => ∫⁻ x, R n x (V n) ∂data Q μ n) atTop (𝓝 0) := by
  obtain ⟨l,u,L,he⟩ := h.envelope
  obtain ⟨B,hB,c,hc,hW⟩ := exists_neighborhood he h.noise h.truth h.location h.mass_pos h.support h.lower
  rw [ENNReal.tendsto_nhds_zero]
  intro ε hε
  obtain ⟨r,hr₀,hr⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hε
  have hr' : (0 : ℝ) < r := by exact_mod_cast hr₀
  set η := (r : ℝ)/3 with hη
  have hη₀ : 0 < η := by positivity
  set d := η/(2*B) with hd
  have hd₀ : 0 < d := by positivity
  have h₃ := ENNReal.Tendsto.const_mul (a := ENNReal.ofReal (2/(d*c))) h₂ (Or.inr ENNReal.ofReal_ne_top)
  rw [mul_zero] at h₃
  have hη' : 0 < ENNReal.ofReal η := ENNReal.ofReal_pos.mpr hη₀
  filter_upwards [(ENNReal.tendsto_nhds_zero.mp h₁) _ hη',(ENNReal.tendsto_nhds_zero.mp h₃) _ hη',eventually_gt_atTop 0] with n h₄ h₅ hn
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  obtain ⟨W,mW,h₆,h₇⟩ := hW n hn
  have h₈ : 0 < c*(n : ℝ)^(-exponent K m D) := by positivity
  have hW₀ : sticks m G W ≠ 0 := ((ENNReal.ofReal_pos.mpr h₈).trans_le h₆).ne'
  have h₉ :=
      InverseEvidence.posterior_risk_le (hR n) (mV n) mW hW₀ (ENNReal.ofReal_pos.mpr hd₀).ne'
        ENNReal.ofReal_ne_top h₇ (mS n)
  refine h₉.trans (le_trans ?_ hr.le)
  have e₁ : 2*(ENNReal.ofReal d*ENNReal.ofReal B) = ENNReal.ofReal η := by
    rw [← ENNReal.ofReal_mul hd₀.le,← ENNReal.ofReal_ofNat,← ENNReal.ofReal_mul (by norm_num)]
    congr 1
    rw [hd]
    field_simp
  have e₂ : (ENNReal.ofReal d*(sticks m G W/2))⁻¹ ≤ ENNReal.ofReal (2/(d*c))*ENNReal.ofReal ((n : ℝ)^exponent K m D) := by
    have h₁₀ : ENNReal.ofReal (d*(c*(n : ℝ)^(-exponent K m D)/2)) ≤ ENNReal.ofReal d*(sticks m G W/2) := by
      rw [ENNReal.ofReal_mul hd₀.le,ENNReal.ofReal_div_of_pos two_pos,ENNReal.ofReal_ofNat]
      exact mul_le_mul_right (ENNReal.div_le_div_right h₆ _) _
    refine (ENNReal.inv_le_inv.mpr h₁₀).trans (le_of_eq ?_)
    rw [← ENNReal.ofReal_inv_of_pos (by positivity),← ENNReal.ofReal_mul (by positivity)]
    congr 1
    rw [Real.rpow_neg hn'.le]
    field_simp
  rw [e₁]
  refine (add_le_add (add_le_add h₄ le_rfl) ((mul_le_mul_left e₂ _).trans ((le_of_eq (mul_assoc _ _ _)).trans h₅))).trans (le_of_eq ?_)
  rw [← ENNReal.ofReal_add hη₀.le hη₀.le,← ENNReal.ofReal_add (by positivity) hη₀.le,← ENNReal.ofReal_coe_nnreal]
  congr 1
  rw [hη]
  ring

/-- The exponential bound for the tests at the scale `(log n/n)^(1/2)`. -/
theorem exp_scale_eq {A B : ℝ} {n : ℕ} (hn : 0 < n) : Real.exp (-(n*scale A n^2/(2*B^2))) =
    (n : ℝ)^(-(A^2/(2*B^2))) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  rw [scale,mul_pow,Real.sq_sqrt (div_nonneg (Real.log_natCast_nonneg n) hn'.le),Real.rpow_def_of_pos hn']
  congr 1
  field_simp

/-- The mean of a bounded function under the true mixture. -/
theorem integral_conv_eq_sum {T : E → ℝ} (hT : Continuous T) {B : ℝ} (hB : ∀ x, abs (T x) ≤ B)
    (hQ : Truth Q K w a) : ∫ y, T y ∂(Q ∗ μ) = ∑ k : Fin (K+1), w k*∫ x, T (a k+x) ∂μ := by
  have hi : Integrable T (Q ∗ μ) := Integrable.of_bound hT.aestronglyMeasurable B (ae_of_all _ hB)
  have hm : Measurable fun θ => ∫ x, T (θ+x) ∂μ := (StronglyMeasurable.integral_prod_right' (f := fun p : E × E => T (p.1+p.2)) (hT.comp continuous_add).stronglyMeasurable).measurable
  rw [integral_conv hi]
  refine (hQ.series.hasSum hm (B := B) fun k => ?_).unique (hasSum_fintype _)
  have h := norm_integral_le_of_norm_le_const (μ := μ) (f := fun x => T (a k+x)) (ae_of_all _ fun x => hB _)
  simpa using h

/-- **The posterior is close to the truth at the scale `(log n/n)^(1/2)`.** The exceptional sets are measurable. -/
theorem exists_posterior_close (h : Setting ρ f μ Θ Q K w a m G D)
    {R : ∀ n, Kernel (Fin n → E) (ℕ → ℝ × E)} [∀ n, IsMarkovKernel (R n)]
      (hs : IsProbabilityMeasure (sticks m G))
        (hR : ∀ n, IsPosterior (sticks m G) (model μ n) (R n))
    {δ : ℝ} (hδ : 0 < δ) (hsep : ∀ j k : Fin (K+1), j ≠ k → 2*δ ≤ ‖a j-a k‖) :
    ∃ A > 0, ∃ V : ℕ → Set (ℕ → ℝ × E), (∀ n, MeasurableSet (V n)) ∧ Tendsto (fun n => ∫⁻ x, R n x (V n) ∂data Q μ n) atTop (𝓝 0) ∧
      ∀ n, ∀ z ∉ V n, Good Θ z ∧ Close (mixing z : Measure E) (fun k : Fin (K+1) => a k) (fun k => w k) δ (scale A n) := by
  obtain ⟨r,T,B₀,C,hC,hT,hB₀,hcl⟩ := exists_control (κ := Fin (K+1)) (a := fun k => a k) μ h.compact hδ hsep fun k => h.location k (Nat.lt_succ_iff.mp k.2)
  set B := max B₀ 0+1 with hBd
  have hB : 0 < B := by positivity
  have hTB (j : Fin r) (x : E) : abs (T j x) ≤ B := (hB₀ j x).trans ((le_max_left _ _).trans (by linarith))
  have hp : 0 < exponent K m D := by
    have := NNReal.coe_pos.mpr h.mass_pos
    unfold exponent
    positivity
  set A₀ := B*Real.sqrt (2*(exponent K m D+1)) with hA₀
  have hA : A₀^2/(2*B^2) = exponent K m D+1 := by
    rw [hA₀,mul_pow,Real.sq_sqrt (by positivity)]
    field_simp
  have hA' : 0 < A₀ := mul_pos hB (Real.sqrt_pos.mpr (by positivity))
  set t : Fin r → ℝ := fun j => ∫ y, T j y ∂(Q ∗ μ) with ht
  set N := toMeasurable (sticks m G) {z | ¬Good Θ z}
  have hN : sticks m G N = 0 := by rw [measure_toMeasurable]; exact ae_iff.mp (ae_good G h.mass_pos h.support)
  let U : ℕ → Set (ℕ → ℝ × E) := fun n => {z | ∃ j, 2*scale A₀ n < abs (∫ y, T j y ∂((mixing z : Measure E) ∗ μ)-t j)}
  have mU (n : ℕ) : MeasurableSet (U n) := by
    simp only [U,ofPred_exists]
    refine MeasurableSet.iUnion fun j => measurableSet_lt measurable_const ?_
    have h₁ : Measurable fun z : ℕ → ℝ × E => ∫ y, T j y ∂((mixing z : Measure E) ∗ μ) :=
      ((hT j).stronglyMeasurable.integral_kernel (κ := (sampleOnce E).comap (observe μ ∘ mixing) ((measurable_observe μ).comp measurable_mixing))).measurable
    exact continuous_abs.measurable.comp (h₁.sub_const _)
  have hsc (n : ℕ) : 0 ≤ scale A₀ n := mul_nonneg hA'.le (Real.sqrt_nonneg _)
  refine ⟨C*(2*A₀)+A₀,by positivity,fun n => U n ∪ N,fun n => (mU n).union (measurableSet_toMeasurable _ _),?_,fun n z hz => ?_⟩
  · refine posterior_tendsto h hs hR (fun n => (mU n).union (measurableSet_toMeasurable _ _)) (S := fun n => reject T t (scale A₀ n) n) (fun n => measurableSet_reject (fun j => (hT j).measurable) t _ n) ?_ ?_
    · have h₁ := ((order_const (c := 2*r) (by positivity)).mul (order_power (exponent K m D+1))).tendsto (t := 0) (by linarith)
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h₁ (Eventually.of_forall fun _ => zero_le) ?_
      filter_upwards [eventually_gt_atTop 0] with n hn
      have h₂ := reject_le (P := Q ∗ μ) (n := n) (fun j => (hT j).measurable) hB hTB (hsc n)
      rw [exp_scale_eq hn,hA] at h₂
      rw [Real.rpow_zero,ENNReal.ofReal_one,one_mul,← ENNReal.ofReal_toReal (measure_ne_top (data Q μ n) _)]
      exact ENNReal.ofReal_le_ofReal h₂
    · have h₁ := ((order_const (c := 2) zero_le_two).mul (order_power (exponent K m D+1))).tendsto (t := exponent K m D) (by linarith)
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h₁ (Eventually.of_forall fun _ => zero_le) ?_
      filter_upwards [eventually_gt_atTop 0] with n hn
      refine mul_le_mul_right ?_ _
      have h₂ : ∫⁻ z in U n ∪ N, model μ n z (reject T t (scale A₀ n) n)ᶜ ∂sticks m G ≤ ∫⁻ _ in U n ∪ N, ENNReal.ofReal (2*(n : ℝ)^(-(exponent K m D+1))) ∂sticks m G := by
        have hN' : ∀ᵐ z ∂sticks m G, z ∉ N := measure_eq_zero_iff_ae_notMem.mp hN
        refine lintegral_mono_ae ?_
        filter_upwards [ae_restrict_mem ((mU n).union (measurableSet_toMeasurable _ _)),ae_restrict_of_ae hN'] with z hz hzN
        obtain ⟨j,hj⟩ := hz.resolve_right hzN
        have h₃ := accept_le (P := (mixing z : Measure E) ∗ μ) (n := n) (fun j => (hT j).measurable) hB hTB (hsc n) hj
        rw [exp_scale_eq hn,hA] at h₃
        rw [model_apply,← ENNReal.ofReal_toReal (measure_ne_top (Measure.pi fun _ : Fin n => (mixing z : Measure E) ∗ μ) _)]
        exact ENNReal.ofReal_le_ofReal h₃
      refine h₂.trans ?_
      rw [setLIntegral_const]
      exact mul_le_of_le_one_right zero_le prob_le_one
  · have hg : Good Θ z := by
      by_contra h₁
      exact hz (Or.inr (subset_toMeasurable _ _ h₁))
    have h₁ : ∀ j, abs (∫ y, T j y ∂((mixing z : Measure E) ∗ μ)-t j) ≤ 2*scale A₀ n := by
      by_contra! h₂
      exact hz (Or.inl h₂)
    have h₂ := hcl (mixing z : Measure E) (hg.series.ae hg.location) (fun k => w k) (2*scale A₀ n) fun j => by
      have hi : Integrable (T j) ((mixing z : Measure E) ∗ μ) := Integrable.of_bound (hT j).aestronglyMeasurable B (ae_of_all _ (hTB j))
      rw [← integral_conv hi,← integral_conv_eq_sum (hT j) (hTB j) h.truth]
      exact h₁ j
    have h₃ : C*(2*scale A₀ n) ≤ scale (C*(2*A₀)+A₀) n := by
      have h₄ : scale (C*(2*A₀)+A₀) n = C*(2*scale A₀ n)+scale A₀ n := by unfold scale; ring
      rw [h₄]
      linarith [hsc n]
    exact ⟨hg,⟨h₂.outside.trans h₃,fun k => (h₂.mass k).trans h₃,fun k => (h₂.mean k).trans h₃,fun k => (h₂.spread k).trans h₃⟩⟩

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] [IsProbabilityMeasure G] in
/-- A distribution with small probabilities of small balls has no atoms. -/
theorem nullSingletonClass_null_singleton {M : ℝ} (hD : 1 ≤ D)
    (h : ∀ u r, 0 < r → G (Metric.closedBall u r) ≤ ENNReal.ofReal (M*r^D)) :
      NullSingletonClass G := ⟨fun x => by
  have h₁ : Tendsto (fun r : ℝ => ENNReal.ofReal (M*r^D)) (𝓝[>] 0) (𝓝 0) := by
    have h₂ : Continuous fun r : ℝ => ENNReal.ofReal (M*r^D) := ENNReal.continuous_ofReal.comp (continuous_const.mul (continuous_id.pow D))
    have h₃ := h₂.tendsto 0
    rw [zero_pow (by omega),mul_zero,ENNReal.ofReal_zero] at h₃
    exact h₃.mono_left nhdsWithin_le_nhds
  refine le_antisymm (ge_of_tendsto h₁ ?_) zero_le
  filter_upwards [self_mem_nhdsWithin] with r hr
  exact (measure_mono (singleton_subset_iff.mpr (Metric.mem_closedBall_self (mem_Ioi.mp hr).le))).trans (h x r hr)⟩

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [ρ.IsAddHaarMeasure] [IsProbabilityMeasure μ] [IsProbabilityMeasure Q] in
/-- Small balls around the true atoms. -/
theorem exists_radius (h : Setting ρ f μ Θ Q K w a m G D) {γ : ℝ} (hγ : 0 < γ) : ∃ δ > 0, δ ≤ 1 ∧ (∀ j k : Fin (K+1), j ≠ k → 2*δ ≤ ‖a j-a k‖) ∧ (m : ℝ)*(1-G.real (outside (fun k : Fin (K+1) => a k) δ)) < γ := by
  obtain ⟨M,hM,hu⟩ := h.upper
  have hm := NNReal.coe_pos.mpr h.mass_pos
  obtain ⟨s,hs,hsep⟩ : ∃ s > 0, ∀ j k : Fin (K+1), j ≠ k → s ≤ ‖a j-a k‖ := by
    let S : Finset ℝ := insert 1 (((Finset.univ : Finset (Fin (K+1) × Fin (K+1))).filter fun p => p.1 ≠ p.2).image fun p => ‖a p.1-a p.2‖)
    refine ⟨S.min' ⟨1,Finset.mem_insert_self _ _⟩,(Finset.lt_min'_iff _ _).mpr fun x hx => ?_,fun j k hjk => Finset.min'_le _ _ (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨(j,k),Finset.mem_filter.mpr ⟨Finset.mem_univ _,hjk⟩,rfl⟩))⟩
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact one_pos
    · obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hx
      exact norm_pos_iff.mpr (sub_ne_zero.mpr (h.distinct _ (Nat.lt_succ_iff.mp p.1.2) _ (Nat.lt_succ_iff.mp p.2.2) fun h₁ => (Finset.mem_filter.mp hp).2 (Fin.ext h₁)))
  set c := (m : ℝ)*((K+1)*M) with hc
  have hc₀ : 0 < c := by positivity
  refine ⟨min (min 1 (s/2)) (γ/(2*c)),by positivity,(min_le_left _ _).trans (min_le_left _ _),fun j k hjk => ?_,?_⟩
  · have h₁ : min (min 1 (s/2)) (γ/(2*c)) ≤ s/2 := (min_le_left _ _).trans (min_le_right _ _)
    linarith [hsep j k hjk]
  · set δ := min (min 1 (s/2)) (γ/(2*c)) with hδ
    have hδ₀ : 0 < δ := by positivity
    have hδ₁ : δ ≤ 1 := (min_le_left _ _).trans (min_le_left _ _)
    have h₁ : 1-G.real (outside (fun k : Fin (K+1) => a k) δ) ≤ (K+1)*(M*δ) := by
      rw [← probReal_compl_eq_one_sub (measurableSet_outside _ _)]
      have h₂ : (outside (fun k : Fin (K+1) => a k) δ)ᶜ ⊆ ⋃ k : Fin (K+1), Metric.closedBall (a k) δ := fun x hx => by
        rw [mem_compl_iff,mem_outside_iff_notMem_ball] at hx
        push Not at hx
        obtain ⟨k,hk⟩ := hx
        exact mem_iUnion.mpr ⟨k,Metric.ball_subset_closedBall hk⟩
      refine (measureReal_mono h₂).trans ((measureReal_iUnion_fintype_le _).trans ((Finset.sum_le_sum (g := fun _ : Fin (K+1) => M*δ) fun k _ => ?_).trans (le_of_eq ?_)))
      · refine (ENNReal.toReal_mono ENNReal.ofReal_ne_top (hu (a k) δ hδ₀)).trans ?_
        rw [ENNReal.toReal_ofReal (by positivity)]
        exact mul_le_mul_of_nonneg_left (pow_le_of_le_one hδ₀.le hδ₁ (by have := h.dimension; omega)) hM.le
      · rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
        push_cast
        rfl
    calc _ ≤ (m : ℝ)*((K+1)*(M*δ)) := mul_le_mul_of_nonneg_left h₁ hm.le
      _ = c*δ := by rw [hc]; ring
      _ ≤ c*(γ/(2*c)) := mul_le_mul_of_nonneg_left (min_le_right _ _) hc₀.le
      _ < γ := by
        rw [show c*(γ/(2*c)) = γ/2 by field_simp]
        linarith

/-- **The posterior is close to the truth, and the extra weight is small.** The exceptional sets are measurable. -/
theorem exists_posterior_shape (h : Setting ρ f μ Θ Q K w a m G D)
    {R : ∀ n, Kernel (Fin n → E) (ℕ → ℝ × E)} [∀ n, IsMarkovKernel (R n)]
      (hs : IsProbabilityMeasure (sticks m G))
        (hR : ∀ n, IsPosterior (sticks m G) (model μ n) (R n))
    {γ : ℝ} (hγ : 0 < γ) (hγ₁ : γ ≤ 1/4) :
    ∃ δ > 0, δ ≤ 1 ∧ (∀ j k : Fin (K+1), j ≠ k → 2*δ ≤ ‖a j-a k‖) ∧ ∃ A > 0, ∃ V : ℕ → Set (ℕ → ℝ × E), (∀ n, MeasurableSet (V n)) ∧ Tendsto (fun n => ∫⁻ x, R n x (V n) ∂data Q μ n) atTop (𝓝 0) ∧
      ∀ n, ∀ z ∉ V n, Good Θ z ∧ Close (mixing z : Measure E) (fun k : Fin (K+1) => a k) (fun k => w k) δ (scale A n) ∧ remainder z (K+1) < (n : ℝ)^(-(1/2-γ)) := by
  obtain ⟨δ,hδ,hδ₁,hsep,hsm⟩ := exists_radius h hγ
  obtain ⟨A,hA,V,mV,hV,hz⟩ := exists_posterior_close h hs hR hδ hsep
  obtain ⟨M,hM,hu⟩ := h.upper
  have := nullSingletonClass_null_singleton h.dimension hu
  have hl (k : Fin (K+1)) : G (Metric.ball (a k) δ) ≠ 0 := by
    obtain ⟨c,hc,s₀,hs₀,h₁⟩ := h.lower k (Nat.lt_succ_iff.mp k.2)
    have h₂ : 0 < min s₀ (δ/2) := by positivity
    refine ((ENNReal.ofReal_pos.mpr (by positivity)).trans_le ((h₁ _ ⟨h₂,min_le_left _ _⟩).trans (measure_mono (Metric.closedBall_subset_ball ?_)))).ne'
    linarith [min_le_right s₀ (δ/2)]
  have hG : Base G (fun k : Fin (K+1) => a k) δ (Finset.univ.inf' ⟨0,Finset.mem_univ 0⟩ fun k : Fin (K+1) => G.real (Metric.ball (a k) δ)) M D :=
    ⟨(Finset.lt_inf'_iff _).mpr fun k _ => ENNReal.toReal_pos (hl k) (measure_ne_top _ _),hM,fun k => ENNReal.ofReal_le_of_le_toReal (Finset.inf'_le _ (Finset.mem_univ k)),hu⟩
  have hd (j k : Fin (K+1)) (hjk : j ≠ k) : Disjoint (Metric.ball (a j) δ) (Metric.ball (a k) δ) := Metric.ball_disjoint_ball (by rw [dist_eq_norm]; linarith [hsep j k hjk])
  have hr := ExtraRate.extra_rate h.mass_pos h.support hG hd hδ (w := fun k => w k) (fun k => h.truth.pos k (Nat.lt_succ_iff.mp k.2)) (by rw [← h.truth.total,Finset.sum_range]) h.dimension hγ hγ₁ hsm hA
  let U : ℕ → Set (ℕ → ℝ × E) := fun n => {z | (n : ℝ)^(-(1/2-γ)) ≤ remainder z (K+1)} \ V n
  have mU (n : ℕ) : MeasurableSet (U n) := (measurableSet_le measurable_const (measurable_remainder _)).diff (mV n)
  have hU := posterior_tendsto h hs hR mU (S := fun _ => ∅) (fun _ => MeasurableSet.empty) (by simp only [measure_empty]; exact tendsto_const_nhds) (by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hr (fun _ => zero_le) fun n => ?_
    simp only [compl_empty,measure_univ,lintegral_const,one_mul,Measure.restrict_apply MeasurableSet.univ,univ_inter]
    have h₂ : U n ⊆ {z | Close (mixing z : Measure E) (fun k : Fin (K+1) => a k) (fun k => w k) δ (scale A n) ∧ (n : ℝ)^(-(1/2-γ)) ≤ remainder z (K+1)} := fun z h₁ => ⟨(hz n z h₁.2).2,h₁.1⟩
    exact mul_le_mul_right (measure_mono h₂) _)
  refine ⟨δ,hδ,hδ₁,hsep,A,hA,fun n => V n ∪ U n,fun n => (mV n).union (mU n),?_,fun n z h₁ => ?_⟩
  · have h₁ := hV.add hU
    rw [add_zero] at h₁
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h₁ (fun _ => zero_le) fun n => ?_
    change _ ≤ ∫⁻ x, R n x (V n) ∂data Q μ n+∫⁻ x, R n x (U n) ∂data Q μ n
    rw [← lintegral_add_left ((R n).measurable_coe (mV n))]
    exact lintegral_mono fun x => measure_union_le _ _
  · have h₂ : z ∉ V n := fun h₃ => h₁ (Or.inl h₃)
    refine ⟨(hz n z h₂).1,(hz n z h₂).2,?_⟩
    by_contra h₃
    exact h₁ (Or.inr ⟨not_lt.mp h₃,h₂⟩)

/-- **Theorem 2.** The posterior probability that the weight after the first `K+1` sticks is above `n^(-1/2+γ)` converges to zero in mean. -/
theorem tendsto_posterior_extraWeight (h : Setting ρ f μ Θ Q K w a m G D)
    {R : ∀ n, Kernel (Fin n → E) (ℕ → ℝ × E)} [∀ n, IsMarkovKernel (R n)]
      (hs : IsProbabilityMeasure (sticks m G))
        (hR : ∀ n, IsPosterior (sticks m G) (model μ n) (R n))
    {γ : ℝ} (hγ : 0 < γ) : Tendsto (fun n => ∫⁻ x, R n x {z | (n : ℝ)^(-(1/2-γ)) < remainder z (K+1)} ∂data Q μ n) atTop (𝓝 0) := by
  obtain ⟨δ,-,-,-,A,-,V,-,hV,hz⟩ :=
      exists_posterior_shape h hs hR (γ := min γ (1/4)) (by positivity) (min_le_right _ _)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hV (Eventually.of_forall fun _ => zero_le) ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  refine lintegral_mono fun x => measure_mono fun z h₁ => ?_
  by_contra h₂
  have h₃ : (n : ℝ)^(-(1/2-min γ (1/4))) ≤ (n : ℝ)^(-(1/2-γ)) := Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn) (by linarith [min_le_left γ (1/4)])
  exact absurd ((hz n z h₂).2.2.trans_le h₃) (not_lt.mpr (show (n : ℝ)^(-(1/2-γ)) < _ from h₁).le)

end NonparametricBayes.PosteriorWeight
end
