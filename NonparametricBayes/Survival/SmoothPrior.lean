/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Survival.JumpMoments
public import NonparametricBayes.Survival.HazardPaths
public import NonparametricBayes.Survival.BetaProcess

/-! # Independent increment priors with a smooth intensity
GV (2017), Theorem 13.23, p. 417. The prior intensity is s⁻¹q(x,s) dx ds. The general form has a measure α with no atoms in the place of dx. The posterior law of the jump at a failure time has a density proportional to (1-s)^{Y-1}q(x,s). The mean of the Poisson part of the posterior is of the order 1/Y.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology
namespace NonparametricBayes.SmoothPrior
open HazardMoments hiding moment
open JumpMoments HazardPaths HazardSums HazardMarks HazardProcess CensoredData CoxFormulas

variable {q : ℝ → ℝ → ℝ}

/-- The joint density of the intensity. -/
def density (q : ℝ → ℝ → ℝ) (z : ℝ × ℝ) : ℝ≥0∞ := sizeDensity (q z.1) z.2

theorem density_eq (q : ℝ → ℝ → ℝ) : density q = (Prod.snd ⁻¹' Ioo (0 : ℝ) 1).indicator fun z => ENNReal.ofReal (z.2⁻¹*q z.1 z.2) := by
  funext z
  by_cases hz : z.2 ∈ Ioo (0 : ℝ) 1
  · rw [density,sizeDensity,indicator_of_mem hz,indicator_of_mem (s := Prod.snd ⁻¹' Ioo (0 : ℝ) 1) hz]
  · rw [density,sizeDensity,indicator_of_notMem hz,indicator_of_notMem (s := Prod.snd ⁻¹' Ioo (0 : ℝ) 1) hz]

theorem measurable_density (hq : Measurable (Function.uncurry q)) : Measurable (density q) := by
  rw [density_eq]
  exact (measurable_snd.inv.mul hq).ennreal_ofReal.indicator (measurable_snd measurableSet_Ioo)

theorem density_ne_top (z : ℝ × ℝ) : density q z ≠ ⊤ := by
  rw [density_eq]
  by_cases hz : z ∈ Prod.snd ⁻¹' Ioo (0 : ℝ) 1
  · rw [indicator_of_mem hz]
    exact ENNReal.ofReal_ne_top
  · rw [indicator_of_notMem hz]
    exact ENNReal.zero_ne_top

/-- The kernel with the density s⁻¹q(x,s) on the unit interval. -/
def sizeKernel (q : ℝ → ℝ → ℝ) : Kernel ℝ ℝ := (Kernel.const ℝ volume).withDensity fun x s => density q (x,s)

instance (q : ℝ → ℝ → ℝ) : IsSFiniteKernel (sizeKernel q) := Kernel.IsSFiniteKernel.withDensity _ fun _ _ => density_ne_top _

theorem sizeKernel_apply (hq : Measurable (Function.uncurry q)) (x : ℝ) : sizeKernel q x = volume.withDensity (sizeDensity (q x)) := by
  have hm : Measurable (Function.uncurry fun x s => density q (x,s)) := measurable_density hq
  rw [sizeKernel,Kernel.withDensity_apply _ hm,Kernel.const_apply]
  rfl

theorem lintegral_sizeKernel (hq : Measurable (Function.uncurry q)) (x : ℝ) {f : ℝ → ℝ≥0∞} (hf : Measurable f) : ∫⁻ s, f s ∂sizeKernel q x = ∫⁻ s, density q (x,s)*f s := by
  have hm : Measurable (Function.uncurry fun x s => density q (x,s)) := measurable_density hq
  rw [sizeKernel,Kernel.withDensity_apply _ hm,Kernel.const_apply]
  exact lintegral_withDensity_eq_lintegral_mul _ ((measurable_density hq).comp measurable_prodMk_left) hf

theorem ae_sizeKernel_unit_mem_Icc (hq : Measurable (Function.uncurry q)) (x : ℝ) :
    ∀ᵐ s ∂sizeKernel q x, s ∈ Icc (0 : ℝ) 1 := by
  have hx : Measurable (q x) := hq.comp measurable_prodMk_left
  rw [sizeKernel_apply hq]
  refine (ae_withDensity_iff (measurable_sizeDensity hx)).mpr (ae_of_all _ fun s hs => ?_)
  by_contra h
  exact hs (indicator_of_notMem (fun h' => h (Ioo_subset_Icc_self h')) _)

theorem sigmaFinite_sizeKernel (hq : Measurable (Function.uncurry q)) (x : ℝ) : SigmaFinite (sizeKernel q x) := by
  have hm : Measurable (Function.uncurry fun x s => density q (x,s)) := measurable_density hq
  rw [sizeKernel,Kernel.withDensity_apply _ hm,Kernel.const_apply]
  exact SigmaFinite.withDensity_of_ne_top (ae_of_all _ fun s => density_ne_top _)

variable (α : Measure ℝ) [SigmaFinite α]

theorem lintegral_intensity (hq : Measurable (Function.uncurry q)) {f : ℝ × ℝ → ℝ≥0∞} (hf : Measurable f) : ∫⁻ z, f z ∂(α ⊗ₘ sizeKernel q) = ∫⁻ x, (∫⁻ s, density q (x,s)*f (x,s)) ∂α := by
  rw [Measure.lintegral_compProd hf]
  exact lintegral_congr fun x => lintegral_sizeKernel hq x (hf.comp measurable_prodMk_left)

theorem sigmaFinite_intensity (hq : Measurable (Function.uncurry q)) : SigmaFinite (α ⊗ₘ sizeKernel q) := by
  have h₁ : α ⊗ₘ sizeKernel q = (α.prod volume).withDensity (density q) := by
    refine Measure.ext_of_lintegral _ fun f hf => ?_
    have h₂ : Measurable fun z : ℝ × ℝ => density q z*f z := (measurable_density hq).mul hf
    rw [lintegral_intensity α hq hf,lintegral_withDensity_eq_lintegral_mul _ (measurable_density hq) hf]
    exact (lintegral_prod _ h₂.aemeasurable).symm
  rw [h₁]
  exact SigmaFinite.withDensity_of_ne_top (ae_of_all _ density_ne_top)

theorem ae_intensity_unit_mem_Icc (hq : Measurable (Function.uncurry q)) :
    ∀ᵐ z ∂(α ⊗ₘ sizeKernel q), z.2 ∈ Icc (0 : ℝ) 1 :=
  (Measure.ae_compProd_iff (measurable_snd measurableSet_Icc)).mpr
      (ae_of_all _ (ae_sizeKernel_unit_mem_Icc hq))

/-- For sizes in the unit interval, the condition on the failure probabilities in Theorem 13.15 is that the prior mean of the cumulative hazard function is finite. -/
theorem chance_eq (hq : Measurable (Function.uncurry q)) (t : ℝ) : ∫⁻ z, {z : ℝ × ℝ | z.1 ≤ t}.indicator (chance logJump) z ∂(α ⊗ₘ sizeKernel q) = cumulative (α ⊗ₘ sizeKernel q) t :=
  lintegral_congr_ae ((ae_intensity_unit_mem_Icc α hq).mono fun z hz => by
    by_cases h : z ∈ {z : ℝ × ℝ | z.1 ≤ t}
    · rw [indicator_of_mem h,indicator_of_mem h,chance_self hz,size]
    · rw [indicator_of_notMem h,indicator_of_notMem h])

omit [SigmaFinite α] in
/-- The inner integral of the Poisson part. -/
theorem inner_le {q : ℝ → ℝ} {q₀ C A α κ : ℝ} (h : Near q q₀ C α κ) (hA : |q₀| ≤ A) (hC : 0 ≤ C) (hα : 0 < α) (hκ : 0 ≤ κ) {y : ℕ} (hy : κ < (y : ℝ)+1) :
    ∫⁻ s, sizeDensity q s*(ENNReal.ofReal ((1-s)^y)*ENNReal.ofReal s) ≤ ENNReal.ofReal ((A+C)/((y : ℝ)+1-κ)) := by
  have hA₀ := (abs_nonneg q₀).trans hA
  have h₁ (s : ℝ) : sizeDensity q s*(ENNReal.ofReal ((1-s)^y)*ENNReal.ofReal s) ≤ (Ioo (0 : ℝ) 1).indicator (fun s => ENNReal.ofReal (A+C)*ENNReal.ofReal (s^((1 : ℝ)-1)*(1-s)^((y : ℝ)+1-κ-1))) s := by
    by_cases hs : s ∈ Ioo (0 : ℝ) 1
    · have p₁ := sub_pos.mpr hs.2
      rw [sizeDensity,indicator_of_mem hs,indicator_of_mem hs,← ENNReal.ofReal_mul (pow_nonneg p₁.le _),← ENNReal.ofReal_mul' (mul_nonneg (pow_nonneg p₁.le _) hs.1.le),← ENNReal.ofReal_mul (add_nonneg hA₀ hC)]
      refine ENNReal.ofReal_le_ofReal ?_
      have h₂ : q s ≤ (A+C)*(1-s)^(-κ) := by
        have h₃ := (abs_le.mp (h.bound s hs)).2
        have h₄ := (le_abs_self q₀).trans hA
        have h₅ : s^α ≤ 1 := Real.rpow_le_one hs.1.le hs.2.le hα.le
        have h₆ : 1 ≤ (1-s)^(-κ) := Real.one_le_rpow_of_pos_of_le_one_of_nonpos p₁ (by linarith [hs.1]) (neg_nonpos.mpr hκ)
        have h₇ : C*s^α*(1-s)^(-κ) ≤ C*1*(1-s)^(-κ) := by gcongr
        nlinarith
      have h₈ : s⁻¹*q s*((1-s)^y*s) = q s*(1-s)^y := by field_simp [hs.1.ne']
      have h₉ : (1-s)^((y : ℝ)+1-κ-1) = (1-s)^(-κ)*(1-s)^y := by rw [← Real.rpow_natCast,← Real.rpow_add p₁]; ring_nf
      rw [h₈,h₉,sub_self,Real.rpow_zero,one_mul,← mul_assoc]
      exact mul_le_mul_of_nonneg_right h₂ (pow_nonneg p₁.le _)
    · rw [sizeDensity,indicator_of_notMem hs,zero_mul]
      exact zero_le
  have hy' : 0 < (y : ℝ)+1-κ := sub_pos.mpr hy
  have hm : Measurable fun s : ℝ => ENNReal.ofReal (s^((1 : ℝ)-1)*(1-s)^((y : ℝ)+1-κ-1)) := (measurable_beta 1 ((y : ℝ)+1-κ)).ennreal_ofReal
  refine (lintegral_mono h₁).trans (le_of_eq ?_)
  rw [lintegral_indicator measurableSet_Ioo,lintegral_const_mul (ENNReal.ofReal (A+C)) hm,lintegral_beta one_pos hy',beta_one hy',← ENNReal.ofReal_mul (add_nonneg hA₀ hC),mul_one_div]

/-- The intensity of the Poisson part of the posterior. -/
def updated (q : ℝ → ℝ → ℝ) {n : ℕ} (d : Fin n → ℝ × Bool) : Measure (ℝ × ℝ) := (α ⊗ₘ sizeKernel q).withDensity fun z => ENNReal.ofReal ((1-z.2)^atRisk d z.1)

instance (q : ℝ → ℝ → ℝ) {n : ℕ} (d : Fin n → ℝ × Bool) : SFinite (updated α q d) := by unfold updated; infer_instance

theorem measurable_survivalWeight {n : ℕ} (d : Fin n → ℝ × Bool) : Measurable fun z : ℝ × ℝ => ENNReal.ofReal ((1-z.2)^atRisk d z.1) := by
  have h₁ : Measurable fun p : (ℝ × ℝ) × ℕ => ENNReal.ofReal ((1-p.1.2)^p.2) := measurable_from_prod_countable_left fun k => ((measurable_const.sub measurable_snd).pow_const k).ennreal_ofReal
  have h₂ : Measurable fun x : ℝ => atRisk d x := by
    refine measurable_to_countable' fun k => ?_
    have h₃ : Measurable fun x : ℝ => (atRisk d x : ℝ) := BetaProcess.measurable_atRisk d
    have h₄ : (fun x : ℝ => atRisk d x) ⁻¹' {k} = (fun x : ℝ => (atRisk d x : ℝ)) ⁻¹' {(k : ℝ)} := by
      ext x
      simp only [mem_preimage,mem_singleton_iff,Nat.cast_inj]
    rw [h₄]
    exact h₃ (measurableSet_singleton _)
  exact h₁.comp (measurable_id.prodMk (h₂.comp measurable_fst))

theorem cumulative_eq (hq : Measurable (Function.uncurry q)) {n : ℕ} (d : Fin n → ℝ × Bool) (t : ℝ)
    :
    cumulative (updated α q d) t = ∫⁻ x in Iic t, (∫⁻ s, sizeDensity (q x) s*(ENNReal.ofReal ((1-s)^atRisk d x)*ENNReal.ofReal s)) ∂α := by
  have m₁ : Measurable ({z : ℝ × ℝ | z.1 ≤ t}.indicator size) := measurable_size.indicator (measurableSet_upto t)
  rw [cumulative,through,updated,lintegral_withDensity_eq_lintegral_mul _ (measurable_survivalWeight d) m₁,lintegral_intensity α hq ((measurable_survivalWeight d).mul m₁),← lintegral_indicator measurableSet_Iic]
  refine lintegral_congr fun x => ?_
  by_cases hx : x ≤ t
  · rw [indicator_of_mem (s := Iic t) hx]
    refine lintegral_congr fun s => ?_
    rw [Pi.mul_apply,indicator_of_mem (s := {z : ℝ × ℝ | z.1 ≤ t}) (a := (x,s)) hx]
    rfl
  · rw [indicator_of_notMem (s := Iic t) hx]
    refine (lintegral_congr fun s => ?_).trans lintegral_zero
    rw [Pi.mul_apply,indicator_of_notMem (s := {z : ℝ × ℝ | z.1 ≤ t}) (a := (x,s)) hx,mul_zero,mul_zero]

theorem updated_le (hq : Measurable (Function.uncurry q)) {n : ℕ} (d : Fin n → ℝ × Bool) (t : ℝ) : cumulative (updated α q d) t ≤ cumulative (α ⊗ₘ sizeKernel q) t := by
  have m₁ : Measurable ({z : ℝ × ℝ | z.1 ≤ t}.indicator size) := measurable_size.indicator (measurableSet_upto t)
  rw [cumulative,through,updated,lintegral_withDensity_eq_lintegral_mul _ (measurable_survivalWeight d) m₁]
  refine lintegral_mono_ae ((ae_intensity_unit_mem_Icc α hq).mono fun z hz => ?_)
  have h₁ : ENNReal.ofReal ((1-z.2)^atRisk d z.1) ≤ 1 := ENNReal.ofReal_le_one.mpr (pow_le_one₀ (sub_nonneg.mpr hz.2) (by linarith [hz.1]))
  exact (mul_le_mul' h₁ le_rfl).trans_eq (one_mul _)

/-- The mean of the Poisson part of the posterior is of the order 1/Y. -/
theorem cumulative_le (hq : Measurable (Function.uncurry q)) {q₀ : ℝ → ℝ} {a C A β κ t : ℝ}
    (h₀ : α (Iio a) = 0) (hA₀ : 0 ≤ A) (h : ∀ x ∈ Icc a t, Near (q x) (q₀ x) C β κ)
      (hA : ∀ x ∈ Icc a t, |q₀ x| ≤ A) (hC : 0 ≤ C) (hβ : 0 < β) (hκ : 0 ≤ κ) {n : ℕ}
        (d : Fin n → ℝ × Bool) {y : ℝ} (hy : κ < y) (hy' : ∀ x ≤ t, y ≤ atRisk d x) :
    cumulative (updated α q d) t ≤ ENNReal.ofReal ((A+C)/(y-κ))*α (Iic t) := by
  rw [cumulative_eq α hq]
  have h₂ : ∀ᵐ x ∂α.restrict (Iic t), x ∈ Icc a t := by
    refine (ae_restrict_iff' measurableSet_Iic).mpr ?_
    filter_upwards [measure_eq_zero_iff_ae_notMem.mp h₀] with x hx hx'
    exact ⟨not_lt.mp hx,hx'⟩
  refine (lintegral_mono_ae (h₂.mono fun x hx => ?_)).trans_eq (setLIntegral_const _ _)
  have h₁ := hy' x hx.2
  refine (inner_le (h x hx) (hA x hx) hC hβ hκ (by linarith)).trans (ENNReal.ofReal_le_ofReal ?_)
  exact div_le_div_of_nonneg_left (add_nonneg hA₀ hC) (sub_pos.mpr hy) (by linarith)

/-- At a time with one failure, the posterior law of the jump is the law with density proportional to (1-s)^{Y-1}q(x,s). -/
theorem newJump_eq (hq : Measurable (Function.uncurry q)) (y₀ : ℝ) {n : ℕ} (d : Fin n → ℝ × Bool) {x : ℝ} (hx : deaths d x = 1) : proportional (sizeKernel q x) (jumpLikelihood d x) y₀ = jumpLaw (q x) y₀ (atRisk d x) := by
  have h₁ : jumpLikelihood d x = fun s => ENNReal.ofReal (s^1*(1-s)^(atRisk d x-1)) := by
    funext s
    rw [jumpLikelihood,hx]
  rw [sizeKernel_apply hq,h₁,jumpLaw]

theorem ae_proportional_unit_mem_Icc {μ : Measure ℝ} (h : ∀ᵐ s ∂μ, s ∈ Icc (0 : ℝ) 1) (w : ℝ → ℝ≥0∞)
    {y₀ : ℝ} (hy : y₀ ∈ Icc (0 : ℝ) 1) : ∀ᵐ s ∂proportional μ w y₀, s ∈ Icc (0 : ℝ) 1 := by
  classical
  unfold proportional
  split_ifs
  · exact Measure.ae_smul_measure ((withDensity_absolutelyContinuous _ _).ae_le h) _
  · exact (ae_dirac_iff (p := fun s => s ∈ Icc (0 : ℝ) 1) measurableSet_Icc).mpr hy

omit [SigmaFinite α] in
/-- The conditions of the book imply the condition `Near` with constants that do not depend on the time: (1-s)^κ q(x,s) is bounded, and q(x,s)-q₀(x) is of the order s^β for small s, uniformly in x. -/
theorem near_uniform (hq : Measurable (Function.uncurry q)) {q₀ : ℝ → ℝ} {S : Set ℝ} {A M C β κ δ : ℝ} (hA : ∀ x ∈ S, |q₀ x| ≤ A) (hκ : 0 ≤ κ) (hβ : 0 < β) (hδ : 0 < δ)
    (hM : ∀ x ∈ S, ∀ s ∈ Ioo (0 : ℝ) 1, (1-s)^κ*|q x s| ≤ M) (hC : ∀ x ∈ S, ∀ s ∈ Ioo (0 : ℝ) δ, |q x s-q₀ x| ≤ C*s^β) : ∃ D, 0 ≤ D ∧ ∀ x ∈ S, Near (q x) (q₀ x) D β κ := by
  refine ⟨|C|+(|M|+|A|)*δ^(-β),by positivity,fun x hx => ⟨hq.comp measurable_prodMk_left,fun s hs => ?_⟩⟩
  have p₁ := sub_pos.mpr hs.2
  have h₆ : 1 ≤ (1-s)^(-κ) := Real.one_le_rpow_of_pos_of_le_one_of_nonpos p₁ (by linarith [hs.1]) (neg_nonpos.mpr hκ)
  have h₇ : 0 ≤ s^β := Real.rpow_nonneg hs.1.le _
  have h₈ : 0 ≤ (|M|+|A|)*δ^(-β) := by positivity
  rcases lt_or_ge s δ with h | h
  · calc _ ≤ C*s^β := hC x hx s ⟨hs.1,h⟩
      _ ≤ (|C|+(|M|+|A|)*δ^(-β))*s^β := mul_le_mul_of_nonneg_right ((le_abs_self C).trans (le_add_of_nonneg_right h₈)) h₇
      _ ≤ _ := le_mul_of_one_le_right (by positivity) h₆
  · have h₁ : |q x s| ≤ abs M*(1-s)^(-κ) := by
      rw [Real.rpow_neg p₁.le,← div_eq_mul_inv,le_div_iff₀ (Real.rpow_pos_of_pos p₁ _),mul_comm]
      exact (hM x hx s hs).trans (le_abs_self M)
    have h₂ : |q₀ x| ≤ abs A*(1-s)^(-κ) := ((hA x hx).trans (le_abs_self A)).trans (le_mul_of_one_le_right (abs_nonneg A) h₆)
    have h₃ : 1 ≤ δ^(-β)*s^β := by
      rw [Real.rpow_neg hδ.le,inv_mul_eq_div,one_le_div (Real.rpow_pos_of_pos hδ _)]
      exact Real.rpow_le_rpow hδ.le h hβ.le
    calc _ ≤ |q x s|+|q₀ x| := abs_sub _ _
      _ ≤ (|M|+|A|)*(1-s)^(-κ)*1 := by linarith
      _ ≤ (|M|+|A|)*(1-s)^(-κ)*(δ^(-β)*s^β) := mul_le_mul_of_nonneg_left h₃ (by positivity)
      _ = (|M|+|A|)*δ^(-β)*s^β*(1-s)^(-κ) := by ring
      _ ≤ _ := by
        have := mul_nonneg (mul_nonneg (abs_nonneg C) h₇) (zero_le_one.trans h₆)
        nlinarith

end NonparametricBayes.SmoothPrior
