/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Semiparametric.BoundedMeans
public import NonparametricBayes.Semiparametric.SquareSums
public import NonparametricBayes.Posterior.FiniteExperiment
public import Mathlib.Probability.Kernel.WithDensity

/-! # Weighted sums of a small empirical process
Ray and van der Vaart, Annals of Statistics 48 (2020), proofs of Theorems 1 and 2, pp. 14–17 of the PDF. Let the centered sums of a class be uniformly small with high probability, and let the variances be small. Then the sums weighted by a bounded function are uniformly small, if the mean of each weighted function is small. The source uses a lemma of its supplement for this step. The proof here thins the sample at random and replaces the discarded observations by new ones. The weight can depend on an extra parameter, and the exceptional set is jointly measurable in the parameter and the sample.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal
namespace NonparametricBayes.Thinning

open BoundedMeans

variable {E X : Type*} [MeasurableSpace E] [MeasurableSpace X] {P : Measure X} [IsProbabilityMeasure P] {φ : E → X → ℝ} {n : ℕ} {K : ℝ}

/-- The uniform law on the unit interval. -/
def uniform : Measure ℝ := volume.restrict (Ioc 0 1)

theorem isProbabilityMeasure_uniform : IsProbabilityMeasure uniform := ⟨by simp [uniform]⟩

attribute [local instance] isProbabilityMeasure_uniform

theorem measure_uniform_eq {p : ℝ} (hp : p ∈ Icc (0:ℝ) 1) : uniform {u | u ≤ p} =
    ENNReal.ofReal p := by
  have h : {u | u ≤ p} ∩ Ioc 0 1 = Ioc 0 p := by
    ext u
    exact ⟨fun h => ⟨h.2.1,h.1⟩,fun h => ⟨h.2,h.1,h.2.trans hp.2⟩⟩
  rw [uniform,Measure.restrict_apply (measurableSet_le measurable_id measurable_const : MeasurableSet {u : ℝ | u ≤ p}),h,Real.volume_Ioc,sub_zero]

/-- The density of an observation given that it is discarded. -/
def discardDensity (P : Measure X) (φ : E → X → ℝ) (e : E) (x : X) : ℝ := (1-φ e x)/(1-∫ x, φ e x ∂P)

/-- The law of an observation given that it is discarded. -/
def discardKernel (P : Measure X) [IsProbabilityMeasure P] (φ : E → X → ℝ) : Kernel E X :=
  (Kernel.const E P).withDensity fun e x => ENNReal.ofReal (discardDensity P φ e x)

theorem integrable_and_integral_mem_Icc_zero (hφ : Measurable (Function.uncurry φ))
    (hφ₁ : ∀ e x, φ e x ∈ Icc (0:ℝ) (1/2)) (e : E) :
    Integrable (φ e) P ∧ ∫ x, φ e x ∂P ∈ Icc (0:ℝ) (1/2) := by
  have h : Integrable (φ e) P := Integrable.of_bound (hφ.comp measurable_prodMk_left).aestronglyMeasurable (1/2)
    (ae_of_all _ fun x => by rw [Real.norm_eq_abs,abs_of_nonneg (hφ₁ e x).1]; exact (hφ₁ e x).2)
  exact ⟨h,integral_nonneg fun x => (hφ₁ e x).1,(integral_mono h (integrable_const _) fun x => (hφ₁ e x).2).trans_eq (by simp)⟩

theorem discardDensity_mem (hφ : Measurable (Function.uncurry φ)) (hφ₁ : ∀ e x, φ e x ∈ Icc (0:ℝ) (1/2)) (e : E) (x : X) :
    discardDensity P φ e x ∈ Icc (0:ℝ) 2 := by
  obtain ⟨h₁,h₂⟩ := (integrable_and_integral_mem_Icc_zero (P := P) hφ hφ₁ e).2
  obtain ⟨h₃,h₄⟩ := hφ₁ e x
  have h : 0 < 1-∫ x, φ e x ∂P := by linarith
  exact ⟨div_nonneg (by linarith) h.le,(div_le_iff₀ h).mpr (by linarith)⟩

theorem measurable_discardDensity (hφ : Measurable (Function.uncurry φ)) : Measurable (Function.uncurry (discardDensity P φ)) := by
  have h : Measurable fun e => ∫ x, φ e x ∂P := hφ.stronglyMeasurable.integral_prod_right.measurable
  exact (hφ.const_sub 1).div ((h.comp measurable_fst).const_sub 1)

theorem discardKernel_apply (hφ : Measurable (Function.uncurry φ)) (e : E) :
    discardKernel P φ e = P.withDensity fun x => ENNReal.ofReal (discardDensity P φ e x) := by
  rw [discardKernel,Kernel.withDensity_apply _ (measurable_discardDensity hφ).ennreal_ofReal]
  rfl

theorem discard_scale_eq (hφ : Measurable (Function.uncurry φ))
    (hφ₁ : ∀ e x, φ e x ∈ Icc (0:ℝ) (1/2)) (e : E) {A : Set X} (hA : MeasurableSet A) :
    ENNReal.ofReal (1-∫ x, φ e x ∂P)*discardKernel P φ e A = ∫⁻ x in A, ENNReal.ofReal (1-φ e x) ∂P := by
  obtain ⟨h₁,h₂⟩ := (integrable_and_integral_mem_Icc_zero (P := P) hφ hφ₁ e).2
  have h : 0 < 1-∫ x, φ e x ∂P := by linarith
  rw [discardKernel_apply hφ,withDensity_apply _ hA,← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_congr fun x => ?_
  rw [← ENNReal.ofReal_mul h.le,discardDensity,mul_div_cancel₀ _ h.ne']

theorem lintegral_complement (hφ : Measurable (Function.uncurry φ)) (hφ₁ : ∀ e x, φ e x ∈ Icc (0:ℝ) (1/2)) (e : E) :
    ∫⁻ x, ENNReal.ofReal (1-φ e x) ∂P = ENNReal.ofReal (1-∫ x, φ e x ∂P) := by
  have h := integrable_and_integral_mem_Icc_zero (P := P) hφ hφ₁ e
  have h₁ : Integrable (fun x => 1-φ e x) P := (integrable_const 1).sub h.1
  rw [← ofReal_integral_eq_lintegral_ofReal h₁ (ae_of_all _ fun x => by
    have := (hφ₁ e x).2
    change (0:ℝ) ≤ 1-φ e x
    linarith),integral_sub (integrable_const _) h.1]
  simp

theorem isMarkovKernel_discardKernel (hφ : Measurable (Function.uncurry φ))
    (hφ₁ : ∀ e x, φ e x ∈ Icc (0:ℝ) (1/2)) : IsMarkovKernel (discardKernel P φ) := by
  refine ⟨fun e => ⟨?_⟩⟩
  have h := discard_scale_eq (P := P) hφ hφ₁ e MeasurableSet.univ
  rw [setLIntegral_univ,lintegral_complement hφ hφ₁ e] at h
  have h₁ := (integrable_and_integral_mem_Icc_zero (P := P) hφ hφ₁ e).2.2
  have h₂ : ENNReal.ofReal (1-∫ x, φ e x ∂P) ≠ 0 := (ENNReal.ofReal_pos.mpr (by linarith)).ne'
  exact (ENNReal.mul_right_inj h₂ ENNReal.ofReal_ne_top).mp (h.trans (mul_one _).symm)

/-- Keep an observation if the uniform variable is at most its weight, and take the new observation otherwise. -/
def replace (φ : E → X → ℝ) (e : E) (w : (X × ℝ) × X) : X := if w.1.2 ≤ φ e w.1.1 then w.1.1 else w.2

theorem measurable_replace (hφ : Measurable (Function.uncurry φ)) : Measurable (Function.uncurry (replace φ)) := by
  have h : MeasurableSet {w : E × (X × ℝ) × X | w.2.1.2 ≤ φ w.1 w.2.1.1} :=
    measurableSet_le (by fun_prop) (hφ.comp (by fun_prop : Measurable fun w : E × (X × ℝ) × X => (w.1,w.2.1.1)))
  exact Measurable.ite h (by fun_prop) (by fun_prop)

/-- The replaced observation has the original law. -/
theorem measurePreserving_replace (hφ : Measurable (Function.uncurry φ))
    (hφ₁ : ∀ e x, φ e x ∈ Icc (0:ℝ) (1/2)) (e : E) :
    MeasurePreserving (replace φ e) ((P.prod uniform).prod (discardKernel P φ e)) P := by
  have := isMarkovKernel_discardKernel (P := P) hφ hφ₁
  have hm : Measurable (replace φ e) := (measurable_replace hφ).comp measurable_prodMk_left
  refine ⟨hm,Measure.ext fun A hA => ?_⟩
  have hφ₂ : Measurable (φ e) := hφ.comp measurable_prodMk_left
  rw [Measure.map_apply hm hA,Measure.prod_apply (hm hA),lintegral_prod _ (measurable_measure_prodMk_left (hm hA)).aemeasurable]
  have h₁ (x : X) : ∫⁻ u, discardKernel P φ e (Prod.mk (x,u) ⁻¹' (replace φ e ⁻¹' A)) ∂uniform =
      ENNReal.ofReal (φ e x)*A.indicator 1 x+ENNReal.ofReal (1-φ e x)*discardKernel P φ e A := by
    have h₂ (u : ℝ) : discardKernel P φ e (Prod.mk (x,u) ⁻¹' (replace φ e ⁻¹' A)) =
        {u | u ≤ φ e x}.indicator (fun _ => A.indicator 1 x) u+{u | u ≤ φ e x}ᶜ.indicator (fun _ => discardKernel P φ e A) u := by
      by_cases h : u ≤ φ e x
      · have h₃ : Prod.mk (x,u) ⁻¹' (replace φ e ⁻¹' A) = {y | x ∈ A} := by
          ext y
          simp [replace,h]
        rw [h₃,indicator_of_mem (show u ∈ {u | u ≤ φ e x} from h),indicator_of_notMem (show u ∉ {u | u ≤ φ e x}ᶜ from fun h' => h' h),add_zero]
        by_cases h₄ : x ∈ A <;> simp [h₄]
      · have h₃ : Prod.mk (x,u) ⁻¹' (replace φ e ⁻¹' A) = A := by
          ext y
          simp [replace,h]
        rw [h₃,indicator_of_notMem (show u ∉ {u | u ≤ φ e x} from h),indicator_of_mem (show u ∈ {u | u ≤ φ e x}ᶜ from h),zero_add]
    have hs : MeasurableSet {u | u ≤ φ e x} := measurableSet_le measurable_id measurable_const
    have h₅ : φ e x ∈ Icc (0:ℝ) 1 := ⟨(hφ₁ e x).1,(hφ₁ e x).2.trans (by norm_num)⟩
    simp only [h₂]
    rw [lintegral_add_left (measurable_const.indicator hs),lintegral_indicator_const hs,lintegral_indicator_const hs.compl,
      prob_compl_eq_one_sub hs,measure_uniform_eq h₅,ENNReal.ofReal_sub _
        h₅.1,ENNReal.ofReal_one,mul_comm,mul_comm (discardKernel P φ e A)]
  simp only [h₁]
  have h₂ : Measurable fun x => ENNReal.ofReal (1-φ e x) := (hφ₂.const_sub 1).ennreal_ofReal
  rw [lintegral_add_right _ (h₂.mul_const _),lintegral_mul_const _ h₂,lintegral_complement hφ hφ₁,
      discard_scale_eq hφ hφ₁ e hA]
  have h₃ : ∫⁻ x, ENNReal.ofReal (φ e x)*A.indicator 1 x ∂P = ∫⁻ x in A, ENNReal.ofReal (φ e x) ∂P := by
    rw [← lintegral_indicator hA]
    refine lintegral_congr fun x => ?_
    by_cases h : x ∈ A <;> simp [h]
  rw [h₃,← lintegral_add_left hφ₂.ennreal_ofReal]
  have h₄ (x : X) : ENNReal.ofReal (φ e x)+ENNReal.ofReal (1-φ e x) = 1 := by
    rw [← ENNReal.ofReal_add (hφ₁ e x).1 (by linarith [(hφ₁ e x).2]),add_sub_cancel,ENNReal.ofReal_one]
  simp only [h₄,setLIntegral_one]

/-- The replaced sample. -/
def replaceSample (φ : E → X → ℝ) (w : (E × (Fin n → X) × (Fin n → ℝ)) × (Fin n → X)) (i : Fin n) : X :=
  replace φ w.1.1 ((w.1.2.1 i,w.1.2.2 i),w.2 i)

theorem measurable_replaceSample (hφ : Measurable (Function.uncurry φ)) : Measurable (replaceSample φ (n := n)) := by
  refine Measurable.of_eval fun i => ?_
  exact (measurable_replace hφ).comp
    (by fun_prop : Measurable fun w : (E × (Fin n → X) × (Fin n → ℝ)) × (Fin n → X) => (w.1.1,(w.1.2.1 i,w.1.2.2 i),w.2 i))

theorem measurePreserving_replaceSample (hφ : Measurable (Function.uncurry φ))
    (hφ₁ : ∀ e x, φ e x ∈ Icc (0:ℝ) (1/2)) (e : E) :
    MeasurePreserving (fun w : ((Fin n → X) × (Fin n → ℝ)) × (Fin n → X) => replaceSample φ ((e,w.1),w.2))
      (((Measure.pi fun _ => P).prod (Measure.pi fun _ => uniform)).prod (Measure.pi fun _ => discardKernel P φ e)) (Measure.pi fun _ => P) := by
  have := isMarkovKernel_discardKernel (P := P) hφ hφ₁
  have h₁ := (measurePreserving_arrowProdEquivProdArrow X ℝ (Fin n) (fun _ => P) fun _ => uniform).symm
  have h₂ := (measurePreserving_arrowProdEquivProdArrow (X × ℝ) X (Fin n) (fun _ => P.prod uniform) fun _ => discardKernel P φ e).symm
  exact (measurePreserving_pi _ _ fun _ => measurePreserving_replace hφ hφ₁ e).comp
    (h₂.comp (h₁.prod (MeasurePreserving.id (Measure.pi fun _ : Fin n => discardKernel P φ e))))

/-- The event that the replaced sample is likely to leave `G`. -/
def riskySet (P : Measure X) [IsProbabilityMeasure P] (φ : E → X → ℝ) (G : Set (Fin n → X)) : Set (E × (Fin n → X) × (Fin n → ℝ)) :=
  {w | 2⁻¹ ≤ (Measure.pi fun _ => discardKernel P φ w.1) {y | replaceSample φ (w,y) ∉ G}}

theorem measurableSet_riskySet (hφ : Measurable (Function.uncurry φ)) (hφ₁ : ∀ e x, φ e x ∈ Icc (0:ℝ) (1/2)) {G : Set (Fin n → X)}
    (hG : MeasurableSet G) : MeasurableSet (riskySet P φ G) := by
  have := isMarkovKernel_discardKernel (P := P) hφ hφ₁
  let κ : Kernel (E × (Fin n → X) × (Fin n → ℝ)) (Fin n → X) := (finiteExperiment fun _ : Fin n => discardKernel P φ).comap Prod.fst measurable_fst
  exact measurableSet_le measurable_const (Kernel.measurable_kernel_prodMk_left (κ := κ) (measurable_replaceSample hφ hG.compl))

theorem riskySet_le (hφ : Measurable (Function.uncurry φ)) (hφ₁ : ∀ e x, φ e x ∈ Icc (0:ℝ) (1/2))
    {G : Set (Fin n → X)}
    (hG : MeasurableSet G) (e : E) :
    ((Measure.pi fun _ => P).prod (Measure.pi fun _ => uniform)) {w | (e,w) ∈ riskySet P φ G} ≤ 2*(Measure.pi fun _ => P) Gᶜ := by
  have := isMarkovKernel_discardKernel (P := P) hφ hφ₁
  have hp := measurePreserving_replaceSample (P := P) (n := n) hφ hφ₁ e
  have hm := hp.measurable hG.compl
  have h := meas_ge_le_lintegral_div (μ := (Measure.pi fun _ : Fin n => P).prod (Measure.pi fun _ : Fin n => uniform))
    (measurable_measure_prodMk_left (ν := Measure.pi fun _ : Fin n => discardKernel P φ e) hm).aemeasurable
    (ENNReal.inv_ne_zero.mpr ENNReal.ofNat_ne_top) (ENNReal.inv_ne_top.mpr two_ne_zero)
  rw [← Measure.prod_apply hm,hp.measure_preimage hG.compl.nullMeasurableSet,div_eq_mul_inv,inv_inv,mul_comm] at h
  exact h

/-- The samples for which thinning is likely to be risky. -/
def riskySamples (P : Measure X) [IsProbabilityMeasure P] (φ : E → X → ℝ) (G : Set (Fin n → X)) : Set (E × (Fin n → X)) :=
  {w | 2⁻¹ ≤ (Measure.pi fun _ => uniform) {u | (w.1,w.2,u) ∈ riskySet P φ G}}

theorem measurableSet_riskySamples (hφ : Measurable (Function.uncurry φ)) (hφ₁ : ∀ e x, φ e x ∈ Icc (0:ℝ) (1/2)) {G : Set (Fin n → X)}
    (hG : MeasurableSet G) : MeasurableSet (riskySamples P φ G) := by
  have h : MeasurableSet ((fun w : (E × (Fin n → X)) × (Fin n → ℝ) => (w.1.1,w.1.2,w.2)) ⁻¹' riskySet P φ G) :=
    (by fun_prop : Measurable fun w : (E × (Fin n → X)) × (Fin n → ℝ) => (w.1.1,w.1.2,w.2)) (measurableSet_riskySet hφ hφ₁ hG)
  exact measurableSet_le measurable_const (measurable_measure_prodMk_left h)

theorem riskySamples_le (hφ : Measurable (Function.uncurry φ))
    (hφ₁ : ∀ e x, φ e x ∈ Icc (0:ℝ) (1/2)) {G : Set (Fin n → X)}
    (hG : MeasurableSet G) (e : E) : (Measure.pi fun _ => P) {x | (e,x) ∈ riskySamples P φ G} ≤ 4*(Measure.pi fun _ => P) Gᶜ := by
  have hm : MeasurableSet {w : (Fin n → X) × (Fin n → ℝ) | (e,w) ∈ riskySet P φ G} := measurable_prodMk_left (measurableSet_riskySet hφ hφ₁ hG)
  have h := meas_ge_le_lintegral_div (μ := Measure.pi fun _ : Fin n => P)
    (measurable_measure_prodMk_left (ν := Measure.pi fun _ : Fin n => uniform) hm).aemeasurable
    (ENNReal.inv_ne_zero.mpr ENNReal.ofNat_ne_top) (ENNReal.inv_ne_top.mpr two_ne_zero)
  rw [← Measure.prod_apply hm,div_eq_mul_inv,inv_inv,mul_comm] at h
  refine h.trans ((mul_le_mul_right (riskySet_le hφ hφ₁ hG e) 2).trans_eq ?_)
  rw [← mul_assoc]
  norm_num

/-- The mean and the second moment of a centered function under the law of a discarded observation. -/
theorem discard_moments (hφ : Measurable (Function.uncurry φ)) (hφ₁ : ∀ e x, φ e x ∈ Icc (0:ℝ) (1/2)) (e : E) {f : X → ℝ} (hf : MemLp f 2 P)
    (h₀ : ∫ x, f x ∂P = 0) : MemLp f 2 (discardKernel P φ e) ∧ |∫ x, f x ∂discardKernel P φ e| ≤ 2*|∫ x, φ e x*f x ∂P| ∧
      ∫ x, f x^2 ∂discardKernel P φ e ≤ 2*∫ x, f x^2 ∂P := by
  have hd := discardDensity_mem (P := P) hφ hφ₁ e
  have hm : Measurable (discardDensity P φ e) := (measurable_discardDensity hφ).comp measurable_prodMk_left
  have h₁ := (integrable_and_integral_mem_Icc_zero (P := P) hφ hφ₁ e).2
  have h₂ : 0 < 1-∫ x, φ e x ∂P := by linarith [h₁.2]
  have hi : Integrable f P := hf.integrable one_le_two
  have hi₂ : Integrable (fun x => φ e x*f x) P := hi.bdd_mul (hφ.comp measurable_prodMk_left).aestronglyMeasurable
    (ae_of_all _ fun x => (by rw [Real.norm_eq_abs,abs_of_nonneg (hφ₁ e x).1]; exact (hφ₁ e x).2 : ‖φ e x‖ ≤ 1/2))
  have hle : discardKernel P φ e ≤ (2:ℝ≥0∞) • P := by
    rw [discardKernel_apply hφ,← withDensity_const]
    refine withDensity_mono (ae_of_all _ fun x => ?_)
    exact (ENNReal.ofReal_le_ofReal (hd x).2).trans_eq (by simp)
  have he (h : X → ℝ) : ∫ x, h x ∂discardKernel P φ e = ∫ x, discardDensity P φ e x*h x ∂P := by
    rw [discardKernel_apply hφ,integral_withDensity_eq_integral_toReal_smul hm.ennreal_ofReal (ae_of_all _ fun x => ENNReal.ofReal_lt_top)]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    change (ENNReal.ofReal _).toReal • h x = _
    rw [ENNReal.toReal_ofReal (hd x).1,smul_eq_mul]
  refine ⟨(hf.smul_measure ENNReal.ofNat_ne_top).mono_measure hle,?_,?_⟩
  · have h₃ : ∫ x, discardDensity P φ e x*f x ∂P = -(∫ x, φ e x*f x ∂P)/(1-∫ x, φ e x ∂P) := by
      have h₄ : (fun x => discardDensity P φ e x*f x) = fun x => (f x-φ e x*f x)/(1-∫ x, φ e x ∂P) := funext fun x => by
        rw [discardDensity]
        ring
      rw [h₄,integral_div,integral_sub hi hi₂,h₀,zero_sub]
    rw [he,h₃,abs_div,abs_neg,abs_of_pos h₂,div_le_iff₀ h₂]
    nlinarith [abs_nonneg (∫ x, φ e x*f x ∂P),h₁.2]
  · have hs := hf.integrable_sq
    rw [he,← integral_const_mul]
    refine integral_mono_of_nonneg (ae_of_all _ fun x => mul_nonneg (hd x).1 (sq_nonneg _)) (hs.const_mul 2) (ae_of_all _ fun x => ?_)
    exact mul_le_mul_of_nonneg_right (hd x).2 (sq_nonneg _)

/-- A thinned sum is small for every choice of the uniform variables outside the risky set. -/
theorem thinned_sum_le (hφ : Measurable (Function.uncurry φ)) (hφ₁ : ∀ e x, φ e x ∈ Icc (0:ℝ) (1/2))
    {G : Set (Fin n → X)} {e : E} {x : Fin n → X}
    {u : Fin n → ℝ} (hu : (e,x,u) ∉ riskySet P φ G) {f : X → ℝ} (hf : MemLp f 2 P) (h₀ : ∫ x, f x ∂P = 0) (hK : 0 < K)
    (hv : n*∫ x, f x^2 ∂P ≤ K^2/4) (hm : n*|∫ x, φ e x*f x ∂P| ≤ K) (hs : ∀ x ∈ G, |∑ i, f (x i)| ≤ K) :
    |∑ i, if u i ≤ φ e (x i) then f (x i) else 0| ≤ 4*K := by
  classical
  have := isMarkovKernel_discardKernel (P := P) hφ hφ₁
  obtain ⟨m₁,m₂,m₃⟩ := discard_moments hφ hφ₁ e hf h₀
  let Y : Fin n → X → ℝ := fun i y => if u i ≤ φ e (x i) then 0 else f y
  have hY (i : Fin n) : MemLp (Y i) 2 (discardKernel P φ e) := by
    by_cases h : u i ≤ φ e (x i)
    · simp [Y,h]
    · simpa only [Y,h,ite_false] using m₁
  have hY₁ (i : Fin n) : variance (Y i) (discardKernel P φ e) ≤ 2*∫ x, f x^2 ∂P := by
    refine le_trans ?_ m₃
    by_cases h : u i ≤ φ e (x i)
    · simp only [Y,h,ite_true]
      exact (variance_zero _).trans_le (integral_nonneg fun _ => sq_nonneg _)
    · simp only [Y,h,ite_false]
      exact variance_le_expectation_sq m₁.aestronglyMeasurable
  have hY₂ (i : Fin n) : |∫ y, Y i y ∂discardKernel P φ e| ≤ 2*|∫ x, φ e x*f x ∂P| := by
    by_cases h : u i ≤ φ e (x i)
    · simp only [Y,h,ite_true,integral_zero,abs_zero]
      positivity
    · simpa only [Y,h,ite_false] using m₂
  have h₁ := coordinate_tail_le hY (v := K^2/2) (by
    refine (Finset.sum_le_sum fun i _ => hY₁ i).trans ?_
    rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    linarith) hK
  have h₂ : ENNReal.ofReal (K^2/2/K^2) = 2⁻¹ := by
    rw [show K^2/2/K^2 = (2:ℝ)⁻¹ by field_simp,ENNReal.ofReal_inv_of_pos two_pos,ENNReal.ofReal_ofNat]
  obtain ⟨y,hy₁,hy₂⟩ := exists_outside (not_le.mp hu) (h₁.trans_eq h₂)
  have h₃ := hs _ (not_not.mp hy₁)
  have h₄ : |∑ i, Y i (y i)-∑ i, ∫ y, Y i y ∂discardKernel P φ e| < K := not_le.mp hy₂
  have h₅ : ∑ i, f (replaceSample φ ((e,x,u),y) i) = (∑ i, if u i ≤ φ e (x i) then f (x i) else 0)+∑ i, Y i (y i) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases h : u i ≤ φ e (x i) <;> simp [replaceSample,replace,Y,h]
  have h₆ : |∑ i, ∫ y, Y i y ∂discardKernel P φ e| ≤ 2*K := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun i _ => hY₂ i).trans ?_)
    rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    linarith
  rw [h₅] at h₃
  rw [abs_le] at *
  rw [abs_lt] at h₄
  constructor <;> linarith [h₃.1,h₃.2,h₄.1,h₄.2,h₆.1,h₆.2]

/-- The mean of the thinned sum over the uniform variables is the weighted sum. -/
theorem weighted_sum_le (hφ : Measurable (Function.uncurry φ))
    (hφ₁ : ∀ e x, φ e x ∈ Icc (0:ℝ) (1/2)) {G : Set (Fin n → X)} {e : E} {x : Fin n → X}
    (hx : (e,x) ∉ riskySamples P φ G) {f : X → ℝ} (hf : MemLp f 2 P) (h₀ : ∫ x, f x ∂P = 0) (hK : 0 < K)
    (hv : n*∫ x, f x^2 ∂P ≤ K^2/4) (hm : n*|∫ x, φ e x*f x ∂P| ≤ K) (hs : ∀ x ∈ G, |∑ i, f (x i)| ≤ K) (h₂ : ∑ i, f (x i)^2 ≤ 32*K^2) :
    |∑ i, φ e (x i)*f (x i)| ≤ 8*K := by
  classical
  let Y : Fin n → ℝ → ℝ := fun i u => if u ≤ φ e (x i) then f (x i) else 0
  have hY₀ (i : Fin n) : Measurable (Y i) := Measurable.ite (measurableSet_le measurable_id measurable_const) measurable_const measurable_const
  have hY₁ (i : Fin n) (u : ℝ) : |Y i u| ≤ |f (x i)| := by
    by_cases h : u ≤ φ e (x i) <;> simp [Y,h]
  have hY (i : Fin n) : MemLp (Y i) 2 uniform := MemLp.of_bound (hY₀ i).aestronglyMeasurable _ (ae_of_all _ (hY₁ i))
  have hY₂ (i : Fin n) : ∫ u, Y i u ∂uniform = φ e (x i)*f (x i) := by
    have h : Y i = {u | u ≤ φ e (x i)}.indicator fun _ => f (x i) := funext fun u => by
      by_cases h : u ≤ φ e (x i) <;> simp [Y,h]
    have h₃ := hφ₁ e (x i)
    rw [h,integral_indicator_const _ (measurableSet_le measurable_id measurable_const : MeasurableSet {u : ℝ | u ≤ φ e (x i)}),measureReal_def,
      measure_uniform_eq ⟨h₃.1,h₃.2.trans (by norm_num)⟩,ENNReal.toReal_ofReal h₃.1,smul_eq_mul]
  have hY₃ (i : Fin n) : variance (Y i) uniform ≤ f (x i)^2/4 := by
    have h : ∀ u, Y i u ∈ Icc (min 0 (f (x i))) (max 0 (f (x i))) := fun u => by
      by_cases h : u ≤ φ e (x i) <;> simp [Y,h]
    refine (variance_le_sq_of_bounded (ae_of_all _ h) (hY₀ i).aemeasurable).trans_eq ?_
    rcases le_total 0 (f (x i)) with h|h <;> simp [h] <;> ring
  have h₃ := coordinate_tail_le hY (v := 8*K^2) (by
    refine (Finset.sum_le_sum fun i _ => hY₃ i).trans ?_
    rw [← Finset.sum_div]
    linarith) (show 0 < 4*K by positivity)
  have h₄ : ENNReal.ofReal (8*K^2/(4*K)^2) = 2⁻¹ := by
    rw [show 8*K^2/(4*K)^2 = (2:ℝ)⁻¹ by field_simp; norm_num,ENNReal.ofReal_inv_of_pos two_pos,ENNReal.ofReal_ofNat]
  obtain ⟨u,hu₁,hu₂⟩ := exists_outside (not_le.mp hx) (h₃.trans_eq h₄)
  have h₅ : |∑ i, Y i (u i)-∑ i, ∫ u, Y i u ∂uniform| < 4*K := not_le.mp hu₂
  have h₆ : |∑ i, Y i (u i)| ≤ 4*K := thinned_sum_le hφ hφ₁ hu₁ hf h₀ hK hv hm hs
  simp only [hY₂] at h₅
  rw [abs_le] at *
  rw [abs_lt] at h₅
  constructor <;> linarith [h₅.1,h₅.2,h₆.1,h₆.2]

/-- The functions whose sums are to be bounded. The class depends only on the law, the set `G`, and the constant `K`. -/
structure SmallSums (P : Measure X) (G : Set (Fin n → X)) (K : ℝ) (f : X → ℝ) : Prop where
  square : MemLp f 2 P
  center : ∫ x, f x ∂P = 0
  second : n*∫ x, f x^2 ∂P ≤ K^2/4
  sums : ∀ x ∈ G, |∑ i, f (x i)| ≤ K

/-- The sums of squares and the sums with a bounded multiplier are uniformly small outside a jointly measurable set. The sections of this set have probability at most 53 times that of the complement of `G`. The bound for the weighted sums requires that the mean of the weighted function is small. -/
theorem exists_multiplier_sums {ψ : E → X → ℝ} (hψ : Measurable (Function.uncurry ψ)) {B : ℝ}
    (hB : 0 < B) (hψ₁ : ∀ e x, |ψ e x| ≤ B) (hK : 0 < K)
    {G : Set (Fin n → X)} (hG : MeasurableSet G) : ∃ N : Set (E × (Fin n → X)), MeasurableSet N ∧
      (∀ e, (Measure.pi fun _ => P) {x | (e,x) ∈ N} ≤ 53*(Measure.pi fun _ => P) Gᶜ) ∧
      ∀ e x, (e,x) ∉ N → ∀ f, SmallSums P G K f → (∑ i, f (x i)^2 ≤ 32*K^2) ∧
        (n*|∫ x, ψ e x*f x ∂P| ≤ 4*B*K → |∑ i, ψ e (x i)*f (x i)| ≤ 33*B*K) := by
  let φ : E → X → ℝ := fun e x => (1+ψ e x/B)/4
  have hφ : Measurable (Function.uncurry φ) := ((hψ.div_const B).const_add 1).div_const 4
  have hφ₁ (e : E) (x : X) : φ e x ∈ Icc (0:ℝ) (1/2) := by
    have h : |ψ e x/B| ≤ 1 := by
      rw [abs_div,abs_of_pos hB]
      exact (div_le_one hB).mpr (hψ₁ e x)
    obtain ⟨h₁,h₂⟩ := abs_le.mp h
    constructor <;> simp only [φ] <;> linarith
  obtain ⟨S,hS,hS₁,hS₂⟩ :=
      SignCube.exists_square_sums (F := P) (T := {f : X → ℝ // SmallSums P G K f})
        (g := fun f => f.1)
    (fun f => f.2.square) (fun f => f.2.center) hK (fun f => f.2.second) hG fun x hx f => f.2.sums x hx
  refine ⟨riskySamples P φ G ∪ Prod.snd ⁻¹' (S ∪ Gᶜ),(measurableSet_riskySamples hφ hφ₁ hG).union (measurable_snd (hS.union hG.compl)),fun e => ?_,
    fun e x hx f hf => ?_⟩
  · refine (measure_union_le _ _).trans
      ((add_le_add (riskySamples_le hφ hφ₁ hG e)
        ((measure_union_le _ _).trans (add_le_add hS₁ le_rfl))).trans_eq ?_)
    ring
  · simp only [mem_union,mem_preimage,not_or,mem_compl_iff,not_not] at hx
    obtain ⟨hx₁,hx₂,hx₃⟩ := hx
    have h₂ := hS₂ x hx₂ ⟨f,hf⟩
    refine ⟨h₂,fun hm => ?_⟩
    have hi : Integrable f P := hf.square.integrable one_le_two
    have hi₂ : Integrable (fun x => ψ e x*f x) P := hi.bdd_mul (hψ.comp measurable_prodMk_left).aestronglyMeasurable (ae_of_all _ (hψ₁ e))
    have h₃ : ∫ x, φ e x*f x ∂P = (∫ x, ψ e x*f x ∂P)/(4*B) := by
      have h : (fun x => φ e x*f x) = fun x => f x/4+ψ e x*f x/(4*B) := funext fun x => by
        simp only [φ]
        field_simp
      rw [h,integral_add (hi.div_const _) (hi₂.div_const _),integral_div,integral_div,hf.center,zero_div,zero_add]
    have h₄ := weighted_sum_le hφ hφ₁ hx₁ hf.square hf.center hK hf.second (by
      rw [h₃,abs_div,abs_of_pos (by positivity : 0 < 4*B),← mul_div_assoc,div_le_iff₀ (by positivity)]
      linarith) hf.sums h₂
    have h₅ : ∑ i, ψ e (x i)*f (x i) = 4*B*(∑ i, φ e (x i)*f (x i))-B*∑ i, f (x i) := by
      rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [φ]
      field_simp
      ring
    rw [h₅]
    refine (abs_sub _ _).trans ?_
    rw [abs_mul (4*B),abs_mul B,abs_of_pos hB,abs_of_pos (by positivity : 0 < 4*B)]
    have h₆ := mul_le_mul_of_nonneg_left h₄ (by positivity : 0 ≤ 4*B)
    have h₇ := mul_le_mul_of_nonneg_left (hf.sums x hx₃) hB.le
    linarith

end NonparametricBayes.Thinning
