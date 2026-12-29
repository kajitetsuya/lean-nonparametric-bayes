/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.SpeciesSampling.RandomMeasureMoments
public import NonparametricBayes.SpeciesSampling.MomentSeries
public import NonparametricBayes.SpeciesSampling.StickHeads
public import NonparametricBayes.SpeciesSampling.DirichletVariance

/-! # Mixtures of independent random measures with Dirichlet weights
Used for GV (2017), Proposition 14.35, p. 467, and Lemma 14.39, p. 471. The moments of an integral under a mixture of independent random probability measures with an independent Dirichlet vector of weights are given by a product of power series. Two mixtures have the same law if these products are equal. Zero parameters are allowed.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter PowerSeries
open scoped ENNReal NNReal Nat
open NonparametricBayes.RandomMoments (total measurable_total total_le law_ext_moments)
open NonparametricBayes.MomentSeries
open NonparametricBayes.SpeciesSampling (rising rising_nonneg orElse orElse_coe measurable_orElse)
namespace NonparametricBayes.RandomMixture

variable {S : Type*} [MeasurableSpace S]

/-- A weighted sum of probability measures, for nonnegative weights with sum one. For other weights, the value can be one of the components. -/
def mixture {I : Type*} [Fintype I] [Nonempty I] (p : (I → ℝ) × (I → ProbabilityMeasure S)) : ProbabilityMeasure S :=
  orElse (∑ i, ENNReal.ofReal (p.1 i) • (p.2 i : Measure S),p.2 (Classical.arbitrary I))

variable {I : Type*} [Fintype I] [Nonempty I]

theorem measurable_mixture : Measurable (mixture (S := S) (I := I)) := by
  have h : Measurable fun p : (I → ℝ) × (I → ProbabilityMeasure S) => ∑ i, ENNReal.ofReal (p.1 i) • (p.2 i : Measure S) := by
    refine Measure.measurable_of_measurable_coe _ fun A hA => ?_
    simp only [sum_apply,smul_apply,smul_eq_mul]
    refine Finset.measurable_fun_sum _ fun i _ => ?_
    exact ((measurable_pi_apply i).comp measurable_fst).ennreal_ofReal.mul ((Measure.measurable_coe hA).comp (measurable_subtypeVal.comp ((measurable_pi_apply i).comp measurable_snd)))
  exact measurable_orElse.comp (h.prodMk ((measurable_pi_apply _).comp measurable_snd))

theorem mixture_coe {w : I → ℝ} (hw : ∀ i, 0 ≤ w i) (hs : ∑ i, w i = 1) (P : I → ProbabilityMeasure S) : (mixture (w,P) : Measure S) = ∑ i, ENNReal.ofReal (w i) • (P i : Measure S) := by
  refine orElse_coe ?_ _
  simp only [sum_apply,smul_apply,smul_eq_mul,measure_univ,mul_one]
  rw [← ENNReal.ofReal_sum_of_nonneg fun i _ => hw i,hs,ENNReal.ofReal_one]

theorem total_eq_sum {w : I → ℝ} (hw : ∀ i, 0 ≤ w i) (hs : ∑ i, w i = 1)
    (P : I → ProbabilityMeasure S) (h : S → ℝ≥0∞) : total h (mixture (w,P)) = ∑ i,
      ENNReal.ofReal (w i)*total h (P i) := by
  unfold total
  rw [mixture_coe hw hs,lintegral_finsetSum_measure]
  exact Finset.sum_congr rfl fun i _ => lintegral_smul_measure _ _

/-- The mean of a power of an integral. -/
def powerMean (ρ : Measure (ProbabilityMeasure S)) (h : S → ℝ≥0∞) (n : ℕ) : ℝ≥0∞ := ∫⁻ P, total h P^n ∂ρ

theorem powerMean_ne_top (ρ : Measure (ProbabilityMeasure S)) [IsProbabilityMeasure ρ] {h : S → ℝ≥0∞} {B : ℝ≥0} (hB : ∀ x, h x ≤ B) (n : ℕ) : powerMean ρ h n ≠ ∞ := by
  refine ne_top_of_le_ne_top (ENNReal.pow_ne_top (n := n) (ENNReal.coe_ne_top (r := B))) ?_
  refine (lintegral_mono fun P => pow_le_pow_left (total_le hB P) n).trans_eq ?_
  rw [lintegral_const,measure_univ,mul_one]

/-- The series of the moments of an integral, scaled by an independent gamma variable. -/
def cellSeries (a : ℝ) (ρ : Measure (ProbabilityMeasure S)) (h : S → ℝ≥0∞) : PowerSeries ℝ := PowerSeries.mk fun n => rising a n*(powerMean ρ h n).toReal/(n ! : ℝ)

/-- The law of the mixture of independent random measures with Dirichlet weights. -/
def mixtureLaw (a : I → ℝ≥0) (ρ : I → Measure (ProbabilityMeasure S)) : Measure (ProbabilityMeasure S) := ((dirichletLaw a).prod (Measure.pi ρ)).map mixture

theorem rising_nonneg {x : ℝ} (hx : 0 ≤ x) (n : ℕ) : 0 ≤ rising x n :=
    Finset.prod_nonneg fun i _ => by positivity

variable (a : I → ℝ≥0) (ρ : I → Measure (ProbabilityMeasure S)) [∀ i, IsProbabilityMeasure (ρ i)] {h : S → ℝ≥0∞}

instance : IsProbabilityMeasure (mixtureLaw a ρ) := (Measure.isProbabilityMeasure_map_iff measurable_mixture.aemeasurable).mpr inferInstance

omit [Nonempty I] [∀ i, IsProbabilityMeasure (ρ i)] in
theorem measurable_weightedTotal (hh : Measurable h) (n : ℕ) : Measurable fun p : (I → ℝ) × (I → ProbabilityMeasure S) => (∑ i, ENNReal.ofReal (p.1 i)*total h (p.2 i))^n := by
  refine Measurable.pow_const (Finset.measurable_fun_sum _ fun i _ => ?_) n
  exact ((measurable_pi_apply i).comp measurable_fst).ennreal_ofReal.mul ((measurable_total hh).comp ((measurable_pi_apply i).comp measurable_snd))

omit [Nonempty I] in
/-- The moments of a sum of independent random measures with independent gamma weights. -/
theorem gamma_moments_eq (hh : Measurable h) {B : ℝ≥0} (hB : ∀ x, h x ≤ B) (n : ℕ) :
    ∫⁻ p, (∑ i, ENNReal.ofReal (p.1 i)*total h (p.2 i))^n ∂(Measure.pi fun i => gammaCell (a i)).prod (Measure.pi ρ) = ENNReal.ofReal ((n ! : ℝ)*coeff n (∏ i, cellSeries (a i) (ρ i) h)) := by
  have hL := measurable_total hh
  let κ (i : I) : Measure (ℝ × ProbabilityMeasure S) := (gammaCell (a i)).prod (ρ i)
  let Y (z : ℝ × ProbabilityMeasure S) : ℝ≥0∞ := ENNReal.ofReal z.1*total h z.2
  have hY : Measurable Y := measurable_fst.ennreal_ofReal.mul (hL.comp measurable_snd)
  let X (i : I) (z : I → ℝ × ProbabilityMeasure S) : ℝ≥0∞ := Y (z i)
  have hX (i : I) : Measurable (X i) := hY.comp (measurable_pi_apply i)
  have hi : iIndepFun X (Measure.pi κ) := iIndepFun_pi (μ := κ) (X := fun _ => Y) fun _ => hY.aemeasurable
  have h₁ (i : I) (n : ℕ) : ∫⁻ z, X i z^n ∂Measure.pi κ = ENNReal.ofReal (rising (a i) n)*powerMean (ρ i) h n := by
    refine ((measurePreserving_eval κ i).lintegral_comp (hY.pow_const n)).trans ?_
    simp only [Y,mul_pow]
    have hq : Measurable fun x : ℝ => ENNReal.ofReal x^n := measurable_id.ennreal_ofReal.pow_const n
    exact (lintegral_prod_mul hq.aemeasurable (hL.pow_const n).aemeasurable).trans
        (congrArg (· * _) (gamma_moment_eq n (a i)))
  have h₂ (i : I) : FiniteMoments (Measure.pi κ) (X i) := fun n => by
    rw [h₁]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (powerMean_ne_top _ hB n)
  obtain ⟨h₃,h₄⟩ := momentSeries_sum hX hi h₂ Finset.univ
  have h₅ (i : I) : momentSeries (Measure.pi κ) (X i) = cellSeries (a i) (ρ i) h := by
    ext n
    simp only [momentSeries,cellSeries,coeff_mk]
    rw [h₁,ENNReal.toReal_mul,ENNReal.toReal_ofReal (rising_nonneg (a i).coe_nonneg n)]
  simp only [h₅] at h₄
  have h₆ : ∫⁻ z, (∑ i, X i z)^n ∂Measure.pi κ = ENNReal.ofReal ((n ! : ℝ)*coeff n (∏ i, cellSeries (a i) (ρ i) h)) := by
    rw [← h₄]
    simp only [momentSeries,coeff_mk]
    rw [mul_div_cancel₀ _ (by positivity : (n ! : ℝ) ≠ 0),ENNReal.ofReal_toReal (h₃ n)]
  rw [← (measurePreserving_arrowProdEquivProdArrow ℝ (ProbabilityMeasure S) I (fun i => gammaCell (a i)) ρ).lintegral_comp (measurable_weightedTotal hh n)]
  exact h₆

/-- The moments of an integral under a mixture. -/
theorem powerMean_eq (ha : 0 < ∑ i, a i) (hh : Measurable h) {B : ℝ≥0} (hB : ∀ x, h x ≤ B) (n : ℕ) :
    powerMean (mixtureLaw a ρ) h n*ENNReal.ofReal (rising (∑ i, a i : ℝ≥0) n) = ENNReal.ofReal ((n ! : ℝ)*coeff n (∏ i, cellSeries (a i) (ρ i) h)) := by
  have hL := measurable_total hh
  let F (p : (I → ℝ) × (I → ProbabilityMeasure S)) : ℝ≥0∞ := (∑ i, ENNReal.ofReal (p.1 i)*total h (p.2 i))^n
  have hF : Measurable F := measurable_weightedTotal hh n
  have h₁ : ∀ᵐ w ∂dirichletLaw a, (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1 := by
    have h₂ : 0 < DirichletVariance.totalShape a := by
      unfold DirichletVariance.totalShape
      exact_mod_cast ha
    filter_upwards [DirichletVariance.ae_weights_eq_one h₂] with w hw
      using ⟨fun i => (hw.2 i).1,hw.1⟩
  have h₂ : powerMean (mixtureLaw a ρ) h n = ∫⁻ p, F p ∂(dirichletLaw a).prod (Measure.pi ρ) := by
    unfold powerMean mixtureLaw
    rw [lintegral_map (hL.pow_const n) measurable_mixture]
    refine lintegral_congr_ae ?_
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae h₁] with p hp
    rw [show p = (p.1,p.2) from rfl,total_eq_sum hp.1 hp.2]
  have h₃ : ∀ᵐ u ∂Measure.pi fun i => gammaCell (a i), ∀ P : I → ProbabilityMeasure S, F (proportions u,P)*ENNReal.ofReal (∑ i, u i)^n = F (u,P) := by
    have h₄ : ∀ᵐ u ∂Measure.pi fun i => gammaCell (a i), ∀ i, 0 ≤ u i ∧ (0 < u i ↔ 0 < a i) :=
      ae_all_iff.mpr fun i => (measurePreserving_eval (fun i => gammaCell (a i)) i).quasiMeasurePreserving.ae (gammaCell_support (a i))
    obtain ⟨i₀,-,hi₀⟩ := Finset.exists_ne_zero_of_sum_ne_zero ha.ne'
    filter_upwards [h₄] with u hu P
    have h₅ : 0 < ∑ i, u i := Finset.sum_pos' (fun i _ => (hu i).1) ⟨i₀,Finset.mem_univ _,(hu i₀).2.mpr (pos_iff_ne_zero.mpr hi₀)⟩
    simp only [F]
    rw [← mul_pow,Finset.sum_mul]
    refine congrArg (·^n) (Finset.sum_congr rfl fun i _ => ?_)
    have h₆ : 0 ≤ proportions u i := div_nonneg (hu i).1 h₅.le
    have h₇ : proportions u i*∑ i, u i = u i := div_mul_cancel₀ _ h₅.ne'
    rw [mul_right_comm,← ENNReal.ofReal_mul h₆,h₇]
  rw [h₂,← gamma_moments_eq a ρ hh hB n,lintegral_prod _ hF.aemeasurable,
      lintegral_prod _ (measurable_weightedTotal hh n).aemeasurable,← lintegral_pi_gammaCell_eq a
        hF.lintegral_prod_right' n]
  refine lintegral_congr_ae ?_
  filter_upwards [h₃] with u hu
  have hF₁ : Measurable fun P => F (proportions u,P) := hF.comp measurable_prodMk_left
  rw [← lintegral_mul_const _ hF₁]
  exact lintegral_congr fun P => hu P

/-- Two mixtures have the same law if the total parameters and the products of the series are equal. -/
theorem mixtureLaw_ext (ha : 0 < ∑ i, a i) {J : Type*} [Fintype J] [Nonempty J] (b : J → ℝ≥0) (τ : J → Measure (ProbabilityMeasure S)) [∀ j, IsProbabilityMeasure (τ j)]
    (hs : ∑ i, a i = ∑ j, b j) (hp : ∀ h : S → ℝ≥0∞, Measurable h → (∃ B : ℝ≥0, ∀ x, h x ≤ B) → ∏ i, cellSeries (a i) (ρ i) h = ∏ j, cellSeries (b j) (τ j) h) :
    mixtureLaw a ρ = mixtureLaw b τ := by
  refine law_ext_moments fun h hh hB n => ?_
  obtain ⟨B,hB₁⟩ := hB
  have h₁ := powerMean_eq a ρ ha hh hB₁ n
  rw [hp h hh ⟨B,hB₁⟩,← powerMean_eq b τ (hs ▸ ha) hh hB₁ n,← hs] at h₁
  have h₂ : (0 : ℝ) < (∑ i, a i : ℝ≥0) := by exact_mod_cast ha
  have h₅ : ENNReal.ofReal (rising (∑ i, a i : ℝ≥0) n) ≠ 0 := (ENNReal.ofReal_pos.mpr (Finset.prod_pos fun i _ => by positivity)).ne'
  exact (ENNReal.mul_left_inj h₅ ENNReal.ofReal_ne_top).mp h₁

/-- A mixture with one component is this component. -/
theorem mixtureLaw_eq {b : ℝ≥0} (hb : 0 < b) (τ : Measure (ProbabilityMeasure S))
    [IsProbabilityMeasure τ] : mixtureLaw (fun _ : Unit => b) (fun _ => τ) = τ := by
  refine law_ext_moments fun h hh hB n => ?_
  obtain ⟨B,hB₁⟩ := hB
  have h₁ := powerMean_eq (fun _ : Unit => b) (fun _ => τ) (by simpa using hb) hh hB₁ n
  have h₂ : (0 : ℝ) < b := by exact_mod_cast hb
  have h₃ : 0 < rising b n := Finset.prod_pos fun i _ => by positivity
  simp only [Finset.univ_unique,Finset.sum_singleton,Finset.prod_singleton,cellSeries,coeff_mk] at h₁
  rw [mul_div_cancel₀ _ (by positivity : (n ! : ℝ) ≠ 0),ENNReal.ofReal_mul h₃.le,ENNReal.ofReal_toReal (powerMean_ne_top τ hB₁ n),mul_comm (ENNReal.ofReal _)] at h₁
  exact (ENNReal.mul_left_inj (ENNReal.ofReal_pos.mpr h₃).ne' ENNReal.ofReal_ne_top).mp h₁

end NonparametricBayes.RandomMixture
