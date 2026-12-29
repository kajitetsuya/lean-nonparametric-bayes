/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.DirichletLimit.BootstrapLaplace
public import NonparametricBayes.Dirichlet.DirichletMoments

/-! # The variance of a mean under the Bayesian bootstrap
Under the Bayesian bootstrap, the integral of a function has the sample mean as its mean, and its variance is the sample variance divided by `n+1`. The bound is used here in the proof of Theorem 1 of Yiu, Fong, Holmes, and Rousseau, JRSS-B 87 (2025), pp. 1032–1033, for functions that change with a posterior draw.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal
namespace NonparametricBayes.OneStep

open LaplaceTransform BridgeLimit
variable {X : Type*} [MeasurableSpace X] {n : ℕ} {x : Fin n → X} {f : X → ℝ}

/-- The product moments of uniform Dirichlet weights. -/
theorem integrable_dirichletLaw_and_integral_dirichletLaw_eq (i j : Fin n) :
    Integrable (fun p : Fin n → ℝ => p i*p j) (dirichletLaw (ones n)) ∧
    ∫ p, p i*p j ∂dirichletLaw (ones n) = (1+if i = j then 1 else 0)/(n*(n+1)) := by
  have hn : 0 < n := i.pos
  have hp := dirichletLaw_onFace (a := ones n) ⟨⟨0,hn⟩,zero_lt_one⟩
  have hb : ∀ᵐ p ∂dirichletLaw (ones n), ∀ k, p k ∈ Icc (0:ℝ) 1 := by
    filter_upwards [hp] with p hp k
    exact ⟨(hp.2 k).1,hp.1 ▸ Finset.single_le_sum (f := p) (fun k _ => (hp.2 k).1) (Finset.mem_univ k)⟩
  have hm : Measurable fun p : Fin n → ℝ => p i*p j := by fun_prop
  have hi : Integrable (fun p : Fin n → ℝ => p i*p j) (dirichletLaw (ones n)) := by
    refine Integrable.of_bound hm.aestronglyMeasurable 1 ?_
    filter_upwards [hb] with p hp
    rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (hp i).1,abs_of_nonneg (hp j).1]
    exact (mul_le_mul (hp i).2 (hp j).2 (hp j).1 zero_le_one).trans_eq (one_mul 1)
  refine ⟨hi,?_⟩
  have h := lintegral_dirichletLaw_eq_update (ones n) i j
  have he : ∫⁻ p, ENNReal.ofReal (p i)*ENNReal.ofReal (p j) ∂dirichletLaw (ones n) = ENNReal.ofReal (∫ p, p i*p j ∂dirichletLaw (ones n)) := by
    rw [ofReal_integral_eq_lintegral_ofReal hi (by filter_upwards [hb] with p hp using mul_nonneg (hp i).1 (hp j).1)]
    refine lintegral_congr_ae ?_
    filter_upwards [hb] with p hp using (ENNReal.ofReal_mul (hp i).1).symm
  rw [he] at h
  have h₁ := congrArg ENNReal.toReal h
  have h₂ : 0 ≤ ∫ p, p i*p j ∂dirichletLaw (ones n) := integral_nonneg_of_ae (by filter_upwards [hb] with p hp using mul_nonneg (hp i).1 (hp j).1)
  have h₃ : ∑ k, ones n k = (n:ℝ≥0) := by simp [ones]
  rw [h₃,ENNReal.toReal_mul,ENNReal.toReal_mul,ENNReal.toReal_ofReal h₂,ENNReal.toReal_mul,
    ENNReal.toReal_add (by finiteness) (by finiteness)] at h₁
  have hn₀ : (0:ℝ) < n := by positivity
  rw [eq_div_iff (by positivity)]
  by_cases hij : i = j
  · subst hij
    simp [ones] at h₁ ⊢
    norm_num at h₁
    linarith
  · simp [ones,hij] at h₁ ⊢
    linarith

/-- The exact variance of the integral of a function under the Bayesian bootstrap. -/
theorem bootstrap_variance (x : Fin n → X) (i : Fin n) (hf : Measurable f) :
    Integrable (fun p => (atMeasure f p-empirical f x)^2) (bayesianBootstrap x i) ∧
      ∫ p, (atMeasure f p-empirical f x)^2 ∂bayesianBootstrap x i = varianceRow x f/(n+1) := by
  have hn : 0 < n := i.pos
  have hn₀ : (0:ℝ) < n := by positivity
  let u : Fin n → ℝ := fun j => f (x j)-empirical f x
  have hu : ∑ j, u j = 0 := by
    simp only [u,Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,empirical_sum,sub_self]
  have hu₂ : ∑ j, u j^2 = n*varianceRow x f := by
    have h := quad_eq hn x f √n
    simp only [quad,ones,NNReal.coe_one,one_mul,direction] at h
    rw [sq_sqrt hn₀.le] at h
    rw [← h]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [mul_div_cancel_left₀ _ (sqrt_pos.mpr hn₀).ne']
  have hm : Measurable fun p => (atMeasure f p-empirical f x)^2 := ((measurable_atMeasure hf).sub_const _).pow_const 2
  have hc : (fun p => (atMeasure f p-empirical f x)^2) ∘ atomicDraw x (ones n) (x i) =ᵐ[dirichletLaw (ones n)]
      fun p => ∑ j, ∑ k, u j*u k*(p j*p k) := by
    filter_upwards [dirichletLaw_onFace (a := ones n) ⟨i,zero_lt_one⟩] with p hp
    have h₁ : atMeasure f (atomicDraw x (ones n) (x i) p)-empirical f x = ∑ j, u j*p j := by
      rw [atMeasure_eq_mix hp x i hf,mix]
      simp only [u,sub_mul,Finset.sum_sub_distrib,← Finset.mul_sum,hp.1,mul_one,Function.comp_apply]
    simp only [Function.comp_apply]
    rw [h₁,sq,Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by ring
  have hi : Integrable (fun p : Fin n → ℝ => ∑ j, ∑ k, u j*u k*(p j*p k)) (dirichletLaw (ones n)) :=
    integrable_finsetSum _ fun j _ => integrable_finsetSum _ fun k _ =>
      (integrable_dirichletLaw_and_integral_dirichletLaw_eq j k).1.const_mul _
  have hd := measurable_atomicDraw x (ones n) (x i)
  constructor
  · rw [bayesianBootstrap_eq]
    exact (integrable_map_measure hm.aestronglyMeasurable hd.aemeasurable).mpr (hi.congr hc.symm)
  · have he := integral_map (μ := dirichletLaw (ones n)) hd.aemeasurable hm.aestronglyMeasurable
    rw [bayesianBootstrap_eq]
    refine he.trans ((integral_congr_ae hc).trans ?_)
    rw [integral_finsetSum _ fun j _ => integrable_finsetSum _ fun k _ =>
        (integrable_dirichletLaw_and_integral_dirichletLaw_eq j k).1.const_mul _]
    simp only
        [integral_finsetSum _ fun k _ =>
          (integrable_dirichletLaw_and_integral_dirichletLaw_eq _ k).1.const_mul
            _,integral_const_mul,(integrable_dirichletLaw_and_integral_dirichletLaw_eq _ _).2]
    have h₂ : ∀ j k : Fin n, u j*u k*((1+if j = k then 1 else 0)/(n*(n+1))) = (u j*u k+if j = k then u j*u k else 0)/(n*(n+1)) := by
      intro j k
      split_ifs <;> ring
    simp only [h₂,← Finset.sum_div,Finset.sum_add_distrib,Finset.sum_ite_eq,Finset.mem_univ,ite_true,← Finset.mul_sum,hu,mul_zero,
      zero_add,← sq,hu₂]
    field_simp

/-- Chebyshev's inequality under the Bayesian bootstrap. -/
theorem measure_bayesianBootstrap_le (x : Fin n → X) (i : Fin n) (hf : Measurable f) {ε : ℝ}
    (hε : 0 < ε) :
    bayesianBootstrap x i {p | ε ≤ |√n*(atMeasure f p-empirical f x)|} ≤ ENNReal.ofReal (empirical (fun z => f z^2) x/ε^2) := by
  have hn : 0 < n := i.pos
  obtain ⟨h₁,h₂⟩ := bootstrap_variance x i hf
  have hn₀ : (0:ℝ) < n := by positivity
  have h₃ := mul_meas_ge_le_integral_of_nonneg (ae_of_all _ fun p => sq_nonneg _) h₁ (ε^2/n)
  rw [h₂] at h₃
  have h₄ : {p | ε ≤ |√n*(atMeasure f p-empirical f x)|} ⊆ {p | ε^2/n ≤ (atMeasure f p-empirical f x)^2} := fun p hp => by
    have h₅ := pow_le_pow_left₀ hε.le (show ε ≤ |√n*(atMeasure f p-empirical f x)| from hp) 2
    rw [sq_abs,mul_pow,sq_sqrt hn₀.le] at h₅
    exact (div_le_iff₀ hn₀).mpr (by linarith)
  refine (measure_mono h₄).trans ?_
  rw [← ofReal_measureReal]
  refine ENNReal.ofReal_le_ofReal ?_
  have h₆ : varianceRow x f ≤ empirical (fun z => f z^2) x := sub_le_self _ (sq_nonneg _)
  have h₇ : 0 ≤ empirical (fun z => f z^2) x := mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  rw [le_div_iff₀ (by positivity)]
  have h₈ : ε^2*(bayesianBootstrap x i).real {p | ε^2/n ≤ (atMeasure f p-empirical f x)^2} ≤ n*(varianceRow x f/(n+1)) := by
    have := mul_le_mul_of_nonneg_left h₃ hn₀.le
    calc _ = n*(ε^2/n*(bayesianBootstrap x i).real {p | ε^2/n ≤ (atMeasure f p-empirical f x)^2}) := by field_simp
      _ ≤ _ := this
  have h₉ : n*(varianceRow x f/(n+1)) ≤ empirical (fun z => f z^2) x := by
    rw [mul_div_assoc',div_le_iff₀ (by positivity)]
    nlinarith
  linarith

end NonparametricBayes.OneStep
