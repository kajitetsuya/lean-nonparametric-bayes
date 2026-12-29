/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.GaussianProcess.FittedValues

/-! # Process priors observed through a finite design
GV (2017), Theorem 11.23, p. 323. A latent process need only
admit measurable maps to its empirical signal spaces. No
injectivity, nested designs, or common Gaussian path space is
needed. Fixed constants require an extra scale-resolution bound.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal Topology
namespace NonparametricBayes

attribute [local instance] isMarkovKernel_fittedExperiment

theorem gaussianProcess_regression_contraction {Θ E : ℕ → Type*}
    [∀ n, MeasurableSpace (Θ n)] [∀ n, NormedAddCommGroup (E n)] [∀ n, NormedSpace ℝ (E n)]
    [∀ n, MeasurableSpace (E n)] [∀ n, BorelSpace (E n)]
    [∀ n, CompleteSpace (E n)] [∀ n, SecondCountableTopology (E n)]
    {prior : ∀ n, Measure (Θ n)} [∀ n, IsProbabilityMeasure (prior n)]
    {T : ∀ n, Θ n → E n} (hT : ∀ n, Measurable (T n))
    [∀ n, IsGaussian ((prior n).map (T n))]
    {ν : ℕ → Measure ℝ} [∀ n, IsProbabilityMeasure (ν n)]
    {K : ∀ n, Kernel (Θ n × ℝ) (Fin n → ℝ)} [∀ n, IsMarkovKernel (K n)]
    {R : ∀ n, Kernel (Fin n → ℝ) (Θ n × ℝ)} [∀ n, IsMarkovKernel (R n)]
    {q : ∀ n, E n → Fin n → ℝ} {w : ∀ n, E n}
    {s r : ℕ → ℝ} {a b L c : ℝ}
    (hR : ∀ n, IsPosterior ((prior n).prod (ν n)) (K n) (R n))
    (hc : ∀ n, (∫ y, y ∂(prior n).map (T n)) = 0)
    (hw : ∀ n, w n ∈ ((prior n).map (T n)).support)
    (ha : 0 < a) (hab : a < b) (hs : ∀ n, s n ∈ Icc a b)
    (hν : ∀ n, ν n (Icc a b)ᶜ = 0)
    (hc' : 0 < c) (hlb : ∀ n, ENNReal.ofReal c • volume.restrict (Icc a b) ≤ ν n)
    (hqm : ∀ n, Measurable (q n))
    (hq : ∀ᶠ n in atTop, ∀ x y, designSum (q n x) (q n y) = n*(dist x y)^2)
    (hk : ∀ n, ∀ᵐ z ∂(prior n).prod (ν n), K n z = fixedRegressionLaw (q n (T n z.1)) z.2)
    (hr : ∀ᶠ n in atTop, 0 < r n) (hz : Tendsto r atTop (𝓝 0))
    (hφ : ∀ᶠ n in atTop, gaussianConcentration ((prior n).map (T n)) (w n) (r n) ≤ n*(r n)^2)
    (hL : 0 ≤ L) (hl : ∀ᶠ n in atTop, -log (r n) ≤ L*(n*(r n)^2)) :
    ∃ (M C : ℝ), 0 < M ∧ 0 < C ∧
      Rejects atTop (fun n => fixedRegressionLaw (q n (w n)) (s n)) R
        (fun n => {z | M*r n < dist (w n) (T n z.1) + |s n-z.2|}) ∧
      ∀ δ : ℕ → ℝ, (∀ᶠ n in atTop, 0 < δ n) →
        (∀ᶠ n in atTop, C*(n*(r n)^2) ≤
          gaussianConcentration ((prior n).map (T n)) (w n) (δ n)) →
        ∀ m : ℝ, m < 1 →
          Rejects atTop (fun n => fixedRegressionLaw (q n (w n)) (s n)) R
            (fun n => {z | dist (w n) (T n z.1) ≤ m*δ n}) := by
  let f (n) : Θ n × ℝ → E n × ℝ := Prod.map (T n) id
  have hf (n) : Measurable (f n) := (hT n).prodMap measurable_id
  have hQ (n) : IsMarkovKernel ((R n).map (f n)) := Kernel.IsMarkovKernel.map _ (hf n)
  have he (n) : IsPosterior (((prior n).map (T n)).prod (ν n))
      (fittedExperiment (hqm n)) ((R n).map (f n)) := by
    apply (hR n).map_signal (hT n) (L := fittedExperiment (hqm n))
    filter_upwards [hk n] with z h
    rw [h,fittedExperiment_eq_fixedRegressionLaw]
  obtain ⟨D,hD⟩ := regression_costs_exist ha b L 1
  have hpos := hD.positive
  have h₁ : ∀ᶠ n in atTop, 0 < r n ∧ r n ≤ 1 :=
    hr.and (hz.eventually (ge_mem_nhds zero_lt_one))
  obtain ⟨hu,hd⟩ := rejects_gaussian_regression he hc hw ha hs hν hq
    (fun n x _ => fittedExperiment_eq_fixedRegressionLaw (hqm n) x) h₁ hφ hL hl (half_pos hc')
      zero_le_one
    (eventually_regression_scale_input_le hs hab hc' hlb hr hz) hD
  have hb := ha.trans hab
  refine ⟨64*b*√D,4*D,by positivity,by positivity,?_,?_⟩
  · exact hu.preimage hf (fun _ => measurableSet_lt measurable_const (by fun_prop))
  intro δ hδ hψ m hm
  exact (hd δ hδ hψ m hm).preimage hf (fun _ => measurableSet_le (by fun_prop) measurable_const)

end NonparametricBayes
