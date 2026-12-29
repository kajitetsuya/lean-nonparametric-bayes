/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import NonparametricBayes.Dirichlet.BootstrapIntegral
import NonparametricBayes.DirichletLimit.BootstrapLimit
import EmpiricalProcess.Statistics.BayesianBootstrap
import EmpiricalProcess.Statistics.ExchangeableBootstrapAS
import EmpiricalProcess.Statistics.ExchangeableBootstrapWeightLaws
import EmpiricalProcess.Statistics.RankCLT

/-! # The Bayesian bootstrap process
GV (2017), §4.7, p. 95 and Theorem 12.2, pp. 364–365.
EmpiricalProcess.Statistics.BayesianBootstrap, normalization in
inv_sqrt_mul_bayesBootProc_apply. The bound on the envelope need only be
pointwise. A single exceptional set works for every coordinate of the class.
-/
open EmpiricalProcess MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal
namespace NonparametricBayes.DirichletDonsker

variable {X : Type*} [MeasurableSpace X] [MeasurableSingletonClass X]
    {F : Set (X → ℝ)} {G : X → ℝ} {n : ℕ}

/-- The process built from normalized exponential weights evaluates the
same probability measure used by the posterior mixture theorem. -/
theorem ae_bootstrap_coordinates_eq (hG : ∀ f ∈ F, ∀ z, |f z| ≤ G z)
    (x : Fin n → X) (i : Fin n) :
    ∀ᵐ y ∂Measure.pi (fun _ : Fin n => expMeasure 1), ∀ f : F,
      (Real.sqrt n)⁻¹ * bayesBootProc hG x y f =
        (∫ t, (f : X → ℝ) t ∂(atomicDraw x (fun _ => 1) (x i) (proportions y) : Measure X)) -
          (n : ℝ)⁻¹ * ∑ j, (f : X → ℝ) (x j) := by
  filter_upwards [bootstrap_integral_ae (E := ℝ) x i] with y hy
  intro f
  rw [inv_sqrt_mul_bayesBootProc_apply hG (Nat.zero_lt_of_lt i.isLt) x y hy.1.ne' f, hy.2]
  simp only [smul_eq_mul]

/-- A measurable statistic with the empirical-process coordinates pushes
the count-base Dirichlet process to the actual EmpiricalProcess conditional
law, even for an uncountable class. -/
theorem bootstrap_map (hG : ∀ f ∈ F, ∀ z, |f z| ≤ G z)
    (x : Fin n → X) (i : Fin n) {T : ProbabilityMeasure X → LInf F} (hT : Measurable T)
    (ht : ∀ p (f : F), (Real.sqrt n)⁻¹ * T p f =
      (∫ t, (f : X → ℝ) t ∂(p : Measure X)) - (n : ℝ)⁻¹ * ∑ j, (f : X → ℝ) (x j)) :
    (bayesianBootstrap x i).map T = bayesCondLaw hG (expMeasure 1) x := by
  rw [bayesianBootstrap, Measure.map_map hT ((measurable_atomicDraw _ _ _).comp measurable_proportions),
    bayesCondLaw]
  apply Measure.map_congr
  filter_upwards [ae_bootstrap_coordinates_eq hG x i] with y hy
  have hn : 0 < n := Nat.zero_lt_of_lt i.isLt
  ext f
  apply mul_left_cancel₀ (by positivity : (Real.sqrt n)⁻¹ ≠ 0)
  exact (ht _ f).trans (hy f).symm

omit [MeasurableSingletonClass X] in
/-- A bounded Lipschitz bound for any measurable image with a uniform
interpolation modulus. -/
theorem dBL_map_betaProcessMixture_le_add {E : Type*} [PseudoMetricSpace E] [MeasurableSpace E]
    [OpensMeasurableSpace E] {D Q : Measure (ProbabilityMeasure X)}
    [IsProbabilityMeasure D] [IsProbabilityMeasure Q] {a b : ℝ≥0} (ha : 0 < a) (hb : 0 < b)
    {T : ProbabilityMeasure X → E} (hT : Measurable T) {C : ℝ} (hc : 0 ≤ C)
    (ht : ∀ p q, ∀ v ∈ Icc (0 : ℝ) 1, dist (T (convexDraw ((p,q),v))) (T q) ≤ C * v) :
    dBL ((betaProcessMixture D Q a b).map T) (Q.map T) ≤
      C * ((a : ℝ) / (a + (b : ℝ))) := by
  apply Real.iSup_le _ (by positivity)
  rintro ⟨f,hf⟩
  have hm := hf.2.continuous.measurable
  change |(∫ t, f t ∂(betaProcessMixture D Q a b).map T) - ∫ t, f t ∂Q.map T| ≤ _
  rw [integral_map hT.aemeasurable hm.aestronglyMeasurable,
    integral_map hT.aemeasurable hm.aestronglyMeasurable]
  refine abs_integral_betaProcessMixture_le_add D Q ha hb (hm.comp hT) (fun p => hf.1 (T p)) ?_
  intro p q v hv
  rw [← Real.dist_eq]
  exact (hf.2.dist_le_mul _ _).trans (by simpa using ht p q v hv)

/-- Finite-sample posterior-to-bootstrap comparison on uniformly bounded
measurable function classes. The caller supplies measurability of the entire
statistic into the sup-norm space. -/
theorem dBL_map_le_sqrt {α : Measure X} [IsFiniteMeasure α]
    {D Q : Measure (ProbabilityMeasure X)} [IsProbabilityMeasure D] [IsProbabilityMeasure Q]
    (h : IsDirichletProcess α D) (x : Fin n → X) (i : Fin n)
    (hq : IsDirichletProcess (α + ∑ j, Measure.dirac (x j)) Q)
    {B : ℝ} (hb : 0 ≤ B) (hB : ∀ f ∈ F, ∀ z, |f z| ≤ B)
    (hf : ∀ f ∈ F, Measurable f)
    {T : ProbabilityMeasure X → LInf F} (hT : Measurable T)
    (ht : ∀ p (f : F), (Real.sqrt n)⁻¹ * T p f =
      (∫ t, (f : X → ℝ) t ∂(p : Measure X)) - (n : ℝ)⁻¹ * ∑ j, (f : X → ℝ) (x j)) :
    dBL (Q.map T) (bayesCondLaw (G := fun _ => B) hB (expMeasure 1) x) ≤
      (Real.sqrt n * (2*B)) * (α.real univ / (α.real univ + n)) := by
  have hn : 0 < n := Nat.zero_lt_of_lt i.isLt
  have hp : 0 < Real.sqrt n := by positivity
  have he (p : ProbabilityMeasure X) (f : F) :
      T p f = Real.sqrt n * ((∫ t, (f : X → ℝ) t ∂(p : Measure X)) -
        (n : ℝ)⁻¹ * ∑ j, (f : X → ℝ) (x j)) := by
    rw [← ht p f, mul_inv_cancel_left₀ hp.ne']
  have hc (p q : ProbabilityMeasure X) (v : ℝ) (hv : v ∈ Icc (0 : ℝ) 1) :
      dist (T (convexDraw ((p,q),v))) (T q) ≤ (Real.sqrt n * (2*B)) * v := by
    rw [dist_eq_norm]
    refine lp.norm_le_of_forall_le (mul_nonneg (by positivity) hv.1) (fun f => ?_)
    change ‖T (convexDraw ((p,q),v)) f - T q f‖ ≤ _
    rw [he, he, ← mul_sub, sub_sub_sub_cancel_right, Real.norm_eq_abs, abs_mul,
      abs_of_pos hp, mul_assoc]
    exact mul_le_mul_of_nonneg_left
      (abs_integral_convexDraw_le_two_mul p q (hf _ f.2) (hB _ f.2) hv) hp.le
  have hu := dBL_map_betaProcessMixture_le_add (D := D) (Q := bayesianBootstrap x i)
    (ENNReal.toNNReal_pos h.1 (measure_ne_top _ _)) (show 0 < (n : ℝ≥0) by positivity)
    hT (by positivity) hc
  rw [h.weightedUpdate_eq_bootstrap_mixture x i hq, Fintype.card_fin,
    ← bootstrap_map (G := fun _ => B) hB x i hT ht]
  simp only [NNReal.coe_natCast] at hu
  exact hu

open Filter Topology

/-- Transfer convergence in outer probability of the conditional bootstrap
law to the empirical-centered posterior process. The data arrays and their
law are arbitrary. A realization of the process as a measurable sup-norm
statistic is an explicit assumption. -/
theorem tendsto_measure_setOf_lt_dBL_of_bootstrap {α : Measure X} [IsFiniteMeasure α]
    {D : Measure (ProbabilityMeasure X)} [IsProbabilityMeasure D]
    (h : IsDirichletProcess α D)
    (R : ∀ n, Kernel (Fin n → X) (ProbabilityMeasure X)) [∀ n, IsMarkovKernel (R n)]
    (hR : ∀ n (x : Fin n → X), IsDirichletProcess (α + ∑ j, Measure.dirac (x j)) (R n x))
    {B : ℝ} (hb : 0 ≤ B) (hB : ∀ f ∈ F, ∀ z, |f z| ≤ B) (hf : ∀ f ∈ F, Measurable f)
    (T : ∀ n, (Fin n → X) → ProbabilityMeasure X → LInf F)
    (hT : ∀ n x, Measurable (T n x))
    (ht : ∀ n : ℕ, 0 < n → ∀ x p (f : F), (Real.sqrt n)⁻¹ * T n x p f =
      (∫ t, (f : X → ℝ) t ∂(p : Measure X)) - (n : ℝ)⁻¹ * ∑ j, (f : X → ℝ) (x j))
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} (Z : ∀ n, Ω → Fin n → X)
    {ν : Measure (LInf F)} [IsProbabilityMeasure ν]
    (hlim : ∀ ε > 0, Tendsto (fun n => μ {ω | ε <
      dBL (bayesCondLaw (G := fun _ => B) hB (expMeasure 1) (Z n ω)) ν}) atTop (𝓝 0)) :
    ∀ ε > 0, Tendsto (fun n => μ {ω | ε <
      dBL ((R n (Z n ω)).map (T n (Z n ω))) ν}) atTop (𝓝 0) := by
  have : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  refine tendsto_outer_of_add_bound
    (tendsto_beta_perturbation_const (a := α.real univ) measureReal_nonneg hb) ?_ hlim
  filter_upwards [eventually_gt_atTop 0] with n hn
  intro ω
  let x := Z n ω
  have hp : IsProbabilityMeasure ((R n x).map (T n x)) :=
    ⟨by rw [Measure.map_apply (hT n x) MeasurableSet.univ, preimage_univ, measure_univ]⟩
  have he := dBL_map_le_sqrt h x ⟨0,hn⟩ (hR n x) hb hB hf (hT n x) (ht n hn x)
  exact (dBL_triangle ((R n x).map (T n x))
      (bayesCondLaw (G := fun _ => B) hB (expMeasure 1) x) ν).trans (add_le_add_left he _)

/-- A bounded-class, empirical-centered Dirichlet process posterior
central limit theorem in outer probability. The assumptions on the class
and the Gaussian law are those of the standard exponential bootstrap
limit in EmpiricalProcess. This uses a specified all-data posterior. -/
theorem tendsto_measure_setOf_lt_dBL {α : Measure X} [IsFiniteMeasure α]
    {D : Measure (ProbabilityMeasure X)} [IsProbabilityMeasure D]
    (h : IsDirichletProcess α D)
    (R : ∀ n, Kernel (Fin n → X) (ProbabilityMeasure X)) [∀ n, IsMarkovKernel (R n)]
    (hR : ∀ n (x : Fin n → X), IsDirichletProcess (α + ∑ j, Measure.dirac (x j)) (R n x))
    {B : ℝ} (hb : 0 ≤ B) (hB : ∀ f ∈ F, ∀ z, |f z| ≤ B) (hf : ∀ f ∈ F, Measurable f)
    (T : ∀ n, (Fin n → X) → ProbabilityMeasure X → LInf F)
    (hT : ∀ n x, Measurable (T n x))
    (ht : ∀ n : ℕ, 0 < n → ∀ x p (f : F), (Real.sqrt n)⁻¹ * T n x p f =
      (∫ t, (f : X → ℝ) t ∂(p : Measure X)) - (n : ℝ)⁻¹ * ∑ j, (f : X → ℝ) (x j))
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {Z : ℕ → Ω → X} (hm : ∀ i, Measurable (Z i)) (hi : iIndepFun Z μ)
    (hid : ∀ i, IdentDistrib (Z i) (Z 0) μ μ)
    {P : Measure X} [IsProbabilityMeasure P] (hp : μ.map (Z 0) = P)
    (hpm : IsPointwiseMeasurable F)
    (hnet : ∀ ε : ℝ, 0 < ε → ∃ S : Finset (X → ℝ), (S : Set (X → ℝ)) ⊆ F ∧
      ∀ f ∈ F, ∃ g ∈ S, eLpNorm (f - g) 2 P < ENNReal.ofReal ε)
    (hrad : ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∃ k₀ : ℕ, ∀ k ≥ k₀,
      ∫⁻ y, radSupMean (pairDiff F P δ) y ∂(Measure.pi fun _ : Fin k => P) ≤ ENNReal.ofReal ε)
    (hGC : ∀ c : ℝ, 0 < c → Tendsto (fun n : ℕ => μ {ω | c < (Real.sqrt n)⁻¹ *
      ‖empProcLInf P (integrable_const B) hB (fun i : Fin n => Z i ω)‖}) atTop (𝓝 0))
    {ν : Measure (LInf F)} [IsProbabilityMeasure ν]
    (hmarg : ∀ k (φ : Fin k → F), ν.map (coordVec φ) = multivariateGaussian 0
      (empiricalCovMatrix μ Z fun j => (φ j : X → ℝ)))
    (hcont : ∀ᵐ z ∂ν, ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ s t : F,
      eLpNorm ((s : X → ℝ) - (t : X → ℝ)) 2 P < ENNReal.ofReal δ → |z s - z t| ≤ ε) :
    ∀ ε > 0, Tendsto (fun n : ℕ => μ {ω | ε <
      dBL ((R n (fun i => Z i ω)).map (T n (fun i => Z i ω))) ν}) atTop (𝓝 0) := by
  refine tendsto_measure_setOf_lt_dBL_of_bootstrap h R hR hb hB hf T hT ht (fun _ ω i => Z i ω) ?_
  exact tendsto_measure_dBL_bayesCondLaw_expMeasure hm hi hid hp hpm
    (memLp_const B) hB hnet hrad hGC hmarg hcont

/-- Almost-sure conditional bounded-Lipschitz convergence for the
empirical centering, using the exponential exchangeable-weight theorem. -/
theorem ae_tendsto_dBL_posterior {α : Measure X} [IsFiniteMeasure α]
    {D : Measure (ProbabilityMeasure X)} [IsProbabilityMeasure D]
    (h : IsDirichletProcess α D)
    (R : ∀ n, Kernel (Fin n → X) (ProbabilityMeasure X)) [∀ n, IsMarkovKernel (R n)]
    (hR : ∀ n (x : Fin n → X), IsDirichletProcess (α + ∑ j, Measure.dirac (x j)) (R n x))
    {B : ℝ} (hb : 0 ≤ B) (hB : ∀ f ∈ F, ∀ z, |f z| ≤ B) (hf : ∀ f ∈ F, Measurable f)
    (T : ∀ n, (Fin n → X) → ProbabilityMeasure X → LInf F)
    (hT : ∀ n x, Measurable (T n x))
    (ht : ∀ n : ℕ, 0 < n → ∀ x p (f : F), (Real.sqrt n)⁻¹ * T n x p f =
      (∫ t, (f : X → ℝ) t ∂(p : Measure X)) - (n : ℝ)⁻¹ * ∑ j, (f : X → ℝ) (x j))
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {Z : ℕ → Ω → X} (hm : ∀ i, Measurable (Z i)) (hi : iIndepFun Z μ)
    (hid : ∀ i, IdentDistrib (Z i) (Z 0) μ μ)
    {P : Measure X} [IsProbabilityMeasure P] (hp : μ.map (Z 0) = P)
    (hpm : IsPointwiseMeasurable F)
    (hnet : ∀ ε : ℝ, 0 < ε → ∃ S : Finset (X → ℝ), (S : Set (X → ℝ)) ⊆ F ∧
      ∀ f ∈ F, ∃ g ∈ S, eLpNorm (f - g) 2 P < ENNReal.ofReal ε)
    (hrad : ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∃ k₀ : ℕ, ∀ k ≥ k₀,
      ∫⁻ y, radSupMean (pairDiff F P δ) y ∂(Measure.pi fun _ : Fin k => P) ≤ ENNReal.ofReal ε)
    {ν : Measure (LInf F)} [IsProbabilityMeasure ν]
    (hmarg : ∀ k (φ : Fin k → F), ν.map (coordVec φ) = multivariateGaussian 0
      (empiricalCovMatrix μ Z fun j => (φ j : X → ℝ)))
    (hcont : ∀ᵐ z ∂ν, ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ s t : F,
      eLpNorm ((s : X → ℝ) - (t : X → ℝ)) 2 P < ENNReal.ofReal δ → |z s - z t| ≤ ε) :
    ∀ᵐ ω ∂μ, Tendsto (fun n : ℕ =>
      dBL ((R n (fun i => Z i ω)).map (T n (fun i => Z i ω))) ν) atTop (𝓝 0) := by
  have : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  obtain ⟨hex,L,hL,hlay,hmax,hW⟩ := bayesWeightLaw_conditions (expMeasure 1)
    ae_nonneg_expMeasure_one (by rw [integral_id_expMeasure_one]; exact zero_lt_one)
    lorentzNorm_expMeasure_one_ne_top
  have he : ((∫ x, x ^ 2 ∂expMeasure 1) / (∫ x, x ∂expMeasure 1) ^ 2 - 1) = 1 := by
    rw [integral_id_expMeasure_one, integral_sq_expMeasure_one]
    norm_num
  rw [he] at hW
  have hconv := ae_tendsto_dBL_exchCondLaw rankCLT hm hi hid hp hpm (memLp_const B)
    hB hnet hrad (bayesWeightLaw (expMeasure 1)) hex hL hlay hmax hW
    (ν := ν) (fun k φ => by rw [one_smul]; exact hmarg k φ) hcont
  filter_upwards [hconv] with ω hω
  have hu := (tendsto_beta_perturbation_const (a := α.real univ) measureReal_nonneg hb).add hω
  rw [add_zero] at hu
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu ?_ ?_
  · apply Eventually.of_forall
    intro n
    exact dBL_nonneg _ _
  filter_upwards [eventually_gt_atTop 0] with n hn
  let x := fun i : Fin n => Z i ω
  let j : Fin n := ⟨0,hn⟩
  have hp' : IsProbabilityMeasure ((R n x).map (T n x)) :=
    ⟨by rw [Measure.map_apply (hT n x) MeasurableSet.univ, preimage_univ, measure_univ]⟩
  have hnz : ∀ᵐ y ∂(Measure.pi fun _ : Fin n => expMeasure 1), ∑ k, y k ≠ 0 :=
    (ae_sum_pos_and_onFace_one j).mono fun _ hy => hy.1.ne'
  have hq := dBL_map_le_sqrt h x j (hR n x) hb hB hf (hT n x) (ht n hn x)
  rw [exchCondLaw_bayesWeightLaw _ _ _ hnz]
  exact (dBL_triangle ((R n x).map (T n x))
      (bayesCondLaw (G := fun _ => B) hB (expMeasure 1) x) ν).trans (add_le_add_left hq _)

end NonparametricBayes.DirichletDonsker
