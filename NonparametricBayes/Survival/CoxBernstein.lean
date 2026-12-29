/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import NonparametricBayes.Survival.CoxJoint
import NonparametricBayes.Survival.CoxModel
import NonparametricBayes.Survival.CoxTheorem

/-! # The Bernstein–von Mises theorem in the Cox model
GV (2017), Theorem 13.36, p. 427. The prior for the cumulative hazard function has independent increments with the intensity s⁻¹q(x,s)α(dx)ds, and the prior for the regression coefficient has a density that is positive and continuous at the true value. The observations follow the proportional hazard model of `CoxModel`.
-/
open MeasureTheory ProbabilityTheory EmpiricalProcess Set Filter
open scoped ENNReal NNReal Topology BoundedContinuousFunction
noncomputable section
namespace NonparametricBayes.CoxBernstein
open EmpiricalProcess.CubeRoot HazardPaths SmoothPrior CountableJumps DominatedPosterior HazardMarks ProcessLaw PartialLikelihood PartialMaximum CoxDensity CoxRatio CoxDrift CoxLink CoxConditional CoxJoint JointLimit CoxMixture CoxData CoxTypical CoxAlmost CoxModel CensoredData
open HazardLimit (noTimes noLaws)
open HazardTheorem (hazardOf)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

section Information
variable (R : Measure (Obs E)) (β₀ : E)

/-- The efficient information operator, the integral over the failures of the covariance matrix
M₂/M₀-M₁M₁ᵀ/M₀² of the covariates at risk, where M_j(x) is the j-th moment of Z with the weight
exp⟨β₀,Z⟩1{T≥x}. In the proportional hazard model it is the integral of M₂-M₁M₁ᵀ/M₀ under the
baseline hazard measure, by `CoxModel.informationLimit_eq_integral_hazardOf`. Its quadratic form is
`CoxTypical.informationLimit`. In (13.29) of the book, e₀ must be read as M₁/M₀ and not as the
cumulated function e₀ of the theorem. -/
def information : E →L[ℝ] E := ∑ i, ∑ j, (∫ z, atFailure (riskCross R β₀ (basis E i) (basis E j)) z ∂R) • (innerSL ℝ (basis E j)).smulRight (basis E i)

omit [BorelSpace E] in
theorem information_inner_eq (u v : E) : inner ℝ u (information R β₀ v) = ∑ i, ∑ j,
    inner ℝ u (basis E i)*inner ℝ v (basis E j)*∫ z,
      atFailure (riskCross R β₀ (basis E i) (basis E j)) z ∂R := by
  simp only [information,sum_apply,smul_apply,ContinuousLinearMap.smulRight_apply,innerSL_apply_apply,inner_sum,inner_smul_right]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [real_inner_comm v]
  ring

omit [BorelSpace E] in
theorem information_symmetric : (information R β₀ : E →ₗ[ℝ] E).IsSymmetric := by
  intro u v
  change inner ℝ (information R β₀ u) v = inner ℝ u (information R β₀ v)
  rw [real_inner_comm,information_inner_eq,information_inner_eq,Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  have h₁ : riskCross R β₀ (basis E j) (basis E i) = riskCross R β₀ (basis E i) (basis E j) := by
    funext x
    simp only [riskCross,mul_comm]
  rw [h₁]
  ring

variable {R β₀} [IsProbabilityMeasure R] {a b K : ℝ}

theorem inner_eq_informationLimit (h : Model R β₀ a b K) (v : E) : inner ℝ v (information R β₀ v) =
    informationLimit R β₀ v := by
  obtain ⟨c,M,hc,hM,h₁,h₂⟩ := exists_limit_bounds h
  have hi (u w : E) : Integrable (atFailure (riskCross R β₀ u w)) R := by
    have m₀ : Measurable (riskLimit R β₀ fun _ => 1) := measurable_riskLimit measurable_const
    have m₁ : Measurable (riskCross R β₀ u w) := ((measurable_riskLimit (measurable_product u w)).div m₀).sub (((measurable_riskLimit (measurable_inner u)).div m₀).mul ((measurable_riskLimit (measurable_inner w)).div m₀))
    have b₁ (u : E) (x : ℝ) (hx : x ≤ b) :=
        quotient_le hc (h₁ x hx) (abs_riskLimit_le_exp h (fun z hz => inner_le u hz) x) 1
    have b₂ (x : ℝ) (hx : x ≤ b) :=
        quotient_le hc (h₁ x hx) (abs_riskLimit_le_exp h (product_le u w) x) 1
    simp only [pow_one] at b₁ b₂
    refine Integrable.of_bound (measurable_atFailure m₁).aestronglyMeasurable
        (Real.exp (‖β₀‖*K)*(‖u‖*K*(‖w‖*K))/c+Real.exp
          (‖β₀‖*K)*(‖u‖*K)/c*(Real.exp (‖β₀‖*K)*(‖w‖*K)/c)) (ae_abs_atFailure_le h fun x hx => ?_)
    refine (abs_sub _ _).trans (add_le_add (b₂ x hx) ?_)
    rw [abs_mul]
    exact mul_le_mul (b₁ u x hx) (b₁ w x hx) (abs_nonneg _) ((abs_nonneg _).trans (b₁ u x hx))
  have e₁ (z : Obs E) : atFailure (riskVariance R β₀ v) z = ∑ i, ∑ j, inner ℝ v (basis E i)*inner ℝ v (basis E j)*atFailure (riskCross R β₀ (basis E i) (basis E j)) z := by
    by_cases hz : z ∈ {z : Obs E | z.1.2 = true}
    · simp only [atFailure,indicator_of_mem hz]
      exact riskVariance_eq_sum h v _
    · simp only [atFailure,indicator_of_notMem hz,mul_zero,Finset.sum_const_zero]
  rw [information_inner_eq,informationLimit]
  simp only [e₁]
  rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => (hi _ _).const_mul _]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ fun j _ => (hi _ _).const_mul _]
  exact Finset.sum_congr rfl fun j _ => (integral_const_mul _ _).symm

theorem exists_information_eq (h : Model R β₀ a b K) : ∃ V : E → E, ∀ y, information R β₀ (V y) =
    y := by
  have hinj : Function.Injective (information R β₀ : E →ₗ[ℝ] E) := (injective_iff_map_eq_zero _).mpr fun v hv => by
    by_contra hne
    have h₁ := information_pos h hne
    rw [← inner_eq_informationLimit h] at h₁
    have h₂ : information R β₀ v = 0 := hv
    rw [h₂,inner_zero_right] at h₁
    exact lt_irrefl _ h₁
  exact ⟨_,Function.rightInverse_surjInv (LinearMap.injective_iff_surjective.mp hinj)⟩

end Information

section Posterior
variable {α : Measure ℝ} [SigmaFinite α] [NullSingletonClass α] {q : ℝ → ℝ → ℝ} {q₀ : ℝ → ℝ} {a b l A B C γ κ : ℝ}

/-- The joint law of the covariates and the censoring times of n observations. -/
def designLaw (M : Measure (E × EReal)) (n : ℕ) : Measure ((Fin n → E) × (Fin n → EReal)) := (Measure.pi fun _ : Fin n => M).map fun p => (fun i => (p i).1,fun i => (p i).2)

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] in
theorem measurable_split (n : ℕ) : Measurable fun p : Fin n → E × EReal => ((fun i => (p i).1,fun i => (p i).2) : (Fin n → E) × (Fin n → EReal)) :=
  (Measurable.of_eval fun i => measurable_fst.comp (measurable_pi_apply i)).prodMk (Measurable.of_eval fun i => measurable_snd.comp (measurable_pi_apply i))

instance (M : Measure (E × EReal)) [IsProbabilityMeasure M] (n : ℕ) : IsProbabilityMeasure (designLaw M n) := (Measure.isProbabilityMeasure_map_iff (measurable_split n).aemeasurable).mpr inferInstance

/-- The prior law of the regression coefficient and of the points of the cumulative hazard function. -/
abbrev priorLaw (Pi : Measure E) (α : Measure ℝ) [SigmaFinite α] (q : ℝ → ℝ → ℝ) : Measure (E × Measure (ℝ × ℝ)) := CountableJumps.prior Pi noTimes noLaws (α ⊗ₘ sizeKernel q)

/-- The posterior law of Theorem 13.32 for data without ties among the failures. -/
theorem exists_posterior (hI : Intensity α q q₀ a b l A B C γ κ) (hf : ∀ t, cumulative (α ⊗ₘ sizeKernel q) t ≠ ⊤) (Pi : Measure E) [IsProbabilityMeasure Pi] (M : Measure (E × EReal)) [IsProbabilityMeasure M] (hM : ∀ᵐ w ∂M, w.2 ≠ ⊥ ∧ w.2 ≠ ⊤) (n : ℕ) :
    ∃ (Q : Kernel ((Fin n → E) × (Fin n → ℝ × Bool)) (E × Measure (ℝ × ℝ))) (_ : IsMarkovKernel Q), IsPosterior (priorLaw Pi α q) (CoxPosterior.data measurable_logJump measurable_rate (designLaw M n)) Q ∧
      ∀ Z d, (∀ i, (d i).1 ∈ Icc a b) → (∀ i j, (d i).2 = true → (d j).2 = true → (d i).1 = (d j).1 → i = j) → Q (Z,d) = coefficientLaw α q b Pi d Z ⊗ₘ conditionalKernel hI.measurable hf d Z := by
  have := FiniteDimensional.proper_real E
  have hq := hI.measurable
  have := sigmaFinite_sizeKernel hq
  have := sigmaFinite_intensity α hq
  have hG : ∀ᵐ w ∂designLaw M n, ∀ i, w.2 i ≠ ⊥ ∧ (w.2 i = ⊤ → ∀ᵐ p ∂priorLaw Pi α q, CoxPosterior.times measurable_logJump measurable_rate i (w.1,p) {⊤} = 0) := by
    refine ae_all_iff.mpr fun i => ?_
    have h₁ : ∀ᵐ w ∂designLaw M n, w.2 i ∈ ({⊥,⊤} : Set EReal)ᶜ := by
      have hs : MeasurableSet {w : (Fin n → E) × (Fin n → EReal) | w.2 i ∈ ({⊥,⊤} : Set EReal)ᶜ} := ((measurable_pi_apply i).comp measurable_snd) (((measurableSet_singleton _).insert _).compl)
      refine (ae_map_iff (measurable_split n).aemeasurable hs).mpr ?_
      refine ((measurePreserving_eval (fun _ : Fin n => M) i).quasiMeasurePreserving.ae hM).mono fun p hp => ?_
      rintro (h | h)
      · exact hp.1 h
      · exact hp.2 h
    exact h₁.mono fun w hw => ⟨fun h => hw (Or.inl h),fun h => absurd (Or.inr h) hw⟩
  obtain ⟨Q,hQ,hpost,hform⟩ :=
      CoxTheorem.cox_posterior (measurable_rate (E := E) (n := n)) (τ := noTimes) noLaws
        (ρ := sizeKernel q) (α := α) (fun e => e.elim) (fun t => Set.toFinite _)
          (fun t => by rw [chance_eq α hq]; exact hf t) (fun e => e.elim)
            (ae_sizeKernel_unit_mem_Icc hq) Pi 0 0 (designLaw M n) hG
  refine ⟨Q,hQ,hpost,fun Z d ht hd => Measure.ext_of_lintegral _ fun f hm => ?_⟩
  rw [hform Z d f hm,Measure.lintegral_compProd hm]
  have h₁ : CoxFormulas.proportional Pi (CoxTheorem.likelihood rate noTimes noLaws (sizeKernel q) (α ⊗ₘ sizeKernel q) Z d) 0 = coefficientLaw α q b Pi d Z :=
    CoxFormulas.proportional_congr (ae_of_all _ fun β => likelihood_eq noTimes noLaws hI ht hd β) 0
  rw [h₁]
  refine lintegral_congr fun β => ?_
  have h₂ := CoxFormulas.process_congr (SurvivalConjugacy.newTimes noTimes d) (D := CoxFormulas.jumpLaws rate noTimes noLaws (sizeKernel q) 0 d (β,Z)) (D' := jumpLaw q d Z β) rfl (updated_eq (α := α) (d := d) (Z := Z) hq β)
  rw [h₂]
  rfl

end Posterior

variable {α : Measure ℝ} [SigmaFinite α] [NullSingletonClass α] {q : ℝ → ℝ → ℝ} {q₀ : ℝ → ℝ} {a b l A B C γ κ K : ℝ}

/-- The variance function U₀(t) of the limit: the integral of 1/E[exp⟨β₀,Z⟩1{T≥x}] over x ≤ t under the hazard measure of the baseline law. -/
def varianceFunction (M : Measure (E × EReal)) [IsProbabilityMeasure M] (F : Measure ℝ) [IsProbabilityMeasure F] [NullSingletonClass F] (β₀ : E) (t : ℝ) : ℝ := ∫ x in Iic t, (riskTotal M F β₀ x)⁻¹ ∂hazardOf F

/-- The function e₀(t) of the limit: the integral of E[Z exp⟨β₀,Z⟩1{T≥x}]/E[exp⟨β₀,Z⟩1{T≥x}] over x ≤ t under the hazard measure of the baseline law. -/
def driftFunction (M : Measure (E × EReal)) [IsProbabilityMeasure M] (F : Measure ℝ) [IsProbabilityMeasure F] [NullSingletonClass F] (β₀ : E) (t : ℝ) : E := ∫ x in Iic t, (riskTotal M F β₀ x)⁻¹ • riskVector (observationLaw M F β₀) β₀ x ∂hazardOf F

/-- GV (2017), Theorem 13.36, p. 427. The kernels Q_n are the versions of the posterior laws of the regression coefficient and the cumulative hazard function that are given by the explicit formula of Theorem 13.32, for data in [a,b] without ties among the failures. The version matters if the restriction of the baseline law to [a,b] is not absolutely continuous with respect to α, since two versions of the posterior laws can then differ on a set of data sequences with positive probability. The baseline law has no atoms, so its cumulative hazard function is not a value of the prior, which gives discrete cumulative hazard functions. For almost every data sequence from the proportional hazard model, the maximizer of the partial likelihood is unique for all large n, and the posterior law of the pair of √n(β-β̂_n) and √n(H-Ĥ_n) converges weakly to the law of the pair of V and W∘U₀-⟨V,e₀⟩. Here β̂_n is the maximizer, Ĥ_n is Breslow's estimator, V has the centered normal law with the inverse of the efficient information as its covariance, and W is a Brownian motion independent of V. The convergence is in the space of bounded functions on the union of [a,b] and a finite set, with the uniform norm, and the finite set gives any finite number of linear functions of the coefficient. The joint Gaussian law is characterized by its covariance function in `CoxMixture.IsJointLimit`. -/
theorem bernstein_von_mises (hI : Intensity α q q₀ a b l A B C γ κ) (hf : ∀ t, cumulative (α ⊗ₘ sizeKernel q) t ≠ ⊤) (hab : a ≤ b) (hγ : 1/2 < γ)
    {Pi : Measure E} [IsProbabilityMeasure Pi] {β₀ : E} {p : E → ℝ≥0} {ε₀ : ℝ} (hε : 0 < ε₀) (hp : Pi.restrict (Metric.ball β₀ ε₀) = (volume.restrict (Metric.ball β₀ ε₀)).withDensity fun β => (p β : ℝ≥0∞)) (hpm : Measurable p) (hpc : ContinuousAt p β₀) (hp₀ : 0 < p β₀)
    {M : Measure (E × EReal)} [IsProbabilityMeasure M] {F : Measure ℝ} [IsProbabilityMeasure F] [NullSingletonClass F] (h : Design M F a b K) :
    ∃ (Q : ∀ n, Kernel ((Fin n → E) × (Fin n → ℝ × Bool)) (E × Measure (ℝ × ℝ))) (_ : ∀ n, IsMarkovKernel (Q n)), (∀ n, IsPosterior (priorLaw Pi α q) (CoxPosterior.data measurable_logJump measurable_rate (designLaw M n)) (Q n)) ∧
      (∀ n, ∀ Z d, (∀ i, (d i).1 ∈ Icc a b) → (∀ i j, (d i).2 = true → (d j).2 = true → (d i).1 = (d j).1 → i = j) → Q n (Z,d) = coefficientLaw α q b Pi d Z ⊗ₘ conditionalKernel hI.measurable hf d Z) ∧
      ∃ V : E → E, (∀ y, information (observationLaw M F β₀) β₀ (V y) = y) ∧
        (∀ k (w : Fin k → E), ∃ ν : Measure (LInf (Icc a b ⊕ Fin k)), IsJointLimit (varianceFunction M F β₀) (driftFunction M F β₀) V w ν) ∧
        ∀ᵐ ω ∂Measure.infinitePi fun _ : ℕ => observationLaw M F β₀,
          (∀ᶠ n : ℕ in atTop, ∀ β, IsMaximum (fun i : Fin n => (ω i).1) (fun i : Fin n => (ω i).2) β ↔ β = estimator (fun i : Fin n => (ω i).1) fun i : Fin n => (ω i).2) ∧
          ∀ k (w : Fin k → E) (ν : Measure (LInf (Icc a b ⊕ Fin k))), IsJointLimit (varianceFunction M F β₀) (driftFunction M F β₀) V w ν →
            WeakConv (fun n => Q n (fun i => (ω i).2,fun i => (ω i).1)) (joint w (fun n => centered a b (fun i : Fin n => (ω i).1) (fun i : Fin n => (ω i).2) (estimator (fun i : Fin n => (ω i).1) fun i : Fin n => (ω i).2)) (fun n => estimator (fun i : Fin n => (ω i).1) fun i : Fin n => (ω i).2) fun n => √(n : ℝ)) atTop ν := by
  have hM : ∀ᵐ w ∂M, w.2 ≠ ⊥ ∧ w.2 ≠ ⊤ := by
    filter_upwards [not_bot h.lower,h.upper] with w h₁ h₂
    exact ⟨h₁,fun h' => absurd (h'.symm.trans_le h₂) (not_le.mpr (EReal.coe_lt_top b))⟩
  choose Q hQ hpost hform using exists_posterior hI hf Pi M hM
  have hmod := model (β₀ := β₀) h
  obtain ⟨V,hV⟩ := exists_information_eq hmod
  have hU : varianceLimit (observationLaw M F β₀) β₀ = varianceFunction M F β₀ :=
      funext (varianceLimit_eq h)
  have he : driftLimit (observationLaw M F β₀) β₀ = driftFunction M F β₀ := funext (driftLimit_eq h)
  have hlim : ∀ᵐ ω ∂Measure.infinitePi fun _ : ℕ => observationLaw M F β₀,
      (∀ᶠ n : ℕ in atTop, ∀ β, IsMaximum (fun i : Fin n => (ω i).1) (fun i : Fin n => (ω i).2) β ↔ β = estimator (fun i : Fin n => (ω i).1) fun i : Fin n => (ω i).2) ∧
      ∀ k (w : Fin k → E), ∃ ν : Measure (LInf (Icc a b ⊕ Fin k)), IsJointLimit (varianceFunction M F β₀) (driftFunction M F β₀) V w ν ∧
        WeakConv (fun n => Q n (fun i => (ω i).2,fun i => (ω i).1)) (joint w (fun n => centered a b (fun i : Fin n => (ω i).1) (fun i : Fin n => (ω i).2) (estimator (fun i : Fin n => (ω i).1) fun i : Fin n => (ω i).2)) (fun n => estimator (fun i : Fin n => (ω i).1) fun i : Fin n => (ω i).2) fun n => √(n : ℝ)) atTop ν := by
    filter_upwards [typical hmod] with ω hω
    obtain ⟨h₁,h₂,h₃⟩ := hω
    rw [hU,he] at h₂
    refine ⟨h₃,fun k w => ?_⟩
    obtain ⟨ν,hν,hw⟩ :=
        joint_limit h₁ hI hf h₂ hab hγ hε hp hpm hpc hp₀
          (information_symmetric (observationLaw M F β₀) β₀) (inner_eq_informationLimit hmod) hV w
    refine ⟨ν,hν,fun g => (hw g).congr fun n => ?_⟩
    exact congrArg (fun μ : Measure (E × Measure (ℝ × ℝ)) => outerExp μ _) (hform n (fun i => (ω i).2) (fun i => (ω i).1) (h₁.times n) (h₁.distinct n)).symm
  refine ⟨Q,hQ,hpost,hform,V,hV,fun k w => ?_,hlim.mono fun ω hω => ⟨hω.1,fun k w ν hν => ?_⟩⟩
  · obtain ⟨ω,hω⟩ := hlim.exists
    obtain ⟨ν,hν,-⟩ := hω.2 k w
    exact ⟨ν,hν⟩
  · obtain ⟨ν',hν',hw⟩ := hω.2 k w
    rwa [hν.unique hν']

omit [NullSingletonClass α] in
/-- Beta processes satisfy the conditions on the prior intensity, with the exponent γ = 1. The
function c is measurable, positive, and between two positive constants on the interval, and the
measure α is finite up to every time and has no mass before the time a. If α has no atoms, the prior
law of the cumulative hazard function is that of the beta process, by
`HazardTheorem.priorLaw_eq_betaProcess`. -/
theorem beta_intensity {c : ℝ → ℝ} (hc : Measurable c) (hc₀ : ∀ x, 0 < c x) (hab : a ≤ b) (hl : 0 < l) (hcl : ∀ x ∈ Icc a b, l ≤ c x) (hcA : ∀ x ∈ Icc a b, c x ≤ A) (hα : α (Iio a) = 0) (hα' : ∀ t, α (Iic t) ≠ ⊤) :
    Intensity α (HazardTheorem.betaFunction c) c a b l A 1 (A*(1+A)) 1 1 ∧ ∀ t, cumulative (α ⊗ₘ sizeKernel (HazardTheorem.betaFunction c)) t ≠ ⊤ := by
  have h := HazardTheorem.smoothConditions_betaFunction hc hc₀ hab hl hcl hcA hα hα'
  have hA : 0 ≤ A := hl.le.trans ((hcl a ⟨le_rfl,hab⟩).trans (hcA a ⟨le_rfl,hab⟩))
  have h₁ (x : ℝ) : ∫⁻ s in Ioo (0 : ℝ) 1, ENNReal.ofReal (HazardTheorem.betaFunction c x s) = 1 := by
    have h₂ (s : ℝ) : ENNReal.ofReal (HazardTheorem.betaFunction c x s) = ENNReal.ofReal (c x)*ENNReal.ofReal (s^((1 : ℝ)-1)*(1-s)^(c x-1)) := by
      rw [← ENNReal.ofReal_mul (hc₀ x).le,sub_self,Real.rpow_zero,one_mul,HazardTheorem.betaFunction]
    simp only [h₂]
    rw [lintegral_const_mul (ENNReal.ofReal (c x)) (HazardMoments.measurable_beta 1 (c x)).ennreal_ofReal,HazardMoments.lintegral_beta one_pos (hc₀ x),HazardMoments.beta_one (hc₀ x),← ENNReal.ofReal_mul (hc₀ x).le,mul_one_div_cancel (hc₀ x).ne',ENNReal.ofReal_one]
  have h₃ (x : ℝ) : 0 ≤ᵐ[volume.restrict (Ioo (0 : ℝ) 1)] HazardTheorem.betaFunction c x := (ae_restrict_iff' measurableSet_Ioo).mpr (ae_of_all _ fun s hs => h.nonneg x s hs)
  have h₄ (x : ℝ) : AEStronglyMeasurable (HazardTheorem.betaFunction c x) (volume.restrict (Ioo (0 : ℝ) 1)) := (h.measurable.comp measurable_prodMk_left).aestronglyMeasurable
  refine ⟨⟨h.measurable,h.nonneg,hα,hα' b,hl,hcl,hcA,hA,h.constant_nonneg,one_pos,le_rfl,zero_le_one,h.near,fun x _ => ⟨h₄ x,?_⟩,zero_le_one,fun x _ => ?_⟩,h.finite⟩
  · rw [hasFiniteIntegral_iff_ofReal (h₃ x),h₁ x]
    exact ENNReal.one_lt_top
  · rw [integral_eq_lintegral_of_nonneg_ae (h₃ x) (h₄ x),h₁ x,ENNReal.toReal_one]

end NonparametricBayes.CoxBernstein
end
