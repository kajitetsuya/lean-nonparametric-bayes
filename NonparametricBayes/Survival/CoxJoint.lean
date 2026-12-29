/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import NonparametricBayes.Survival.CoxConditional
import NonparametricBayes.Survival.CoxMixture
import NonparametricBayes.Survival.CoxShape

/-! # The joint limit of the posterior in the Cox model for a fixed data sequence
GV (2017), Theorem 13.36, p. 427. For a data sequence with the conditions `CoxRatio.Regular` and `CoxDrift.Sums`, the posterior law of the pair of √n(β-m_n) and √n(H-Ĥ_n) converges weakly to a Gaussian law, where m_n is the maximizer of the partial likelihood and Ĥ_n is Breslow's estimator. The convergence is in the space of bounded functions on the union of the time interval and of a finite set of directions of the regression coefficient.
-/
open MeasureTheory ProbabilityTheory EmpiricalProcess Set Filter
open scoped ENNReal NNReal Topology BoundedContinuousFunction
noncomputable section
namespace NonparametricBayes.CoxJoint
open HazardMoments hiding moment
open CoxFormulas hiding norming
open EmpiricalProcess.CubeRoot HazardPaths SmoothPrior KnownJumps ProcessLaw HazardMarks HazardSums PartialLikelihood CoxDensity CoxRatio CoxDrift CoxHazard CoxLink CoxConditional CoxShape LocalPosterior JointLimit GaussianDensity CoxMixture
open HazardLimit (noTimes noLaws Failures IsLimit)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

section Kernel
variable {α : Measure ℝ} [SigmaFinite α] [NullSingletonClass α] {q : ℝ → ℝ → ℝ} {n : ℕ}

/-- The posterior law of the hazard process depends measurably on the coefficient. -/
theorem measurable_conditional (hq : Measurable (Function.uncurry q)) (hf : ∀ t, cumulative (α ⊗ₘ sizeKernel q) t ≠ ⊤) (d : Fin n → ℝ × Bool) (Z : Fin n → E) : Measurable (conditional α q d Z) := by
  have := FiniteDimensional.proper_real E
  have := sigmaFinite_sizeKernel hq
  have := sigmaFinite_intensity α hq
  have h₁ (β : E) :=
      draw_eq_prod_dirac (rate (E := E) (n := n)) noTimes noLaws (sizeKernel q) 0
        (α ⊗ₘ sizeKernel q) measurable_rate (fun e => e.elim) (ae_sizeKernel_unit_mem_Icc hq)
          (ae_intensity_unit_mem_Icc α hq) (fun t => by rw [chance_eq α hq]; exact hf t) d (β,Z)
  have m₁ : Measurable fun β : E => ((d,(β,Z)) : SurvivalDraw.Input (E × (Fin n → E)) n) := measurable_const.prodMk (measurable_id.prodMk measurable_const)
  let κ : Kernel E (Measure (ℝ × ℝ)) := ((draw noTimes noLaws (sizeKernel q) 0 (α ⊗ₘ sizeKernel q) (measurable_scaledJump rate (measurable_rate (E := E) (n := n)))).comap _ m₁).map Prod.snd
  have h₂ : conditional α q d Z = κ := by
    funext β
    change _ = (((draw noTimes noLaws (sizeKernel q) 0 (α ⊗ₘ sizeKernel q) (measurable_scaledJump rate (measurable_rate (E := E) (n := n)))).comap _ m₁).map Prod.snd) β
    rw [Kernel.map_apply _ measurable_snd,Kernel.comap_apply,h₁ β,Measure.map_snd_prod,measure_univ,one_smul]
    exact CoxFormulas.process_congr (SurvivalConjugacy.newTimes noTimes d) rfl (updated_eq (α := α) (d := d) (Z := Z) hq β).symm
  rw [h₂]
  exact κ.measurable

/-- The posterior law of the hazard process given the coefficient, as a kernel. -/
def conditionalKernel (hq : Measurable (Function.uncurry q)) (hf : ∀ t, cumulative (α ⊗ₘ sizeKernel q) t ≠ ⊤) (d : Fin n → ℝ × Bool) (Z : Fin n → E) : Kernel E (Measure (ℝ × ℝ)) := ⟨conditional α q d Z,measurable_conditional hq hf d Z⟩

instance (hq : Measurable (Function.uncurry q)) (hf : ∀ t, cumulative (α ⊗ₘ sizeKernel q) t ≠ ⊤) (d : Fin n → ℝ × Bool) (Z : Fin n → E) : IsMarkovKernel (conditionalKernel hq hf d Z) := ⟨fun β => inferInstanceAs (IsProbabilityMeasure (conditional α q d Z β))⟩

omit [SigmaFinite α] [NullSingletonClass α] [FiniteDimensional ℝ E] in
/-- The posterior law of the coefficient: the prior law with a density proportional to `CoxDensity.density`. -/
def coefficientLaw (α : Measure ℝ) (q : ℝ → ℝ → ℝ) (b : ℝ) (Pi : Measure E) (d : Fin n → ℝ × Bool) (Z : Fin n → E) : Measure E := proportional Pi (fun β => ENNReal.ofReal (density α q b d Z β)) 0

instance (b : ℝ) (Pi : Measure E) (d : Fin n → ℝ × Bool) (Z : Fin n → E) : IsProbabilityMeasure (coefficientLaw α q b Pi d Z) := by unfold coefficientLaw; infer_instance

end Kernel

section Process
variable {n : ℕ}

open Classical in
/-- The centered process, with the value zero if the cumulative hazard is not finite. -/
def guarded (a b : ℝ) (d : Fin n → ℝ × Bool) (Z : Fin n → E) (β : E) (N : Measure (ℝ × ℝ)) : LInf (Icc a b) := if cumulative N b < ⊤ then centered a b d Z β N else 0

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem guarded_eq {a b : ℝ} {d : Fin n → ℝ × Bool} {Z : Fin n → E} {β : E} {N : Measure (ℝ × ℝ)} (h : cumulative N b < ⊤) : guarded a b d Z β N = centered a b d Z β N := ite_eq_left h

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem measurable_guarded (a b : ℝ) (d : Fin n → ℝ × Bool) (Z : Fin n → E) (β : E) (t : Icc a b) : Measurable fun N => guarded a b d Z β N t := by
  classical
  have h₁ : MeasurableSet {N : Measure (ℝ × ℝ) | cumulative N b < ⊤} := measurable_cumulative b measurableSet_Iio
  have h₂ : (fun N => guarded a b d Z β N t) = fun N => if cumulative N b < ⊤ then √(n : ℝ)*((cumulative N t).toReal-breslow d Z β t) else 0 := by
    funext N
    by_cases h : cumulative N b < ⊤
    · rw [guarded_eq h,ite_eq_left h]
      exact toLInf_apply
          (f := fun t : Icc a b => √(n : ℝ)*((cumulative N t).toReal-breslow d Z β t))
            (bddAbove_range_norm_sqrt d Z β h.ne) t
    · rw [guarded,ite_eq_right h,ite_eq_right h]
      rfl
  rw [h₂]
  exact Measurable.ite h₁ ((((measurable_cumulative (t : ℝ)).ennreal_toReal).sub_const _).const_mul _) measurable_const

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem continuousWithinAt_guarded {a b : ℝ} (d : Fin n → ℝ × Bool) (Z : Fin n → E) (β : E)
    {N : Measure (ℝ × ℝ)} (h : cumulative N b < ⊤) (t : Icc a b) :
      ContinuousWithinAt (guarded a b d Z β N) (Ici t) t := by
  have h₁ : (guarded a b d Z β N : Icc a b → ℝ) = fun t : Icc a b => √(n : ℝ)*((cumulative N t).toReal-breslow d Z β t) := by
    rw [guarded_eq h]
    exact funext fun t => toLInf_apply
        (f := fun t : Icc a b => √(n : ℝ)*((cumulative N t).toReal-breslow d Z β t))
          (bddAbove_range_norm_sqrt d Z β h.ne) t
  let g : Icc a b → Iic b := fun t => ⟨t,t.2.2⟩
  have hg : Continuous g := continuous_subtypeVal.subtype_mk _
  have h₂ : ContinuousWithinAt (fun s : Icc a b => (cumulative N s).toReal) (Ici t) t :=
    ContinuousWithinAt.comp (g := fun s : Iic b => (cumulative N s).toReal) (f := g)
      (t := Ici (g t)) (continuousWithinAt_toReal_cumulative h.ne (g t)) hg.continuousWithinAt fun s
        hs => hs
  have h₃ : ContinuousWithinAt (fun s : Icc a b => breslow d Z β s) (Ici t) t :=
    ContinuousWithinAt.comp (g := breslow d Z β) (f := fun s : Icc a b => (s : ℝ))
      (t := Ici (t : ℝ)) (continuousWithinAt_breslow d Z β t)
        continuous_subtypeVal.continuousWithinAt fun s hs => hs
  rw [h₁]
  exact (h₂.sub h₃).const_mul _

end Process

/-- Weak limits do not change if the maps change on null sets. -/
theorem weakConv_congr {Λ : ℕ → Type*} [∀ n, MeasurableSpace (Λ n)] {μ : ∀ n, Measure (Λ n)} [∀ n, IsProbabilityMeasure (μ n)] {T : Type*} {X Y : ∀ n, Λ n → LInf T} {L : Measure (LInf T)} [IsProbabilityMeasure L] (h : WeakConv μ X atTop L) (he : ∀ n, ∀ᵐ ω ∂μ n, X n ω = Y n ω) : WeakConv μ Y atTop L := by
  refine h.of_distTendstoOuterProb fun ε hε => ?_
  refine tendsto_const_nhds.congr fun n => ?_
  refine (measure_mono_null (fun ω hω => ?_) (ae_iff.mp (he n))).symm
  intro hω'
  have h₁ : ε < dist (X n ω) (Y n ω) := hω
  rw [hω',dist_self] at h₁
  exact h₁.not_ge hε.le

variable {α : Measure ℝ} [SigmaFinite α] [NullSingletonClass α] {q : ℝ → ℝ → ℝ} {q₀ : ℝ → ℝ} {a b l A B C γ κ r K : ℝ}
  {d : ∀ n, Fin n → ℝ × Bool} {Z : ∀ n, Fin n → E} {β₀ : E} {m : ℕ → E} {J : E → ℝ} {U H : ℝ → ℝ} {e : ℝ → E}

/-- The conditions of the general theorem on joint limits hold for the hazard process. -/
theorem process_paths (h : Regular d Z β₀ m J a b r K) (hI : Intensity α q q₀ a b l A B C γ κ) (hf : ∀ t, cumulative (α ⊗ₘ sizeKernel q) t ≠ ⊤) (hS : Sums d Z β₀ a b U H e) (hab : a ≤ b) (hγ : 1/2 < γ) {L : Measure (LInf (Icc a b))} (hL : IsLimit U a b L) :
    Paths (fun n => conditionalKernel hI.measurable hf (d n) (Z n)) (fun n => guarded a b (d n) (Z n) (m n)) m (fun n => √(n : ℝ)) fun v => L.map fun z => z-drift a b e v := by
  have := hL.probability
  have c₁ (v : E) : Continuous fun z : LInf (Icc a b) => z-drift a b e v := continuous_id.sub continuous_const
  have (v : E) : IsProbabilityMeasure (L.map fun z => z-drift a b e v) := (Measure.isProbabilityMeasure_map_iff (c₁ v).measurable.aemeasurable).mpr inferInstance
  refine ⟨fun n t => measurable_guarded a b (d n) (Z n) (m n) t,
      fun n => ⟨{N | cumulative N b < ⊤},measurable_cumulative b measurableSet_Iio,
        fun β => ae_iff.mp (ae_cumulative_lt_top hI (d n) (Z n) β),fun N hN t =>
          continuousWithinAt_guarded (d n) (Z n) (m n) hN t⟩,fun v => ?_,fun v => ?_⟩
  · refine weakConv_congr (weakConv_conditional h hI hS hab hγ hL v) fun n => ?_
    exact (ae_cumulative_lt_top hI (d n) (Z n) (coefficient m v n)).mono fun N hN =>
        (guarded_eq hN).symm
  · have h₁ : UniformContinuous fun t : Icc a b => (inner ℝ v (e t) : ℝ) := CompactSpace.uniformContinuous_of_continuous (continuous_const.inner hS.continuous_drift.domRestrict)
    have hs : MeasurableSet {z : LInf (Icc a b) | Continuous z} := by
      refine IsClosed.measurableSet (isClosed_of_closure_subset fun z hz => ?_)
      obtain ⟨u,hu,hu'⟩ := mem_closure_iff_seq_limit.mp hz
      have h₂ : TendstoUniformly (fun n => (u n : Icc a b → ℝ)) z atTop := by
        refine Metric.tendstoUniformly_iff.mpr fun ε hε => ?_
        filter_upwards [Metric.tendsto_nhds.mp hu' ε hε] with n hn t
        rw [Real.dist_eq,abs_sub_comm]
        refine (abs_apply_sub_le (u n) z t).trans_lt ?_
        rwa [← dist_eq_norm]
      exact h₂.continuous (Eventually.of_forall hu).frequently
    have h₃ : ∀ᵐ (z : LInf (Icc a b)) ∂(L.map fun z => z-drift a b e v), Continuous z := by
      refine (ae_map_iff (p := fun z : LInf (Icc a b) => Continuous z) (c₁ v).measurable.aemeasurable hs).mpr (hL.paths.mono fun z hz => ?_)
      have h₄ : Continuous z := Metric.continuous_iff.mpr fun t ε hε => by
        obtain ⟨δ,hδ,h₅⟩ := hz (ε/2) (half_pos hε)
        exact ⟨δ,hδ,fun s hs => (h₅ s t hs).trans_lt (half_lt_self hε)⟩
      have h₅ : ((z-drift a b e v : LInf (Icc a b)) : Icc a b → ℝ) = fun t => z t-inner ℝ v (e t) := funext fun t => congrArg (fun y => z t-y) (drift_apply hS.continuous_drift v t)
      change Continuous ((z-drift a b e v : LInf (Icc a b)) : Icc a b → ℝ)
      rw [h₅]
      exact h₄.sub h₁.continuous
    filter_upwards [h₃] with z hz ε hε
    obtain ⟨δ,hδ,h₄⟩ := Metric.uniformContinuous_iff.mp (CompactSpace.uniformContinuous_of_continuous hz) ε hε
    exact ⟨δ,hδ,fun s t hst => (h₄ hst).le⟩

omit [SigmaFinite α] [NullSingletonClass α] [FiniteDimensional ℝ E] in
/-- The posterior averages of the coefficient. -/
theorem integral_coefficientLaw_eq (hn : ∀ x, ∀ s ∈ Ioo (0 : ℝ) 1, 0 ≤ q x s)
    (hq : Measurable (Function.uncurry q)) [SFinite α] (Pi : Measure E) (n : ℕ)
      (h₀ : ∫ β, likelihoodRatio α q b d Z m n β ∂Pi ≠ 0) (φ : E → ℝ) :
    ∫ β, φ β ∂coefficientLaw α q b Pi (d n) (Z n) = (∫ β, φ β*likelihoodRatio α q b d Z m n β ∂Pi)/∫ β, likelihoodRatio α q b d Z m n β ∂Pi := by
  let D : E → ℝ := density α q b (d n) (Z n)
  have hD : Measurable D := measurable_density α hq b (d n) (Z n)
  have hD₀ (β : E) : 0 ≤ D β := density_nonneg hn β
  have e₁ (φ : E → ℝ) : ∫ β, φ β*likelihoodRatio α q b d Z m n β ∂Pi = (∫ β, φ β*D β ∂Pi)/D (m n) := by
    rw [← integral_div]
    exact integral_congr_ae (ae_of_all _ fun β => (mul_div_assoc _ _ _).symm)
  have e₂ : ∫ β, likelihoodRatio α q b d Z m n β ∂Pi = (∫ β, D β ∂Pi)/D (m n) := by simpa only [one_mul] using e₁ fun _ => 1
  rw [e₂] at h₀
  have h₁ : D (m n) ≠ 0 := fun h => h₀ (by rw [h,div_zero])
  have h₂ : ∫ β, D β ∂Pi ≠ 0 := fun h => h₀ (by rw [h,zero_div])
  have hi : Integrable D Pi := by
    by_contra h
    exact h₂ (integral_undef h)
  have h₃ : ∫⁻ β, ENNReal.ofReal (D β) ∂Pi = ENNReal.ofReal (∫ β, D β ∂Pi) := (ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ hD₀)).symm
  have h₄ : 0 < ∫ β, D β ∂Pi := (integral_nonneg hD₀).lt_of_ne h₂.symm
  have h₅ : coefficientLaw α q b Pi (d n) (Z n) = (∫⁻ β, ENNReal.ofReal (D β) ∂Pi)⁻¹ • Pi.withDensity fun β => ENNReal.ofReal (D β) :=
    ite_eq_left ⟨by rw [h₃]; exact (ENNReal.ofReal_pos.mpr h₄).ne',by rw [h₃]; exact ENNReal.ofReal_ne_top⟩
  rw [e₁,e₂,div_div_div_cancel_right₀ h₁,h₅,integral_smul_measure,h₃,ENNReal.toReal_inv,ENNReal.toReal_ofReal h₄.le,integral_withDensity_eq_integral_toReal_smul hD.ennreal_ofReal (ae_of_all _ fun _ => ENNReal.ofReal_lt_top),smul_eq_mul,inv_mul_eq_div]
  congr 1
  refine integral_congr_ae (ae_of_all _ fun β => ?_)
  change (ENNReal.ofReal (D β)).toReal • φ β = φ β*D β
  rw [ENNReal.toReal_ofReal (hD₀ β),smul_eq_mul,mul_comm]

omit [NullSingletonClass α] in
/-- The posterior averages of the coefficient converge to averages under a Gaussian law. -/
theorem averages_coefficientLaw {Pi : Measure E} [IsFiniteMeasure Pi] {p : E → ℝ≥0} {ε₀ M c C' : ℝ}
    {δ : ℕ → ℝ} (hI : Intensity α q q₀ a b l A B C γ κ) {I : E →L[ℝ] E} {T : E ≃L[ℝ] E}
      (hT : Root I T)
    (S : Shape Pi β₀ p ε₀ M c C' (fun n => √(n : ℝ)) δ m (likelihoodRatio α q b d Z m) fun v => Real.exp (-(inner ℝ v (I v)/2))) :
    Averages (fun n => coefficientLaw α q b Pi (d n) (Z n)) m (fun n => √(n : ℝ)) ((stdGaussian E).map T) := by
  have hpos : 0 < ∫ v, Real.exp (-(inner ℝ v (I v)/2)) := by
    have h₁ := hT.average_root_eq fun _ => 1
    have : IsProbabilityMeasure ((stdGaussian E).map T) := (Measure.isProbabilityMeasure_map_iff T.continuous.measurable.aemeasurable).mpr inferInstance
    rw [integral_const,probReal_univ,one_smul] at h₁
    refine (integral_nonneg fun v => (Real.exp_pos _).le).lt_of_ne fun h₂ => ?_
    rw [← h₂,div_zero] at h₁
    exact zero_ne_one h₁
  intro φ φ₀ hm hb hφ
  have h₁ := S.tendsto_posterior_mean hpos hm hb hφ
  rw [hT.average_root_eq] at h₁
  refine h₁.congr' ?_
  have h₂ :=
      S.tendsto_posterior_mean hpos (φ := fun _ _ => 1) (φ₀ := fun _ => 1)
        (fun _ => measurable_const) (fun _ _ => abs_one.le) fun _ => tendsto_const_nhds
  simp only [one_mul] at h₂
  rw [div_self hpos.ne'] at h₂
  filter_upwards [h₂.eventually (lt_mem_nhds one_pos)] with n hn
  exact (integral_coefficientLaw_eq hI.nonneg hI.measurable Pi n
      (fun h₀ => by rw [h₀,div_zero] at hn; exact lt_irrefl _ hn) (φ n)).symm

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- The function U in the limit is a covariance function. -/
theorem variance_positive (hS : Sums d Z β₀ a b U H e) : Positive a b U := by
  intro k s x
  have h₁ : Tendsto (fun n : ℕ => ∑ i, ∑ j, x i*(∑ u ∈ fails (d n), if (d n u).1 ≤ min (s i : ℝ) (s j) then n*(total (d n) (Z n) β₀ (d n u).1^2)⁻¹ else 0)*x j) atTop (𝓝 (∑ i, ∑ j, x i*U (min (s i : ℝ) (s j))*x j)) :=
    tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun j _ => ((hS.variance _ ⟨le_min (s i).2.1 (s j).2.1,(min_le_left _ _).trans (s i).2.2⟩).const_mul _).mul_const _
  refine ge_of_tendsto' h₁ fun n => ?_
  have h₂ : ∑ i, ∑ j, x i*(∑ u ∈ fails (d n), if (d n u).1 ≤ min (s i : ℝ) (s j) then n*(total (d n) (Z n) β₀ (d n u).1^2)⁻¹ else 0)*x j = ∑ u ∈ fails (d n), n*(total (d n) (Z n) β₀ (d n u).1^2)⁻¹*(∑ i, if (d n u).1 ≤ s i then x i else 0)^2 := by
    have h₃ (u : Fin n) : n*(total (d n) (Z n) β₀ (d n u).1^2)⁻¹*(∑ i, if (d n u).1 ≤ s i then x i else 0)^2 = ∑ i, ∑ j, x i*(if (d n u).1 ≤ min (s i : ℝ) (s j) then n*(total (d n) (Z n) β₀ (d n u).1^2)⁻¹ else 0)*x j := by
      rw [pow_two (∑ i, _),Finset.sum_mul_sum,Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases h₁ : (d n u).1 ≤ s i <;> by_cases h₂ : (d n u).1 ≤ s j <;> simp only [le_min_iff,h₁,h₂,and_true,and_false,ite_true,ite_false] <;> ring
    simp only [h₃,Finset.mul_sum,Finset.sum_mul]
    rw [Finset.sum_comm]
    refine (Finset.sum_congr rfl fun i _ => Finset.sum_comm).trans ?_
    rw [Finset.sum_comm]
    exact (Finset.sum_congr rfl fun i _ => Finset.sum_comm)
  rw [h₂]
  exact Finset.sum_nonneg fun u _ => mul_nonneg (mul_nonneg (Nat.cast_nonneg n) (inv_nonneg.mpr (sq_nonneg _))) (sq_nonneg _)

variable {ι : Type*} [Finite ι]

/-- GV (2017), Theorem 13.36, p. 427, for a fixed data sequence. -/
theorem joint_limit (h : Regular d Z β₀ m J a b r K) (hI : Intensity α q q₀ a b l A B C γ κ) (hf : ∀ t, cumulative (α ⊗ₘ sizeKernel q) t ≠ ⊤) (hS : Sums d Z β₀ a b U H e) (hab : a ≤ b) (hγ : 1/2 < γ)
    {Pi : Measure E} [IsFiniteMeasure Pi] {p : E → ℝ≥0} {ε₀ : ℝ} (hε : 0 < ε₀) (hp : Pi.restrict (Metric.ball β₀ ε₀) = (volume.restrict (Metric.ball β₀ ε₀)).withDensity fun β => (p β : ℝ≥0∞)) (hpm : Measurable p) (hpc : ContinuousAt p β₀) (hp₀ : 0 < p β₀)
    {I : E →L[ℝ] E} (hIs : (I : E →ₗ[ℝ] E).IsSymmetric) (hIJ : ∀ v, inner ℝ v (I v) = J v) {V : E → E} (hV : ∀ y, I (V y) = y) (w : ι → E) :
    ∃ ν : Measure (LInf (Icc a b ⊕ ι)), IsJointLimit U e V w ν ∧
      WeakConv (fun n => coefficientLaw α q b Pi (d n) (Z n) ⊗ₘ conditionalKernel hI.measurable hf (d n) (Z n)) (joint w (fun n => centered a b (d n) (Z n) (m n)) m fun n => √(n : ℝ)) atTop ν := by
  have : Nonempty (Icc a b) := ⟨⟨a,le_rfl,hab⟩⟩
  have := Fintype.ofFinite ι
  obtain ⟨L,hL,-⟩ := centered_limit h hI hS hab 0
  have := hL.probability
  have hpos : ∀ v, v ≠ 0 → 0 < inner ℝ v (I v) := fun v hv => by rw [hIJ]; exact h.information_pos v hv
  obtain ⟨T,hT⟩ := exists_root hIs hpos
  have hinj : Function.Injective I := (injective_iff_map_eq_zero I).mpr fun v hv => by
    by_contra hne
    have := hpos v hne
    rw [hv,inner_zero_right] at this
    exact lt_irrefl _ this
  have hG : IsProbabilityMeasure ((stdGaussian E).map T) := (Measure.isProbabilityMeasure_map_iff T.continuous.measurable.aemeasurable).mpr inferInstance
  have c₁ (v : E) : Continuous fun z : LInf (Icc a b) => z-drift a b e v := continuous_id.sub continuous_const
  have (v : E) : IsProbabilityMeasure (L.map fun z => z-drift a b e v) := (Measure.isProbabilityMeasure_map_iff (c₁ v).measurable.aemeasurable).mpr inferInstance
  obtain ⟨M,c,C',δ,S⟩ := shape h hI hγ hε hp hpm hpc hp₀
  simp only [← hIJ] at S
  have hU := variance_positive hS
  obtain ⟨ν,hν,ht,hw,hm⟩ :=
      (process_paths h hI hf hS hab hγ hL).exists_joint w (averages_coefficientLaw hI hT S)
        ((eventually_gt_atTop 0).mono fun n hn => (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)).ne')
    (fun k c => multivariateGaussian 0 (Matrix.of fun i j => covariance U e V w (c i) (c j))) fun k
      c g => integral_multivariateGaussian_zero_eq hU hL hT hinj hV
        (drift_apply hS.continuous_drift) c g
  refine ⟨ν,⟨hν,ht,hm⟩,weakConv_congr hw fun n => ?_⟩
  have h₁ : MeasurableSet {q : E × Measure (ℝ × ℝ) | cumulative q.2 b < ⊤} := ((measurable_cumulative b).comp measurable_snd) measurableSet_Iio
  have h₂ :
      ∀ᵐ q ∂(coefficientLaw α q b Pi (d n) (Z n) ⊗ₘ conditionalKernel hI.measurable hf (d n) (Z n)),
        cumulative q.2 b < ⊤ :=
          (Measure.ae_compProd_iff h₁).mpr
            (ae_of_all _ fun β => ae_cumulative_lt_top hI (d n) (Z n) β)
  exact h₂.mono fun q hq => by rw [joint,joint,guarded_eq hq]

end NonparametricBayes.CoxJoint
end
