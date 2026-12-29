/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Semiparametric.DirectionChange
public import NonparametricBayes.Semiparametric.GaussianPerturbation
public import NonparametricBayes.Semiparametric.CausalPosterior

/-! # The Bernstein–von Mises theorem for a prior with an estimated direction
Ray and van der Vaart, Annals of Statistics 48 (2020), Theorem 2, pp. 10–11 of the PDF. The logit of the response probability has the prior `w+λd`, where `d` is an estimate of the inverse propensity score from independent data and `λ` is an independent Gaussian variable. The theorem does not assume that the propensity score is smooth. It assumes that the estimate converges at a rate `τ`, and that `√n·τ·r` tends to zero, where `r` is the rate for the response probability. In examples, these rates depend on the smoothness. The prior on `w` can depend on the prior on the propensity score, and both can change with the sample size. They are arbitrary, except that the logits are jointly measurable in the parameter and the covariate. The estimate is jointly measurable in the data and the covariate. The limit holds in outer probability for the joint law of the estimate and the sample. For each fixed value of the estimate, the product formula for the posterior is also proved.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Topology
namespace NonparametricBayes.CausalInference

open FractionalPosterior

variable {Z : Type*} [MeasurableSpace Z] {F : Measure Z} [IsProbabilityMeasure F] {a b : Z → ℝ} {A : ℝ}

theorem measurable_jointLogit {W E : Type*} [MeasurableSpace W] [MeasurableSpace E] {w : W → Z → ℝ} (hw : Measurable (Function.uncurry w))
    {d : E → Z → ℝ} (hd : Measurable (Function.uncurry d)) (e : E) : Measurable (Function.uncurry (perturbedLogit w (d e))) :=
  measurable_perturbedLogit hw (hd.comp measurable_prodMk_left)

section Truncation
variable {E : Type*} [MeasurableSpace E] {d : E → Z → ℝ}

/-- An estimate whose norms are not too large is not changed by a truncation that satisfies the bounds everywhere. -/
theorem exists_truncation (ha : Measurable a) (ha₁ : ∀ z, a z ∈ Icc 1 A) (hd : Measurable (Function.uncurry d)) {M : ℝ} (hM : 0 ≤ M) (s : ℝ) :
    ∃ d' : E → Z → ℝ, Measurable (Function.uncurry d') ∧ (∀ e z, |d' e z| ≤ max M A) ∧ (∀ e, ∫ z, (a z-d' e z)^2 ∂F ≤ s^2) ∧
      ∀ e, (∀ z, |d e z| ≤ M) → ∫ z, (a z-d e z)^2 ∂F ≤ s^2 → d' e = d e := by
  classical
  let g : E → Z → ℝ := fun e z => max (-M) (min M (d e z))
  have hg : Measurable (Function.uncurry g) := measurable_const.max (measurable_const.min hd)
  have hg₁ (e : E) (z : Z) : |g e z| ≤ M := abs_le.mpr ⟨le_max_left _ _,max_le (by linarith) (min_le_left _ _)⟩
  let S := {e | ∫ z, (a z-g e z)^2 ∂F ≤ s^2}
  have hS : MeasurableSet S := by
    have h : Measurable fun w : E × Z => (a w.2-g w.1 w.2)^2 := ((ha.comp measurable_snd).sub hg).pow_const 2
    exact measurableSet_le h.stronglyMeasurable.integral_prod_right.measurable measurable_const
  refine ⟨fun e => if e ∈ S then g e else a,?_,fun e z => ?_,fun e => ?_,fun e h₁ h₂ => ?_⟩
  · have h : (Function.uncurry fun e => if e ∈ S then g e else a) = fun w : E × Z => if w.1 ∈ S then g w.1 w.2 else a w.2 := funext fun w => by
      by_cases h : w.1 ∈ S <;> simp [Function.uncurry,h]
    rw [h]
    exact Measurable.ite (measurable_fst hS) hg (ha.comp measurable_snd)
  · by_cases h : e ∈ S
    · simp only [h,ite_true]
      exact (hg₁ e z).trans (le_max_left _ _)
    · simp only [h,ite_false]
      exact (abs_le.mpr ⟨by linarith [(ha₁ z).1,(ha₁ z).2],(ha₁ z).2⟩ : |a z| ≤ A).trans (le_max_right _ _)
  · by_cases h : e ∈ S
    · simp only [h,ite_true]
      exact h
    · simp only [h,ite_false,sub_self]
      simpa using sq_nonneg s
  · have h₃ : g e = d e := funext fun z => by
      obtain ⟨h₄,h₅⟩ := abs_le.mp (h₁ z)
      change max (-M) (min M (d e z)) = _
      rw [min_eq_right h₅,max_eq_right h₄]
    have h₄ : e ∈ S := by
      change ∫ z, (a z-g e z)^2 ∂F ≤ s^2
      rwa [h₃]
    simp only [h₄,ite_true,h₃]

end Truncation

variable {α : Measure Z} [IsFiniteMeasure α] {W E : ℕ → Type*} [∀ n, MeasurableSpace (W n)] [∀ n, MeasurableSpace (E n)]
  {ρ : ∀ n, Measure (W n)} [∀ n, IsProbabilityMeasure (ρ n)] {ξ w : ∀ n, W n → Z → ℝ} {v : ℕ → ℝ≥0} {R : ∀ n, Measure (E n)}
  [∀ n, IsProbabilityMeasure (R n)] {d : ∀ n, E n → Z → ℝ} {C : ℕ → Set (Z → ℝ)} {u r τ : ℕ → ℝ}
  {Q : (Σ n : ℕ, E n × (Fin n → Z × Response)) → Measure (ProbabilityMeasure Z)} [∀ p, IsProbabilityMeasure (Q p)]
  {c : (Σ n : ℕ, E n × (Fin n → Z × Response)) → ℝ}

/-- The posterior of the perturbed prior, given the estimate of the direction and the sample. -/
def perturbedPosterior (ρ : ∀ n, Measure (W n)) (ξ w : ∀ n, W n → Z → ℝ) (v : ℕ → ℝ≥0) (d : ∀ n, E n → Z → ℝ)
    (p : Σ n : ℕ, E n × (Fin n → Z × Response)) : Measure (W p.1 × ℝ) :=
  logitPosterior ((ρ p.1).prod (gaussianReal 0 (v p.1))) (fun θ => ξ p.1 θ.1) (perturbedLogit (w p.1) (d p.1 p.2.1)) p.2.2

omit [MeasurableSpace Z] [∀ n, MeasurableSpace (E n)] in
theorem isProbabilityMeasure_perturbedPosterior (p : Σ n : ℕ, E n × (Fin n → Z × Response)) :
    IsProbabilityMeasure (perturbedPosterior ρ ξ w v d p) := by
  unfold perturbedPosterior
  infer_instance

attribute [instance] isProbabilityMeasure_perturbedPosterior

theorem measurable_firstLogit {W : Type*} [MeasurableSpace W] {ξ : W → Z → ℝ} (hξ : Measurable (Function.uncurry ξ)) :
    Measurable (Function.uncurry fun θ : W × ℝ => ξ θ.1) :=
  hξ.comp (by fun_prop : Measurable fun q : (W × ℝ) × Z => (q.1.1,q.2))

omit [∀ n, MeasurableSpace (E n)] in
/-- Fix a value of the estimate. Give the logits the prior (3.8) and the covariate law an independent Dirichlet process prior with base measure `α`. Then the product of `perturbedPosterior` and the Dirichlet process `Q` with the updated base measure is a posterior. -/
theorem perturbed_posterior {n : ℕ} {D : Measure (ProbabilityMeasure Z)} [IsProbabilityMeasure D] (hD : IsDirichletProcess α D)
    (hξ : Measurable (Function.uncurry (ξ n))) (hw : Measurable (Function.uncurry (w n))) (e : E n) (hd : Measurable (d n e))
    (hQ : ∀ x : Fin n → Z × Response, IsDirichletProcess (α+∑ i, Measure.dirac (x i).1) (Q ⟨n,e,x⟩)) :
    ∃ (K : Kernel (Fin n → Z × Response) ((W n × ℝ) × ProbabilityMeasure Z)) (_ : IsMarkovKernel K),
      (∀ x, K x = (perturbedPosterior ρ ξ w v d ⟨n,e,x⟩).prod (Q ⟨n,e,x⟩)) ∧
        IsPosterior (((ρ n).prod (gaussianReal 0 (v n))).prod D) (finiteExperiment fun _ : Fin n => observationKernel (ξ := fun θ : W n × ℝ => ξ n θ.1)
          (measurable_firstLogit hξ) (measurable_perturbedLogit hw hd)) K :=
  exists_eq_prod_logitPosterior_and_isPosterior_prod (ρ := (ρ n).prod (gaussianReal 0 (v n)))
      (Q := fun x => Q ⟨n,e,x⟩) hD (measurable_firstLogit hξ) (measurable_perturbedLogit hw hd) n hQ

/-- The four averages at the truth are close to their limits when the center depends on more than the sample. -/
theorem eventually_centeredSample_joint (ha : Measurable a) (ha₁ : ∀ z, a z ∈ Icc 1 A)
    (hb : Measurable b) (hb₁ : ∀ z, b z ∈ Icc (0:ℝ) 1)
    (hc : Tendsto (fun p : Σ n : ℕ, E n × (Fin n → Z × Response) => √p.1*((p.1:ℝ)⁻¹*∑ i, influenceTerm a b (p.2.2 i)-c p))
      (outerLimit atTop fun n => (R n).prod (Measure.pi fun _ : Fin n => truthLaw F ha hb)) (𝓝 0)) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ p : Σ n : ℕ, E n × (Fin n → Z × Response) in outerLimit atTop (fun n => (R n).prod (Measure.pi fun _ : Fin n => truthLaw F ha hb)),
      CenteredSample F a b δ (∫ z, a z*(b z*(1-b z)) ∂F) (c p) p.2.2 := by
  have hP := isProbabilityMeasure_causalLaw (F := F) (he := ha.inv) (hc := hb) (inv_mem ha₁) hb₁
  have h₁ :=
      eventually_centeredSample_centered (F := F) (ha := ha) (hb := hb) ha₁ hb₁
        (c := fun p => (p.1:ℝ)⁻¹*∑ i, influenceTerm a b (p.2 i))
    (by simp only [sub_self,mul_zero]; exact tendsto_const_nhds) hδ
  have h₂ := (OuterMaps.tendsto_map (L := atTop) (f := fun n => Prod.snd) fun n : ℕ =>
    measurePreserving_snd (μ := R n) (ν := Measure.pi fun _ : Fin n => truthLaw F ha hb)).eventually h₁
  filter_upwards [h₂,((tendsto_zero_iff_abs_tendsto_zero _).mp hc).eventually_le_const hδ] with p k₁ k₂
  exact ⟨k₁.information,k₂,k₁.mean,k₁.second⟩

/-- Theorem 2 of Ray and van der Vaart. The conditions on the estimate are (3.7) and boundedness in probability (`htight`). The conditions on the posterior and on the sets `C n` are (3.9), (3.10), (3.11), and (3.12). The variance of `λ` is of larger order than `1/n` (`hv`), and the product of the two rates is of smaller order than `1/√n` (`hτr`). The covariate law has a Dirichlet process posterior (`hQ`), and the center satisfies (2.6) (`hc`). -/
theorem perturbed_bernstein_von_mises (ha : Measurable a) (ha₁ : ∀ z, a z ∈ Icc 1 A) (hb : Measurable b) (hb₁ : ∀ z, b z ∈ Icc (0:ℝ) 1)
    (hξ : ∀ n, Measurable (Function.uncurry (ξ n))) (hw : ∀ n, Measurable (Function.uncurry (w n))) (hd : ∀ n, Measurable (Function.uncurry (d n)))
    (hC : ∀ n e, MeasurableSet {θ : W n × ℝ | perturbedLogit (w n) (d n e) θ ∈ C n})
    (htight : ∀ ε : ℝ≥0∞, 0 < ε → ∃ M : ℝ, ∀ᶠ n in atTop, R n {e | ¬ ((∀ z, |d n e z| ≤ M) ∧ ∫ z, (a z-d n e z)^2 ∂F ≤ (M*τ n)^2)} ≤ ε)
    (hτ₀ : ∀ n, 0 ≤ τ n) (hτ : Tendsto τ atTop (𝓝 0)) (hu : Tendsto u atTop (𝓝 0)) (hr₀ : ∀ n, 0 ≤ r n) (hr : Tendsto r atTop (𝓝 0))
    (hv : Tendsto (fun n : ℕ => (n:ℝ)*v n) atTop atTop) (hτr : Tendsto (fun n : ℕ => √n*(τ n*r n)) atTop (𝓝 0))
    (hQ : ∀ᶠ p in outerLimit atTop (fun n => (R n).prod (Measure.pi fun _ : Fin n => truthLaw F ha hb)),
      IsDirichletProcess (α+∑ i, Measure.dirac (p.2.2 i).1) (Q p))
    (hscale : Tendsto (fun p : Σ n : ℕ, E n × (Fin n → Z × Response) => perturbedPosterior ρ ξ w v d p {θ | |θ.2| ≤ u p.1*v p.1*√p.1})
      (outerLimit atTop fun n => (R n).prod (Measure.pi fun _ : Fin n => truthLaw F ha hb)) (𝓝 1))
    (hmass : ∀ t : ℝ, Tendsto (fun p : Σ n : ℕ, E n × (Fin n → Z × Response) =>
      perturbedPosterior ρ ξ w v d p {θ | perturbedLogit (w p.1) (d p.1 p.2.1) (θ.1,θ.2+t/√p.1) ∈ C p.1})
      (outerLimit atTop fun n => (R n).prod (Measure.pi fun _ : Fin n => truthLaw F ha hb)) (𝓝 1))
    (hdist : ∀ n, ∀ η ∈ C n, ∫ z, (sigmoid (η z)-b z)^2 ∂F ≤ r n^2) (hproc : UniformProcess F b (fun _ η => η) C)
    (hc : Tendsto (fun p : Σ n : ℕ, E n × (Fin n → Z × Response) => √p.1*((p.1:ℝ)⁻¹*∑ i, influenceTerm a b (p.2.2 i)-c p))
      (outerLimit atTop fun n => (R n).prod (Measure.pi fun _ : Fin n => truthLaw F ha hb)) (𝓝 0)) :
    Tendsto (fun p : Σ n : ℕ, E n × (Fin n → Z × Response) => law ((perturbedPosterior ρ ξ w v d p).prod (Q p))
      (((measurable_meanResponse (measurable_jointLogit (hw p.1) (hd p.1) p.2.1)).sub_const (c p)).const_mul √p.1))
      (outerLimit atTop fun n => (R n).prod (Measure.pi fun _ : Fin n => truthLaw F ha hb))
      (𝓝 (centered (efficientVariance F a b).toNNReal)) := by
  have hP := isProbabilityMeasure_causalLaw (F := F) (he := ha.inv) (hc := hb) (inv_mem ha₁) hb₁
  set l := outerLimit atTop fun n => (R n).prod (Measure.pi fun _ : Fin n => truthLaw F ha hb)
  refine OuterMaps.tendsto_of_tight fun ε hε => ?_
  obtain ⟨M,hM⟩ := htight ε hε
  let S : Set (Σ n : ℕ, E n × (Fin n → Z × Response)) := {p | (∀ z, |d p.1 p.2.1 z| ≤ M) ∧ ∫ z, (a z-d p.1 p.2.1 z)^2 ∂F ≤ (M*τ p.1)^2}
  refine ⟨S,?_,?_⟩
  · filter_upwards [hM] with n hn
    exact (OuterMaps.preimage_le (measurePreserving_fst (μ := R n) (ν := Measure.pi fun _ : Fin n => truthLaw F ha hb))
      {e | ¬ ((∀ z, |d n e z| ≤ M) ∧ ∫ z, (a z-d n e z)^2 ∂F ≤ (M*τ n)^2)}).trans hn
  have hl : l ⊓ 𝓟 S ≤ l := inf_le_left
  have hS : ∀ᶠ p in l ⊓ 𝓟 S, p ∈ S := mem_inf_of_right (mem_principal_self S)
  have hN : Tendsto (fun p : Σ n : ℕ, E n × (Fin n → Z × Response) => p.1) (l ⊓ 𝓟 S) atTop := OuterMaps.tendsto_index.mono_left hl
  choose d' h₁ h₂ h₃ h₄ using fun n => exists_truncation (F := F) (d := d n) ha ha₁ (hd n) (abs_nonneg M) (abs M*τ n)
  have hd' : ∀ p ∈ S, d' p.1 p.2.1 = d p.1 p.2.1 := fun p hp => h₄ p.1 p.2.1 (fun z => (hp.1 z).trans (le_abs_self M))
    (hp.2.trans_eq (by rw [mul_pow,mul_pow,sq_abs]))
  have hη (p : Σ n : ℕ, E n × (Fin n → Z × Response)) : Measurable (Function.uncurry (perturbedLogit (w p.1) (d p.1 p.2.1))) :=
    measurable_jointLogit (hw p.1) (hd p.1) p.2.1
  let k : ℕ → ℝ := fun n => abs (u n)*v n*√n+√(v n)
  let H : ∀ p : Σ n : ℕ, E n × (Fin n → Z × Response), Set (W p.1 × ℝ) :=
    fun p => {θ | perturbedLogit (w p.1) (d p.1 p.2.1) θ ∈ C p.1} ∩ {θ | |θ.2| ≤ k p.1}
  have hH (p : Σ n : ℕ, E n × (Fin n → Z × Response)) : MeasurableSet (H p) :=
    (hC p.1 p.2.1).inter (measurableSet_le (continuous_abs.measurable.comp measurable_snd) measurable_const)
  let C' : ℕ → Set (Z → ℝ) := fun n => {η ∈ C n | Measurable η}
  have hC' (p : Σ n : ℕ, E n × (Fin n → Z × Response)) (θ : W p.1 × ℝ) (hθ : θ ∈ H p) : perturbedLogit (w p.1) (d p.1 p.2.1) θ ∈ C' p.1 :=
    ⟨hθ.1,(hη p).comp measurable_prodMk_left⟩
  have hproc' : UniformProcess F b (fun _ η => η) C' := fun ε hε => (hproc ε hε).mono fun p h η hη => h η hη.1
  have hdist' : UniformDistance F b (fun _ η => η) C' := fun ε hε => by
    filter_upwards [hr.eventually_le_const hε] with n hn η hη
    exact (hdist n η hη.1).trans (pow_le_pow_left₀ (hr₀ n) hn 2)
  have hv₀ : ∀ᶠ n : ℕ in atTop, 0 < n ∧ v n ≠ 0 := by
    filter_upwards [hv.eventually_gt_atTop 0] with n hn
    refine ⟨Nat.pos_of_ne_zero fun h => ?_,fun h => ?_⟩ <;> simp [h] at hn
  have hsq : Tendsto (fun n : ℕ => √((n:ℝ)*v n)) atTop atTop := tendsto_sqrt_atTop.comp hv
  have hset (t : ℝ) : Tendsto (fun p => perturbedPosterior ρ ξ w v d p {θ | (θ.1,θ.2+t/√p.1) ∈ H p}) (l ⊓ 𝓟 S) (𝓝 1) := by
    refine tendsto_mass_inter
        (fun p => measurableSet_le (continuous_abs.measurable.comp measurable_snd) measurable_const)
          ((hmass t).mono_left hl)
      (hscale.mono_left hl) ?_
    filter_upwards [hN.eventually ((hsq.eventually_ge_atTop |t|).and hv₀)] with p ⟨j₁,j₂,_⟩ θ hθ
    refine ⟨hθ.1,(abs_add_le _ _).trans (add_le_add (le_trans hθ.2 ?_) ?_)⟩
    · gcongr
      exact le_abs_self _
    · have hr : (0:ℝ) < √p.1 := sqrt_pos.mpr (by positivity)
      rw [abs_div,abs_of_pos hr,div_le_iff₀ hr,mul_comm,← sqrt_mul (Nat.cast_nonneg _)]
      exact j₁
  refine tendsto_causal_filter (l := l ⊓ 𝓟 S) (N := fun p => p.1) (Θ := fun p => W p.1 × ℝ)
      (x := fun p => p.2.2)
    (ρ := fun p => (ρ p.1).prod (gaussianReal 0 (v p.1))) (ξ := fun p θ => ξ p.1 θ.1) (η := fun p => perturbedLogit (w p.1) (d p.1 p.2.1))
    (H := H) (d := fun p => d p.1 p.2.1) hN ha₁ hb hb₁
    (fun p => (hξ p.1).comp (by fun_prop : Measurable fun q : (W p.1 × ℝ) × Z => (q.1.1,q.2))) hη hH (hl hQ)
    (fun ε hε => hl (eventually_centeredSample_joint ha ha₁ hb hb₁ hc hε)) (fun ε hε => ?_) ?_
      (fun t ε hε => ?_) fun t => ?_
  · have h := (OuterMaps.tendsto_map (L := atTop) (f := fun n => Prod.snd) fun n : ℕ =>
      measurePreserving_snd (μ := R n) (ν := Measure.pi fun _ : Fin n => truthLaw F ha hb)).eventually
      (retained_eventually (F := F) (ha := ha) (hb := hb) (fun n θ hθ => by exact hθ.2) ha₁ hb₁ hdist' hproc' hε)
    exact hl (h.mono fun p hp θ hθ => hp _ (hC' p θ hθ))
  · have h := hset 0
    simp only [zero_div,add_zero] at h
    exact h
  · have h₅ : Tendsto (fun n => abs M*τ n) atTop (𝓝 0) := by simpa using hτ.const_mul |M|
    have h₆ : Tendsto (fun n : ℕ => √n*(abs M*τ n*r n)) atTop (𝓝 0) := by
      have h := hτr.const_mul |M|
      rw [mul_zero] at h
      exact h.congr fun n => by ring
    have h :=
        eventually_abs_responseLog_le (F := F) (R := R) (ha := ha) (hb := hb) (Θ := fun _ => Z → ℝ)
          (η := fun _ η => η) (H := C') h₁ h₂ ha₁
      (le_max_right _ _) hb₁ h₅ (fun n => mul_nonneg (abs_nonneg M) (hτ₀ n)) h₃ (fun n θ hθ => hθ.2) hr₀ hr
      (fun n η hη => hdist n η hη.1) hproc' h₆ t hε
    filter_upwards [hl h,hS] with p j₁ j₂ θ hθ
    rw [← hd' p j₂]
    have j₃ := j₁ _ (hC' p θ hθ)
    rwa [← hd' p j₂] at j₃
  · refine tendsto_close (hset t) fun ε hε => ?_
    have h₅ : Tendsto (fun n : ℕ => abs (u n)*|t|+|t|/√((n:ℝ)*v n)+t^2/2/((n:ℝ)*v n)) atTop (𝓝 0) := by
      have h := ((hu.abs.mul_const |t|).add ((tendsto_const_nhds (x := |t|)).div_atTop hsq)).add (tendsto_const_nhds (x := t^2/2) |>.div_atTop hv)
      simpa only [abs_zero,zero_mul,add_zero] using h
    filter_upwards [hN.eventually ((h₅.eventually_le_const hε).and hv₀)] with p ⟨j₁,j₂,j₃⟩
    refine ratioMass_le_and_measure_logitPosterior_le j₃ (hξ p.1) (hw p.1)
        ((hd p.1).comp measurable_prodMk_left) p.2.2 (hH p) (fun θ hθ => hθ.2) t
          (le_trans (le_of_eq ?_) j₁)
    have hn₀ : (0:ℝ) < p.1 := by positivity
    have hv₁ : (0:ℝ) < v p.1 := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr j₃)
    have hr₁ : 0 < √(p.1:ℝ) := sqrt_pos.mpr hn₀
    have hr₂ : 0 < √(v p.1:ℝ) := sqrt_pos.mpr hv₁
    have e₁ : √(p.1:ℝ)^2 = p.1 := sq_sqrt hn₀.le
    have e₂ : √(v p.1:ℝ)^2 = v p.1 := sq_sqrt hv₁.le
    rw [abs_div,abs_of_pos hr₁,sqrt_mul hn₀.le,div_pow,e₁]
    simp only [k]
    field_simp
    linear_combination 2*abs t*p.1*e₂

end NonparametricBayes.CausalInference
