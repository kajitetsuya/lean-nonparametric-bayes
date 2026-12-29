/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Semiparametric.CausalMoments
public import NonparametricBayes.Semiparametric.DirichletTransform
public import NonparametricBayes.Semiparametric.MatchedUpdate
public import NonparametricBayes.Semiparametric.RetainedShift

/-! # The limit of the posterior of the mean response along a filter
Ray and van der Vaart, Annals of Statistics 48 (2020), proof of Theorem 1, pp. 14–15 of the PDF. The samples are indexed by an arbitrary filter and satisfy finitely many numerical bounds. The posterior is the product of the posterior of the parameters and a Dirichlet process posterior of the covariate law. The likelihood factor of the propensity score is an arbitrary weight, because it does not involve the response probability.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Topology
namespace NonparametricBayes.CausalInference

open BridgeLimit LaplaceTransform FractionalPosterior

variable {Z : Type*} [MeasurableSpace Z]

/-- The likelihood weight of a parameter. The factor `u` does not depend on the response probability. -/
def causalWeight {Θ : Type*} (u : Θ → ℝ≥0∞) (η : Θ → Z → ℝ) {n : ℕ} (x : Fin n → Z × Response) (θ : Θ) : ℝ≥0∞ :=
  u θ*ENNReal.ofReal (exp (responseLog (η θ) x))

/-- The mean response as a function of the parameter and the covariate law. -/
def meanResponse {Θ : Type*} (η : Θ → Z → ℝ) (p : Θ × ProbabilityMeasure Z) : ℝ := ∫ z, sigmoid (η p.1 z) ∂(p.2 : Measure Z)

theorem measurable_responseScore (o : Response) : Measurable (responseScore o) := by
  cases o with
  | missing => exact measurable_const
  | recorded y =>
    change Measurable fun x => (if y then x else 0)-log (1+exp x)
    cases y <;> simp only [Bool.false_eq_true,ite_true,ite_false] <;> fun_prop

theorem measurable_causalWeight {Θ : Type*} [MeasurableSpace Θ] {u : Θ → ℝ≥0∞} (hu : Measurable u) {η : Θ → Z → ℝ}
    (hη : Measurable (Function.uncurry η)) {n : ℕ} (x : Fin n → Z × Response) : Measurable (causalWeight u η x) := by
  refine hu.mul (Measurable.ennreal_ofReal (measurable_exp.comp (Finset.measurable_fun_sum _ fun i _ => ?_)))
  exact (measurable_responseScore _).comp (hη.comp (measurable_id.prodMk measurable_const))

theorem measurable_meanResponse {Θ : Type*} [MeasurableSpace Θ] {η : Θ → Z → ℝ} (hη : Measurable (Function.uncurry η)) :
    Measurable (meanResponse η) := by
  have h : Measurable (Function.uncurry fun (p : Θ × ProbabilityMeasure Z) z => sigmoid (η p.1 z)) :=
    continuous_sigmoid.measurable.comp (hη.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd))
  exact (h.stronglyMeasurable.integral_kernel_prod_right (κ := (sampleOnce Z).comap Prod.snd measurable_snd)).measurable

variable {I : Type*} {l : Filter I} {Θ : I → Type*} [∀ i, MeasurableSpace (Θ i)] {N : I → ℕ} {x : ∀ i, Fin (N i) → Z × Response}
  {ρ G : ∀ i, Measure (Θ i)} [∀ i, IsProbabilityMeasure (G i)] {η : ∀ i, Θ i → Z → ℝ} {u : ∀ i, Θ i → ℝ≥0∞}
  {Q : I → Measure (ProbabilityMeasure Z)} [∀ i, IsProbabilityMeasure (Q i)] {H : ∀ i, Set (Θ i)} {α F : Measure Z} [IsFiniteMeasure α]
  [IsProbabilityMeasure F] {a b : Z → ℝ} {A V : ℝ} {δ c : I → ℝ} {v : ℝ≥0}

/-- The posterior of the scaled mean response is asymptotically normal when the samples satisfy the bounds along the filter. -/
theorem tendsto_causal (hN : Tendsto N l atTop)
    (hQ : ∀ᶠ i in l, IsDirichletProcess (α+∑ j, Measure.dirac (x i j).1) (Q i))
    (hη : ∀ i, Measurable (Function.uncurry (η i))) (hu : ∀ i, Measurable (u i)) (hH : ∀ i, MeasurableSet (H i)) (ha : ∀ z, |a z| ≤ A)
    (hb : Measurable b) (hb₁ : ∀ z, b z ∈ Icc (0:ℝ) 1) (hδ : Tendsto δ l (𝓝 0)) (hs : ∀ᶠ i in l, CenteredSample F a b (δ i) V (c i) (x i))
    (hr : ∀ᶠ i in l, ∀ θ ∈ H i, Retained F a b (δ i) (x i) (η i θ))
    (he : ∀ᶠ i in l, (∫⁻ θ, causalWeight (u i) (η i) (x i) θ ∂ρ i) ∈ Ioo (0:ℝ≥0∞) ∞)
    (hp : Tendsto (fun i => weightedUpdate (ρ i) (causalWeight (u i) (η i) (x i)) (G i) (H i)) l (𝓝 1))
    (hshift : ∀ t, Tendsto (fun i => ratioMass (ρ i) (H i) (causalWeight (u i) (fun θ => shiftedLogit a (N i) t (η i θ)) (x i))
      (causalWeight (u i) (η i) (x i))) l (𝓝 1)) (hv : (v:ℝ) = V+variance b F) :
    Tendsto (fun i => law ((weightedUpdate (ρ i) (causalWeight (u i) (η i) (x i)) (G i)).prod (Q i))
      (((measurable_meanResponse (hη i)).sub_const (c i)).const_mul √(N i))) l (𝓝 (centered v)) := by
  have hw (i : I) := measurable_causalWeight (hu i) (hη i) (x i)
  let R := fun i => weightedUpdate (ρ i) (causalWeight (u i) (η i) (x i)) (G i)
  refine tendsto_retained_gaussian (P := fun i => (R i).prod (Q i)) (S := fun i => H i ×ˢ univ) _
      (fun i => (hH i).prod .univ) ?_ fun t => ?_
  · have h (i : I) : (R i).prod (Q i) (H i ×ˢ univ)ᶜ = 1-R i (H i) := by
      rw [prob_compl_eq_one_sub ((hH i).prod .univ),Measure.prod_prod,measure_univ,mul_one]
    simp only [h]
    simpa using ENNReal.Tendsto.sub (tendsto_const_nhds (x := (1:ℝ≥0∞))) hp (Or.inl ENNReal.one_ne_top)
  let z := fun i j => (x i j).1
  let g : ∀ i, Θ i → ℝ := fun i θ => t*√(N i)*(empirical (fun z => sigmoid (η i θ z)) (z i)-c i)+
    log (transform (Q i) (z i) (fun z => sigmoid (η i θ z)) t)
  have hη₁ (i : I) (θ : Θ i) : Measurable (η i θ) := (hη i).comp measurable_prodMk_left
  have hz (i : I) (y : Z) : Measurable fun θ => sigmoid (η i θ y) := continuous_sigmoid.measurable.comp ((hη i).comp measurable_prodMk_right)
  have hE (i : I) : Measurable fun θ => empirical (fun z => sigmoid (η i θ z)) (z i) :=
    (Finset.measurable_fun_sum _ fun j _ => hz i _).const_mul _
  have hg (i : I) : Measurable (g i) := by
    refine (((hE i).sub_const _).const_mul _).add (measurable_log.comp ?_)
    have h : Measurable (Function.uncurry fun (θ : Θ i) (p : ProbabilityMeasure Z) => tilt (z i) (fun z => sigmoid (η i θ z)) t p) :=
      measurable_exp.comp (((measurable_meanResponse (hη i)).sub ((hE i).comp measurable_fst)).const_mul _)
    exact h.stronglyMeasurable.integral_prod_right.measurable
  have hd : Tendsto (fun i => 5*δ i) l (𝓝 0) := by simpa using hδ.const_mul 5
  obtain ⟨r,hr₀,hr₁⟩ := exists_dirichlet (P := F) hN (x := z) hQ hd (show 0 < |t|+1 by positivity)
  let e : I → ℝ := fun i => 2*abs t*δ i+t^2/2*(A^2+1)*δ i+|t|^3*A^3/√(N i)+(2*r i+t^2/2*(4*δ i))
  have he₀ : Tendsto e l (𝓝 0) := by
    have h₁ : Tendsto (fun i => |t|^3*A^3/√(N i)) l (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.comp hN))
    have h := (((hδ.const_mul (2*|t|)).add (hδ.const_mul (t^2/2*(A^2+1)))).add h₁).add ((hr₀.const_mul 2).add ((hδ.const_mul 4).const_mul (t^2/2)))
    simp only [mul_zero,add_zero] at h
    exact h
  have key : ∀ᶠ i in l, ∀ θ ∈ H i, (∫⁻ p, expo t (√(N i)*(meanResponse (η i) (θ,p)-c i)) ∂Q i = expo 1 (g i θ)) ∧
      |g i θ+(responseLog (η i θ) (x i)-responseLog (shiftedLogit a (N i) t (η i θ)) (x i))-(v:ℝ)*t^2/2| ≤ e i := by
    filter_upwards [hs,hr,hr₁,hr₀.eventually_le_const (by norm_num : (0:ℝ) < 1/2),hN.eventually_gt_atTop 0] with i h₁ h₂ h₃ h₄ hn θ hθ
    have hδ₀ : 0 ≤ δ i := (abs_nonneg _).trans h₁.information
    have h₅ := h₂ θ hθ
    obtain ⟨m₁,m₂⟩ := empirical_close_le hb hb₁ (hη₁ i θ) hδ₀ hn h₅ h₁
    have m₃ := (population_close hb hb₁ (hη₁ i θ) hδ₀ h₅.distance).2.2
    obtain ⟨h₆,h₇⟩ := h₃ (fun z => sigmoid (η i θ z)) (continuous_sigmoid.measurable.comp (hη₁ i θ))
      (fun z => abs_le.mpr ⟨by linarith [sigmoid_nonneg (η i θ z)],sigmoid_le_one _⟩) m₁ m₂ t (by linarith)
    obtain ⟨h₈,h₉⟩ := log_close (div_nonneg (mul_nonneg (sq_nonneg t) (variance_nonneg _ _)) zero_le_two) h₄ h₇
    refine ⟨?_,?_⟩
    · have k₁ (p : ProbabilityMeasure Z) : expo t (√(N i)*(meanResponse (η i) (θ,p)-c i)) =
          ENNReal.ofReal (exp (t*√(N i)*(empirical (fun z => sigmoid (η i θ z)) (z i)-c i)))*
            ENNReal.ofReal (tilt (z i) (fun z => sigmoid (η i θ z)) t p) := by
        rw [← ENNReal.ofReal_mul (exp_pos _).le,tilt,← exp_add]
        refine congrArg _ (congrArg exp ?_)
        change _ = _+t*√(N i)*(meanResponse (η i) (θ,p)-_)
        ring
      simp only [k₁]
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,← ofReal_integral_eq_lintegral_ofReal h₆ (ae_of_all _ fun p => (exp_pos _).le),
        ← ENNReal.ofReal_mul (exp_pos _).le,expo,one_mul,exp_add]
      change _ = ENNReal.ofReal (_*exp (log (transform _ _ _ _)))
      rw [exp_log h₈]
      rfl
    · have k₁ := exponent_le hn ha hb₁ hδ₀ (x i) h₅.multiplier h₅.squares h₁.information h₁.center t
      have k₂ : |t^2/2*(variance (fun z => sigmoid (η i θ z)) F-variance b F)| ≤ t^2/2*(4*δ i) := by
        rw [abs_mul,abs_of_nonneg (by positivity : 0 ≤ t^2/2)]
        exact mul_le_mul_of_nonneg_left m₃ (by positivity)
      have k₃ : g i θ+(responseLog (η i θ) (x i)-responseLog (shiftedLogit a (N i) t (η i θ)) (x i))-(v:ℝ)*t^2/2 =
          (t*√(N i)*(((N i:ℕ):ℝ)⁻¹*∑ j, sigmoid (η i θ (x i j).1)-c i)+
            (responseLog (η i θ) (x i)-responseLog (shiftedLogit a (N i) t (η i θ)) (x i))-t^2/2*V)+
          ((log (transform (Q i) (z i) (fun z => sigmoid (η i θ z)) t)-t^2*variance (fun z => sigmoid (η i θ z)) F/2)+
            t^2/2*(variance (fun z => sigmoid (η i θ z)) F-variance b F)) := by
        rw [hv]
        simp only [g,empirical,z]
        ring
      rw [k₃]
      exact (abs_add_le _ _).trans (add_le_add k₁ ((abs_add_le _ _).trans (add_le_add h₉ k₂)))
  have hm : ∀ᶠ i in l, matched (ρ i) (H i) (causalWeight (u i) (η i) (x i)) (causalWeight (u i) (fun θ => shiftedLogit a (N i) t (η i θ)) (x i))
      (g i) 1 ((v:ℝ)*t^2/2) (e i) := by
    filter_upwards [key] with i hi
    refine ae_restrict_of_forall_mem (hH i) fun θ hθ => ⟨_,(hi θ hθ).2,?_⟩
    rw [causalWeight,causalWeight,expo,one_mul,mul_assoc,mul_left_comm (ENNReal.ofReal _) (u i θ),← ENNReal.ofReal_mul (exp_pos _).le,← ENNReal.ofReal_mul (exp_pos _).le,
      ← exp_add,← exp_add]
    refine congrArg _ (congrArg _ (congrArg exp ?_))
    ring
  refine (Tendsto.congr' ?_
      (InverseProblem.tendsto_lintegral_restrict_weightedUpdate (F := G) hw hg hH he he₀ hm
        (hshift t)))
  filter_upwards [key] with i hi
  rw [← Measure.prod_restrict,Measure.restrict_univ,lintegral_prod]
  · exact (setLIntegral_congr_fun (hH i) fun θ hθ => (hi θ hθ).1).symm
  · exact ((expo_measurable t).comp (((measurable_meanResponse (hη i)).sub_const (c i)).const_mul _)).aemeasurable

end NonparametricBayes.CausalInference
