/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Dirichlet.SamplePosterior
public import NonparametricBayes.Contraction.Product
public import NonparametricBayes.Posterior.Update

/-! # The posterior for covariates and marks with independent priors
Ray and van der Vaart, Annals of Statistics 48 (2020), (3.1), p. 8 of the PDF. The covariates have a random law `p`, and each covariate carries a mark whose conditional density depends on another parameter `θ`. If `θ` and `p` are independent under the prior, the posterior is a product. The first factor is the Bayes update of the prior on `θ` by the conditional likelihood of the marks, and the second factor is any posterior for `p` based on the covariates alone. The mark space and both parameter priors are arbitrary, and the model for the covariates need not be dominated.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal
namespace NonparametricBayes.Marked

variable {Z Y Θ : Type*} [MeasurableSpace Z] [MeasurableSpace Y] [MeasurableSpace Θ] {ν : Measure Y} [SigmaFinite ν]
  {q : Θ → Z → Y → ℝ≥0∞} {n : ℕ}

/-- Tonelli's theorem for a product of functions of the coordinates. The measure need not be finite. -/
theorem lintegral_coordinates {X : Type*} [MeasurableSpace X] (μ : Measure X) [SigmaFinite μ] : ∀ {n : ℕ} {f : Fin n → X → ℝ≥0∞},
    (∀ i, Measurable (f i)) → ∫⁻ x, ∏ i, f i (x i) ∂(Measure.pi fun _ => μ) = ∏ i, ∫⁻ y, f i y ∂μ
  | 0, f, _ => by simp
  | n+1, f, hf => by
    have h := (measurePreserving_piFinSuccAbove (fun _ : Fin (n+1) => μ) 0).symm
    have h₁ : Measurable fun x : Fin (n+1) → X => ∏ i, f i (x i) :=
      Finset.measurable_fun_prod _ fun i _ => (hf i).comp (measurable_pi_apply i)
    rw [← h.map_eq,lintegral_map h₁ h.measurable,Fin.prod_univ_succ,← lintegral_coordinates μ fun i => hf i.succ,
      ← lintegral_prod_mul (hf 0).aemeasurable (Finset.measurable_fun_prod _ fun i _ => (hf i.succ).comp (measurable_pi_apply i)).aemeasurable]
    refine lintegral_congr fun z => ?_
    rw [Fin.prod_univ_succ]
    rfl

/-- The law of a sample from a density with respect to a sigma-finite measure. -/
theorem pi_density_eq {X : Type*} [MeasurableSpace X] {μ P : Measure X} [SigmaFinite μ]
    [IsProbabilityMeasure P] {f : X → ℝ≥0∞} (hf : Measurable f)
    (h : μ.withDensity f = P) (n : ℕ) : (Measure.pi fun _ : Fin n => μ).withDensity (fun x => ∏ i, f (x i)) = Measure.pi fun _ => P := by
  classical
  symm
  refine Measure.pi_eq fun s hs => ?_
  rw [withDensity_apply _ (MeasurableSet.univ_pi hs),← lintegral_indicator (MeasurableSet.univ_pi hs)]
  have h₁ (x : Fin n → X) : (univ.pi s).indicator (fun x => ∏ i, f (x i)) x = ∏ i, (s i).indicator f (x i) := by
    by_cases hx : x ∈ univ.pi s
    · rw [indicator_of_mem hx]
      exact Finset.prod_congr rfl fun i _ => (indicator_of_mem (hx i (mem_univ i)) f).symm
    · rw [indicator_of_notMem hx]
      simp only [Set.mem_pi,mem_univ,true_implies] at hx
      push Not at hx
      obtain ⟨i,hi⟩ := hx
      exact (Finset.prod_eq_zero (Finset.mem_univ i) (indicator_of_notMem hi f)).symm
  simp only [h₁]
  rw [lintegral_coordinates μ (f := fun i => (s i).indicator f) fun i => hf.indicator (hs i)]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [← h,withDensity_apply _ (hs i),lintegral_indicator (hs i)]

/-- The conditional likelihood of the marks. -/
def markLikelihood (q : Θ → Z → Y → ℝ≥0∞) {n : ℕ} (x : Fin n → Z × Y) (θ : Θ) : ℝ≥0∞ := ∏ i, q θ (x i).1 (x i).2

theorem measurable_markLikelihood (hq : Measurable fun w : Θ × Z × Y => q w.1 w.2.1 w.2.2) :
    Measurable (Function.uncurry (markLikelihood q (n := n))) := by
  have h : Measurable fun w : (Fin n → Z × Y) × Θ => ∏ i, q w.2 (w.1 i).1 (w.1 i).2 := Finset.measurable_fun_prod _ fun i _ =>
    hq.comp (by fun_prop : Measurable fun w : (Fin n → Z × Y) × Θ => (w.2,(w.1 i).1,(w.1 i).2))
  exact h

/-- The law of one covariate and its mark. -/
def pairMeasure (ν : Measure Y) (q : Θ → Z → Y → ℝ≥0∞) (w : Θ × ProbabilityMeasure Z) : Measure (Z × Y) :=
  ((w.2 : Measure Z).prod ν).withDensity fun z => q w.1 z.1 z.2

theorem lintegral_pairMeasure (hq : Measurable fun w : Θ × Z × Y => q w.1 w.2.1 w.2.2) (w : Θ × ProbabilityMeasure Z) {f : Z × Y → ℝ≥0∞}
    (hf : Measurable f) : ∫⁻ z, f z ∂pairMeasure ν q w = ∫⁻ z, ∫⁻ y, q w.1 z y*f (z,y) ∂ν ∂(w.2 : Measure Z) := by
  have h : Measurable fun z : Z × Y => q w.1 z.1 z.2 := hq.comp (measurable_const.prodMk measurable_id)
  rw [pairMeasure,lintegral_withDensity_eq_lintegral_mul _ h hf,lintegral_prod _ (h.mul hf).aemeasurable]
  rfl

/-- The experiment with one covariate and its mark. -/
def pairKernel (ν : Measure Y) [SigmaFinite ν] {q : Θ → Z → Y → ℝ≥0∞} (hq : Measurable fun w : Θ × Z × Y => q w.1 w.2.1 w.2.2) :
    Kernel (Θ × ProbabilityMeasure Z) (Z × Y) where
  toFun := pairMeasure ν q
  measurable' := by
    refine Measure.measurable_of_measurable_coe _ fun s hs => ?_
    let u : Z × Y → ℝ≥0∞ := s.indicator 1
    let κ : Kernel (Θ × ProbabilityMeasure Z) Z := (sampleOnce Z).comap Prod.snd measurable_snd
    have hu : Measurable u := measurable_one.indicator hs
    have h : Measurable fun w : (Θ × ProbabilityMeasure Z) × Z => ∫⁻ y, q w.1.1 w.2 y*u (w.2,y) ∂ν := by
      refine Measurable.lintegral_prod_right' (f := fun v : ((Θ × ProbabilityMeasure Z) × Z) × Y => q v.1.1.1 v.1.2 v.2*u (v.1.2,v.2)) ?_
      exact (hq.comp (by fun_prop : Measurable fun v : ((Θ × ProbabilityMeasure Z) × Z) × Y => (v.1.1.1,v.1.2,v.2))).mul
        (hu.comp (by fun_prop : Measurable fun v : ((Θ × ProbabilityMeasure Z) × Z) × Y => (v.1.2,v.2)))
    have h₁ (w : Θ × ProbabilityMeasure Z) : pairMeasure ν q w s = ∫⁻ z, ∫⁻ y, q w.1 z y*u (z,y) ∂ν ∂κ w := by
      rw [← lintegral_indicator_one hs]
      exact lintegral_pairMeasure hq w hu
    simp only [h₁]
    exact Measurable.lintegral_kernel_prod_right (κ := κ) h

theorem isMarkovKernel_pairKernel (hq : Measurable fun w : Θ × Z × Y => q w.1 w.2.1 w.2.2)
    (hq₁ : ∀ θ z, ∫⁻ y, q θ z y ∂ν = 1) :
    IsMarkovKernel (pairKernel ν hq) := by
  refine ⟨fun w => ⟨?_⟩⟩
  have h := lintegral_pairMeasure (ν := ν) hq w (measurable_const (a := 1))
  simp only [mul_one,hq₁,lintegral_const,measure_univ,one_mul] at h
  exact h

/-- A sample of covariates and marks as one sample of pairs. -/
def zip (w : (Fin n → Z) × (Fin n → Y)) (i : Fin n) : Z × Y := (w.1 i,w.2 i)

theorem measurable_zip : Measurable (zip : (Fin n → Z) × (Fin n → Y) → Fin n → Z × Y) := by
  refine Measurable.of_eval fun i => ?_
  exact (by fun_prop : Measurable fun w : (Fin n → Z) × (Fin n → Y) => (w.1 i,w.2 i))

theorem lintegral_pairs (p : Measure Z) [IsProbabilityMeasure p] {f : (Fin n → Z × Y) → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ x, f x ∂(Measure.pi fun _ => p.prod ν) = ∫⁻ z, ∫⁻ y, f (zip (z,y)) ∂(Measure.pi fun _ => ν) ∂(Measure.pi fun _ => p) := by
  have h := (measurePreserving_arrowProdEquivProdArrow Z Y (Fin n) (fun _ => p) (fun _ => ν)).symm
  rw [← h.map_eq,lintegral_map hf h.measurable]
  exact lintegral_prod _ (hf.comp h.measurable).aemeasurable

variable {ρ : Measure Θ} [IsProbabilityMeasure ρ] {D : Measure (ProbabilityMeasure Z)} [IsProbabilityMeasure D]

/-- The posterior of the parameter of the marks, for a fixed sample. -/
def markPosterior (ρ : Measure Θ) (q : Θ → Z → Y → ℝ≥0∞) (x : Fin n → Z × Y) : Measure Θ := weightedUpdate ρ (markLikelihood q x) ρ

omit [MeasurableSpace Z] [MeasurableSpace Y] in
theorem isProbabilityMeasure_markPosterior (x : Fin n → Z × Y) :
    IsProbabilityMeasure (markPosterior ρ q x) := by
  unfold markPosterior
  infer_instance

/-- The posterior of the pair of parameters. -/
def pairPosterior (ρ : Measure Θ) [IsProbabilityMeasure ρ] (hq : Measurable fun w : Θ × Z × Y => q w.1 w.2.1 w.2.2)
    (S : Kernel (Fin n → Z) (ProbabilityMeasure Z)) : Kernel (Fin n → Z × Y) (Θ × ProbabilityMeasure Z) :=
  updateKernel ρ (markLikelihood q) (measurable_markLikelihood hq) (Kernel.const _ ρ) ×ₖ
    S.comap (fun x i => (x i).1) (Measurable.of_eval fun i => measurable_fst.comp (measurable_pi_apply i))

theorem isMarkovKernel_updateKernel (hq : Measurable fun w : Θ × Z × Y => q w.1 w.2.1 w.2.2) :
    IsMarkovKernel (updateKernel ρ (markLikelihood q (n := n)) (measurable_markLikelihood hq) (Kernel.const _ ρ)) :=
  ⟨fun x => isProbabilityMeasure_markPosterior x⟩

theorem pairPosterior_apply (hq : Measurable fun w : Θ × Z × Y => q w.1 w.2.1 w.2.2) (S : Kernel (Fin n → Z) (ProbabilityMeasure Z)) [IsMarkovKernel S]
    (x : Fin n → Z × Y) : pairPosterior ρ hq S x = (markPosterior ρ q x).prod (S fun i => (x i).1) := by
  have := isMarkovKernel_updateKernel (ρ := ρ) (n := n) hq
  exact Kernel.prod_apply _ _ _

omit [IsProbabilityMeasure ρ] in
/-- Normalization by the evidence for integrals. -/
theorem evidence_mul_lintegral {w f : Θ → ℝ≥0∞} (hw : Measurable w) (hf : Measurable f) (h : ∫⁻ θ, w θ ∂ρ < ∞) :
    (∫⁻ θ, w θ ∂ρ)*∫⁻ θ, f θ ∂weightedUpdate ρ w ρ = ∫⁻ θ, w θ*f θ ∂ρ := by
  by_cases h₀ : ∫⁻ θ, w θ ∂ρ = 0
  · have h₁ := (lintegral_eq_zero_iff hw).mp h₀
    rw [h₀,zero_mul]
    refine (lintegral_eq_zero_of_ae_eq_zero ?_).symm
    filter_upwards [h₁] with θ hθ
    simp only [hθ,Pi.zero_apply,zero_mul]
  · rw [weightedUpdate,ite_eq_left ⟨pos_iff_ne_zero.mpr h₀,h⟩,lintegral_smul_measure,smul_eq_mul,← mul_assoc,ENNReal.mul_inv_cancel h₀ h.ne,one_mul,
      lintegral_withDensity_eq_lintegral_mul _ hw hf]
    rfl

theorem isMarkovKernel_pairPosterior (hq : Measurable fun w : Θ × Z × Y => q w.1 w.2.1 w.2.2)
    (S : Kernel (Fin n → Z) (ProbabilityMeasure Z))
    [IsMarkovKernel S] : IsMarkovKernel (pairPosterior ρ hq S) := by
  have := isMarkovKernel_updateKernel (ρ := ρ) (n := n) hq
  unfold pairPosterior
  infer_instance

attribute [instance] isMarkovKernel_pairPosterior

/-- The product of the two posteriors is a posterior for the product prior. -/
theorem pair_posterior (hq : Measurable fun w : Θ × Z × Y => q w.1 w.2.1 w.2.2)
    [IsMarkovKernel (pairKernel ν hq)] {S : Kernel (Fin n → Z) (ProbabilityMeasure Z)} [IsMarkovKernel S] (hS : IsPosterior D (sampleIID Z n) S) :
    IsPosterior (ρ.prod D) (finiteExperiment fun _ : Fin n => pairKernel ν hq) (pairPosterior ρ hq S) := by
  let L := markLikelihood q (n := n)
  have hL : Measurable (Function.uncurry L) := measurable_markLikelihood hq
  let m : ProbabilityMeasure Z → Measure (Fin n → Z × Y) := fun p => Measure.pi fun _ => (p : Measure Z).prod ν
  -- The experiment has the density `L` relative to independent covariates and marks.
  have k₁ (w : Θ × ProbabilityMeasure Z) {f : (Fin n → Z × Y) → ℝ≥0∞} (hf : Measurable f) :
      ∫⁻ x, f x ∂finiteExperiment (fun _ : Fin n => pairKernel ν hq) w = ∫⁻ x, L x w.1*f x ∂m w.2 := by
    have h : Measurable fun z : Z × Y => q w.1 z.1 z.2 := hq.comp (measurable_const.prodMk measurable_id)
    have h₁ := pi_density_eq (μ := (w.2 : Measure Z).prod ν) (P := pairKernel ν hq w) h rfl n
    change ∫⁻ x, f x ∂Measure.pi (fun _ : Fin n => pairKernel ν hq w) = _
    rw [← h₁,lintegral_withDensity_eq_lintegral_mul _
      (Finset.measurable_fun_prod _ fun i _ => h.comp (measurable_pi_apply i) : Measurable fun x : Fin n → Z × Y => ∏ i, q w.1 (x i).1 (x i).2) hf]
    rfl
  have hz {f : (Fin n → Z × Y) × ProbabilityMeasure Z → ℝ≥0∞} (hf : Measurable f) :
      Measurable fun w : (Fin n → Z) × ProbabilityMeasure Z => ∫⁻ y, f (zip (w.1,y),w.2) ∂(Measure.pi fun _ => ν) := by
    refine Measurable.lintegral_prod_right' (f := fun v : ((Fin n → Z) × ProbabilityMeasure Z) × (Fin n → Y) => f (zip (v.1.1,v.2),v.1.2)) ?_
    exact hf.comp ((measurable_zip.comp (by fun_prop : Measurable fun v : ((Fin n → Z) × ProbabilityMeasure Z) × (Fin n → Y) => (v.1.1,v.2))).prodMk
      (measurable_snd.comp measurable_fst))
  -- The posterior for the covariates also disintegrates functions of the marks.
  have k₂ {f : (Fin n → Z × Y) × ProbabilityMeasure Z → ℝ≥0∞} (hf : Measurable f) :
      ∫⁻ p, ∫⁻ x, ∫⁻ p', f (x,p') ∂S (fun i => (x i).1) ∂m p ∂D = ∫⁻ p, ∫⁻ x, f (x,p) ∂m p ∂D := by
    let g : (Fin n → Z) × ProbabilityMeasure Z → ℝ≥0∞ := fun w => ∫⁻ y, f (zip (w.1,y),w.2) ∂(Measure.pi fun _ => ν)
    have hg : Measurable g := hz hf
    have h₁ : ∫⁻ p, ∫⁻ z, ∫⁻ p', g (z,p') ∂S z ∂sampleIID Z n p ∂D = ∫⁻ p, ∫⁻ z, g (z,p) ∂sampleIID Z n p ∂D := by
      have h := congrArg (fun κ => ∫⁻ w, g w ∂κ) (show (sampleIID Z n ∘ₘ D) ⊗ₘ S = (D ⊗ₘ sampleIID Z n).map Prod.swap from hS)
      rw [Measure.lintegral_compProd hg,Measure.lintegral_bind (Kernel.aemeasurable _) (hg.lintegral_kernel_prod_right' (κ := S)).aemeasurable,
        lintegral_map hg measurable_swap,Measure.lintegral_compProd (f := fun v => g v.swap) (hg.comp measurable_swap)] at h
      exact h
    have hs : Measurable fun x : Fin n → Z × Y => ∫⁻ p', f (x,p') ∂S (fun i => (x i).1) :=
      Measurable.lintegral_kernel_prod_right (κ := S.comap (fun (x : Fin n → Z × Y) i => (x i).1)
        (Measurable.of_eval fun i => measurable_fst.comp (measurable_pi_apply i))) (f := fun x p' => f (x,p')) hf
    have h₂ (p : ProbabilityMeasure Z) : ∫⁻ x, ∫⁻ p', f (x,p') ∂S (fun i => (x i).1) ∂m p = ∫⁻ z, ∫⁻ p', g (z,p') ∂S z ∂sampleIID Z n p := by
      rw [lintegral_pairs _ hs]
      refine lintegral_congr fun z => ?_
      change ∫⁻ y, ∫⁻ p', f (zip (z,y),p') ∂S z ∂(Measure.pi fun _ => ν) = ∫⁻ p', ∫⁻ y, f (zip (z,y),p') ∂(Measure.pi fun _ => ν) ∂S z
      exact lintegral_lintegral_swap (f := fun y p' => f (zip (z,y),p'))
        (hf.comp ((measurable_zip.comp (measurable_const.prodMk measurable_fst)).prodMk measurable_snd)).aemeasurable
    have h₃ (p : ProbabilityMeasure Z) : ∫⁻ x, f (x,p) ∂m p = ∫⁻ z, g (z,p) ∂sampleIID Z n p := lintegral_pairs _ (hf.comp (measurable_id.prodMk measurable_const))
    simp only [h₂,h₃]
    exact h₁
  have hσ (p : ProbabilityMeasure Z) : SigmaFinite (m p) := by
    change SigmaFinite (Measure.pi fun _ => (p : Measure Z).prod ν)
    infer_instance
  let κ : Kernel (Θ × ProbabilityMeasure Z) (Fin n → Z) := (sampleIID Z n).comap Prod.snd measurable_snd
  -- Integrals over a sample depend measurably on the parameters.
  have k₃ {h : (Θ × ProbabilityMeasure Z) × (Fin n → Z × Y) → ℝ≥0∞} (hh : Measurable h) :
      Measurable fun w : Θ × ProbabilityMeasure Z => ∫⁻ x, h (w,x) ∂m w.2 := by
    have h₁ : Measurable fun v : (Θ × ProbabilityMeasure Z) × (Fin n → Z) => ∫⁻ y, h (v.1,zip (v.2,y)) ∂(Measure.pi fun _ => ν) := by
      refine Measurable.lintegral_prod_right' (f := fun u : ((Θ × ProbabilityMeasure Z) × (Fin n → Z)) × (Fin n → Y) => h (u.1.1,zip (u.1.2,u.2))) ?_
      exact hh.comp ((measurable_fst.comp measurable_fst).prodMk (measurable_zip.comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd)))
    have h₂ (w : Θ × ProbabilityMeasure Z) : ∫⁻ x, h (w,x) ∂m w.2 =
        ∫⁻ z, ∫⁻ y, h (w,zip (z,y)) ∂(Measure.pi fun _ => ν) ∂κ w :=
      lintegral_pairs _ (hh.comp (measurable_const.prodMk measurable_id))
    simp only [h₂]
    exact Measurable.lintegral_kernel_prod_right (κ := κ) h₁
  -- Exchange the parameter of the marks with the sample.
  have k₄ {h : (Fin n → Z × Y) × Θ × ProbabilityMeasure Z → ℝ≥0∞} (hh : Measurable h) :
      ∫⁻ w, ∫⁻ x, h (x,w) ∂finiteExperiment (fun _ : Fin n => pairKernel ν hq) w ∂ρ.prod D =
        ∫⁻ p, ∫⁻ x, ∫⁻ θ, L x θ*h (x,θ,p) ∂ρ ∂m p ∂D := by
    have h₁ : Measurable fun u : (Θ × ProbabilityMeasure Z) × (Fin n → Z × Y) => L u.2 u.1.1*h (u.2,u.1) :=
      (hL.comp (measurable_snd.prodMk (measurable_fst.comp measurable_fst))).mul (hh.comp measurable_swap)
    have h₂ (w : Θ × ProbabilityMeasure Z) : ∫⁻ x, h (x,w) ∂finiteExperiment (fun _ : Fin n => pairKernel ν hq) w = ∫⁻ x, L x w.1*h (x,w) ∂m w.2 :=
      k₁ w (hh.comp (measurable_id.prodMk measurable_const))
    simp only [h₂]
    rw [lintegral_prod_symm _ (k₃ h₁).aemeasurable]
    refine lintegral_congr fun p => ?_
    change ∫⁻ θ, ∫⁻ x, L x θ*h (x,θ,p) ∂m p ∂ρ = _
    exact lintegral_lintegral_swap (f := fun θ x => L x θ*h (x,θ,p))
      (h₁.comp ((measurable_fst.prodMk measurable_const).prodMk measurable_snd)).aemeasurable
  have hg : Measurable fun x => ∫⁻ θ, L x θ ∂ρ := hL.lintegral_prod_right
  -- The evidence is finite for almost every sample.
  have k₅ (p : ProbabilityMeasure Z) : ∀ᵐ x ∂m p, ∫⁻ θ, L x θ ∂ρ < ∞ := by
    refine ae_lt_top hg ?_
    have h₁ : ∫⁻ x, ∫⁻ θ, L x θ ∂ρ ∂m p = ∫⁻ θ, ∫⁻ x, L x θ ∂m p ∂ρ :=
      lintegral_lintegral_swap (f := fun x θ => L x θ) hL.aemeasurable
    have h₂ (θ : Θ) : ∫⁻ x, L x θ ∂m p = 1 := by
      have h := k₁ (θ,p) (measurable_const (a := 1))
      rw [lintegral_const,measure_univ] at h
      simpa only [mul_one] using h.symm
    rw [h₁]
    simp only [h₂,lintegral_const,measure_univ,mul_one]
    exact ENNReal.one_ne_top
  refine Measure.ext_of_lintegral _ fun f hf => ?_
  have hG : Measurable fun x => ∫⁻ v, f (x,v) ∂pairPosterior ρ hq S x := hf.lintegral_kernel_prod_right' (κ := pairPosterior ρ hq S)
  rw [Measure.lintegral_compProd hf,Measure.lintegral_bind (Kernel.aemeasurable _) hG.aemeasurable,lintegral_map hf measurable_swap,
    Measure.lintegral_compProd (f := fun v => f v.swap) (hf.comp measurable_swap)]
  refine (k₄ (h := fun u => ∫⁻ v, f (u.1,v) ∂pairPosterior ρ hq S u.1) (hG.comp measurable_fst)).trans (Eq.trans ?_ (k₄ hf).symm)
  have hF : Measurable fun u : (Fin n → Z × Y) × ProbabilityMeasure Z => ∫⁻ θ, L u.1 θ*f (u.1,θ,u.2) ∂ρ := by
    refine Measurable.lintegral_prod_right' (f := fun v : ((Fin n → Z × Y) × ProbabilityMeasure Z) × Θ => L v.1.1 v.2*f (v.1.1,v.2,v.1.2)) ?_
    exact (hL.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)).mul
      (hf.comp (by fun_prop : Measurable fun v : ((Fin n → Z × Y) × ProbabilityMeasure Z) × Θ => (v.1.1,v.2,v.1.2)))
  refine Eq.trans (lintegral_congr fun p => lintegral_congr_ae ?_) (k₂ hF)
  filter_upwards [k₅ p] with x hx
  have hx₁ : Measurable (L x) := hL.comp measurable_prodMk_left
  have h₁ : Measurable fun θ => ∫⁻ p', f (x,θ,p') ∂S fun i => (x i).1 :=
    Measurable.lintegral_prod_right' (f := fun u : Θ × ProbabilityMeasure Z => f (x,u)) (hf.comp measurable_prodMk_left)
  change ∫⁻ θ, L x θ*∫⁻ v, f (x,v) ∂pairPosterior ρ hq S x ∂ρ = _
  have := isProbabilityMeasure_markPosterior (ρ := ρ) (q := q) x
  rw [lintegral_mul_const _ hx₁,pairPosterior_apply,lintegral_prod (fun v => f (x,v)) (hf.comp measurable_prodMk_left).aemeasurable]
  refine (evidence_mul_lintegral hx₁ h₁ hx).trans ?_
  have h₂ (θ : Θ) : L x θ*∫⁻ p', f (x,θ,p') ∂S (fun i => (x i).1) = ∫⁻ p', L x θ*f (x,θ,p') ∂S fun i => (x i).1 :=
    (lintegral_const_mul _ (hf.comp (measurable_const.prodMk (measurable_const.prodMk measurable_id)))).symm
  simp only [h₂]
  exact lintegral_lintegral_swap (f := fun θ p' => L x θ*f (x,θ,p'))
    ((hx₁.comp measurable_fst).mul (hf.comp measurable_prodMk_left)).aemeasurable

end NonparametricBayes.Marked
