/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import NonparametricBayes.SpeciesSampling.PosteriorDonsker
import NonparametricBayes.SpeciesSampling.DistinctGrowth
import NonparametricBayes.SpeciesSampling.RegularGrowth

/-! # Printed forms of the Bernstein–von Mises theorem for the Pitman–Yor posterior
GV (2017), Lemma 14.39, p. 471, and Franssen and van der Vaart (2022), Theorem 1 and Corollary 2, PDF p. 5–7. The limit theorems are about convergence for almost every data sequence. The limit covariance is written as in the paper, for a mixture of a discrete and an atomless law, for a discrete law, and for an atomless law. For an atomless law the center is a mixture of the empirical measure and the base measure. For a discrete law with few atoms of moderate size the center is the empirical measure.
-/
open MeasureTheory ProbabilityTheory EmpiricalProcess Set Filter
open scoped ENNReal NNReal Topology
noncomputable section
namespace NonparametricBayes.PosteriorArray
open SpeciesSampling DistinctAverages DirichletAverages RandomMixture BridgeLimit EmpiricalProcess.CubeRoot

variable {S : Type*} [MeasurableSpace S] {s : StickParameters} {G : Measure S} [hG : IsProbabilityMeasure G] {ω : ℕ → S} {T : Type*} {f : T → S → ℝ} {F : S → ℝ} {P₀ : Measure S}

theorem mixture_eq_one {x s gd hd gc hc gG hG dd cc GG : ℝ} (h : 1-s*x ≠ 0) :
    (1-x)*dd+(1-s)*x*cc+x*(s*(1-s)*GG+s^2*(gG*hG))-((1-x)*gd+(1-s)*x*gc+x*(s*gG))*((1-x)*hd+(1-s)*x*hc+x*(s*hG)) =
      (1-x)*(dd-gd*hd)+(1-s)*x*(cc-gc*hc)+s*(1-s)*x*(GG-gG*hG)+s*x*(1-s*x)*(((1-x)*gd+(1-s)*x*gc)/(1-s*x)-gG)*(((1-x)*hd+(1-s)*x*hc)/(1-s*x)-hG)+(1-s)*(1-x)*x/(1-s*x)*(gc-gd)*(hc-hd) := by
  have h₁ : s*x*(1-s*x)*(((1-x)*gd+(1-s)*x*gc)/(1-s*x)-gG)*(((1-x)*hd+(1-s)*x*hc)/(1-s*x)-hG)+(1-s)*(1-x)*x/(1-s*x)*(gc-gd)*(hc-hd) =
      (s*x*(((1-x)*gd+(1-s)*x*gc)-(1-s*x)*gG)*(((1-x)*hd+(1-s)*x*hc)-(1-s*x)*hG)+(1-s)*(1-x)*x*(gc-gd)*(hc-hd))/(1-s*x) := by
    generalize 1-s*x = d at h
    field_simp
  rw [add_assoc _ (s*x*(1-s*x)*_*_),h₁,← sub_eq_iff_eq_add',eq_div_iff h]
  ring

omit hG in
theorem diffusePart_eq_zero [MeasurableSingletonClass S] [IsFiniteMeasure P₀]
    (h : P₀ (atoms P₀)ᶜ = 0) : diffusePart P₀ = 0 := Measure.restrict_eq_zero.mpr h

omit hG in
theorem diffusePart_eq (h : ∀ x, P₀ {x} = 0) : diffusePart P₀ = P₀ := by
  have h₁ : atoms P₀ = ∅ := eq_empty_of_forall_notMem fun x hx => hx (h x)
  unfold diffusePart
  rw [h₁,compl_empty,Measure.restrict_univ]

omit hG in
theorem diffusePart_eq_ofReal_smul [MeasurableSingletonClass S] {Pd Pc : Measure S}
    [IsProbabilityMeasure Pd] [IsProbabilityMeasure Pc] {ξ : ℝ} (hd : Pd (atoms Pd)ᶜ = 0)
      (hc : ∀ x, Pc {x} = 0) :
    diffusePart (ENNReal.ofReal (1-ξ) • Pd+ENNReal.ofReal ξ • Pc) = ENNReal.ofReal ξ • Pc := by
  have h₁ : (atoms (ENNReal.ofReal (1-ξ) • Pd+ENNReal.ofReal ξ • Pc)) = {x | ENNReal.ofReal (1-ξ)*Pd {x} ≠ 0} := by
    ext x
    change (ENNReal.ofReal (1-ξ) • Pd+ENNReal.ofReal ξ • Pc) {x} ≠ 0 ↔ _
    rw [add_apply,smul_apply,smul_apply,hc,smul_zero,add_zero]
    rfl
  have h₂ : {x | ENNReal.ofReal (1-ξ)*Pd {x} ≠ 0} ⊆ atoms Pd := fun x hx => right_ne_zero_of_mul hx
  have h₃ : Pc {x | ENNReal.ofReal (1-ξ)*Pd {x} ≠ 0} = 0 := by
    have h₄ := (countable_atoms Pd).mono h₂
    rw [← biUnion_of_singleton {x | ENNReal.ofReal (1-ξ)*Pd {x} ≠ 0}]
    exact (measure_biUnion_null_iff h₄).mpr fun x _ => hc x
  unfold diffusePart
  rw [h₁,Measure.restrict_add,Measure.restrict_smul,Measure.restrict_smul]
  have h₅ : ENNReal.ofReal (1-ξ) • Pd.restrict {x | ENNReal.ofReal (1-ξ)*Pd {x} ≠ 0}ᶜ = 0 := by
    by_cases h₆ : ENNReal.ofReal (1-ξ) = 0
    · rw [h₆,zero_smul]
    · have h₇ : {x | ENNReal.ofReal (1-ξ)*Pd {x} ≠ 0} = atoms Pd := Subset.antisymm h₂ fun x hx => mul_ne_zero h₆ hx
      rw [h₇,Measure.restrict_eq_zero.mpr hd,smul_zero]
  rw [h₅,zero_add,Measure.restrict_eq_self_of_ae_mem]
  exact measure_mono_null (fun x hx => not_not.mp hx) h₃

/-- The limit covariance for a mixture of a discrete and an atomless law. -/
theorem limitCovariance_mixture_eq [MeasurableSingletonClass S] {Pd Pc : Measure S}
    [IsProbabilityMeasure Pd] [IsProbabilityMeasure Pc] {ξ : ℝ} (h₀ : 0 ≤ ξ) (h₁ : ξ ≤ 1)
      (hd : Pd (atoms Pd)ᶜ = 0) (hc : ∀ x, Pc {x} = 0)
    (hP : P₀ = ENNReal.ofReal (1-ξ) • Pd+ENNReal.ofReal ξ • Pc) {g h : S → ℝ} (gd : MemLp g 2 Pd) (hd' : MemLp h 2 Pd) (gc : MemLp g 2 Pc) (hc' : MemLp h 2 Pc) (gG : MemLp g 2 G) (hG' : MemLp h 2 G) :
    limitCovariance s G P₀ ((diffusePart P₀).real univ) g h = (1-ξ)*cov[g,h;Pd]+(1-s.discount)*ξ*cov[g,h;Pc]+s.discount*(1-s.discount)*ξ*cov[g,h;G]
      +s.discount*ξ*(1-s.discount*ξ)*(((1-ξ)*∫ x, g x ∂Pd+(1-s.discount)*ξ*∫ x, g x ∂Pc)/(1-s.discount*ξ)-∫ x, g x ∂G)*(((1-ξ)*∫ x, h x ∂Pd+(1-s.discount)*ξ*∫ x, h x ∂Pc)/(1-s.discount*ξ)-∫ x, h x ∂G)
      +(1-s.discount)*(1-ξ)*ξ/(1-s.discount*ξ)*(∫ x, g x ∂Pc-∫ x, g x ∂Pd)*(∫ x, h x ∂Pc-∫ x, h x ∂Pd) := by
  have h₂ : diffusePart P₀ =
      ENNReal.ofReal ξ • Pc := by rw [hP]; exact diffusePart_eq_ofReal_smul hd hc
  have h₃ : (diffusePart P₀).real univ = ξ := by
    rw [h₂,measureReal_ennreal_smul_apply,ENNReal.toReal_ofReal h₀]
    simp
  have h₄ (k : S → ℝ) (k₁ : Integrable k Pd) (k₂ : Integrable k Pc) : pointMean s P₀ k = (1-ξ)*∫ x, k x ∂Pd+(1-s.discount)*ξ*∫ x, k x ∂Pc := by
    unfold pointMean
    rw [h₂,hP,integral_add_measure (k₁.smul_measure ENNReal.ofReal_ne_top) (k₂.smul_measure ENNReal.ofReal_ne_top),integral_smul_measure,integral_smul_measure,ENNReal.toReal_ofReal h₀,ENNReal.toReal_ofReal (sub_nonneg.mpr h₁)]
    simp only [smul_eq_mul]
    ring
  have h₅ : 1-s.discount*ξ ≠ 0 := by
    have : s.discount*ξ ≤ s.discount := mul_le_of_le_one_right s.range.1 h₁
    exact (sub_pos.mpr (this.trans_lt s.range.2)).ne'
  rw [h₃,covariance_eq_sub gd hd',covariance_eq_sub gc hc',covariance_eq_sub gG hG']
  unfold limitCovariance secondLimit firstLimit
  rw [h₄ (fun x => g x*h x) (gd.integrable_mul hd') (gc.integrable_mul hc'),h₄ _ (gd.integrable one_le_two) (gc.integrable one_le_two),h₄ _ (hd'.integrable one_le_two) (hc'.integrable one_le_two)]
  simp only [Pi.mul_apply]
  exact mixture_eq_one h₅

omit hG in
/-- The limit covariance for a discrete law. -/
theorem limitCovariance_eq_covariance [MeasurableSingletonClass S] [IsProbabilityMeasure P₀]
    (hP : P₀ (atoms P₀)ᶜ = 0) {g h : S → ℝ} (g₂ : MemLp g 2 P₀) (h₂ : MemLp h 2 P₀) :
    limitCovariance s G P₀ ((diffusePart P₀).real univ) g h = cov[g,h;P₀] := by
  rw [diffusePart_eq_zero hP,covariance_eq_sub g₂ h₂]
  unfold limitCovariance secondLimit firstLimit pointMean
  rw [diffusePart_eq_zero hP]
  simp

/-- The limit covariance for an atomless law. -/
theorem limitCovariance_atomless_eq [IsProbabilityMeasure P₀] (hP : ∀ x, P₀ {x} = 0) {g h : S → ℝ}
    (g₂ : MemLp g 2 P₀) (h₂ : MemLp h 2 P₀) (gG : MemLp g 2 G) (hG' : MemLp h 2 G) :
    limitCovariance s G P₀ ((diffusePart P₀).real univ) g h = (1-s.discount)*cov[g,h;P₀]+s.discount*(1-s.discount)*cov[g,h;G]+s.discount*(1-s.discount)*(∫ x, g x ∂P₀-∫ x, g x ∂G)*(∫ x, h x ∂P₀-∫ x, h x ∂G) := by
  rw [diffusePart_eq hP,covariance_eq_sub g₂ h₂,covariance_eq_sub gG hG']
  unfold limitCovariance secondLimit firstLimit pointMean
  rw [diffusePart_eq hP,probReal_univ]
  simp only [Pi.mul_apply]
  ring

/-- The scaled integrals of the class with general centers. -/
def centeredProcess (f : T → S → ℝ) (c : ℕ → T → ℝ) (n : ℕ) (P : ProbabilityMeasure S) : LInf T := toLInf fun t => √(n : ℝ)*(atMeasure (f t) P-c n t)

/-- The center can be replaced by a center that is uniformly close. -/
theorem GoodPath.weakConv_change_center [MeasurableEq S] {ξ : ℝ} (hf : Envelope F f G)
    (h : GoodPath s F f P₀ ω ξ) {W : Measure (LInf T)} [IsProbabilityMeasure W] {c : ℕ → T → ℝ}
    (hc : ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, ∀ t, √(n : ℝ)*abs (sampleCenter s G (f t) ω n-c n t) ≤ ε)
    (hW : WeakConv (fun n => speciesPosterior (pitmanYorWeights s) G n (prefixSample n ω)) (bridgeProcess s G f ω) atTop W) :
    WeakConv (fun n => speciesPosterior (pitmanYorWeights s) G n (prefixSample n ω)) (centeredProcess f c) atTop W := by
  obtain ⟨C,hC,h₁⟩ := h.exists_center hf
  refine hW.of_distTendstoOuterProb fun ε hε => ?_
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_gt_atTop 0,h₁,hc ε hε] with n hn h₃ h₄
  symm
  refine measure_mono_null (fun P hP => ?_)
      (ae_iff.mp (ae_integrable_posterior_regular (s := s) (ω := ω) hf hn))
  intro hi
  have h₅ : ε < dist (bridgeProcess s G f ω n P) (centeredProcess f c n P) := hP
  refine h₅.not_ge ?_
  have h₉ (t : T) : abs (√(n : ℝ)*(atMeasure (f t) P-sampleCenter s G (f t) ω n)-√(n : ℝ)*(atMeasure (f t) P-c n t)) ≤ ε := by
    rw [← mul_sub,abs_mul,abs_of_nonneg (Real.sqrt_nonneg _),show atMeasure (f t) P-sampleCenter s G (f t) ω n-(atMeasure (f t) P-c n t) = -(sampleCenter s G (f t) ω n-c n t) by ring,abs_neg]
    exact h₄ t
  refine toLInf_dist_le hε.le ?_ h₉
  refine ⟨√(n : ℝ)*(∫ x, F x ∂(P : Measure S)+(C+∫ x, F x ∂G))+ε,?_⟩
  rintro _ ⟨t,rfl⟩
  have h₆ : abs (atMeasure (f t) P) ≤ ∫ x, F x ∂(P : Measure S) := norm_integral_le_of_norm_le (f := f t) hi (ae_of_all _ (hf.bound t))
  have h₇ : abs (∫ x, f t x ∂G) ≤ ∫ x, F x ∂G := norm_integral_le_of_norm_le (f := f t) (hf.square.integrable one_le_two) (ae_of_all _ (hf.bound t))
  have h₈ := h₃ t
  have h₀ : abs (√(n : ℝ)*(atMeasure (f t) P-sampleCenter s G (f t) ω n)) ≤ √(n : ℝ)*(∫ x, F x ∂(P : Measure S)+(C+∫ x, F x ∂G)) := by
    rw [abs_mul,abs_of_nonneg (Real.sqrt_nonneg _)]
    refine mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _)
    rw [abs_le] at h₆ h₇ h₈ ⊢
    constructor <;> linarith [h₆.1,h₆.2,h₇.1,h₇.2,h₈.1,h₈.2]
  have h₂ := h₉ t
  change abs (√(n : ℝ)*(atMeasure (f t) P-c n t)) ≤ _
  rw [abs_le] at h₀ h₂ ⊢
  constructor <;> linarith [h₀.1,h₀.2,h₂.1,h₂.2]

/-- The center for an atomless law. -/
def mixedCenter (s : StickParameters) (G : Measure S) (f : T → S → ℝ) (ω : ℕ → S) (n : ℕ) (t : T) : ℝ := (1-s.discount)*((∑ i ∈ Finset.range n, f t (ω i))/n)+s.discount*∫ x, f t x ∂G

/-- The averages of the class. -/
def sampleMean (f : T → S → ℝ) (ω : ℕ → S) (n : ℕ) (t : T) : ℝ := (∑ i ∈ Finset.range n, f t (ω i))/n

omit hG in
theorem sampleCenter_eq_mixedCenter (hω : Function.Injective ω) {n : ℕ} (hn : 0 < n) (t : T) :
    sampleCenter s G (f t) ω n = mixedCenter s G f ω n t := by
  classical
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have h₁ (g : S → ℝ) : distinctSum g ω n = ∑ i ∈ Finset.range n, g (ω i) := by
    unfold distinctSum
    convert Finset.sum_image (s := Finset.range n) (g := ω) (f := g) hω.injOn
  have h₂ : (distinctCount (prefixSample n ω) : ℝ) = n := by
    have h₃ := sum_distinct (fun _ => (1 : ℝ)) ω n
    rw [h₁] at h₃
    simpa using h₃
  rw [sampleCenter_eq _ hn,h₂,div_self hn']
  unfold pointAverage mixedCenter
  rw [h₁]
  ring

theorem mean_gap_le (hf : Envelope F f G) {n : ℕ} (hn : 0 < n) (t : T) : √(n : ℝ)*abs (sampleCenter s G (f t) ω n-sampleMean f ω n t) ≤ s.discount*(distinctSum (fun _ => (1 : ℝ)) ω n/√n*∫ x, F x ∂G+distinctSum F ω n/√n) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hz : 0 < √(n : ℝ) := Real.sqrt_pos.mpr hn'
  have hK : distinctSum (fun _ => (1 : ℝ)) ω n = distinctCount (prefixSample n ω) := by
    rw [← sum_distinct]
    simp
  have h₁ : sampleCenter s G (f t) ω n-sampleMean f ω n t = s.discount*((distinctCount (prefixSample n ω) : ℝ)*∫ x, f t x ∂G-distinctSum (f t) ω n)/n := by
    rw [sampleCenter_eq _ hn]
    unfold pointAverage sampleMean
    ring
  have h₂ : abs (distinctSum (f t) ω n) ≤ distinctSum F ω n := (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun x _ => hf.bound t x)
  have h₃ : abs (∫ x, f t x ∂G) ≤ ∫ x, F x ∂G := norm_integral_le_of_norm_le (f := f t) (hf.square.integrable one_le_two) (ae_of_all _ (hf.bound t))
  have h₄ : abs ((distinctCount (prefixSample n ω) : ℝ)*∫ x, f t x ∂G-distinctSum (f t) ω n) ≤ distinctCount (prefixSample n ω)*∫ x, F x ∂G+distinctSum F ω n := by
    refine (abs_sub _ _).trans (add_le_add ?_ h₂)
    rw [abs_mul,abs_of_nonneg (Nat.cast_nonneg _)]
    exact mul_le_mul_of_nonneg_left h₃ (Nat.cast_nonneg _)
  rw [h₁,abs_div,abs_mul,abs_of_nonneg s.range.1,abs_of_pos hn',hK]
  have h₅ : √(n : ℝ)*(s.discount*abs ((distinctCount (prefixSample n ω) : ℝ)*∫ x, f t x ∂G-distinctSum (f t) ω n)/n) = s.discount*(abs ((distinctCount (prefixSample n ω) : ℝ)*∫ x, f t x ∂G-distinctSum (f t) ω n)/√n) := by
    have h₆ : √(n : ℝ)*√(n : ℝ) = n := Real.mul_self_sqrt hn'.le
    generalize abs ((distinctCount (prefixSample n ω) : ℝ)*∫ x, f t x ∂G-distinctSum (f t) ω n) = A
    nth_rewrite 2 [← h₆]
    generalize √(n : ℝ) = z at hz
    field_simp
  rw [h₅]
  refine mul_le_mul_of_nonneg_left ((div_le_div_of_nonneg_right h₄ hz.le).trans (le_of_eq ?_)) s.range.1
  ring

/-- The class is Donsker for the true law, and its integrals are Donsker for the Pitman–Yor law. -/
structure DonskerPair (s : StickParameters) (G P₀ : Measure S) [IsProbabilityMeasure G] [IsProbabilityMeasure P₀] (F : S → ℝ) (f : T → S → ℝ) : Prop where
  envelope : Envelope F f G
  square : MemLp F 2 P₀
  point : IsDonsker P₀ (range f)
  process : 0 < s.discount → IsDonsker (baseLaw s G) (range fun t => cutMean F (f t))

theorem DonskerPair.ae_goodPath_measureReal_diffusePart [StandardBorelSpace S]
    [IsProbabilityMeasure P₀] (h : DonskerPair s G P₀ F f) :
      ∀ᵐ ω ∂Measure.infinitePi (fun _ : ℕ => P₀),
        GoodPath s F f P₀ ω ((diffusePart P₀).real univ) := by
  have hd : IsDonskerL2 P₀ (range f) := h.point.isDonskerL2 (M := ∫ x, F x ∂P₀) (by rintro _ ⟨t,rfl⟩; exact h.envelope.measurable t) (by rintro _ ⟨t,rfl⟩; exact h.envelope.true_memLp h.square t)
    (by rintro _ ⟨t,rfl⟩; exact norm_integral_le_of_norm_le (f := f t) (h.square.integrable one_le_two) (ae_of_all _ (h.envelope.bound t)))
  exact (donskerPath_ae s h.envelope h.square hd).mono fun ω h => h.1

/-- The theorem of the paper for a mixture of a discrete and an atomless true law. The convergence holds for almost every data sequence. The envelope is square integrable under the base measure and under both components. -/
theorem mixture_bernstein_vonMises [StandardBorelSpace S] [Nonempty T] [IsProbabilityMeasure P₀] (h : DonskerPair s G P₀ F f) {Pd Pc : Measure S} [IsProbabilityMeasure Pd] [IsProbabilityMeasure Pc] {ξ : ℝ} (h₀ : 0 ≤ ξ) (h₁ : ξ ≤ 1)
    (hd : Pd (atoms Pd)ᶜ = 0) (hc : ∀ x, Pc {x} = 0) (hP : P₀ = ENNReal.ofReal (1-ξ) • Pd+ENNReal.ofReal ξ • Pc) (hFd : MemLp F 2 Pd) (hFc : MemLp F 2 Pc) :
    ∃ W : Measure (LInf T), IsProbabilityMeasure W ∧ (∀ ε : ℝ, 0 < ε → ∃ K : Set (LInf T), IsCompact K ∧ ENNReal.ofReal (1-ε) ≤ W K) ∧
      (∀ k (c : Fin k → T), W.map (coordVec c) = multivariateGaussian 0 (Matrix.of fun j l => (1-ξ)*cov[f (c j),f (c l);Pd]+(1-s.discount)*ξ*cov[f (c j),f (c l);Pc]+s.discount*(1-s.discount)*ξ*cov[f (c j),f (c l);G]
        +s.discount*ξ*(1-s.discount*ξ)*(((1-ξ)*∫ x, f (c j) x ∂Pd+(1-s.discount)*ξ*∫ x, f (c j) x ∂Pc)/(1-s.discount*ξ)-∫ x, f (c j) x ∂G)*(((1-ξ)*∫ x, f (c l) x ∂Pd+(1-s.discount)*ξ*∫ x, f (c l) x ∂Pc)/(1-s.discount*ξ)-∫ x, f (c l) x ∂G)
        +(1-s.discount)*(1-ξ)*ξ/(1-s.discount*ξ)*(∫ x, f (c j) x ∂Pc-∫ x, f (c j) x ∂Pd)*(∫ x, f (c l) x ∂Pc-∫ x, f (c l) x ∂Pd))) ∧
      ∀ᵐ ω ∂Measure.infinitePi (fun _ : ℕ => P₀), WeakConv (fun n => speciesPosterior (pitmanYorWeights s) G n (prefixSample n ω)) (bridgeProcess s G f ω) atTop W := by
  obtain ⟨W,hW,hK,hm,hw⟩ := bernstein_vonMises P₀ s h.envelope h.square h.point h.process
  refine ⟨W,hW,hK,fun k c => (hm k c).trans ?_,hw⟩
  congr 2
  ext j l
  exact limitCovariance_mixture_eq h₀ h₁ hd hc hP (h.envelope.true_memLp hFd _)
      (h.envelope.true_memLp hFd _) (h.envelope.true_memLp hFc _) (h.envelope.true_memLp hFc _)
        (h.envelope.memLp _) (h.envelope.memLp _)

/-- The theorem for an atomless true law, with the center of the book. -/
theorem atomless_bernstein_vonMises [StandardBorelSpace S] [Nonempty T] [IsProbabilityMeasure P₀] (h : DonskerPair s G P₀ F f) (hP : ∀ x, P₀ {x} = 0) :
    ∃ W : Measure (LInf T), IsProbabilityMeasure W ∧ (∀ ε : ℝ, 0 < ε → ∃ K : Set (LInf T), IsCompact K ∧ ENNReal.ofReal (1-ε) ≤ W K) ∧
      (∀ k (c : Fin k → T), W.map (coordVec c) = multivariateGaussian 0 (Matrix.of fun j l => (1-s.discount)*cov[f (c j),f (c l);P₀]+s.discount*(1-s.discount)*cov[f (c j),f (c l);G]
        +s.discount*(1-s.discount)*(∫ x, f (c j) x ∂P₀-∫ x, f (c j) x ∂G)*(∫ x, f (c l) x ∂P₀-∫ x, f (c l) x ∂G))) ∧
      ∀ᵐ ω ∂Measure.infinitePi (fun _ : ℕ => P₀), WeakConv (fun n => speciesPosterior (pitmanYorWeights s) G n (prefixSample n ω)) (centeredProcess f (mixedCenter s G f ω)) atTop W := by
  obtain ⟨W,hW,hK,hm,hc⟩ := bernstein_vonMises P₀ s h.envelope h.square h.point h.process
  refine ⟨W,hW,hK,fun k c => (hm k c).trans ?_,?_⟩
  · congr 2
    ext j l
    exact limitCovariance_atomless_eq hP (h.envelope.true_memLp h.square _)
        (h.envelope.true_memLp h.square _) (h.envelope.memLp _) (h.envelope.memLp _)
  · filter_upwards
      [hc,h.ae_goodPath_measureReal_diffusePart,Exchangeable.ae_measure_singleton_ne_zero P₀] with ω
        h₁ h₂ h₃
    have hω : Function.Injective ω := fun i j hij => by
      by_contra h₄
      exact h₃ i j h₄ hij (hP _)
    refine h₂.weakConv_change_center h.envelope (fun ε hε => ?_) h₁
    filter_upwards [eventually_gt_atTop 0] with n hn t
    rw [sampleCenter_eq_mixedCenter hω hn,sub_self,abs_zero,mul_zero]
    exact hε.le

/-- The theorem for a discrete true law, centered at the empirical measure. -/
theorem discrete_bernstein_vonMises [StandardBorelSpace S] [Nonempty T] [IsProbabilityMeasure P₀] (h : DonskerPair s G P₀ F f) {J : Type*} [Countable J] (x : J → S) (hx : P₀ (range x)ᶜ = 0) {θ θ' : ℝ} (hθ : 0 ≤ θ) (h₁ : θ < 1/2) (hθ' : 0 ≤ θ') (h₁' : θ' < 1/2)
    (hs : Summable fun j => (P₀.real {x j})^θ) (hs' : Summable fun j => F (x j)*(P₀.real {x j})^θ') :
    ∃ W : Measure (LInf T), IsProbabilityMeasure W ∧ (∀ ε : ℝ, 0 < ε → ∃ K : Set (LInf T), IsCompact K ∧ ENNReal.ofReal (1-ε) ≤ W K) ∧
      (∀ k (c : Fin k → T), W.map (coordVec c) = multivariateGaussian 0 (Matrix.of fun j l => cov[f (c j),f (c l);P₀])) ∧
      ∀ᵐ ω ∂Measure.infinitePi (fun _ : ℕ => P₀), WeakConv (fun n => speciesPosterior (pitmanYorWeights s) G n (prefixSample n ω)) (centeredProcess f (sampleMean f ω)) atTop W := by
  have hP : P₀ (atoms P₀)ᶜ = 0 := by
    have h₂ : (atoms P₀)ᶜ ⊆ (range x)ᶜ ∪ (range x ∩ (atoms P₀)ᶜ) := fun y hy => by
      by_cases h₃ : y ∈ range x
      · exact Or.inr ⟨h₃,hy⟩
      · exact Or.inl h₃
    refine measure_mono_null h₂ (measure_union_null hx ?_)
    have h₄ : (range x ∩ (atoms P₀)ᶜ).Countable := (countable_range x).mono inter_subset_left
    rw [← biUnion_of_singleton (range x ∩ (atoms P₀)ᶜ)]
    exact (measure_biUnion_null_iff h₄).mpr fun y hy => not_not.mp hy.2
  obtain ⟨W,hW,hK,hm,hc⟩ := bernstein_vonMises P₀ s h.envelope h.square h.point h.process
  refine ⟨W,hW,hK,fun k c => (hm k c).trans ?_,?_⟩
  · congr 2
    ext j l
    exact limitCovariance_eq_covariance hP (h.envelope.true_memLp h.square _)
        (h.envelope.true_memLp h.square _)
  · filter_upwards
      [hc,h.ae_goodPath_measureReal_diffusePart,
        DistinctGrowth.ae_tendsto_distinctSum_div_sqrt P₀ x hx (f := fun _ => 1)
          (fun _ => zero_le_one) hθ h₁
            (by simpa using hs),DistinctGrowth.ae_tendsto_distinctSum_div_sqrt P₀ x hx
              h.envelope.nonneg hθ' h₁' hs'] with ω h₂ h₃ h₄ h₅
    refine h₃.weakConv_change_center h.envelope (fun ε hε => ?_) h₂
    have h₆ := ((h₄.mul_const (∫ x, F x ∂G)).add h₅).const_mul s.discount
    rw [zero_mul,add_zero,mul_zero] at h₆
    filter_upwards [eventually_gt_atTop 0,h₆.eventually (ge_mem_nhds hε)] with n hn h₇ t
    exact (mean_gap_le h.envelope hn t).trans h₇

/-- Polynomial bounds for the masses and for the envelope. -/
theorem polynomial_bernstein_vonMises [StandardBorelSpace S] [Nonempty T] [IsProbabilityMeasure P₀] (h : DonskerPair s G P₀ F f) (x : ℕ → S) (hx : P₀ (range x)ᶜ = 0) {C D a b : ℝ} (hb : 0 ≤ b)
    (h₁ : ∀ j : ℕ, P₀.real {x j} ≤ C*((j : ℝ)+1)^(-a)) (h₂ : ∀ j : ℕ, F (x j) ≤ D*((j : ℝ)+1)^b) (hab : 2*b+2 < a) :
    ∃ W : Measure (LInf T), IsProbabilityMeasure W ∧ (∀ ε : ℝ, 0 < ε → ∃ K : Set (LInf T), IsCompact K ∧ ENNReal.ofReal (1-ε) ≤ W K) ∧
      (∀ k (c : Fin k → T), W.map (coordVec c) = multivariateGaussian 0 (Matrix.of fun j l => cov[f (c j),f (c l);P₀])) ∧
      ∀ᵐ ω ∂Measure.infinitePi (fun _ : ℕ => P₀), WeakConv (fun n => speciesPosterior (pitmanYorWeights s) G n (prefixSample n ω)) (centeredProcess f (sampleMean f ω)) atTop W := by
  obtain ⟨θ,hθ,hθ₁,hs⟩ :=
      DistinctGrowth.exists_polynomial_summable (f := fun _ => 1) (D := 1) (b := 0)
        (fun j => measureReal_nonneg) (fun _ => zero_le_one) le_rfl h₁ (fun j => by simp)
          (by linarith)
  obtain ⟨θ',hθ',hθ₁',hs'⟩ :=
      DistinctGrowth.exists_polynomial_summable (fun j => measureReal_nonneg)
        (fun j => h.envelope.nonneg (x j)) hb h₁ h₂ hab
  exact discrete_bernstein_vonMises h x hx hθ hθ₁ hθ' hθ₁' (by simpa using hs) hs'

/-- A bounded class and a regularly varying count of atoms. The proof uses the limit only for `l = 2`. -/
theorem regular_bernstein_vonMises [StandardBorelSpace S] [Nonempty T] [IsProbabilityMeasure P₀] (h : DonskerPair s G P₀ F f) (hP : P₀ (atoms P₀)ᶜ = 0) {B : ℝ} (hB : ∀ x, F x ≤ B) {κ : ℝ} (hκ : κ < 1/2)
    (hr : ∀ l : ℝ, 0 < l → Tendsto (fun u => (RegularGrowth.atomCount P₀ (l*u) : ℝ)/RegularGrowth.atomCount P₀ u) atTop (𝓝 (l^κ))) :
    ∃ W : Measure (LInf T), IsProbabilityMeasure W ∧ (∀ ε : ℝ, 0 < ε → ∃ K : Set (LInf T), IsCompact K ∧ ENNReal.ofReal (1-ε) ≤ W K) ∧
      (∀ k (c : Fin k → T), W.map (coordVec c) = multivariateGaussian 0 (Matrix.of fun j l => cov[f (c j),f (c l);P₀])) ∧
      ∀ᵐ ω ∂Measure.infinitePi (fun _ : ℕ => P₀), WeakConv (fun n => speciesPosterior (pitmanYorWeights s) G n (prefixSample n ω)) (centeredProcess f (sampleMean f ω)) atTop W := by
  obtain ⟨θ,hθ,hθ₁,hs⟩ := RegularGrowth.exists_regular_summable P₀ hκ (hr 2 (by norm_num))
  have := (countable_atoms P₀).to_subtype
  refine discrete_bernstein_vonMises h (Subtype.val : atoms P₀ → S) (by rwa [Subtype.range_coe]) hθ hθ₁ hθ hθ₁ hs ?_
  exact Summable.of_nonneg_of_le (fun j => mul_nonneg (h.envelope.nonneg _) (Real.rpow_nonneg measureReal_nonneg _)) (fun j => mul_le_mul_of_nonneg_right (hB _) (Real.rpow_nonneg measureReal_nonneg _)) (hs.mul_left B)

end NonparametricBayes.PosteriorArray
end
