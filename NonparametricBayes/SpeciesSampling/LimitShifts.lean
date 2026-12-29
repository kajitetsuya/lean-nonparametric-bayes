/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import NonparametricBayes.SpeciesSampling.LimitForms

/-! # Shifts of the class by constants, and finite classes
Franssen and van der Vaart (2022), Theorem 1 and Corollary 2, PDF p. 5–7. The posterior process does not change if a constant is subtracted from every function. So the envelope conditions are needed only for the functions minus constants, such as the functions minus their means under the true law, as in the paper. The same holds for GV (2017), Lemma 14.39, p. 471. The conditions of the theorem hold for finite classes of square integrable functions. The kernel is the posterior law if the base measure has no atoms, as the paper assumes.
-/
open MeasureTheory ProbabilityTheory EmpiricalProcess Set Filter
open scoped ENNReal NNReal Topology
noncomputable section
namespace NonparametricBayes.MeanPosterior
open PosteriorArray SpeciesSampling DistinctAverages DirichletAverages RandomMixture RandomLimit EmpiricalProcess.CubeRoot
open BridgeLimit (atMeasure)

variable {S : Type*} [MeasurableSpace S] {s : StickParameters} {G : Measure S} [hG : IsProbabilityMeasure G] {ω : ℕ → S} {T : Type*} {f : T → S → ℝ} {F : S → ℝ} {P₀ : Measure S}

theorem integral_shift {μ : Measure S} [IsProbabilityMeasure μ] {g : S → ℝ} {a : ℝ} (hg : Integrable (fun x => g x-a) μ) : ∫ x, (g x-a) ∂μ = ∫ x, g x ∂μ-a := by
  have h : Integrable g μ := (hg.add (integrable_const a)).congr (ae_of_all _ fun x => sub_add_cancel (g x) a)
  rw [integral_sub h (integrable_const a)]
  simp

/-- The center of a function minus a constant is the center minus the constant. -/
theorem sampleCenter_eq_sampleCenter_sub {g : S → ℝ} {a : ℝ} (hg : Integrable (fun x => g x-a) G)
    {n : ℕ} (hn : 0 < n) : sampleCenter s G (fun x => g x-a) ω n = sampleCenter s G g ω n-a := by
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have hK : (distinctCount (prefixSample n ω) : ℝ) ≠ 0 := by exact_mod_cast (distinctCount_pos hn (prefixSample n ω)).ne'
  have h₁ : distinctSum (fun x => g x-a) ω n = distinctSum g ω n-distinctCount (prefixSample n ω)*a := by
    rw [← sum_distinct,← sum_distinct,Finset.sum_sub_distrib]
    simp
  unfold sampleCenter
  rw [h₁,integral_shift hg,Finset.sum_sub_distrib,Finset.sum_const,Finset.card_range,nsmul_eq_mul]
  field_simp
  ring

/-- The posterior process does not change if constants are subtracted from the functions. -/
theorem ae_bridgeProcess_eq_bridgeProcess [MeasurableEq S] {c : T → ℝ}
    (hf : MeanEnvelope F (fun t x => f t x-c t) G) (n : ℕ) (ω : ℕ → S) :
    ∀ᵐ P ∂speciesPosterior (pitmanYorWeights s) G n (prefixSample n ω), bridgeProcess s G (fun t x => f t x-c t) ω n P = bridgeProcess s G f ω n P := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · refine ae_of_all _ fun P => congrArg toLInf (funext fun t => ?_)
    simp
  · filter_upwards [ae_integrable_posterior_regular (s := s) (ω := ω) hf hn] with P hP
    refine congrArg toLInf (funext fun t => ?_)
    have h₁ : Integrable (fun x => f t x-c t) (P : Measure S) := hP.mono' (hf.measurable t).aestronglyMeasurable (ae_of_all _ (hf.bound t))
    have h₂ : Integrable (fun x => f t x-c t) G := hf.integrable.mono' (hf.measurable t).aestronglyMeasurable (ae_of_all _ (hf.bound t))
    have h₃ : atMeasure (fun x => f t x-c t) P = atMeasure (f t) P-c t := integral_shift h₁
    rw [h₃,sampleCenter_eq_sampleCenter_sub h₂ hn]
    ring

/-- A limit for the functions minus constants is a limit for the functions. -/
theorem HasLimit.shift [MeasurableEq S] {c : T → ℝ} (hf : MeanEnvelope F (fun t x => f t x-c t) G) {C : T → T → ℝ} {W : Measure (LInf T)} (h : HasLimit s G P₀ F (bridgeProcess s G fun t x => f t x-c t) C W) : HasLimit s G P₀ F (bridgeProcess s G f) C W := by
  have := h.prob
  have h₀ (ω : ℕ → S) (n : ℕ) : ∀ᵐ P ∂speciesPosterior (pitmanYorWeights s) G n (prefixSample n ω), dist (bridgeProcess s G (fun t x => f t x-c t) ω n P) (bridgeProcess s G f ω n P) ≤ 0 :=
    (ae_bridgeProcess_eq_bridgeProcess hf n ω).mono fun P hP => by rw [hP,dist_self]
  refine ⟨h.prob,h.tight,h.values,fun ε hε => ?_,fun hF => (h.almost hF).mono fun ω hω => hω.of_distTendstoOuterProb fun ε hε => ?_⟩
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (h.probability ε hε) (fun _ => zero_le) fun n => measure_mono fun ω hω => ?_
    have h₁ :=
        supBL1_le_supBL1_add
          (μ := fun n => speciesPosterior (pitmanYorWeights s) G n (prefixSample n ω))
            (X := bridgeProcess s G (fun t x => f t x-c t) ω) (Y := bridgeProcess s G f ω) (W := W)
              le_rfl (h₀ ω n)
    rw [add_zero] at h₁
    exact lt_of_lt_of_le hω h₁
  · refine tendsto_const_nhds.congr fun n => ?_
    symm
    exact measure_mono_null (fun P hP => not_le.mpr (hε.trans hP)) (ae_iff.mp (h₀ ω n))

/-- The limit covariance does not change if constants are subtracted from the functions. -/
theorem limitCovariance_shift_eq [MeasurableSingletonClass S] [IsProbabilityMeasure P₀]
    {g h : S → ℝ} (g₀ : MemLp g 2 P₀) (h₀ : MemLp h 2 P₀) (g₁ : MemLp g 2 G) (h₁ : MemLp h 2 G)
      (a b : ℝ) :
    limitCovariance s G P₀ ((diffusePart P₀).real univ) (fun x => g x-a) (fun x => h x-b) = limitCovariance s G P₀ ((diffusePart P₀).real univ) g h := by
  have k₁ {μ : Measure S} [IsFiniteMeasure μ] {g : S → ℝ} (hg : MemLp g 2 μ) (a : ℝ) : ∫ x, (g x-a) ∂μ = ∫ x, g x ∂μ-μ.real univ*a := by
    rw [integral_sub (hg.integrable one_le_two) (integrable_const a)]
    simp
  have k₂ {μ : Measure S} [IsFiniteMeasure μ] {g h : S → ℝ} (hg : MemLp g 2 μ) (hh : MemLp h 2 μ) (a b : ℝ) : ∫ x, (g x-a)*(h x-b) ∂μ = ∫ x, g x*h x ∂μ-b*∫ x, g x ∂μ-a*∫ x, h x ∂μ+μ.real univ*(a*b) := by
    have i₁ : Integrable (fun x => g x*h x) μ := hg.integrable_mul hh
    have i₂ : Integrable (fun x => b*g x) μ := (hg.integrable one_le_two).const_mul b
    have i₃ : Integrable (fun x => a*h x) μ := (hh.integrable one_le_two).const_mul a
    have i₄ : Integrable (fun x => g x*h x-b*g x) μ := i₁.sub i₂
    have i₅ : Integrable (fun x => g x*h x-b*g x-a*h x) μ := i₄.sub i₃
    have h₂ : ∫ x, (g x-a)*(h x-b) ∂μ = ∫ x, (g x*h x-b*g x-a*h x+a*b) ∂μ := integral_congr_ae (ae_of_all _ fun x => by ring)
    rw [h₂,integral_add i₅ (integrable_const _),integral_sub i₄ i₃,integral_sub i₁ i₂,integral_const_mul,integral_const_mul]
    simp
  have g₂ : MemLp g 2 (diffusePart P₀) := g₀.restrict _
  have h₂ : MemLp h 2 (diffusePart P₀) := h₀.restrict _
  have : IsFiniteMeasure (diffusePart P₀) := by unfold diffusePart; infer_instance
  unfold limitCovariance secondLimit firstLimit pointMean
  rw [k₁ g₀,k₁ h₀,k₁ g₁,k₁ h₁,k₁ g₂,k₁ h₂,k₂ g₀ h₀,k₂ g₂ h₂,k₂ g₁ h₁,probReal_univ (μ := P₀),probReal_univ (μ := G)]
  ring

/-- Square integrability does not change if a constant is subtracted. -/
theorem memLp_unshift {μ : Measure S} [IsFiniteMeasure μ] {g : S → ℝ} {a : ℝ} (hg : MemLp (fun x => g x-a) 2 μ) : MemLp g 2 μ :=
  (hg.add (memLp_const a)).ae_eq (ae_of_all _ fun x => sub_add_cancel (g x) a)

/-- **Theorem 1 of the paper** with conditions on the functions minus constants, for example minus their means under the true law. The envelope of these differences is measurable and integrable under the true law and under the base measure. -/
theorem MeanPair.exists_shift [StandardBorelSpace S] [IsProbabilityMeasure P₀] {c : T → ℝ}
    (h : MeanPair s G P₀ F fun t x => f t x-c t) :
    ∃ W : Measure (LInf T), HasLimit s G P₀ F (bridgeProcess s G f) (fun t u => limitCovariance s G P₀ ((diffusePart P₀).real univ) (f t) (f u)) W := by
  obtain ⟨W,hW⟩ := h.exists_limit
  exact ⟨W,(hW.shift h.envelope).covariance fun t u => limitCovariance_shift_eq
      (memLp_unshift (h.square t)) (memLp_unshift (h.square u))
        (memLp_unshift (h.envelope.square t)) (memLp_unshift (h.envelope.square u)) _ _⟩

/-- Processes that agree for almost every data sequence have the same limit. -/
theorem HasLimit.congr_paths [MeasurableEq S] {X Y : (ℕ → S) → ℕ → ProbabilityMeasure S → LInf T} {C : T → T → ℝ} {W : Measure (LInf T)} (h : HasLimit s G P₀ F X C W) (hXY : ∀ᵐ ω ∂Measure.infinitePi (fun _ : ℕ => P₀), X ω = Y ω) : HasLimit s G P₀ F Y C W := by
  refine ⟨h.prob,h.tight,h.values,fun ε hε => (h.probability ε hε).congr fun n => measure_congr ?_,fun hF => ?_⟩
  · filter_upwards [hXY] with ω hω
    change ε < supBL1 _ (X ω) W n ↔ ε < supBL1 _ (Y ω) W n
    rw [hω]
  · filter_upwards [h.almost hF,hXY] with ω h₁ hω
    rwa [← hω]

/-- **Lemma 14.39 of the book** with conditions on the functions minus constants. The center is the center of the book. -/
theorem MeanPair.pitmanYor_bernstein_von_mises_of_atomless [StandardBorelSpace S]
    [IsProbabilityMeasure P₀] {c : T → ℝ} (h : MeanPair s G P₀ F fun t x => f t x-c t)
      (hP : ∀ x, P₀ {x} = 0) :
    ∃ W : Measure (LInf T), HasLimit s G P₀ F (fun ω => centeredProcess f (mixedCenter s G f ω)) (fun t u => (1-s.discount)*cov[f t,f u;P₀]+s.discount*(1-s.discount)*cov[f t,f u;G]
      +s.discount*(1-s.discount)*(∫ x, f t x ∂P₀-∫ x, f t x ∂G)*(∫ x, f u x ∂P₀-∫ x, f u x ∂G)) W := by
  obtain ⟨W,hW⟩ := h.exists_shift
  refine ⟨W,
      (hW.covariance fun t u => limitCovariance_atomless_eq hP (memLp_unshift (h.square t))
        (memLp_unshift (h.square u)) (memLp_unshift (h.envelope.square t))
          (memLp_unshift (h.envelope.square u))).congr_paths ?_⟩
  filter_upwards [Exchangeable.ae_measure_singleton_ne_zero P₀] with ω h₃
  have hω : Function.Injective ω := fun i j hij => by
    by_contra h₄
    exact h₃ i j h₄ hij (hP _)
  refine funext fun n => funext fun P => congrArg toLInf (funext fun t => ?_)
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · rw [sampleCenter_eq_mixedCenter hω hn]

/-- The conditions hold for a nonempty finite class of measurable functions that are square integrable under the true law and under the base measure, with a measurable envelope that is integrable under both laws. -/
theorem MeanPair.finite [Finite T] [Nonempty T] [IsProbabilityMeasure P₀] (s : StickParameters) (hm : ∀ t, Measurable (f t)) (hFm : Measurable F) (hb : ∀ t x, abs (f t x) ≤ F x) (hF₀ : ∀ x, 0 ≤ F x) (hF : Integrable F P₀) (hG' : Integrable F G) (h₀ : ∀ t, MemLp (f t) 2 P₀) (h₁ : ∀ t, MemLp (f t) 2 G) : MeanPair s G P₀ F f := by
  have hf : MeanEnvelope F f G := ⟨hm,hFm,hb,hF₀,hG',h₁⟩
  refine ⟨hf,hF,h₀,?_,fun _ => ?_⟩
  · exact (isDonskerL2_of_finite (finite_range f) (by rintro _ ⟨t,rfl⟩; exact h₀ t)).isDonsker (by rintro _ ⟨t,rfl⟩; exact hm t) hF (by rintro _ ⟨t,rfl⟩; exact hb t)
  · exact (isDonskerL2_of_finite (finite_range _)
      (by rintro _ ⟨t,rfl⟩; exact hf.process_memLp _ t)).isDonsker
        (by rintro _ ⟨t,rfl⟩; exact measurable_cutMean hFm (hm t)) (hf.integrable_cutMean _)
          (by rintro _ ⟨t,rfl⟩ P; exact abs_cutMean_le (hb t) P)

/-- **Corollary 2 (ii)** for one measurable function that is square integrable under the true law and under the base measure, with polynomial bounds for the masses and for the function. -/
theorem exists_single_polynomial [StandardBorelSpace S] [IsProbabilityMeasure P₀]
    (s : StickParameters) {g : S → ℝ} (hm : Measurable g) (h₀ : MemLp g 2 P₀) (h₁ : MemLp g 2 G)
      (x : ℕ → S) (hx : P₀ (range x)ᶜ = 0) {C D a b : ℝ} (hb : 0 ≤ b)
    (h₂ : ∀ j : ℕ, P₀.real {x j} ≤ C*((j : ℝ)+1)^(-a)) (h₃ : ∀ j : ℕ, abs (g (x j)) ≤ D*((j : ℝ)+1)^b) (hab : 2*b+2 < a) :
    ∃ W : Measure (LInf Unit), HasLimit s G P₀ (fun x => abs (g x)) (fun ω => centeredProcess (fun _ => g) (PosteriorArray.sampleMean (fun _ => g) ω)) (fun _ _ => cov[g,g;P₀]) W :=
  (MeanPair.finite (f := fun _ : Unit => g) s (fun _ => hm) (continuous_abs.measurable.comp hm)
      (fun _ _ => le_rfl) (fun _ => abs_nonneg _) (h₀.integrable one_le_two).abs
        (h₁.integrable one_le_two).abs (fun _ => h₀) fun _ =>
          h₁).pitmanYor_bernstein_von_mises_of_polynomial x hx hb h₂ h₃ hab

end NonparametricBayes.MeanPosterior
end
