/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import NonparametricBayes.SpeciesSampling.PosteriorForms
import EmpiricalProcess.Donsker.CharacterizationSufficiency

/-! # Brackets for integrals under the Pitman–Yor process
The last claim of GV (2017), Lemma 14.39, p. 471, for bracketing. Brackets for a class under the base measure give brackets for the integrals of the class under the Pitman–Yor law, of no larger size. So a class with finite bracketing integrals under the true law and the base measure satisfies the conditions of the Bernstein–von Mises theorem.
-/
open MeasureTheory ProbabilityTheory EmpiricalProcess Set Filter
open scoped ENNReal NNReal Topology
noncomputable section
namespace NonparametricBayes.PosteriorArray
open SpeciesSampling DistinctAverages DirichletAverages RandomMixture BridgeLimit EmpiricalProcess.CubeRoot

variable {S : Type*} [MeasurableSpace S] {s : StickParameters} {G : Measure S} [hG : IsProbabilityMeasure G] {T : Type*} {f : T → S → ℝ} {F : S → ℝ} {P₀ : Measure S}

theorem cutMean_square_le {h : S → ℝ} (hh : Measurable h) (P : ProbabilityMeasure S) : ‖cutMean F h P‖ₑ^2 ≤ ∫⁻ x, ‖h x‖ₑ^2 ∂(P : Measure S) := by
  have h₁ : ‖cutMean F h P‖ₑ ≤ eLpNorm h 2 (P : Measure S) := by
    by_cases hi : Integrable F (P : Measure S)
    · rw [cutMean_eq_atMeasure hi]
      refine (eNorm_integral_le_lintegral_eNorm _).trans ?_
      rw [← eLpNorm_one_eq_lintegral_eNorm hh.aestronglyMeasurable]
      exact eLpNorm_le_eLpNorm_of_exponent_le one_le_two
    · rw [cutMean_eq_zero hi,eNorm_zero]
      exact zero_le
  refine (pow_le_pow_left h₁ 2).trans (le_of_eq ?_)
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top hh.aestronglyMeasurable,← ENNReal.rpow_natCast,← ENNReal.rpow_mul]
  simp

theorem process_lintegral {h : S → ℝ≥0∞} (hh : Measurable h) : ∫⁻ P, ∫⁻ x, h x ∂(P : Measure S) ∂s.law G = ∫⁻ x, h x ∂G := by
  conv_rhs => rw [← process_draw_eq (s := s) (G := G)]
  exact (Measure.lintegral_bind (sampleOnce S).aemeasurable hh.aemeasurable).symm

/-- Integrals under the process have a norm that is at most the norm under the base measure. -/
theorem cutMean_norm_le {h : S → ℝ} (hF : Measurable F) (hh : Measurable h) : eLpNorm (cutMean F h) 2 (s.law G) ≤ eLpNorm h 2 G := by
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top hh.aestronglyMeasurable,eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top (measurable_cutMean hF hh).aestronglyMeasurable]
  refine ENNReal.rpow_le_rpow ?_ (by positivity)
  simp only [ENNReal.toReal_ofNat,ENNReal.rpow_ofNat]
  refine (lintegral_mono fun P => cutMean_square_le hh P).trans (le_of_eq ?_)
  exact process_lintegral (hh.eNorm.pow_const 2)

/-- The bracketing numbers do not increase. -/
theorem l2BracketingNumber_law_le_l2BracketingNumber_range (hf : Envelope F f G) (ε : ℝ≥0∞) :
    l2BracketingNumber (s.law G) ε (range fun t => cutMean F (f t)) ≤
      l2BracketingNumber G ε (range f) := by
  refine le_iInf₂ fun n ⟨b,hb,hc⟩ => iInf₂_le_of_le n ?_ le_rfl
  let l (i : Fin n) (x : S) : ℝ := max (-F x) (min (F x) ((b i).1 x))
  let u (i : Fin n) (x : S) : ℝ := max (-F x) (min (F x) ((b i).2 x))
  have hF := hf.envelope_measurable
  have ml (i : Fin n) : Measurable (l i) := hF.neg.max (hF.min (hb i).1.1)
  have mu (i : Fin n) : Measurable (u i) := hF.neg.max (hF.min (hb i).1.2.1)
  have hle (i : Fin n) (x : S) : l i x ≤ u i x := max_le_max le_rfl (min_le_min le_rfl ((hb i).2.1 x))
  have hbd (v : ℝ) (x : S) : abs (max (-F x) (min (F x) v)) ≤ F x := abs_le.mpr ⟨le_max_left _ _,max_le (by linarith [hf.nonneg x]) (min_le_left _ _)⟩
  have bl (i : Fin n) (x : S) : abs (l i x) ≤ F x := hbd _ x
  have bu (i : Fin n) (x : S) : abs (u i x) ≤ F x := hbd _ x
  have hl {h : S → ℝ} (h₁ : Measurable h) (h₂ : ∀ x, abs (h x) ≤ F x) :
      MemLp (cutMean F h) 2 (s.law G) :=
        (hf.memLp_cutMean s).of_le (measurable_cutMean hF h₁).aestronglyMeasurable
          (ae_of_all _ fun P => by
    rw [Real.norm_eq_abs,Real.norm_eq_abs]
    exact (abs_cutMean_le h₂ P).trans (le_abs_self _))
  have hi {h : S → ℝ} (h₁ : Measurable h) (h₂ : ∀ x, abs (h x) ≤ F x) {P : ProbabilityMeasure S} (hP : Integrable F (P : Measure S)) : Integrable h (P : Measure S) := hP.mono' h₁.aestronglyMeasurable (ae_of_all _ h₂)
  have hmono {g h : S → ℝ} (g₁ : Measurable g) (g₂ : ∀ x, abs (g x) ≤ F x) (h₁ : Measurable h) (h₂ : ∀ x, abs (h x) ≤ F x) (hgh : ∀ x, g x ≤ h x) : cutMean F g ≤ cutMean F h := fun P => by
    by_cases hP : Integrable F (P : Measure S)
    · rw [cutMean_eq_atMeasure hP,cutMean_eq_atMeasure hP]
      exact integral_mono (hi g₁ g₂ hP) (hi h₁ h₂ hP) hgh
    · rw [cutMean_eq_zero hP,cutMean_eq_zero hP]
  refine ⟨fun i => (cutMean F (l i),cutMean F (u i)),fun i => ⟨⟨measurable_cutMean hF (ml i),measurable_cutMean hF (mu i),hl (ml i) (bl i),hl (mu i) (bu i)⟩,hmono (ml i) (bl i) (mu i) (bu i) (hle i),?_⟩,?_⟩
  · refine lt_of_le_of_lt ?_ (hb i).2.2
    have h₁ : cutMean F (u i)-cutMean F (l i) = cutMean F (u i-l i) := by
      funext P
      by_cases hP : Integrable F (P : Measure S)
      · rw [Pi.sub_apply,cutMean_eq_atMeasure hP,cutMean_eq_atMeasure hP,cutMean_eq_atMeasure hP]
        exact (integral_sub (hi (mu i) (bu i) hP) (hi (ml i) (bl i) hP)).symm
      · rw [Pi.sub_apply,cutMean_eq_zero hP,cutMean_eq_zero hP,cutMean_eq_zero hP,sub_zero]
    change eLpNorm (cutMean F (u i)-cutMean F (l i)) 2 (s.law G) ≤ eLpNorm ((b i).2-(b i).1) 2 G
    rw [h₁]
    refine (cutMean_norm_le hF ((mu i).sub (ml i))).trans (eLpNorm_mono ((mu i).sub (ml i)).aestronglyMeasurable fun x => ?_)
    have h₂ : 0 ≤ u i x-l i x := sub_nonneg.mpr (hle i x)
    have h₃ : (b i).1 x ≤ (b i).2 x := (hb i).2.1 x
    rw [Pi.sub_apply,Pi.sub_apply,Real.norm_of_nonneg h₂,Real.norm_of_nonneg (sub_nonneg.mpr h₃)]
    have h₄ := abs_max_sub_max_le_abs (min (F x) ((b i).2 x)) (min (F x) ((b i).1 x)) (-F x)
    have h₅ := abs_min_sub_min_le_max (F x) ((b i).2 x) (F x) ((b i).1 x)
    rw [sub_self,abs_zero,max_eq_right (abs_nonneg _),abs_of_nonneg (sub_nonneg.mpr h₃)] at h₅
    refine le_trans ?_ h₅
    refine (le_abs_self _).trans (le_trans (le_of_eq ?_) h₄)
    unfold u l
    rw [max_comm (-F x),max_comm (-F x)]
  · rintro _ ⟨t,rfl⟩
    obtain ⟨i,h₁,h₂⟩ := hc (f t) ⟨t,rfl⟩
    have h₃ (x : S) : max (-F x) (min (F x) (f t x)) = f t x := by
      have := abs_le.mp (hf.bound t x)
      rw [min_eq_right this.2,max_eq_right this.1]
    refine ⟨i,hmono (ml i) (bl i) (hf.measurable t) (hf.bound t) fun x => ?_,hmono (hf.measurable t) (hf.bound t) (mu i) (bu i) fun x => ?_⟩
    · rw [← h₃ x]
      exact max_le_max le_rfl (min_le_min le_rfl (h₁ x))
    · rw [← h₃ x]
      exact max_le_max le_rfl (min_le_min le_rfl (h₂ x))

/-- Finite bracketing integrals give the conditions of the theorem. -/
theorem exists_bracketing_pair [IsProbabilityMeasure P₀] (hm : ∀ t, Measurable (f t))
    (h₀ : l2BracketingIntegral P₀ 1 (range f) ≠ ⊤) (h₁ : l2BracketingIntegral G 1 (range f) ≠ ⊤) :
      ∃ F, DonskerPair s G P₀ F f := by
  obtain ⟨F₀,m₀,n₀,l₀,b₀⟩ := exists_envelope_of_l2BracketingIntegral_ne_top h₀
  obtain ⟨F₁,m₁,n₁,l₁,b₁⟩ := exists_envelope_of_l2BracketingIntegral_ne_top h₁
  let F (x : S) := min (F₀ x) (F₁ x)
  have hF : Measurable F := m₀.min m₁
  have hF₀ (x : S) : 0 ≤ F x := le_min (n₀ x) (n₁ x)
  have hG : MemLp F 2 G := l₁.of_le hF.aestronglyMeasurable (ae_of_all _ fun x => by
    rw [Real.norm_of_nonneg (hF₀ x),Real.norm_of_nonneg (n₁ x)]
    exact min_le_right _ _)
  have hP : MemLp F 2 P₀ := l₀.of_le hF.aestronglyMeasurable (ae_of_all _ fun x => by
    rw [Real.norm_of_nonneg (hF₀ x),Real.norm_of_nonneg (n₀ x)]
    exact min_le_left _ _)
  have he : Envelope F f G := ⟨hm,hF,fun t x => le_min (b₀ _ ⟨t,rfl⟩ x) (b₁ _ ⟨t,rfl⟩ x),hF₀,hG⟩
  refine ⟨F,he,hP,isDonsker_of_l2BracketingIntegral (by rintro _ ⟨t,rfl⟩; exact hm t) h₀,fun _ => isDonsker_of_l2BracketingIntegral (by rintro _ ⟨t,rfl⟩; exact measurable_cutMean hF (hm t)) ?_⟩
  exact ne_top_of_le_ne_top h₁
      (lintegral_mono fun ε => entropyIntegrand_mono
        (l2BracketingNumber_law_le_l2BracketingNumber_range he _))

end NonparametricBayes.PosteriorArray
end
