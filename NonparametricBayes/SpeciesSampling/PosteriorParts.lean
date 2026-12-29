/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import NonparametricBayes.SpeciesSampling.PosteriorSplit

/-! # Uniform bounds for the parts of the scaled sum
Used for GV (2017), Lemma 14.39, p. 471, and Franssen and van der Vaart (2022), Theorem 1. The bounds are uniform over pairs of functions that are close under the true law and whose integrals are close under the Pitman–Yor law. The condition on the integrals is not used when the discount is zero.
-/
open MeasureTheory ProbabilityTheory EmpiricalProcess Set Filter
open scoped ENNReal NNReal Topology
noncomputable section
namespace NonparametricBayes.PosteriorArray
open SpeciesSampling DistinctAverages DirichletAverages RandomMixture OuterTest GammaMoments GammaDomination

theorem lorentzNorm_gammaCell_ne_top (b : ℝ≥0) : lorentzNorm (gammaCell b) 2 ≠ ⊤ := by
  refine LipschitzGaussianization.lorentzNorm_two_ne_top_of_integrable_rpow (r := 3) (by norm_num) ?_
  refine (gammaCell_pow_integrable b 3).congr ((gammaCell_support b).mono fun x hx => ?_)
  change x^3 = |x|^(3 : ℝ)
  rw [abs_of_nonneg hx.1]
  exact_mod_cast (Real.rpow_natCast x 3).symm

variable {S : Type*} [MeasurableSpace S] {s : StickParameters} {G : Measure S} [hG : IsProbabilityMeasure G] {ω : ℕ → S} {T : Type*} {f : T → S → ℝ} {F : S → ℝ} {P₀ : Measure S}

/-- The distance under the true law. -/
def pointGap (P₀ : Measure S) (f : T → S → ℝ) (t u : T) : ℝ := (eLpNorm (f t-f u) 2 P₀).toReal

/-- The distance of the integrals under the Pitman–Yor law, times the square root of the discount. -/
def processGap (s : StickParameters) (G : Measure S) [IsProbabilityMeasure G] (F : S → ℝ) (f : T → S → ℝ) (t u : T) : ℝ :=
  √s.discount*(eLpNorm (cutMean F (f t)-cutMean F (f u)) 2 (baseLaw s G)).toReal

/-- The pairs of close functions. -/
def Close (s : StickParameters) (G : Measure S) [IsProbabilityMeasure G] (P₀ : Measure S) (F : S → ℝ) (f : T → S → ℝ) (δ : ℝ) (t u : T) : Prop :=
  pointGap P₀ f t u < δ ∧ processGap s G F f t u < δ

/-- The condition on the class under the Pitman–Yor law. -/
def ProcessDonsker (s : StickParameters) (G : Measure S) [IsProbabilityMeasure G] (F : S → ℝ) (f : T → S → ℝ) : Prop :=
  0 < s.discount → IsDonskerL2 (baseLaw s G) (range fun t => cutMean F (f t))

theorem Envelope.process_memLp (hf : Envelope F f G) (r : StickParameters) (t : T) : MemLp (cutMean F (f t)) 2 (r.law G) :=
  (hf.memLp_cutMean r).of_le
      (measurable_cutMean hf.envelope_measurable (hf.measurable t)).aestronglyMeasurable
        (ae_of_all _ fun P => by
    rw [Real.norm_eq_abs,Real.norm_eq_abs]
    exact (abs_cutMean_le (hf.bound t) P).trans (le_abs_self _))

theorem mean_le_gap {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ] {g h : X → ℝ} (hg : MemLp g 2 μ) (hh : MemLp h 2 μ) : ∫ x, abs (g x-h x) ∂μ ≤ (eLpNorm (g-h) 2 μ).toReal := by
  have h₁ := hg.sub hh
  have h₂ : eLpNorm (g-h) 1 μ ≤ eLpNorm (g-h) 2 μ := eLpNorm_le_eLpNorm_of_exponent_le (by norm_num)
  rw [eLpNorm_one_eq_lintegral_eNorm h₁.aestronglyMeasurable] at h₂
  have h₃ := ENNReal.toReal_mono h₁.eLpNorm_ne_top h₂
  refine le_trans (le_of_eq ?_) h₃
  exact integral_norm_eq_lintegral_eNorm h₁.aestronglyMeasurable

/-- The distance of the means is small. -/
theorem Envelope.sqrt_discount_le_processGap (hf : Envelope F f G) (t u : T) :
    √s.discount*abs (∫ x, f t x ∂G-∫ x, f u x ∂G) ≤ processGap s G F f t u := by
  let r := withConcentration s s.discount
  have h₁ : ∫ x, f t x ∂G-∫ x, f u x ∂G = ∫ P, (cutMean F (f t) P-cutMean F (f u) P) ∂baseLaw s G := by
    rw [integral_sub ((hf.process_memLp r t).integrable one_le_two)
        ((hf.process_memLp r u).integrable one_le_two),hf.process_mean_eq r t,hf.process_mean_eq r
          u]
  rw [h₁]
  exact mul_le_mul_of_nonneg_left (abs_integral_le_integral_abs.trans (mean_le_gap (hf.process_memLp r t) (hf.process_memLp r u))) (Real.sqrt_nonneg _)

/-- The part from the random measures after the first one. -/
theorem exists_process (hf : Envelope F f G) (hd : ProcessDonsker s G F f) (P₀ : Measure S) {ε : ℝ}
    (he : 0 < ε) : ∃ δ : ℝ, 0 < δ ∧ ∃ B : ℝ≥0∞, B ≠ ⊤ ∧ ∀ δ' ≤ δ, ∀ K : ℕ,
    outerLIntegral ((Measure.pi fun _ : Fin K => baseLaw s G).prod (Measure.pi fun _ : Fin K => gammaCell s.discount.toNNReal))
      (fun z => ⨆ p : {p : T × T // Close s G P₀ F f δ' p.1 p.2}, ‖∑ i, z.2 i*(cutMean F (f p.1.1) (z.1 i)-cutMean F (f p.1.2) (z.1 i)-(∫ x, f p.1.1 x ∂G-∫ x, f p.1.2 x ∂G))‖ₑ) ≤ B+ENNReal.ofReal √K*ENNReal.ofReal ε := by
  let r := withConcentration s s.discount
  rcases s.range.1.eq_or_lt with h₀ | h₀
  · refine ⟨1,one_pos,0,ENNReal.zero_ne_top,fun δ' _ K => ?_⟩
    let A : Set ((Fin K → ProbabilityMeasure S) × (Fin K → ℝ)) := {z | z.2 = 0}
    have hA : MeasurableSet A := measurable_snd (measurableSet_singleton 0)
    have h₂ : ∀ᵐ z ∂((Measure.pi fun _ : Fin K => baseLaw s G).prod (Measure.pi fun _ : Fin K => gammaCell s.discount.toNNReal)), z ∈ A := by
      refine Measure.quasiMeasurePreserving_snd.ae (p := fun w => w = 0) ?_
      refine (ae_all_iff.mpr fun i => (measurePreserving_eval (fun _ : Fin K => gammaCell s.discount.toNNReal) i).quasiMeasurePreserving.ae (p := fun y : ℝ => y = 0) ?_).mono fun w hw => funext hw
      rw [← h₀,Real.toNNReal_zero,gammaCell,ite_eq_left rfl]
      exact (ae_dirac_iff (measurableSet_singleton _)).mpr rfl
    refine (outer_le (W := Aᶜ.indicator fun _ => ⊤) (measurable_const.indicator hA.compl).aemeasurable fun z => ?_).trans ?_
    · by_cases hz : z ∈ A
      · have h₃ : z.2 = 0 := hz
        simp [h₃]
      · rw [indicator_of_mem (s := Aᶜ) hz]
        exact le_top
    · rw [lintegral_indicator hA.compl,setLIntegral_const,show ((Measure.pi fun _ : Fin K => baseLaw s G).prod (Measure.pi fun _ : Fin K => gammaCell s.discount.toNNReal)) Aᶜ = 0 from h₂,mul_zero]
      exact zero_le
  · obtain ⟨δ,hδ,B,hB,h₁⟩ :=
      exists_weighted (P := baseLaw s G) (hd h₀)
        (measurable_cutMean hf.envelope_measurable hf.envelope_measurable).aemeasurable
          (hf.memLp_cutMean r)
      (by rintro _ ⟨t,rfl⟩ P; exact abs_cutMean_le (hf.bound t) P)
        (lorentzNorm_gammaCell_ne_top s.discount.toNNReal) he
    refine ⟨√s.discount*δ,by positivity,B,hB,fun δ' hδ' K => (outerLIntegral_mono fun z => iSup_le fun p => ?_).trans (h₁ K)⟩
    have h₂ := lt_of_lt_of_le p.2.2 hδ'
    have h₃ := lt_of_mul_lt_mul_left h₂ (Real.sqrt_nonneg _)
    have h₄ := (hf.process_memLp r p.1.1).sub (hf.process_memLp r p.1.2)
    refine le_iSup₂_of_le (f := fun (h : ProbabilityMeasure S → ℝ) (_ : h ∈ centeredPairs (baseLaw s G) (range fun t => cutMean F (f t)) δ) => ‖∑ i, z.2 i*h (z.1 i)‖ₑ)
      (fun P => (cutMean F (f p.1.1)-cutMean F (f p.1.2)) P-∫ Q, (cutMean F (f p.1.1)-cutMean F (f p.1.2)) Q ∂baseLaw s G) ⟨_,⟨_,⟨p.1.1,rfl⟩,_,⟨p.1.2,rfl⟩,?_,rfl⟩,rfl⟩ (le_of_eq ?_)
    · rw [← ENNReal.ofReal_toReal h₄.eLpNorm_ne_top]
      exact (ENNReal.ofReal_lt_ofReal_iff hδ).mpr h₃
    · have h₅ : ∫ Q, (cutMean F (f p.1.1)-cutMean F (f p.1.2)) Q ∂baseLaw s G = ∫ x, f p.1.1 x ∂G-∫ x, f p.1.2 x ∂G := by
        rw [← hf.process_mean_eq r p.1.1,← hf.process_mean_eq r p.1.2]
        exact integral_sub ((hf.process_memLp r p.1.1).integrable one_le_two) ((hf.process_memLp r p.1.2).integrable one_le_two)
      rw [h₅]
      rfl

/-- The part from the first random measure. -/
theorem lintegral_prod_gammaCell_ne_top (hf : Envelope F f G) (r : StickParameters) (b : ℝ≥0) :
    ∫⁻ z : ℝ × ProbabilityMeasure S,
      ‖z.1*(2*(cutMean F F z.2+∫ x, F x ∂G))‖ₑ ∂(gammaCell b).prod (r.law G) ≠ ⊤ := by
  have h₁ : Integrable (fun P : ProbabilityMeasure S => 2*(cutMean F F P+∫ x, F x ∂G)) (r.law G) :=
      (((hf.memLp_cutMean r).integrable one_le_two).add (integrable_const _)).const_mul 2
  have h₂ : Integrable (fun x : ℝ => x) (gammaCell b) := (gamma_memLp b).integrable one_le_two
  exact (h₂.mul_prod h₁).2.ne

end NonparametricBayes.PosteriorArray
end
