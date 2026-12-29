/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import NonparametricBayes.SpeciesSampling.PosteriorBridge
import NonparametricBayes.SpeciesSampling.PosteriorEquicontinuity
import NonparametricBayes.SpeciesSampling.ProcessBrackets
import NonparametricBayes.SpeciesSampling.TailOscillation

/-! # The Pitman–Yor posterior with an integrable envelope
Used for Franssen and van der Vaart (2022), Theorem 1. The bounds for the oscillation of the scaled sum are extended to classes whose envelope is integrable under the base measure. Only the functions themselves are square integrable.
-/
open MeasureTheory ProbabilityTheory EmpiricalProcess Set Filter
open scoped ENNReal NNReal Topology
noncomputable section
namespace NonparametricBayes.MeanPosterior
open PosteriorArray SpeciesSampling DistinctAverages DirichletAverages RandomMixture OuterTest GammaMoments GammaDomination

variable {S : Type*} [MeasurableSpace S] {s : StickParameters} {G : Measure S} [hG : IsProbabilityMeasure G] {ω : ℕ → S} {T : Type*} {f : T → S → ℝ} {F : S → ℝ} {P₀ : Measure S}

/-- Conditions on the class of functions. The envelope is integrable, and the functions are square integrable. -/
structure MeanEnvelope (F : S → ℝ) (f : T → S → ℝ) (G : Measure S) : Prop where
  measurable : ∀ t, Measurable (f t)
  envelope_measurable : Measurable F
  bound : ∀ t x, abs (f t x) ≤ F x
  nonneg : ∀ x, 0 ≤ F x
  integrable : Integrable F G
  square : ∀ t, MemLp (f t) 2 G

theorem MeanEnvelope.process_mean_eq (h : MeanEnvelope F f G) (r : StickParameters) (t : T) : ∫ P,
    cutMean F (f t) P ∂r.law G = ∫ x, f t x ∂G :=
  (integral_congr_ae (cutMean_ae (process_integrable r G (h.integrable)) _)).trans
      (SpeciesSampling.process_mean_eq r G ((h.square t).integrable one_le_two))

theorem MeanEnvelope.process_memLp (hf : MeanEnvelope F f G) (r : StickParameters) (t : T) : MemLp (cutMean F (f t)) 2 (r.law G) :=
  (memLp_congr_ae (cutMean_ae (process_integrable r G hf.integrable) _)).mpr (SpeciesSampling.process_memLp r G (hf.measurable t) (hf.square t))

/-- The integral of the envelope is integrable under the Pitman–Yor law. -/
theorem MeanEnvelope.integrable_cutMean (hf : MeanEnvelope F f G) (r : StickParameters) :
    Integrable (cutMean F F) (r.law G) := by
  refine ⟨(measurable_cutMean hf.envelope_measurable hf.envelope_measurable).aestronglyMeasurable,?_⟩
  have h : ∫⁻ P, ‖cutMean F F P‖ₑ ∂r.law G ≤ ∫⁻ P : ProbabilityMeasure S, ∫⁻ x, ‖F x‖ₑ ∂(P : Measure S) ∂r.law G := by
    refine lintegral_mono fun P => ?_
    by_cases hi : Integrable F (P : Measure S)
    · rw [cutMean_eq_atMeasure hi]
      exact eNorm_integral_le_lintegral_eNorm _
    · rw [cutMean_eq_zero hi,eNorm_zero]
      exact zero_le
  refine h.trans_lt ?_
  rw [process_lintegral hf.envelope_measurable.eNorm]
  exact hf.integrable.2

/-- The center of the array is the center of the posterior distribution. -/
theorem center_eq (hf : MeanEnvelope F f G) {n : ℕ} (hn : 0 < n) (t : T) : DirichletAverages.center (shapes s ω) (laws s G ω) (fun P t => cutMean F (f t) P) n t = posteriorCenter s G (f t) (prefixSample n ω) := by
  have hK := distinctCount_pos hn (prefixSample n ω)
  have h₁ := sum_cells s G ω (fun b ρ => (b : ℝ)*∫ P, cutMean F (f t) P ∂ρ) n
  have h₂ : ∑ i, (shapes s ω n i : ℝ) = s.concentration+n := by
    have h := cellShape_sum s hn (prefixSample n ω)
    rw [NNReal.coe_sum] at h
    exact (Equiv.sum_comp finSumFinEquiv.symm fun i => (cellShape s (prefixSample n ω) i : ℝ)).trans h
  have h₃ (k : Fin (distinctCount (prefixSample n ω))) : ∫ P, cutMean F (f t) P ∂processLaw s G k = ∫ x, f t x ∂G := by
    unfold processLaw
    split_ifs <;> exact hf.process_mean_eq _ t
  have h₄ (y : S) :=
      integral_dirac_pointMass_eq hf.envelope_measurable (hf.measurable t) (u := fun x => x)
        measurable_id y
  simp only [h₃,h₄] at h₁
  unfold DirichletAverages.center posteriorCenter
  rw [h₁,h₂,← Finset.sum_mul,processShape_sum s hK]
  refine congrArg (fun z => (z+(s.concentration+distinctCount (prefixSample n ω)*s.discount)*∫ x, f t x ∂G)/(s.concentration+n)) ?_
  exact observationShape_sum s (prefixSample n ω) (f t)

theorem ae_fst_nonneg_and_integrable_snd (hf : MeanEnvelope F f G) (n : ℕ) :
    ∀ᵐ x ∂rowLaw (shapes s ω) (laws s G ω) n, ∀ i, 0 ≤ (x i).1 ∧
      Integrable F ((x i).2 : Measure S) := by
  refine ae_all_iff.mpr fun i => ?_
  have h₁ : ∀ᵐ P : ProbabilityMeasure S ∂laws s G ω n i, Integrable F (P : Measure S) := by
    refine law_cases (p := fun ρ => ∀ᵐ P : ProbabilityMeasure S ∂ρ, Integrable F (P : Measure S)) (fun y => ?_) (fun r => process_integrable r G (hf.integrable)) n i
    refine (ae_dirac_iff (measurableSet_integrable hf.envelope_measurable)).mpr ?_
    exact integrable_dirac' hf.envelope_measurable.stronglyMeasurable (by finiteness)
  have h₂ : ∀ᵐ z ∂(gammaCell (shapes s ω n i)).prod (laws s G ω n i), 0 ≤ z.1 ∧ Integrable F (z.2 : Measure S) :=
    (Measure.quasiMeasurePreserving_fst.ae ((gammaCell_support _).mono fun _ h => h.1)).and (Measure.quasiMeasurePreserving_snd.ae h₁)
  exact (measurePreserving_eval (fun i => (gammaCell (shapes s ω n i)).prod (laws s G ω n i)) i).quasiMeasurePreserving.ae h₂

/-- The integral under the random measure is a weighted average. -/
theorem cutMean_eq (hf : MeanEnvelope F f G) {n : ℕ} (hn : 0 < n)
    {x : Fin (size ω n) → ℝ × ProbabilityMeasure S}
      (hx : ∀ i, 0 ≤ (x i).1 ∧ Integrable F ((x i).2 : Measure S)) (hs : 0 < ∑ i, (x i).1) (t : T) :
    cutMean F (f t) (assemble G ω n x) = (∑ i, (x i).1*cutMean F (f t) (x i).2)/∑ i, (x i).1 := by
  have : Nonempty (Fin n ⊕ Fin (distinctCount (prefixSample n ω))) := ⟨Sum.inl ⟨0,hn⟩⟩
  let e : Fin n ⊕ Fin (distinctCount (prefixSample n ω)) ≃ Fin (size ω n) := finSumFinEquiv
  have h₁ : ∑ j, (x (e j)).1 = ∑ i, (x i).1 := Equiv.sum_comp e fun i => (x i).1
  have h₂ : assemble G ω n x = mixture (proportions fun i => (x (e i)).1,fun i => (x (e i)).2) := assemble_eq G ω hn x
  have h₃ : (proportions fun i => (x (e i)).1) = fun i => (x (e i)).1/∑ i, (x i).1 := funext fun i => congrArg ((x (e i)).1/·) h₁
  rw [h₂,h₃,
      cutMean_eq_sum (F := F) (fun i => div_nonneg (hx _).1 hs.le)
        (by rw [← Finset.sum_div,h₁,div_self hs.ne']) (fun i => (hx _).2) (hf.measurable t)
          (hf.bound t)]
  rw [Finset.sum_div]
  refine Eq.trans (Finset.sum_congr rfl fun i _ => div_mul_eq_mul_div (x (e i)).1 (∑ i, (x i).1) (cutMean F (f t) (x (e i)).2)) ?_
  exact Equiv.sum_comp e fun i => (x i).1*cutMean F (f t) (x i).2/∑ i, (x i).1

/-- The distance of the means is small. -/
theorem MeanEnvelope.sqrt_discount_le_processGap (hf : MeanEnvelope F f G) (t u : T) :
    √s.discount*abs (∫ x, f t x ∂G-∫ x, f u x ∂G) ≤ processGap s G F f t u := by
  let r := withConcentration s s.discount
  have h₁ : ∫ x, f t x ∂G-∫ x, f u x ∂G = ∫ P, (cutMean F (f t) P-cutMean F (f u) P) ∂baseLaw s G := by
    rw [integral_sub ((hf.process_memLp r t).integrable one_le_two)
        ((hf.process_memLp r u).integrable one_le_two),hf.process_mean_eq r t,hf.process_mean_eq r
          u]
  rw [h₁]
  exact mul_le_mul_of_nonneg_left (abs_integral_le_integral_abs.trans (mean_le_gap (hf.process_memLp r t) (hf.process_memLp r u))) (Real.sqrt_nonneg _)

/-- The part from the random measures after the first one. -/
theorem exists_process (hf : MeanEnvelope F f G) (hd : ProcessDonsker s G F f) (P₀ : Measure S)
    {ε : ℝ} (he : 0 < ε) : ∃ δ : ℝ, 0 < δ ∧ ∃ B : ℝ≥0∞, B ≠ ⊤ ∧ ∀ δ' ≤ δ, ∀ K : ℕ,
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
      exists_weighted_tail (P := baseLaw s G) (hd h₀)
        (measurable_cutMean hf.envelope_measurable hf.envelope_measurable).aemeasurable
          (hf.integrable_cutMean r)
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
theorem lintegral_prod_gammaCell_ne_top (hf : MeanEnvelope F f G) (r : StickParameters) (b : ℝ≥0) :
    ∫⁻ z : ℝ × ProbabilityMeasure S,
      ‖z.1*(2*(cutMean F F z.2+∫ x, F x ∂G))‖ₑ ∂(gammaCell b).prod (r.law G) ≠ ⊤ := by
  have h₁ : Integrable (fun P : ProbabilityMeasure S => 2*(cutMean F F P+∫ x, F x ∂G)) (r.law G) :=
      (((hf.integrable_cutMean r)).add (integrable_const _)).const_mul 2
  have h₂ : Integrable (fun x : ℝ => x) (gammaCell b) := (gamma_memLp b).integrable one_le_two
  exact (h₂.mul_prod h₁).2.ne

theorem MeanEnvelope.center_eq (hf : MeanEnvelope F f G) {n : ℕ} (hn : 0 < n) (t u : T) :
    (∑ i : Fin n, (observationShape s (prefixSample n ω) i : ℝ)+∑ k : Fin (distinctCount (prefixSample n ω)), (processShape s k : ℝ))*centerGap s G F f ω n t u =
      ∑ i : Fin n, (observationShape s (prefixSample n ω) i : ℝ)*(f t (ω i)-f u (ω i))+meanGap G f t u*∑ k : Fin (distinctCount (prefixSample n ω)), (processShape s k : ℝ) := by
  have h₁ (t : T) : (s.concentration+n)*DirichletAverages.center (shapes s ω) (laws s G ω) (fun P t => cutMean F (f t) P) n t =
      ∑ i : Fin n, (observationShape s (prefixSample n ω) i : ℝ)*f t (ω i)+(∑ k : Fin (distinctCount (prefixSample n ω)), (processShape s k : ℝ))*∫ x, f t x ∂G := by
    have h₂ : ∑ i, (shapes s ω n i : ℝ) = s.concentration+n := by
      rw [sum_index]
      simp only [shapes_eq_observationShape,shapes_eq_processShape]
      exact sum_eq_concentration_add s hn
    unfold DirichletAverages.center
    rw [h₂,mul_div_cancel₀ _ (total_pos s hn).ne',sum_index,Finset.sum_mul]
    simp only
        [shapes_eq_observationShape,shapes_eq_processShape,laws_eq_dirac_pointMass,
          laws_eq_processLaw]
    refine congrArg₂ (·+·) (Finset.sum_congr rfl fun i _ => ?_) (Finset.sum_congr rfl fun k _ => ?_)
    · exact congrArg _
        (integral_dirac_pointMass_eq hf.envelope_measurable (hf.measurable t) (u := fun x => x)
          measurable_id _)
    · refine congrArg _ ?_
      unfold processLaw
      split_ifs <;> exact hf.process_mean_eq _ t
  rw [sum_eq_concentration_add s hn]
  unfold centerGap meanGap
  rw [mul_sub,h₁,h₁]
  simp only [mul_sub,Finset.sum_sub_distrib]
  ring

/-- The difference of two centers is small for close functions. -/
theorem MeanEnvelope.centerGap_le (hf : MeanEnvelope F f G) {n : ℕ} (hn : 0 < n) (hM : 2*abs s.concentration ≤ n) (t u : T) :
    abs (centerGap s G F f ω n t u) ≤ 2*((∑ i ∈ Finset.range n, abs (f t (ω i)-f u (ω i)))/n)+2*(abs (meanGap G f t u)*(abs s.concentration/n+s.discount)) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have h₁ := hf.center_eq (s := s) (ω := ω) hn t u
  rw [sum_eq_concentration_add s hn] at h₁
  have h₂ : (n : ℝ)/2 ≤ s.concentration+n := by linarith [neg_abs_le s.concentration]
  obtain ⟨h₃,h₄⟩ := sum_nonneg_and_sum_le (ω := ω) s hn
  have h₅ : abs (∑ i : Fin n, (observationShape s (prefixSample n ω) i : ℝ)*(f t (ω i)-f u (ω i))) ≤ ∑ i ∈ Finset.range n, abs (f t (ω i)-f u (ω i)) := by
    rw [Finset.sum_range]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [abs_mul,abs_of_nonneg (NNReal.coe_nonneg _)]
    exact mul_le_of_le_one_left (abs_nonneg _) (by exact_mod_cast point_shape_le s n i)
  have h₆ : (n : ℝ)/2*abs (centerGap s G F f ω n t u) ≤ ∑ i ∈ Finset.range n, abs (f t (ω i)-f u (ω i))+abs (meanGap G f t u)*(abs s.concentration+n*s.discount) := by
    refine (mul_le_mul_of_nonneg_right h₂ (abs_nonneg _)).trans ?_
    rw [← abs_of_pos (total_pos s hn),← abs_mul,h₁]
    refine (abs_add_le _ _).trans (add_le_add h₅ ?_)
    rw [abs_mul,abs_of_nonneg h₃]
    exact mul_le_mul_of_nonneg_left h₄ (abs_nonneg _)
  have h₇ : 2*((∑ i ∈ Finset.range n, abs (f t (ω i)-f u (ω i)))/n)+2*(abs (meanGap G f t u)*(abs s.concentration/n+s.discount)) = (∑ i ∈ Finset.range n, abs (f t (ω i)-f u (ω i))+abs (meanGap G f t u)*(abs s.concentration+n*s.discount))/(n/2) := by
    field_simp
  rw [h₇,le_div_iff₀ (by positivity),mul_comm]
  exact h₆

/-- The parts of the difference of two scaled sums. -/
theorem sqrt_mul_scaledSum_eq (hf : MeanEnvelope F f G) {n : ℕ} (hn : 0 < n)
    {x : Fin (size ω n) → ℝ × ProbabilityMeasure S}
      (hx : ∀ i : Fin n, (x (pointIndex ω n i)).2 = pointMass (ω i)) (t u : T) :
    √(n : ℝ)*(scaledSum (shapes s ω) (laws s G ω) (fun P t => cutMean F (f t) P) n x t-scaledSum (shapes s ω) (laws s G ω) (fun P t => cutMean F (f t) P) n x u) =
      ∑ i : Fin n, ((x (pointIndex ω n i)).1-observationShape s (prefixSample n ω) i)*(f t (ω i)-f u (ω i)-(∫ x, f t x ∂P₀-∫ x, f u x ∂P₀))
      +(x (processIndex ω n ⟨0,distinctCount_pos hn _⟩)).1*(cutMean F (f t) (x (processIndex ω n ⟨0,distinctCount_pos hn _⟩)).2-cutMean F (f u) (x (processIndex ω n ⟨0,distinctCount_pos hn _⟩)).2-meanGap G f t u)
      +∑ j : Fin (distinctCount (prefixSample n ω)-1), (x (processIndex ω n ⟨j+1,by omega⟩)).1*(cutMean F (f t) (x (processIndex ω n ⟨j+1,by omega⟩)).2-cutMean F (f u) (x (processIndex ω n ⟨j+1,by omega⟩)).2-meanGap G f t u)
      +(∫ x, f t x ∂P₀-∫ x, f u x ∂P₀-centerGap s G F f ω n t u)*(∑ i : Fin n, (x (pointIndex ω n i)).1-∑ i : Fin n, (observationShape s (prefixSample n ω) i : ℝ))
      +(meanGap G f t u-centerGap s G F f ω n t u)*(∑ k, (x (processIndex ω n k)).1-∑ k : Fin (distinctCount (prefixSample n ω)), (processShape s k : ℝ)) := by
  have hn' : √(n : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (by exact_mod_cast hn)).ne'
  rw [← centered_split_eq (distinctCount_pos hn (prefixSample n ω))
      (fun i => (x (pointIndex ω n i)).1) (fun i => (observationShape s (prefixSample n ω) i : ℝ))
        (fun i => f t (ω i)-f u (ω i)) (fun k => (x (processIndex ω n k)).1)
    (fun k => (processShape s k : ℝ))
      (fun k => cutMean F (f t) (x (processIndex ω n k)).2-cutMean F (f u)
        (x (processIndex ω n k)).2) (∫ x, f t x ∂P₀-∫ x, f u x ∂P₀) (meanGap G f t u)
          (centerGap s G F f ω n t u) (hf.center_eq hn t u)]
  unfold scaledSum
  rw [← mul_sub,mul_inv_cancel_left₀ hn',← Finset.sum_sub_distrib,sum_index]
  refine congrArg₂ (·+·) (Finset.sum_congr rfl fun i _ => ?_) (Finset.sum_congr rfl fun k _ => ?_)
  · rw [hx i]
    beta_reduce
    rw [SpeciesSampling.cutMean_eq hf.envelope_measurable (hf.measurable t),
        SpeciesSampling.cutMean_eq hf.envelope_measurable (hf.measurable u)]
    unfold centerGap
    ring
  · unfold centerGap
    ring

omit hG in
theorem MeanEnvelope.abs_cutMean_le (hf : MeanEnvelope F f G) (P : ProbabilityMeasure S) (t u : T) :
    abs (cutMean F (f t) P-cutMean F (f u) P-meanGap G f t u) ≤ 2*(cutMean F F P+∫ x, F x ∂G) := by
  have h₁ (t : T) := SpeciesSampling.abs_cutMean_le (hf.bound t) P
  have h₂ (t : T) : abs (∫ x, f t x ∂G) ≤ ∫ x, F x ∂G := norm_integral_le_of_norm_le (f := f t) (hf.integrable) (ae_of_all _ (hf.bound t))
  have a₁ := abs_le.mp (h₁ t)
  have a₂ := abs_le.mp (h₁ u)
  have a₃ := abs_le.mp (h₂ t)
  have a₄ := abs_le.mp (h₂ u)
  unfold meanGap
  rw [abs_le]
  constructor <;> linarith [a₁.1,a₁.2,a₂.1,a₂.2,a₃.1,a₃.2,a₄.1,a₄.2]

/-- The outer probability of a large difference for close functions, for one number of observations. -/
theorem deviation_le [StandardBorelSpace S] (hf : MeanEnvelope F f G) {n : ℕ} (hn : 0 < n)
    {δ ε U₁ U₂ : ℝ}
    (h₁ : ∀ t u, Close s G P₀ F f δ t u → abs (∫ x, f t x ∂P₀-∫ x, f u x ∂P₀-centerGap s G F f ω n t u) ≤ U₁)
    (h₂ : ∀ t u, Close s G P₀ F f δ t u → abs (meanGap G f t u-centerGap s G F f ω n t u) ≤ U₂) :
    ENNReal.ofReal (√(n : ℝ)*ε)*rowLaw (shapes s ω) (laws s G ω) n {x | ∃ t u, Close s G P₀ F f δ t u ∧ ε < abs (scaledSum (shapes s ω) (laws s G ω) (fun P t => cutMean F (f t) P) n x t-scaledSum (shapes s ω) (laws s G ω) (fun P t => cutMean F (f t) P) n x u)} ≤
      ∫⁻ x, supSum (pointValue P₀ f ω δ n) (fun i => x i-1) ∂(Measure.pi fun _ : Fin n => gammaCell 1)+firstMean s G F
      +outerLIntegral ((Measure.pi fun _ : Fin (distinctCount (prefixSample n ω)-1) => baseLaw s G).prod (Measure.pi fun _ : Fin (distinctCount (prefixSample n ω)-1) => gammaCell s.discount.toNNReal)) (processSup s G P₀ F f δ (distinctCount (prefixSample n ω)-1))
      +ENNReal.ofReal U₁*ENNReal.ofReal √n+ENNReal.ofReal U₂*ENNReal.ofReal √(abs s.concentration+n*s.discount) := by
  have hn' : (0 : ℝ) < √(n : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast hn)
  let K := distinctCount (prefixSample n ω)
  have hK : 0 < K := distinctCount_pos hn _
  let μ := rowLaw (shapes s ω) (laws s G ω) n
  let ν := (Measure.pi fun _ : Fin (K-1) => baseLaw s G).prod (Measure.pi fun _ : Fin (K-1) => gammaCell s.discount.toNNReal)
  let a (i : Fin n) := observationShape s (prefixSample n ω) i
  let b (k : Fin K) := processShape s k
  let A₁ (w : Fin n → ℝ) : ℝ≥0∞ := supSum (pointValue P₀ f ω δ n) fun i => w i-a i
  let A₂ (z : ℝ × ProbabilityMeasure S) : ℝ≥0∞ := ‖z.1*(2*(cutMean F F z.2+∫ x, F x ∂G))‖ₑ
  let A₃ := measurableCover ν (processSup s G P₀ F f δ (K-1))
  let A₄ (w : Fin n → ℝ) : ℝ≥0∞ := ‖∑ i, w i-∑ i, (a i : ℝ)‖ₑ
  let A₅ (w : Fin K → ℝ) : ℝ≥0∞ := ‖∑ i, w i-∑ i, (b i : ℝ)‖ₑ
  have m₁ : Measurable A₁ := (measurable_supSum _).comp (by fun_prop)
  have hF := measurable_cutMean hf.envelope_measurable hf.envelope_measurable
  have m₂ : Measurable A₂ := by unfold A₂; fun_prop
  have m₃ : Measurable A₃ := measurable_measurableCover _ _
  have m₄ : Measurable A₄ := by unfold A₄; fun_prop
  have m₅ : Measurable A₅ := by unfold A₅; fun_prop
  have q₁ := measurePreserving_point_weights s G ω n
  have q₂ := measurePreserving_rowLaw s G ω hK
  have q₃ := measurePreserving_other_processes s G ω n
  have q₅ := measurePreserving_process_weights s G ω n
  let r₁ (x : Fin (size ω n) → ℝ × ProbabilityMeasure S) (i : Fin n) := (x (pointIndex ω n i)).1
  let r₂ (x : Fin (size ω n) → ℝ × ProbabilityMeasure S) := x (processIndex ω n ⟨0,hK⟩)
  let r₃ (x : Fin (size ω n) → ℝ × ProbabilityMeasure S) := (fun j : Fin (K-1) => (x (processIndex ω n ⟨j+1,by omega⟩)).2,fun j : Fin (K-1) => (x (processIndex ω n ⟨j+1,by omega⟩)).1)
  let r₅ (x : Fin (size ω n) → ℝ × ProbabilityMeasure S) (k : Fin K) := (x (processIndex ω n k)).1
  let M (x : Fin (size ω n) → ℝ × ProbabilityMeasure S) : ℝ≥0∞ := A₁ (r₁ x)+A₂ (r₂ x)+A₃ (r₃ x)+ENNReal.ofReal U₁*A₄ (r₁ x)+ENNReal.ofReal U₂*A₅ (r₅ x)
  have c₁ : Measurable fun x => A₁ (r₁ x) := m₁.comp q₁.measurable
  have c₂ : Measurable fun x => A₂ (r₂ x) := m₂.comp q₂.measurable
  have c₃ : Measurable fun x => A₃ (r₃ x) := m₃.comp q₃.measurable
  have c₄ : Measurable fun x => ENNReal.ofReal U₁*A₄ (r₁ x) := (m₄.comp q₁.measurable).const_mul _
  have c₅ : Measurable fun x => ENNReal.ofReal U₂*A₅ (r₅ x) := (m₅.comp q₅.measurable).const_mul _
  have hM : ∫⁻ x, M x ∂μ = ∫⁻ x, A₁ (r₁ x) ∂μ+∫⁻ x, A₂ (r₂ x) ∂μ+∫⁻ x, A₃ (r₃ x) ∂μ+ENNReal.ofReal U₁*∫⁻ x, A₄ (r₁ x) ∂μ+ENNReal.ofReal U₂*∫⁻ x, A₅ (r₅ x) ∂μ := by
    unfold M
    rw [lintegral_add_right _ c₅,lintegral_add_right _ c₄,lintegral_add_right _ c₃,lintegral_add_right _ c₂,lintegral_const_mul (ENNReal.ofReal U₁) (show Measurable fun x => A₄ (r₁ x) from m₄.comp q₁.measurable),lintegral_const_mul (ENNReal.ofReal U₂) (show Measurable fun x => A₅ (r₅ x) from m₅.comp q₅.measurable)]
  have h₃ : rowLaw (shapes s ω) (laws s G ω) n {x | ∃ t u, Close s G P₀ F f δ t u ∧ ε < abs (scaledSum (shapes s ω) (laws s G ω) (fun P t => cutMean F (f t) P) n x t-scaledSum (shapes s ω) (laws s G ω) (fun P t => cutMean F (f t) P) n x u)} ≤ μ {x | ENNReal.ofReal (√(n : ℝ)*ε) ≤ M x} := by
    refine measure_mono_ae ?_
    filter_upwards [ae_snd_eq_pointMass s G ω n] with x hx hx'
    obtain ⟨t,u,h₄,h₅⟩ := hx'
    have h₆ := sqrt_mul_scaledSum_eq (P₀ := P₀) (s := s) hf hn hx t u
    change ENNReal.ofReal (√(n : ℝ)*ε) ≤ M x
    refine (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left h₅.le hn'.le)).trans ?_
    rw [← abs_of_pos hn',← abs_mul,h₆,← Real.eNorm_eq_ofReal_abs]
    refine (eNorm_add_le _ _).trans (add_le_add ((eNorm_add_le _ _).trans (add_le_add ((eNorm_add_le _ _).trans (add_le_add ((eNorm_add_le _ _).trans (add_le_add ?_ ?_)) ?_)) ?_)) ?_)
    · exact le_iSup (fun p : {p : T × T // pointGap P₀ f p.1 p.2 < δ} => ‖∑ i, (r₁ x i-a i)*pointValue P₀ f ω δ n p i‖ₑ) ⟨(t,u),h₄.1⟩
    · unfold A₂
      rw [eNorm_mul,eNorm_mul]
      refine mul_le_mul_right ?_ _
      rw [Real.eNorm_eq_ofReal_abs,Real.eNorm_eq_ofReal_abs]
      exact ENNReal.ofReal_le_ofReal ((hf.abs_cutMean_le _ t u).trans (le_abs_self _))
    · refine le_trans ?_ (le_measurableCover ν (processSup s G P₀ F f δ (K-1)) (r₃ x))
      exact le_iSup (fun p : {p : T × T // Close s G P₀ F f δ p.1 p.2} => ‖∑ i, (r₃ x).2 i*(cutMean F (f p.1.1) ((r₃ x).1 i)-cutMean F (f p.1.2) ((r₃ x).1 i)-(∫ x, f p.1.1 x ∂G-∫ x, f p.1.2 x ∂G))‖ₑ) ⟨(t,u),h₄⟩
    · rw [eNorm_mul,Real.eNorm_eq_ofReal_abs]
      exact mul_le_mul_left (ENNReal.ofReal_le_ofReal (h₁ t u h₄)) _
    · rw [eNorm_mul,Real.eNorm_eq_ofReal_abs]
      exact mul_le_mul_left (ENNReal.ofReal_le_ofReal (h₂ t u h₄)) _
  refine (mul_le_mul_right h₃ _).trans ((mul_meas_ge_le_lintegral₀ (((((c₁.add c₂).add c₃).add c₄).add c₅).aemeasurable) _).trans ?_)
  refine hM.le.trans ?_
  refine add_le_add (add_le_add (add_le_add (add_le_add ?_ ?_) ?_) (mul_le_mul_right ?_ _)) (mul_le_mul_right ?_ _)
  · refine (q₁.lintegral_comp m₁).trans_le ?_
    have h₄ := supSum_mono (pointValue P₀ f ω δ n) (a := a) (b := fun _ => 1) fun i => point_shape_le s n i
    simpa only [NNReal.coe_one] using h₄
  · exact (q₂.lintegral_comp m₂).le
  · refine (q₃.lintegral_comp m₃).trans_le ?_
    rw [outerLIntegral_eq_lintegral_measurableCover]
  · refine (q₁.lintegral_comp m₄).trans_le
      ((lintegral_pi_gammaCell_le a).trans (ENNReal.ofReal_le_ofReal (Real.sqrt_le_sqrt ?_)))
    refine (Finset.sum_le_sum fun i _ => (show (a i : ℝ) ≤ 1 by exact_mod_cast point_shape_le s n i)).trans ?_
    simp
  · exact (q₅.lintegral_comp m₅).trans_le
      ((lintegral_pi_gammaCell_le b).trans
        (ENNReal.ofReal_le_ofReal (Real.sqrt_le_sqrt (sum_nonneg_and_sum_le s hn).2)))

omit hG in
theorem MeanEnvelope.abs_meanGap_le (hf : MeanEnvelope F f G) (t u : T) : abs (meanGap G f t u) ≤
    2*∫ x, F x ∂G := by
  have h₂ (t : T) : abs (∫ x, f t x ∂G) ≤ ∫ x, F x ∂G := norm_integral_le_of_norm_le (f := f t) (hf.integrable) (ae_of_all _ (hf.bound t))
  exact (abs_sub _ _).trans ((add_le_add (h₂ t) (h₂ u)).trans_eq (two_mul _).symm)

/-- A uniform bound for the differences of the means. -/
theorem MeanEnvelope.exists_uniform_gap (hf : MeanEnvelope F f G) (P₀ : Measure S) {δ : ℝ}
    (hδ : 0 < δ) : ∃ g : ℝ, 0 ≤ g ∧ g ≤ 2*∫ x, F x ∂G ∧ √s.discount*g ≤ δ ∧ ∀ t u,
      Close s G P₀ F f δ t u → abs (meanGap G f t u) ≤ g := by
  have h₀ : 0 ≤ 2*∫ x, F x ∂G := mul_nonneg (by norm_num) (integral_nonneg hf.nonneg)
  rcases (Real.sqrt_nonneg s.discount).eq_or_lt with h | h
  · refine ⟨_,h₀,le_rfl,?_,fun t u _ => hf.abs_meanGap_le t u⟩
    rw [← h,zero_mul]
    exact hδ.le
  · refine ⟨min (2*∫ x, F x ∂G) (δ/√s.discount),le_min h₀ (by positivity),min_le_left _ _,?_,
      fun t u h₁ => le_min (hf.abs_meanGap_le t u) ?_⟩
    · exact (mul_le_mul_of_nonneg_left (min_le_right _ _) h.le).trans_eq (mul_div_cancel₀ _ h.ne')
    · rw [le_div_iff₀' h]
      exact (hf.sqrt_discount_le_processGap t u).trans h₁.2.le

theorem ae_integrable_posterior_regular [MeasurableEq S] (hf : MeanEnvelope F f G) {n : ℕ}
    (hn : 0 < n) : ∀ᵐ P :
      ProbabilityMeasure S ∂speciesPosterior (pitmanYorWeights s) G n (prefixSample n ω),
        Integrable F (P : Measure S) := by
  have : Nonempty (Fin n ⊕ Fin (distinctCount (prefixSample n ω))) := ⟨Sum.inl ⟨0,hn⟩⟩
  rw [← map_assemble_eq_speciesPosterior_prefixSample s G ω hn,
      ae_map_iff (measurable_assemble G ω n).aemeasurable
        (measurableSet_integrable hf.envelope_measurable)]
  have hs : 0 < ∑ i, (shapes s ω n i : ℝ) := by
    have h := cellShape_sum s hn (prefixSample n ω)
    rw [NNReal.coe_sum] at h
    rw [show ∑ i, (shapes s ω n i : ℝ) = s.concentration+n from (Equiv.sum_comp finSumFinEquiv.symm fun i => (cellShape s (prefixSample n ω) i : ℝ)).trans h]
    exact total_pos s hn
  filter_upwards
      [ae_fst_nonneg_and_integrable_snd (s := s) (ω := ω) hf n,total_positive (ρ := laws s G ω) hs]
        with x hx h₁
  have h₂ : ∑ j : Fin n ⊕ Fin (distinctCount (prefixSample n ω)), (x (finSumFinEquiv j)).1 = ∑ i, (x i).1 := Equiv.sum_comp finSumFinEquiv fun i => (x i).1
  let w := proportions fun i : Fin n ⊕ Fin (distinctCount (prefixSample n ω)) => (x (finSumFinEquiv i)).1
  have hw (i) : 0 ≤ w i := div_nonneg (hx _).1 (h₂ ▸ h₁.le)
  have hw₁ : ∑ i, w i = 1 := by
    unfold w proportions
    rw [← Finset.sum_div]
    exact div_self (h₂ ▸ h₁.ne')
  rw [assemble_eq G ω hn x,RandomMixture.mixture_coe hw hw₁]
  exact integrable_finsetSum_measure.mpr fun i _ => (hx _).2.smul_measure ENNReal.ofReal_ne_top
/-- The averages of absolute differences are bounded for one number of observations. -/
def AverageBound (P₀ : Measure S) (f : T → S → ℝ) (ω : ℕ → S) (n : ℕ) (e : ℝ) : Prop :=
  ∀ t u, (∑ i ∈ Finset.range n, abs (f t (ω i)-f u (ω i)))/n ≤ ∫ x, abs (f t x-f u x) ∂P₀+e

/-- The mean of the weighted sums is bounded for one number of observations. -/
def WeightBound (P₀ : Measure S) (f : T → S → ℝ) (ω : ℕ → S) (δ : ℝ) (n : ℕ) (e : ℝ) : Prop :=
  ∫⁻ x, supSum (pointValue P₀ f ω δ n) (fun i => x i-1) ∂(Measure.pi fun _ : Fin n => gammaCell 1) ≤ ENNReal.ofReal √n*ENNReal.ofReal e

/-- The oscillation of the scaled sum is small for every data sequence with the two bounds. -/
theorem exists_eventually_measure_rowLaw_le [StandardBorelSpace S] [IsProbabilityMeasure P₀]
    (hf : MeanEnvelope F f G) (hl : ∀ t, MemLp (f t) 2 P₀) (hd : ProcessDonsker s G F f)
      {ε κ δ₁ : ℝ} (hε : 0 < ε) (hκ : 0 < κ) (hδ₁ : 0 < δ₁) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n in atTop, ∀ ω : ℕ → S, AverageBound P₀ f ω n (ε*κ/20) → WeightBound P₀ f ω δ₁ n (ε*κ/20) →
      rowLaw (shapes s ω) (laws s G ω) n {x | ∃ t u, Close s G P₀ F f δ t u ∧ ε < abs (scaledSum (shapes s ω) (laws s G ω) (fun P t => cutMean F (f t) P) n x t-scaledSum (shapes s ω) (laws s G ω) (fun P t => cutMean F (f t) P) n x u)} ≤ ENNReal.ofReal κ := by
  let e := ε*κ/20
  have he : 0 < e := by positivity
  obtain ⟨δ₂,hδ₂,B,hB,h₂⟩ := exists_process hf hd P₀ he
  let δ := min e (min δ₁ δ₂)
  have hδ : 0 < δ := lt_min he (lt_min hδ₁ hδ₂)
  have d₀ : δ ≤ e := min_le_left _ _
  have d₁ : δ ≤ δ₁ := (min_le_right _ _).trans (min_le_left _ _)
  have d₂ : δ ≤ δ₂ := (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨g,hg,hg₁,hg₂,hg₃⟩ := hf.exists_uniform_gap (s := s) P₀ hδ
  let I := ∫ x, F x ∂G
  let m := abs s.concentration
  let c := (firstMean s G F).toReal+B.toReal
  have hm₀ : 0 ≤ m := abs_nonneg _
  have hI : 0 ≤ I := integral_nonneg hf.nonneg
  have hσ : √s.discount ≤ 1 := Real.sqrt_le_one.mpr s.range.2.le
  have hσ₀ := s.range.1
  let q (n : ℕ) := 4*e+2*(g*(m/n))+2*δ
  have hq (n : ℕ) : 0 ≤ q n := by unfold q; positivity
  refine ⟨δ,hδ,?_⟩
  have h₃ : Tendsto (fun n : ℕ => 2*e+c*(√(n : ℝ))⁻¹+(δ+q n)+((g+q n)*(√m*(√(n : ℝ))⁻¹)+(δ+q n))) atTop (𝓝 (2*e+c*0+(δ+(4*e+2*(g*0)+2*δ))+((g+(4*e+2*(g*0)+2*δ))*(√m*0)+(δ+(4*e+2*(g*0)+2*δ))))) := by
    have i₁ : Tendsto (fun n : ℕ => (√(n : ℝ))⁻¹) atTop (𝓝 0) := (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).inv_tendsto_atTop
    have i₂ : Tendsto (fun n : ℕ => m/(n : ℝ)) atTop (𝓝 0) := tendsto_const_div_atTop_nhds_zero_nat _
    have i₃ : Tendsto q atTop (𝓝 (4*e+2*(g*0)+2*δ)) := ((((i₂.const_mul g).const_mul 2).const_add _).add_const _)
    exact (((i₁.const_mul c).const_add _).add (i₃.const_add _)).add (((i₃.const_add _).mul (i₁.const_mul _)).add (i₃.const_add _))
  have h₄ : 2*e+c*0+(δ+(4*e+2*(g*0)+2*δ))+((g+(4*e+2*(g*0)+2*δ))*(√m*0)+(δ+(4*e+2*(g*0)+2*δ))) < ε*κ := by
    have : ε*κ = 20*e := by unfold e; ring
    rw [this]
    nlinarith
  filter_upwards [h₃.eventually (gt_mem_nhds h₄),eventually_gt_atTop 0,eventually_ge_atTop ⌈2*m⌉₊] with n k₃ hn hn₂ ω k₂ k₁
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hz : (0 : ℝ) < √(n : ℝ) := Real.sqrt_pos.mpr hn'
  have hM : 2*abs s.concentration ≤ n := (Nat.le_ceil _).trans (by exact_mod_cast hn₂)
  have h₅ (t u : T) (hc : Close s G P₀ F f δ t u) : abs (∫ x, f t x ∂P₀-∫ x, f u x ∂P₀) ≤ δ ∧ ∫ x, abs (f t x-f u x) ∂P₀ ≤ δ := by
    have h₆ : ∫ x, abs (f t x-f u x) ∂P₀ ≤ δ := (mean_le_gap (hl t) (hl u)).trans hc.1.le
    refine ⟨?_,h₆⟩
    rw [← integral_sub ((hl t).integrable one_le_two) ((hl u).integrable one_le_two)]
    exact abs_integral_le_integral_abs.trans h₆
  have h₆ (t u : T) (hc : Close s G P₀ F f δ t u) : abs (centerGap s G F f ω n t u) ≤ q n := by
    refine (hf.centerGap_le hn hM t u).trans ?_
    have j₁ : (∑ i ∈ Finset.range n, abs (f t (ω i)-f u (ω i)))/n ≤ δ+e := (k₂ t u).trans (add_le_add (h₅ t u hc).2 le_rfl)
    have j₂ := hg₃ t u hc
    have j₃ : g*s.discount ≤ δ := by
      have : g*s.discount = √s.discount*(√s.discount*g) := by rw [← mul_assoc,Real.mul_self_sqrt hσ₀,mul_comm]
      rw [this]
      exact (mul_le_of_le_one_left (mul_nonneg (Real.sqrt_nonneg _) hg) hσ).trans hg₂
    have j₄ : abs (meanGap G f t u)*(m/n+s.discount) ≤ g*(m/n)+δ := (mul_le_mul_of_nonneg_right j₂ (by positivity)).trans (by rw [mul_add]; exact add_le_add le_rfl j₃)
    unfold q
    change 2*_+2*(abs (meanGap G f t u)*(m/n+s.discount)) ≤ _
    linarith
  have h₇ := deviation_le (s := s) (P₀ := P₀) (ω := ω) (ε := ε) (U₁ := δ+q n) (U₂ := g+q n) hf hn
    (fun t u hc => (abs_sub _ _).trans (add_le_add (h₅ t u hc).1 (h₆ t u hc))) (fun t u hc => (abs_sub _ _).trans (add_le_add (hg₃ t u hc) (h₆ t u hc)))
  have h₈ : ∫⁻ x, supSum (pointValue P₀ f ω δ n) (fun i => x i-1) ∂(Measure.pi fun _ : Fin n => gammaCell 1) ≤ ENNReal.ofReal √n*ENNReal.ofReal e :=
    (lintegral_mono fun x => iSup_le fun p => le_iSup (fun p : {p : T × T // pointGap P₀ f p.1 p.2 < δ₁} => ‖∑ i, (x i-1)*pointValue P₀ f ω δ₁ n p i‖ₑ) ⟨p.1,p.2.trans_le d₁⟩).trans k₁
  have h₉ := h₂ δ d₂ (distinctCount (prefixSample n ω)-1)
  have hC : firstMean s G F ≠ ⊤ := lintegral_prod_gammaCell_ne_top hf _ _
  have hK : √((distinctCount (prefixSample n ω)-1 : ℕ) : ℝ) ≤ √(n : ℝ) := by
    refine Real.sqrt_le_sqrt ?_
    have hK₁ := distinctSum_abs_le (fun _ => (1 : ℝ)) ω n
    rw [← sum_distinct] at hK₁
    have hK₂ : (distinctCount (prefixSample n ω) : ℝ) ≤ n := by simpa using hK₁
    exact (by exact_mod_cast Nat.sub_le _ _ : ((distinctCount (prefixSample n ω)-1 : ℕ) : ℝ) ≤ distinctCount (prefixSample n ω)).trans hK₂
  have hr : √(abs s.concentration+n*s.discount) ≤ √m+√(n : ℝ)*√s.discount := by
    rw [← Real.sqrt_mul hn'.le]
    refine Real.sqrt_le_iff.mpr ⟨by positivity,?_⟩
    have w₁ := Real.sq_sqrt hm₀
    have w₂ := Real.sq_sqrt (show 0 ≤ (n : ℝ)*s.discount by positivity)
    have w₃ : 0 ≤ √m*√((n : ℝ)*s.discount) := by positivity
    change m+_ ≤ _
    nlinarith
  let z := √(n : ℝ)
  have hR : ENNReal.ofReal (z*ε)*rowLaw (shapes s ω) (laws s G ω) n {x | ∃ t u, Close s G P₀ F f δ t u ∧ ε < abs (scaledSum (shapes s ω) (laws s G ω) (fun P t => cutMean F (f t) P) n x t-scaledSum (shapes s ω) (laws s G ω) (fun P t => cutMean F (f t) P) n x u)} ≤
      ENNReal.ofReal (z*e+(firstMean s G F).toReal+(B.toReal+z*e)+(δ+q n)*z+(g+q n)*(√m+z*√s.discount)) := by
    refine h₇.trans ?_
    rw [ofReal_parts_eq hz.le he.le ENNReal.toReal_nonneg ENNReal.toReal_nonneg
        (add_nonneg hδ.le (hq n)) (add_nonneg hg (hq n))
          (show 0 ≤ √m+z*√s.discount by positivity),ENNReal.ofReal_toReal hC,ENNReal.ofReal_toReal
            hB]
    exact add_le_add (add_le_add (add_le_add (add_le_add h₈ le_rfl) (h₉.trans (add_le_add le_rfl (mul_le_mul_left (ENNReal.ofReal_le_ofReal hK) _)))) le_rfl) (mul_le_mul_right (ENNReal.ofReal_le_ofReal hr) _)
  have hS : z*e+(firstMean s G F).toReal+(B.toReal+z*e)+(δ+q n)*z+(g+q n)*(√m+z*√s.discount) ≤ z*(ε*κ) := by
    have l₁ : z*(2*e+c*z⁻¹+(δ+q n)+((g+q n)*(√m*z⁻¹)+(δ+q n))) = 2*(z*e)+c+(δ+q n)*z+(g+q n)*√m+z*(δ+q n) := by
      have : z*z⁻¹ = 1 := mul_inv_cancel₀ hz.ne'
      linear_combination (c+(g+q n)*√m)*this
    have l₂ := mul_le_mul_of_nonneg_left k₃.le hz.le
    have l₃ : (g+q n)*√s.discount ≤ δ+q n := by
      rw [add_mul,mul_comm g]
      exact add_le_add hg₂ (mul_le_of_le_one_right (hq n) hσ)
    have l₄ := mul_le_mul_of_nonneg_left l₃ hz.le
    change z*(2*e+c*z⁻¹+(δ+q n)+((g+q n)*(√m*z⁻¹)+(δ+q n))) ≤ z*(ε*κ) at l₂
    rw [l₁] at l₂
    unfold c at l₂
    linarith
  have hT := hR.trans (ENNReal.ofReal_le_ofReal hS)
  rw [← mul_assoc,ENNReal.ofReal_mul (show 0 ≤ z*ε by positivity)] at hT
  exact (ENNReal.mul_le_mul_iff_right (ENNReal.ofReal_pos.mpr (by positivity)).ne' ENNReal.ofReal_ne_top).mp hT

end NonparametricBayes.MeanPosterior
end
