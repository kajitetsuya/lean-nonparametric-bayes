/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import NonparametricBayes.SpeciesSampling.PosteriorEquicontinuity
import NonparametricBayes.DirichletLimit.OuterContraction
import NonparametricBayes.DirichletLimit.JointWeights

/-! # Almost every data sequence is uniform over a Donsker class
Used for GV (2017), Lemma 14.39, p. 471, and Franssen and van der Vaart (2022), Theorem 1 and Lemma 8. For a Donsker class with a square integrable envelope, the averages of absolute differences and the averages with exponential weights are uniformly controlled for almost every data sequence. The limits of averages extend from a countable dense part of the class to the whole class.
-/
open MeasureTheory ProbabilityTheory EmpiricalProcess Set Filter
open scoped ENNReal NNReal Topology
noncomputable section
namespace NonparametricBayes.PosteriorArray
open SpeciesSampling DistinctAverages DirichletAverages RandomMixture OuterTest GammaMoments GammaDomination

attribute [local instance] isProbabilityMeasure_innovation

variable {S : Type*} [MeasurableSpace S] {s : StickParameters} {G : Measure S} {ω : ℕ → S} {T : Type*} {f : T → S → ℝ} {F : S → ℝ} {P₀ : Measure S}

theorem measurePreserving_sub_one (n : ℕ) :
    MeasurePreserving (fun x : Fin n → ℝ => fun i => x i-1)
      (Measure.pi fun _ : Fin n => gammaCell 1) (Measure.pi fun _ : Fin n => innovation) := by
  have h : gammaCell 1 = expMeasure 1 := by
    rw [gammaCell,ite_eq_right one_ne_zero]
    rfl
  have h₁ : MeasurePreserving (fun x : ℝ => x-1) (gammaCell 1) innovation := ⟨by fun_prop,by rw [h]; rfl⟩
  exact measurePreserving_pi (fun _ : Fin n => gammaCell 1) (fun _ : Fin n => innovation) fun _ => h₁

/-- The average of absolute differences is uniformly controlled. -/
theorem ae_eventually_average_le [IsProbabilityMeasure P₀] (hd : IsDonskerL2 P₀ (range f))
    (hm : ∀ t, Measurable (f t)) (hi : Integrable F P₀) (hb : ∀ t x, abs (f t x) ≤ F x) :
    ∀ᵐ ω ∂canonLaw P₀, ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, ∀ t u, (∑ i ∈ Finset.range n, abs (f t (ω i)-f u (ω i)))/n ≤ ∫ x, abs (f t x-f u x) ∂P₀+ε := by
  let H : Set (S → ℝ) := range fun p : T × T => f p.1-f p.2
  have h₁ :=
      isGlivenkoCantelli_gc_class hd (by rintro _ ⟨t,rfl⟩; exact hm t) hi
        (by rintro _ ⟨t,rfl⟩; exact hb t)
  have hH : IsGlivenkoCantelli P₀ H := by
    obtain ⟨h₂,D,hD,hD₁,hD₂⟩ := h₁
    refine ⟨?_,fun n ω => D n ω+D n ω,fun n => (hD n).add (hD n),fun n ω => iSup₂_le ?_,hD₂.mono fun ω h => by simpa using h.add h⟩
    · rintro _ ⟨p,rfl⟩
      exact (h₂ _ ⟨p.1,rfl⟩).sub (h₂ _ ⟨p.2,rfl⟩)
    · rintro _ ⟨p,rfl⟩
      have h₃ (t : T) : ENNReal.ofReal |empDev P₀ canonSample n (f t) ω| ≤ D n ω := le_trans (le_iSup₂ (f := fun (g : S → ℝ) (_ : g ∈ range f) => ENNReal.ofReal |empDev P₀ canonSample n g ω|) (f t) ⟨t,rfl⟩) (hD₁ n ω)
      have h₄ : empDev P₀ canonSample n (f p.1-f p.2) ω = empDev P₀ canonSample n (f p.1) ω-empDev P₀ canonSample n (f p.2) ω := by
        unfold empDev
        simp only [Pi.sub_apply]
        rw [integral_sub (h₂ _ ⟨p.1,rfl⟩) (h₂ _ ⟨p.2,rfl⟩),Finset.sum_sub_distrib]
        ring
      beta_reduce
      rw [h₄]
      refine (ENNReal.ofReal_le_ofReal (abs_sub _ _)).trans ?_
      rw [ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _)]
      exact add_le_add (h₃ _) (h₃ _)
  have h₂ := NonparametricBayes.Contraction.contraction_gc (G := fun x => 2*F x) (hi.const_mul 2) (by
    rintro _ ⟨p,rfl⟩ x
    refine (abs_sub (f p.1 x) (f p.2 x)).trans ?_
    linarith [hb p.1 x,hb p.2 x]) (by rintro _ ⟨p,rfl⟩; exact (hm _).sub (hm _)) hH (φ := abs) (fun x y => abs_abs_sub_abs_le_abs_sub x y) abs_zero
  obtain ⟨-,D,-,hD₁,hD₂⟩ := h₂
  filter_upwards [hD₂] with ω h ε hε
  filter_upwards [h.eventually (ge_mem_nhds (ENNReal.ofReal_pos.mpr hε))] with n hn t u
  have h₃ : ENNReal.ofReal |empDev P₀ canonSample n (abs ∘ (f t-f u)) ω| ≤ ENNReal.ofReal ε :=
    le_trans (le_iSup₂ (f := fun (g : S → ℝ) (_ : g ∈ NonparametricBayes.Contraction.image abs H) => ENNReal.ofReal |empDev P₀ canonSample n g ω|) (abs ∘ (f t-f u)) ⟨_,⟨(t,u),rfl⟩,rfl⟩) ((hD₁ n ω).trans hn)
  have h₄ := (le_abs_self _).trans ((ENNReal.ofReal_le_ofReal_iff hε.le).mp h₃)
  unfold empDev at h₄
  rw [div_eq_inv_mul]
  change (n : ℝ)⁻¹*∑ i ∈ Finset.range n, abs (f t (ω i)-f u (ω i))-∫ x, abs (f t x-f u x) ∂P₀ ≤ ε at h₄
  linarith

/-- The averages with exponential weights are uniformly controlled. -/
theorem ae_exists_eventually_lintegral_pi_gammaCell_le [IsProbabilityMeasure P₀]
    (hd : IsDonskerL2 P₀ (range f)) (hFm : Measurable F) (hF : MemLp F 2 P₀)
      (hb : ∀ t x, abs (f t x) ≤ F x) :
    ∀ᵐ ω ∂canonLaw P₀, ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n : ℕ in atTop, ∫⁻ x, supSum (pointValue P₀ f ω δ n) (fun i => x i-1) ∂(Measure.pi fun _ : Fin n => gammaCell 1) ≤ ENNReal.ofReal √n*ENNReal.ofReal ε := by
  let l := (lorentzNorm innovation 2).toReal
  have hl : 0 ≤ l := ENNReal.toReal_nonneg
  let c := 6*√2*(2*l)+1
  have hc : 0 < c := by positivity
  have h₁ (k : ℕ) :=
      exists_ae_limsup_guardCost_le (R := innovation) hd hFm.aemeasurable hF
        (by rintro _ ⟨t,rfl⟩; exact hb t) integral_innovation_eq_zero lorentzNorm_innovation_ne_top
          (show 0 < 1/((k : ℝ)+1)/c by positivity)
  choose δ hδ h₂ using h₁
  filter_upwards [ae_all_iff.mpr h₂] with ω h ε hε
  obtain ⟨k,hk⟩ := exists_nat_one_div_lt hε
  refine ⟨δ k,hδ k,?_⟩
  have h₃ : ENNReal.ofReal (6*√2)*(2*lorentzNorm innovation 2*ENNReal.ofReal (1/((k : ℝ)+1)/c)) < ENNReal.ofReal ε := by
    rw [← ENNReal.ofReal_toReal lorentzNorm_innovation_ne_top,
        show (2 : ℝ≥0∞) =
          ENNReal.ofReal 2 by simp,← ENNReal.ofReal_mul (by norm_num),← ENNReal.ofReal_mul
                                (by positivity),← ENNReal.ofReal_mul (by positivity)]
    refine (ENNReal.ofReal_lt_ofReal_iff hε).mpr (lt_of_le_of_lt ?_ hk)
    change 6*√2*(2*l*(1/((k : ℝ)+1)/c)) ≤ _
    have h₄ : 6*√2*(2*l*(1/((k : ℝ)+1)/c)) = 6*√2*(2*l)/c*(1/((k : ℝ)+1)) := by ring
    rw [h₄]
    refine mul_le_of_le_one_left (by positivity) ((div_le_one hc).mpr ?_)
    unfold c
    linarith
  filter_upwards [eventually_lt_of_limsup_lt ((h k).trans_lt h₃),eventually_gt_atTop 0] with n hn hn₀
  have hz : 0 < ENNReal.ofReal √(n : ℝ) := ENNReal.ofReal_pos.mpr (Real.sqrt_pos.mpr (by exact_mod_cast hn₀))
  unfold guardCost at hn
  rw [ENNReal.div_lt_iff (Or.inl hz.ne') (Or.inl ENNReal.ofReal_ne_top),mul_comm] at hn
  refine le_trans ?_ hn.le
  rw [(measurePreserving_sub_one n).lintegral_comp (measurable_supSum _)]
  refine lintegral_mono fun w => le_trans (iSup_le fun p => ?_) (le_measurableCover _ _ _)
  have hl' (t : T) : Integrable (f t) P₀ := (hd.1 _ ⟨t,rfl⟩).integrable one_le_two
  refine le_iSup₂_of_le (f := fun (h : S → ℝ) (_ : h ∈ centeredPairs P₀ (range f) (δ k)) => ‖∑ i, w i*h (ω i)‖ₑ) (fun x => (f p.1.1-f p.1.2) x-∫ y, (f p.1.1-f p.1.2) y ∂P₀)
    ⟨_,⟨_,⟨p.1.1,rfl⟩,_,⟨p.1.2,rfl⟩,?_,rfl⟩,rfl⟩ (le_of_eq ?_)
  · rw [← ENNReal.ofReal_toReal ((hd.1 _ ⟨p.1.1,rfl⟩).sub (hd.1 _ ⟨p.1.2,rfl⟩)).eLpNorm_ne_top]
    exact (ENNReal.ofReal_lt_ofReal_iff (hδ k)).mpr p.2
  · have h₅ : ∫ y, (f p.1.1-f p.1.2) y ∂P₀ = ∫ x, f p.1.1 x ∂P₀-∫ x, f p.1.2 x ∂P₀ := integral_sub (hl' _) (hl' _)
    rw [h₅]
    rfl

/-- Almost every data sequence is uniform. -/
theorem uniformPath_ae [IsProbabilityMeasure P₀] (hd : IsDonskerL2 P₀ (range f)) (hm : ∀ t, Measurable (f t)) (hFm : Measurable F) (hF : MemLp F 2 P₀) (hb : ∀ t x, abs (f t x) ≤ F x) : ∀ᵐ ω ∂canonLaw P₀, UniformPath P₀ f ω := by
  filter_upwards
      [ae_eventually_average_le hd hm (hF.integrable one_le_two) hb,
        ae_exists_eventually_lintegral_pi_gammaCell_le hd hFm hF hb] with ω h₁ h₂
  exact ⟨h₁,h₂⟩

omit [MeasurableSpace S] in
theorem pointAverage_sub (g h : S → ℝ) (n : ℕ) : pointAverage s ω g n-pointAverage s ω h n = pointAverage s ω (fun x => g x-h x) n := by
  unfold pointAverage distinctSum
  rw [Finset.sum_sub_distrib,Finset.sum_sub_distrib]
  ring

omit [MeasurableSpace S] in
theorem distinctSum_nonneg {g : S → ℝ} (hg : ∀ x, 0 ≤ g x) (n : ℕ) : 0 ≤ distinctSum g ω n := Finset.sum_nonneg fun x _ => hg x

omit [MeasurableSpace S] in
theorem pointAverage_le {g : S → ℝ} (hg : ∀ x, 0 ≤ g x) (n : ℕ) : pointAverage s ω g n ≤ (∑ i ∈ Finset.range n, g (ω i))/n :=
  div_le_div_of_nonneg_right (sub_le_self _ (mul_nonneg s.range.1 (distinctSum_nonneg hg n))) (Nat.cast_nonneg n)

omit [MeasurableSpace S] in
theorem average_le_pointAverage {g : S → ℝ} (hg : ∀ x, 0 ≤ g x) (n : ℕ) : (1-s.discount)*((∑ i ∈ Finset.range n, g (ω i))/n) ≤ pointAverage s ω g n := by
  have h₁ := (le_abs_self _).trans (distinctSum_abs_le g ω n)
  simp only [abs_of_nonneg (hg _)] at h₁
  unfold pointAverage
  rw [← mul_div_assoc]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg n)
  have := mul_le_mul_of_nonneg_left h₁ s.range.1
  linarith

theorem pointMean_sub {g h : S → ℝ} (hg : Integrable g P₀) (hh : Integrable h P₀) : pointMean s P₀ g-pointMean s P₀ h = pointMean s P₀ fun x => g x-h x := by
  have h₁ : Integrable g (diffusePart P₀) := hg.restrict
  have h₂ : Integrable h (diffusePart P₀) := hh.restrict
  unfold pointMean
  rw [integral_sub hg hh,integral_sub h₁ h₂]
  ring

theorem pointMean_eq [MeasurableSingletonClass S] [IsFiniteMeasure P₀] {g : S → ℝ}
    (hg : Integrable g P₀) : pointMean s P₀ g = ∫ x, g x ∂discretePart P₀+(1-s.discount)*∫ x,
      g x ∂diffusePart P₀ := by
  have h₁ : ∫ x, g x ∂P₀ = ∫ x, g x ∂discretePart P₀+∫ x, g x ∂diffusePart P₀ := (integral_add_compl (measurableSet_atoms P₀) hg).symm
  unfold pointMean
  rw [h₁]
  ring

theorem abs_pointMean_le [MeasurableSingletonClass S] [IsFiniteMeasure P₀] {g : S → ℝ} (hg : Integrable g P₀) : abs (pointMean s P₀ g) ≤ ∫ x, abs (g x) ∂P₀ := by
  have h₁ : ∫ x, abs (g x) ∂P₀ = ∫ x, abs (g x) ∂discretePart P₀+∫ x, abs (g x) ∂diffusePart P₀ := (integral_add_compl (measurableSet_atoms P₀) hg.abs).symm
  have h₂ : 0 ≤ 1-s.discount := sub_nonneg.mpr s.range.2.le
  have h₃ : 0 ≤ ∫ x, abs (g x) ∂diffusePart P₀ := integral_nonneg fun x => abs_nonneg _
  rw [pointMean_eq hg,h₁]
  refine (abs_add_le _ _).trans (add_le_add abs_integral_le_integral_abs ?_)
  rw [abs_mul,abs_of_nonneg h₂]
  refine (mul_le_mul_of_nonneg_left abs_integral_le_integral_abs h₂).trans (mul_le_of_le_one_left h₃ ?_)
  linarith [s.range.1]

/-- A limit of averages extends to functions that are close to functions with a limit. -/
theorem tendsto_pointAverage [MeasurableSingletonClass S] [IsFiniteMeasure P₀] {g : S → ℝ}
    (hg : Integrable g P₀)
    (h : ∀ ε : ℝ, 0 < ε → ∃ g' : S → ℝ, Integrable g' P₀ ∧ Tendsto (pointAverage s ω g') atTop (𝓝 (pointMean s P₀ g')) ∧ (∀ᶠ n : ℕ in atTop, (∑ i ∈ Finset.range n, abs (g (ω i)-g' (ω i)))/n ≤ ε) ∧ ∫ x, abs (g x-g' x) ∂P₀ ≤ ε) :
    Tendsto (pointAverage s ω g) atTop (𝓝 (pointMean s P₀ g)) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  obtain ⟨g',h₁,h₂,h₃,h₄⟩ := h (ε/4) (by positivity)
  filter_upwards [Metric.tendsto_nhds.mp h₂ (ε/4) (by positivity),h₃] with n h₅ h₆
  rw [Real.dist_eq] at h₅ ⊢
  have h₇ : abs (pointAverage s ω g n-pointAverage s ω g' n) ≤ ε/4 := by
    rw [pointAverage_sub]
    exact (abs_pointAverage_le (fun x => le_rfl) n).trans ((pointAverage_le (fun x => abs_nonneg _) n).trans h₆)
  have h₈ : abs (pointMean s P₀ g-pointMean s P₀ g') ≤ ε/4 := by
    rw [pointMean_sub hg h₁]
    exact (abs_pointMean_le (hg.sub h₁)).trans h₄
  rw [abs_le] at h₇ h₈
  rw [abs_lt] at h₅ ⊢
  constructor <;> linarith [h₅.1,h₅.2,h₇.1,h₇.2,h₈.1,h₈.2]

end NonparametricBayes.PosteriorArray
end
