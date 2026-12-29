/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import NonparametricBayes.DirichletLimit.OuterMultiplier
import EmpiricalProcess.Bootstrap.MultiplierAlmostSure

/-! # Conditional oscillation after sample centering
GV (2017), Theorem 12.2, pp. 364–365. Separate multiplier oscillations
of population-centered functions from a Glivenko–Cantelli error.
-/
open MeasureTheory ProbabilityTheory EmpiricalProcess Real Set Filter
open scoped ENNReal NNReal Topology Classical
noncomputable section
namespace NonparametricBayes.OuterTest

variable {X : Type*} [MeasurableSpace X] {P : Measure X} [IsProbabilityMeasure P]
    {R : Measure ℝ} [IsProbabilityMeasure R] {F : Set (X → ℝ)}
    {G : X → ℝ} {n : ℕ}

omit [IsProbabilityMeasure P] in
theorem center_eq (x : ℕ → X) (w : Fin n → ℝ) {f g : X → ℝ}
    (hf : Integrable f P) (hg : Integrable g P) :
    (√(n:ℝ))⁻¹ * ∑ i, centeredWeights w i * (f-g) (x i) =
      (√(n:ℝ))⁻¹ * ∑ i, w i * ((f-g) (x i) - ∫ y, (f-g) y ∂P) -
      ((√(n:ℝ))⁻¹ * ∑ i, w i)*(empDev P canonSample n f x-empDev P canonSample n g x) := by
  simp only [empDev,canonSample,Pi.sub_apply,centeredWeights,
    ← Fin.sum_univ_eq_sum_range,integral_sub hf hg]
  simp only [sub_mul,mul_sub,Finset.sum_sub_distrib,← Finset.sum_mul,← Finset.mul_sum]
  ring

def covered (P : Measure X) (R : Measure ℝ) (H : Set (X → ℝ)) (n : ℕ) :=
  measurableCover ((Measure.pi fun _ : Fin n => P).prod (Measure.pi fun _ : Fin n => R))
    (fun p => ⨆ h ∈ H, ‖∑ i, p.2 i*h (p.1 i)‖ₑ)

omit [IsProbabilityMeasure P] in
theorem supAbs_pairDiff_le (R : Measure ℝ) (hf : ∀ f ∈ F, Integrable f P)
    (x : ℕ → X) (w : Fin n → ℝ) (hn : 0 < n) (δ : ℝ) {D : ℝ≥0∞}
    (hd : ∀ f ∈ F, ENNReal.ofReal |empDev P canonSample n f x| ≤ D) :
    supAbs (pairDiff F P δ) (fun h => (√(n:ℝ))⁻¹ * ∑ i, centeredWeights w i * h (x i)) ≤
      (ENNReal.ofReal √n)⁻¹ * covered P R (centeredPairs P F δ) n ((fun i => x i),w) +
      ENNReal.ofReal |(√(n:ℝ))⁻¹ * ∑ i, w i| * (D+D) := by
  refine iSup₂_le ?_
  rintro _ ⟨f,hf',g,hg',hfg,rfl⟩
  dsimp only
  rw [center_eq x w (hf f hf') (hf g hg')]
  refine (ENNReal.ofReal_le_ofReal (abs_sub _ _)).trans (ENNReal.ofReal_add_le.trans
    (add_le_add ?_ ?_))
  · rw [abs_mul,ENNReal.ofReal_mul (abs_nonneg _),
      abs_of_nonneg (by positivity : 0 ≤ (√(n:ℝ))⁻¹),ENNReal.ofReal_inv_of_pos (by positivity)]
    apply mul_le_mul_right
    let h := fun z => (f-g) z - ∫ y, (f-g) y ∂P
    have hh : h ∈ centeredPairs P F δ := ⟨f-g,⟨f,hf',g,hg',hfg,rfl⟩,rfl⟩
    rw [← Real.eNorm_eq_ofReal_abs]
    unfold covered
    refine le_trans ?_ (le_measurableCover _ _ _)
    exact le_iSup₂_of_le h hh le_rfl
  rw [abs_mul,ENNReal.ofReal_mul (abs_nonneg _)]
  exact mul_le_mul_right ((ENNReal.ofReal_le_ofReal (abs_sub _ _)).trans
    (ENNReal.ofReal_add_le.trans (add_le_add (hd f hf') (hd g hg')))) _

omit [IsProbabilityMeasure P] in
theorem exchSupMean_pairDiff_le_guardCost (hf : ∀ f ∈ F, Integrable f P) (x : ℕ → X)
    (hR : MemLp id 2 R) (h₀ : ∫ y, y ∂R = 0) (hn : 0 < n)
    (δ : ℝ) {D : ℝ≥0∞} (hd : ∀ f ∈ F, ENNReal.ofReal |empDev P canonSample n f x| ≤ D) :
    exchSupMean (pairDiff F P δ) (Measure.pi fun _ : Fin n => R) (fun i => x i) ≤
      guardCost P R (centeredPairs P F δ) n x +
      (1+ENNReal.ofReal (∫ y, y^2 ∂R))*(D+D) := by
  let B := fun w : Fin n → ℝ => covered P R (centeredPairs P F δ) n ((fun i => x i),w)
  have hb : Measurable B := (measurable_measurableCover _ _).comp measurable_prodMk_left
  let A := fun w : Fin n → ℝ => ENNReal.ofReal |(√(n:ℝ))⁻¹ * ∑ i, w i|
  have ha : Measurable A := by unfold A;fun_prop
  refine (lintegral_mono (fun w : Fin n → ℝ => supAbs_pairDiff_le R hf x w hn δ hd)).trans ?_
  have hm : Measurable (fun w => (ENNReal.ofReal √n)⁻¹*B w) := measurable_const.mul hb
  change (∫⁻ w, (ENNReal.ofReal √n)⁻¹*B w + A w*(D+D) ∂Measure.pi (fun _ : Fin n => R)) ≤ _
  rw [lintegral_add_left hm,lintegral_const_mul _ hb,lintegral_mul_const _ ha,
    guardCost,ENNReal.div_eq_inv_mul]
  exact add_le_add le_rfl (mul_le_mul_left (lintegral_ofReal_abs_inv_sqrt_sum_le R hR h₀ n) _)

theorem isGlivenkoCantelli_gc_class (hd : IsDonskerL2 P F) (hf : ∀ f ∈ F, Measurable f)
    (hG : Integrable G P) (hg : ∀ f ∈ F, ∀ z, |f z| ≤ G z) : IsGlivenkoCantelli P F := by
  have h : IsWeakGlivenkoCantelli P F := ⟨fun f h => (hd.1 f h).integrable one_le_two,
    fun _ hx => tendsto_measure_exists_lt_abs_empDev_of_donsker measurable_canonSample
      (iIndepFun_canonSample P) (identDistrib_canonSample P) (map_canonSample P 0)
      hf hG hg hd.1 hd.2.1 hd.2.2 hx⟩
  exact h.isGlivenkoCantelli_of_integrable hG hg

theorem exists_ae_limsup_guardCost_le (hd : IsDonskerL2 P F) (hm : AEMeasurable G P)
    (hG : MemLp G 2 P)
    (hg : ∀ f ∈ F, ∀ z, |f z| ≤ G z)
    (h₀ : ∫ y, y ∂R = 0) (hL : lorentzNorm R 2 ≠ ⊤) {ε : ℝ} (he : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᵐ ω ∂canonLaw P,
      limsup (fun n => guardCost P R (centeredPairs P F δ) n ω) atTop ≤
        ENNReal.ofReal (6*√2)*(2*lorentzNorm R 2*ENNReal.ofReal ε) := by
  obtain ⟨δ,hδ,h⟩ := exists_eventually_outerLIntegral_pi_le hd hm hG hg he
  have hi := (memLp_id_two_of_lorentzNorm_ne_top R hL).integrable one_le_two
  exact ⟨δ,hδ,
      ae_limsup_guardCost_le (aemeasurable_budget P hm) (memLp_budget hG) (budget_nonneg P G)
    (centeredPairs_le hG hg) hi h₀ hL h⟩


theorem ae_exists_eventually_exchSupMean_pairDiff_le (hd : IsDonskerL2 P F)
    (hf : ∀ f ∈ F, Measurable f)
    (hm : AEMeasurable G P) (hG : MemLp G 2 P) (hg : ∀ f ∈ F, ∀ z, |f z| ≤ G z)
    (h₀ : ∫ y, y ∂R = 0) (hL : lorentzNorm R 2 ≠ ⊤) :
    ∀ᵐ ω ∂canonLaw P, ∀ ε : ℝ, 0 < ε →
      ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n : ℕ in atTop,
      exchSupMean (pairDiff F P δ) (Measure.pi fun _ : Fin n => R)
        (fun i => ω i) ≤ ENNReal.ofReal ε := by
  have hc := isGlivenkoCantelli_gc_class hd hf (hG.integrable one_le_two) hg
  obtain ⟨D,_,hD,hD'⟩ := hc.2
  choose d hd₀ he using fun k : ℕ => exists_ae_limsup_guardCost_le hd hm hG hg h₀ hL
    (show 0 < 1/((k:ℝ)+1) by positivity)
  have hs : Tendsto (fun k : ℕ => ENNReal.ofReal (6*√2)*(2*lorentzNorm R 2*
      ENNReal.ofReal (1/((k:ℝ)+1)))) atTop (𝓝 0) := by
    have ht := ENNReal.tendsto_ofReal tendsto_one_div_add_atTop_nhds_zero_nat
    rw [ENNReal.ofReal_zero] at ht
    simpa using ENNReal.Tendsto.const_mul
      (ENNReal.Tendsto.const_mul ht (Or.inr (ENNReal.mul_ne_top (by norm_num) hL))
        (a := 2*lorentzNorm R 2))
      (Or.inr ENNReal.ofReal_ne_top) (a := ENNReal.ofReal (6*√2))
  filter_upwards [hD',ae_all_iff.mpr he] with ω hw hw'
  intro ε hε
  have hhalf := half_pos hε
  have hne := ENNReal.ofReal_pos.mpr hhalf
  obtain ⟨k,hk⟩ := (hs.eventually (gt_mem_nhds hne)).exists
  have ha := eventually_lt_of_limsup_lt ((hw' k).trans_lt hk)
  have hmean : Tendsto (fun n => (1+ENNReal.ofReal (∫ y, y^2 ∂R))*(D n ω + D n ω))
      atTop (𝓝 0) := by
    simpa using ENNReal.Tendsto.const_mul (hw.add hw)
      (Or.inr (by simp)) (a := 1+ENNReal.ofReal (∫ y, y^2 ∂R))
  refine ⟨d k,hd₀ k,?_⟩
  filter_upwards [ha,hmean.eventually (gt_mem_nhds hne),eventually_gt_atTop 0] with n hn h₁ hn'
  have hle (f) (h : f ∈ F) : ENNReal.ofReal |empDev P canonSample n f ω| ≤ D n ω :=
    (le_iSup₂ (f := fun f (_ : f ∈ F) => ENNReal.ofReal |empDev P canonSample n f ω|)
      f h).trans (hD n ω)
  refine (exchSupMean_pairDiff_le_guardCost hc.1 ω (memLp_id_two_of_lorentzNorm_ne_top R hL) h₀ hn'
      (d k) hle).trans ?_
  exact (add_le_add hn.le h₁.le).trans_eq (by
    rw [← ENNReal.ofReal_add hhalf.le hhalf.le,add_halves])

end NonparametricBayes.OuterTest
end
