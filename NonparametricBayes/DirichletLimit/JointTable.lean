/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import NonparametricBayes.DirichletLimit.JointProjection
import NonparametricBayes.DirichletLimit.JointGap

/-! # Joint test approximants for both posterior centerings
GV (2017), Theorem 12.2, pp. 364–365. Measurable cost before
taking a supremum over tests. The net is fixed independently of the row.
-/
open MeasureTheory ProbabilityTheory EmpiricalProcess Real Set Filter
open scoped Topology ENNReal NNReal Classical
noncomputable section
namespace NonparametricBayes.OuterTest
open BridgeLimit
attribute [local instance] isProbabilityMeasure_exponentials isProbabilityMeasure_innovation

variable {X : Type*} [MeasurableSpace X] {P : Measure X} [IsProbabilityMeasure P]
    {F : Set (X → ℝ)} {n m : ℕ} {d : ℝ} {a : Fin m → F} {j : F → Fin m}
    {D : (ℕ → X) → ℝ≥0∞} {ν : Measure (LInf F)} [IsProbabilityMeasure ν] {G : X → ℝ}

def samples (a : Fin m → F) (n : ℕ) (ω : ℕ → X) :=
  table (evals F) a (row canonSample n ω)

def expected (ν : Measure (LInf F)) (φ : (F → ℝ) → ℝ) :=
  ∫ z, φ (fun i => z i) ∂ν

def tariff (P : Measure X) (d : ℝ) (D : (ℕ → X) → ℝ≥0∞) (a : Fin m → F)
    (j : F → Fin m) (ν : Measure (LInf F)) (n : ℕ) :=
  tabCost j (samples a n) (budgetError P (centeredPairs P F d) D n) (expected ν)

theorem sample_measurable (hf : ∀ f ∈ F, Measurable f) (a : Fin m → F) (n : ℕ) :
    Measurable (samples a n) :=
  (table_measurable (fun j : F => hf _ j.2) a n).comp
    (Measurable.of_eval fun i => measurable_canonSample i)

theorem tariff_measurable (hf : ∀ f ∈ F, Measurable f)
    (P : Measure X) (d : ℝ) (hD : Measurable D) (a : Fin m → F) (j : F → Fin m)
    (ν : Measure (LInf F)) (n : ℕ) : Measurable (tariff P d D a j ν n) :=
  tabCost_measurable _ (sample_measurable hf a n)
    (budgetError_measurable _ _ hD _) _

theorem jointBound_canonLaw (hf : ∀ f ∈ F, Measurable f) (hd : IsDonskerL2 P F)
    (hd₀ : 0 < d) (ha : ∀ t, l2Dist P F t (a (j t)) < d)
    (hm : Measurable D) (hD : ∀ ω, ∀ f ∈ F,
      ENNReal.ofReal |empDev P canonSample n f ω| ≤ D ω) (i : Fin n)
    (ν : Measure (LInf F)) :
    JointBound (canonLaw P) (exponentials n)
      (fun z => bootstrap (row canonSample n z.1) i (evals F) z.2)
      (expected ν) (tariff P d D a j ν n) := by
  refine jointBound_exponentials j (sample_measurable hf a n)
    (budgetError_measurable _ _ hm _) (abs_budgetError_le_two _ _ _ _) ?_ _
  filter_upwards [Measure.quasiMeasurePreserving_snd.ae
    (show ∀ᵐ y ∂exponentials n, 0 < ∑ k, y k ∧ OnFace (fun _ => 1) (proportions y)
      from ae_sum_pos_and_onFace_one i)] with z hz
  exact abs_sub_le_budgetError hf hd hd₀ ha (hD _) i hz.2

theorem tariff_le (hf : ∀ f ∈ F, Measurable f) (hd : IsDonskerL2 P F)
    (hg : ∀ f ∈ F, ∀ z, |f z| ≤ G z)
    (hd₀ : 0 < d) (ha : ∀ t, l2Dist P F t (a (j t)) < d)
    (hm : Measurable D) (ω : ℕ → X)
    (hD : ∀ f ∈ F, ENNReal.ofReal |empDev P canonSample n f ω| ≤ D ω) (i : Fin n)
    (ν : Measure (LInf F)) [IsProbabilityMeasure ν] :
    tariff P d D a j ν n ω ≤
      ENNReal.ofReal (dBL (bayesCondLaw hg (expMeasure 1) (row canonSample n ω)) ν) +
      2*(2*exponentials n (exceptional n)+2*(guardCost P innovation
        (centeredPairs P F d) n ω+2*(D ω+D ω))) := by
  let E := budgetError P (centeredPairs P F d) D n
  have hi : Integrable (fun y => E (ω,y)) (exponentials n) :=
    Integrable.of_bound ((budgetError_measurable P _ hm n).comp measurable_prodMk_left).aestronglyMeasurable
      2 (ae_of_all _ fun _ => (Real.norm_eq_abs _).trans_le (abs_budgetError_le_two _ _ _ _ _))
  let y := fun u => bootstrap (row canonSample n ω) i (evals F) u
  have he : ∀ᵐ u ∂exponentials n, ∀ φ, LipschitzTest φ →
      |φ (y u)-φ (projected j (samples a n ω) u)| ≤ E (ω,u) := by
    filter_upwards [ae_sum_pos_and_onFace_one i] with z hz
    exact abs_sub_le_budgetError hf hd hd₀ ha hD i hz.2
  have hh := tab_le j (b := expected ν) hi he
    (DirichletDonsker.controls_integral (ν := ν) hf hg (row canonSample n ω) i)
  unfold tariff tabCost
  refine (add_le_add hh le_rfl).trans ?_
  rw [add_assoc,← two_mul]
  exact add_le_add le_rfl (mul_le_mul_right (lintegral_exponentials_le _ _ _ _ _) _)


theorem exists_ae_eventually_guardCost_le (hd : IsDonskerL2 P F) (hG : MemLp G 2 P)
    (hg : ∀ f ∈ F, ∀ z, |f z| ≤ G z) {ε : ℝ} (he : 0 < ε) :
    ∃ d, 0 < d ∧ ∀ᵐ ω ∂canonLaw P, ∀ᶠ n in atTop,
      guardCost P innovation (centeredPairs P F d) n ω ≤ ENNReal.ofReal ε := by
  have ht := ENNReal.tendsto_ofReal tendsto_one_div_add_atTop_nhds_zero_nat
  rw [ENNReal.ofReal_zero] at ht
  have hs : Tendsto (fun k : ℕ => ENNReal.ofReal (6*√2)*(2*lorentzNorm innovation 2*
      ENNReal.ofReal (1/((k:ℝ)+1)))) atTop (𝓝 0) := by
    simpa using ENNReal.Tendsto.const_mul
      (ENNReal.Tendsto.const_mul ht
        (Or.inr (ENNReal.mul_ne_top (by norm_num) lorentzNorm_innovation_ne_top))
        (a := 2*lorentzNorm innovation 2))
      (Or.inr ENNReal.ofReal_ne_top) (a := ENNReal.ofReal (6*√2))
  obtain ⟨k,hk⟩ := (hs.eventually (gt_mem_nhds (ENNReal.ofReal_pos.mpr he))).exists
  obtain ⟨d,h₁,h₂⟩ := exists_ae_limsup_guardCost_le hd hG.aestronglyMeasurable.aemeasurable hG hg
    integral_innovation_eq_zero lorentzNorm_innovation_ne_top (by positivity : 0 < 1/((k:ℝ)+1))
  refine ⟨d,h₁,?_⟩
  filter_upwards [h₂] with ω hω
  exact (eventually_lt_of_limsup_lt (hω.trans_lt hk)).mono fun _ h => h.le

theorem exists_tariff (hf : ∀ f ∈ F, Measurable f) (hd : IsDonskerL2 P F)
    (hG : MemLp G 2 P) (hg : ∀ f ∈ F, ∀ z, |f z| ≤ G z)
    (hν : ∀ᵐ ω ∂canonLaw P, Tendsto (fun n => dBL
      (bayesCondLaw hg (expMeasure 1) (row canonSample n ω)) ν) atTop (𝓝 0))
    (ε : ℝ) (he : 0 < ε) :
    ∃ r : ℕ → (ℕ → X) → ℝ≥0∞, (∀ n, Measurable (r n)) ∧
    (∀ᵐ ω ∂canonLaw P, ∀ᶠ n in atTop, r n ω ≤ ENNReal.ofReal ε) ∧
    ∀ n, ∀ i : Fin n, JointBound (canonLaw P) (exponentials n)
      (fun z => bootstrap (row canonSample n z.1) i (evals F) z.2)
      (expected ν) (r n) := by
  obtain ⟨D,hD,hF,hlim⟩ := (isGlivenkoCantelli_gc_class hd hf (hG.integrable one_le_two) hg).2
  have h₁ (n ω) (f : X → ℝ) (hf : f ∈ F) :
      ENNReal.ofReal |empDev P canonSample n f ω| ≤ D n ω :=
    (le_iSup₂ (f := fun f (_ : f ∈ F) => ENNReal.ofReal |empDev P canonSample n f ω|)
      f hf).trans (hF n ω)
  let u := ε/25
  have hu : 0 < u := by unfold u;positivity
  obtain ⟨δ,hδ,hg'⟩ := exists_ae_eventually_guardCost_le hd hG hg hu
  obtain ⟨m,a,j,ha⟩ := exists_fin_net hd.2.1 hδ
  refine ⟨fun n => tariff P δ (D n) a j ν n,fun n =>
    tariff_measurable hf P δ (hD n) a j ν n,?_,fun n i =>
    jointBound_canonLaw hf hd hδ ha (hD n) (h₁ n) i ν⟩
  filter_upwards [hlim,hg',hν] with ω hω hω' hv
  have hx := ENNReal.ofReal_pos.mpr hu
  filter_upwards [hω.eventually (ge_mem_nhds hx),hω',hv.eventually (ge_mem_nhds hu),
    tendsto_measure_exponentials_exceptional.eventually (ge_mem_nhds hx),eventually_gt_atTop 0]
      with n hn hs hr hc hp
  refine (tariff_le hf hd hg hδ ha (hD n) ω (h₁ n ω) ⟨0,hp⟩ ν).trans ?_
  have h₂ := ENNReal.ofReal_le_ofReal hr
  refine (add_le_add h₂ (mul_le_mul_right (add_le_add (mul_le_mul_right hc 2)
    (mul_le_mul_right (add_le_add hs (mul_le_mul_right (add_le_add hn hn) 2)) 2)) 2)).trans_eq ?_
  rw [show ε = 25*u by unfold u;ring, ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 25)]
  norm_num
  ring

end NonparametricBayes.OuterTest
end
