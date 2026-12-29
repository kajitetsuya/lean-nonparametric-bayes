/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.SpeciesSampling.PitmanYorPosterior
public import NonparametricBayes.SpeciesSampling.DirichletVariance
public import NonparametricBayes.SpeciesSampling.SpeciesMoments

/-! # The center and the spread of integrals under the Pitman–Yor posterior
Used for GV (2017), Theorem 14.38, p. 470. Under the posterior distribution, the integral of a bounded function is close to an explicit center. For at least one observation, the mean squared distance is at most `10*B^2` divided by the sample size plus the concentration, where `B` is a bound of the function. This holds for every vector of observations and every center measure. The kernel is a posterior distribution if the center measure has no atoms.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Classical
namespace NonparametricBayes.SpeciesSampling
open scoped RandomPartition
open BridgeLimit (atMeasure measurable_atMeasure)
open DirichletVariance

variable {S : Type*} [MeasurableSpace S] (s : StickParameters)

/-- The center of the integral of a function under the posterior distribution. -/
def posteriorCenter (G : Measure S) (f : S → ℝ) {n : ℕ} (x : Fin n → S) : ℝ :=
  (∑ i, f (x i)-s.discount*∑ j, f (distinctValue x j)+(s.concentration+distinctCount x*s.discount)*∫ y, f y ∂G)/(s.concentration+n)

omit [MeasurableSpace S] in
/-- The sum over the observations, grouped by their values. -/
theorem sum_distinctValue (f : S → ℝ) {n : ℕ} (x : Fin n → S) : ∑ j : Fin (distinctCount x), (labelCount (labels x) j : ℝ)*f (distinctValue x j) = ∑ i, f (x i) := by
  let e (i : Fin n) : Fin (distinctCount x) := ⟨labels x i,lt_height _ i⟩
  rw [← Finset.sum_fiberwise Finset.univ e]
  refine Finset.sum_congr rfl fun j _ => ?_
  have h (i : Fin n) (hi : i ∈ Finset.univ.filter (e · = j)) : f (x i) = f (distinctValue x j) := by
    rw [← (Finset.mem_filter.mp hi).2]
    exact congrArg f (distinctValue_eq x i).symm
  rw [Finset.sum_congr rfl h,Finset.sum_const,nsmul_eq_mul]
  refine congrArg (fun k : ℕ => (k : ℝ)*_) (congrArg Finset.card (Finset.filter_congr fun i _ => ?_))
  exact (Fin.ext_iff (a := e i) (b := j)).symm

/-- The parameters of the Dirichlet vector with the weight of the new process. -/
def fullShape {n : ℕ} (x : Fin n → S) : Fin (distinctCount x+1) → ℝ≥0 := Fin.snoc (dirichletShape s (labels x)) (s.concentration+distinctCount x*s.discount).toNNReal

omit [MeasurableSpace S] in
theorem totalShape_eq_concentration_add {n : ℕ} (hn : 0 < n) (x : Fin n → S) :
    totalShape (fullShape s x) = s.concentration+n := by
  have hc : IsPath (labels x) := isPath_blockLabels (Setoid.ker x)
  have hK : 0 < distinctCount x := (Nat.zero_le _).trans_lt (lt_height (labels x) ⟨0,hn⟩)
  have h := dirichletShape_sum s hc
  rw [NNReal.coe_sum] at h
  unfold totalShape fullShape
  rw [Fin.sum_univ_castSucc]
  simp only [Fin.snoc_castSucc,Fin.snoc_last]
  rw [h,Real.coe_toNNReal _ (advance_pos s hK).le]
  ring

/-- The values of the function at the different observations, and the mean under the center measure. -/
def fullValue (G : Measure S) (f : S → ℝ) {n : ℕ} (x : Fin n → S) : Fin (distinctCount x+1) → ℝ := Fin.snoc (fun j => f (distinctValue x j)) (∫ y, f y ∂G)

theorem weightedMean_eq_posteriorCenter (G : Measure S) (f : S → ℝ) {n : ℕ} (hn : 0 < n)
    (x : Fin n → S) : weightedMean (fullShape s x) (fullValue G f x) = posteriorCenter s G f x := by
  have hc : IsPath (labels x) := isPath_blockLabels (Setoid.ker x)
  have hK : 0 < distinctCount x := (Nat.zero_le _).trans_lt (lt_height (labels x) ⟨0,hn⟩)
  unfold weightedMean posteriorCenter
  rw [totalShape_eq_concentration_add s hn x,Fin.sum_univ_castSucc]
  unfold fullShape fullValue
  simp only [Fin.snoc_castSucc,Fin.snoc_last,dirichletShape_coe s hc,sub_mul]
  rw [Finset.sum_sub_distrib,sum_distinctValue,← Finset.mul_sum,Real.coe_toNNReal _ (advance_pos s hK).le]

theorem abs_mean_le (G : Measure S) [IsProbabilityMeasure G] {f : S → ℝ} {B : ℝ} (hB : ∀ y, abs (f y) ≤ B) : abs (∫ y, f y ∂G) ≤ B := by
  have h := norm_integral_le_of_norm_le_const (μ := G) (f := f) (ae_of_all _ hB)
  rwa [probReal_univ,mul_one] at h

/-- The integral under the random measure with a given Dirichlet vector. -/
theorem atMeasure_headDraw_eq {K : ℕ} (y : Fin K → S) {f : S → ℝ} (hf : Measurable f) {B : ℝ}
    (hB : ∀ y, abs (f y) ≤ B) {p : Fin (K+1) → ℝ} (h₁ : ∑ i, p i = 1)
      (h₀ : ∀ i, p i ∈ Icc (0 : ℝ) 1)
    (Q : ProbabilityMeasure S) : atMeasure f (headDraw y (HeadSticks.splitLast p,Q)) = ∑ j : Fin K, p j.castSucc*f (y j)+p (Fin.last K)*atMeasure f Q := by
  have hi (μ : Measure S) [IsFiniteMeasure μ] : Integrable f μ := Integrable.of_bound hf.aestronglyMeasurable B (ae_of_all _ hB)
  have ht : atomicMass y (fun j : Fin K => p j.castSucc) univ =
      ENNReal.ofReal (∑ j : Fin K, p j.castSucc) := measure_atomicMass_univ_eq y fun j => (h₀ _).1
  have hu : headMeasure y (HeadSticks.splitLast p,Q) univ = 1 := by
    change (atomicMass y (fun j : Fin K => p j.castSucc)+ENNReal.ofReal (p (Fin.last K)) • (Q : Measure S)) univ = 1
    rw [add_apply,ht,smul_apply,measure_univ,smul_eq_mul,mul_one,← ENNReal.ofReal_add (Finset.sum_nonneg fun j _ => (h₀ _).1) (h₀ _).1,← Fin.sum_univ_castSucc,h₁,ENNReal.ofReal_one]
  have hfin : IsFiniteMeasure (atomicMass y (fun j : Fin K => p j.castSucc)) := ⟨by rw [ht]; exact ENNReal.ofReal_lt_top⟩
  unfold atMeasure headDraw
  rw [orElse_coe hu]
  change ∫ z, f z ∂(atomicMass y (fun j : Fin K => p j.castSucc)+ENNReal.ofReal (p (Fin.last K)) • (Q : Measure S)) = _
  rw [integral_add_measure (hi _) ((hi _).smul_measure ENNReal.ofReal_ne_top),integral_smul_measure,ENNReal.toReal_ofReal (h₀ _).1,integral_atomicMass y (fun j => (h₀ _).1) hf.stronglyMeasurable]
  rfl

/-- A bound for the mean squared distance between the integral and its center under the posterior distribution. -/
theorem posterior_spread [MeasurableEq S] (G : Measure S) [IsProbabilityMeasure G] {f : S → ℝ} (hf : Measurable f) {B : ℝ} (hB : ∀ y, abs (f y) ≤ B) {n : ℕ} (hn : 0 < n) (x : Fin n → S) :
    Integrable (fun P => (atMeasure f P-posteriorCenter s G f x)^2) (speciesPosterior (pitmanYorWeights s) G n x) ∧
      ∫ P, (atMeasure f P-posteriorCenter s G f x)^2 ∂speciesPosterior (pitmanYorWeights s) G n x ≤ 10*B^2/(s.concentration+n) := by
  let c := posteriorCenter s G f x
  let D := dirichletLaw (fullShape s x)
  let Q := (advance s (distinctCount x)).law G
  let u := fullValue G f x
  let g := ∫ y, f y ∂G
  let T (z : (Fin (distinctCount x+1) → ℝ) × ProbabilityMeasure S) : ProbabilityMeasure S := headDraw (distinctValue x) (HeadSticks.splitLast z.1,z.2)
  have hK : 0 < distinctCount x := (Nat.zero_le _).trans_lt (lt_height (labels x) ⟨0,hn⟩)
  have hb : 0 < s.concentration+distinctCount x*s.discount := advance_pos s hK
  have hn₁ : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hN : 0 < s.concentration+n := by linarith [concentration_pos s]
  have ha : 0 < totalShape (fullShape s x) := by rwa [totalShape_eq_concentration_add s hn x]
  have hD : IsProbabilityMeasure D := inferInstanceAs (IsProbabilityMeasure (dirichletLaw _))
  have hT : Measurable T := (measurable_headDraw _).comp ((HeadSticks.measurable_splitLast.comp measurable_fst).prodMk measurable_snd)
  have hlaw : speciesPosterior (pitmanYorWeights s) G n x = (D.prod Q).map T := by
    have h := Measure.map_prod_map D Q (HeadSticks.measurable_splitLast (K := distinctCount x)) measurable_id
    rw [Measure.map_id] at h
    refine (pitmanYor_posterior_dirichlet_eq s G hn x).trans ?_
    refine (congrArg (Measure.map _) h).trans ?_
    exact Measure.map_map (measurable_headDraw _) (HeadSticks.measurable_splitLast.prodMap measurable_id)
  have hat : Measurable (atMeasure f : ProbabilityMeasure S → ℝ) := measurable_atMeasure hf
  have hg : abs g ≤ B := abs_mean_le G hB
  have hm : Measurable fun P : ProbabilityMeasure S => (atMeasure f P-c)^2 := (hat.sub_const c).pow_const 2
  have hbd (P : ProbabilityMeasure S) : ‖(atMeasure f P-c)^2‖ ≤ (B+abs c)^2 := by
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _),← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) ((abs_sub _ _).trans (add_le_add_left (abs_mean_le (P : Measure S) hB) _)) 2
  have hint (μ : Measure (ProbabilityMeasure S)) [IsFiniteMeasure μ] : Integrable (fun P : ProbabilityMeasure S => (atMeasure f P-c)^2) μ :=
    Integrable.of_bound hm.aestronglyMeasurable _ (ae_of_all _ hbd)
  refine ⟨hint _,?_⟩
  let A (p : Fin (distinctCount x+1) → ℝ) : ℝ := (∑ i, p i*u i-weightedMean (fullShape s x) u)^2
  let H (P : ProbabilityMeasure S) : ℝ := (atMeasure f P-g)^2
  have hA := integrable_sq_sum_and_integral_dirichletLaw_eq ha u
  have hf₂ : MemLp f 2 G := MemLp.of_bound hf.aestronglyMeasurable B (ae_of_all _ hB)
  have hH := pitmanYor_variance (advance s (distinctCount x)) G hf hf₂
  have hl := coordinate_mean ha (Fin.last _)
  have hle : ∀ᵐ z ∂D.prod Q, (atMeasure f (T z)-c)^2 ≤ 2*A z.1+2*(z.1 (Fin.last _)*H z.2) := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae (ae_weights_eq_one ha)] with z hz
    have h₁ : atMeasure f (T z) = _ := atMeasure_headDraw_eq (distinctValue x) hf hB hz.1 hz.2 z.2
    have h₂ : ∑ i, z.1 i*u i = ∑ j : Fin (distinctCount x), z.1 j.castSucc*f (distinctValue x j)+z.1 (Fin.last _)*g := by
      rw [Fin.sum_univ_castSucc]
      simp only [u,fullValue,Fin.snoc_castSucc,Fin.snoc_last]
      rfl
    have h₃ : weightedMean (fullShape s x) u = c := weightedMean_eq_posteriorCenter s G f hn x
    have h₄ : atMeasure f (T z)-c = (∑ i, z.1 i*u i-c)+z.1 (Fin.last _)*(atMeasure f z.2-g) := by rw [h₁,h₂]; ring
    obtain ⟨h₅,h₆⟩ := hz.2 (Fin.last _)
    simp only [A,H,h₃,h₄]
    have h₇ : (z.1 (Fin.last _)*(atMeasure f z.2-g))^2 ≤ z.1 (Fin.last _)*(atMeasure f z.2-g)^2 := by
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_right (by nlinarith) (sq_nonneg _)
    nlinarith [sq_nonneg ((∑ i, z.1 i*u i-c)-z.1 (Fin.last _)*(atMeasure f z.2-g))]
  have i₁ : Integrable (fun z : (Fin (distinctCount x+1) → ℝ) × ProbabilityMeasure S => 2*A z.1) (D.prod Q) := (hA.1.comp_fst Q).const_mul 2
  have i₂ : Integrable (fun z : (Fin (distinctCount x+1) → ℝ) × ProbabilityMeasure S => 2*(z.1 (Fin.last _)*H z.2)) (D.prod Q) := (hl.1.mul_prod hH.2.1).const_mul 2
  have hu (i) : u i^2 ≤ B^2 := by
    refine sq_le_sq' ?_ ?_ <;> refine Fin.lastCases ?_ (fun j => ?_) i <;> simp only [u,fullValue,Fin.snoc_castSucc,Fin.snoc_last]
    · exact (abs_le.mp hg).1
    · exact (abs_le.mp (hB _)).1
    · exact (abs_le.mp hg).2
    · exact (abs_le.mp (hB _)).2
  have e₁ : ∫ p, A p ∂D ≤ B^2/(s.concentration+n) := by
    refine (variance_le ha hu).trans ?_
    rw [totalShape_eq_concentration_add s hn x]
    exact div_le_div_of_nonneg_left (sq_nonneg B) hN (by linarith)
  have e₂ : ∫ p, p (Fin.last _) ∂D = (s.concentration+distinctCount x*s.discount)/(s.concentration+n) := by
    refine hl.2.trans ?_
    rw [totalShape_eq_concentration_add s hn x]
    simp only [fullShape,Fin.snoc_last,Real.coe_toNNReal _ hb.le]
  have e₃ : ∫ P, H P ∂Q ≤ 4*B^2/(s.concentration+distinctCount x*s.discount) := by
    refine hH.2.2.trans_le ?_
    have h₁ : ∫ y, (f y-∫ z, f z ∂G)^2 ∂G ≤ 4*B^2 := by
      have h₂ (y : S) : ‖(f y-∫ z, f z ∂G)^2‖ ≤ 4*B^2 := by
        rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _),← sq_abs]
        refine (pow_le_pow_left₀ (abs_nonneg _) ((abs_sub _ _).trans (add_le_add (hB y) hg)) 2).trans_eq (by ring)
      have h₃ := norm_integral_le_of_norm_le_const (μ := G) (ae_of_all _ h₂)
      rw [probReal_univ,mul_one] at h₃
      exact (le_abs_self _).trans h₃
    have h₂ : 0 ≤ ∫ y, (f y-∫ z, f z ∂G)^2 ∂G := integral_nonneg fun _ => sq_nonneg _
    change (1-s.discount)/(s.concentration+distinctCount x*s.discount+1)*_ ≤ _
    have h₃ : (1-s.discount)/(s.concentration+distinctCount x*s.discount+1) ≤ 1/(s.concentration+distinctCount x*s.discount) :=
      div_le_div₀ zero_le_one (by linarith [s.range.1]) hb (by linarith)
    refine (mul_le_mul h₃ h₁ h₂ (by positivity)).trans_eq (by ring)
  have h₀ : ∫ P, (atMeasure f P-c)^2 ∂speciesPosterior (pitmanYorWeights s) G n x = ∫ z, (atMeasure f (T z)-c)^2 ∂D.prod Q := by
    rw [hlaw]
    exact integral_map hT.aemeasurable hm.aestronglyMeasurable
  have hTi : Integrable (fun z => (atMeasure f (T z)-c)^2) (D.prod Q) := Integrable.of_bound (hm.comp hT).aestronglyMeasurable _ (ae_of_all _ fun z => hbd (T z))
  refine h₀.trans_le ((integral_mono_ae hTi (i₁.add i₂) hle).trans ?_)
  have e₄ : ∫ z : (Fin (distinctCount x+1) → ℝ) × ProbabilityMeasure S, 2*A z.1 ∂D.prod Q = 2*∫ p, A p ∂D := by
    rw [integral_const_mul]
    refine congrArg (2*·) ?_
    have h := integral_prod_mul (μ := D) (ν := Q) A fun _ => (1 : ℝ)
    simpa using h
  have e₅ : ∫ z : (Fin (distinctCount x+1) → ℝ) × ProbabilityMeasure S, 2*(z.1 (Fin.last _)*H z.2) ∂D.prod Q = 2*((∫ p, p (Fin.last _) ∂D)*∫ P, H P ∂Q) := by
    rw [integral_const_mul]
    exact congrArg (2*·) (integral_prod_mul (μ := D) (ν := Q) (fun p => p (Fin.last _)) H)
  refine (integral_add i₁ i₂).trans_le ?_
  rw [e₄,e₅,e₂]
  have h₁ : (s.concentration+distinctCount x*s.discount)/(s.concentration+n)*∫ P, H P ∂Q ≤ 4*B^2/(s.concentration+n) := by
    refine (mul_le_mul_of_nonneg_left e₃ (by positivity)).trans_eq ?_
    field_simp
  have h₂ : 10*B^2/(s.concentration+n) = 2*(B^2/(s.concentration+n))+2*(4*B^2/(s.concentration+n)) := by ring
  rw [h₂]
  linarith

/-- Chebyshev's inequality for the posterior distribution. -/
theorem measure_speciesPosterior_le [MeasurableEq S] (G : Measure S) [IsProbabilityMeasure G]
    {f : S → ℝ} (hf : Measurable f) {B : ℝ} (hB : ∀ y, abs (f y) ≤ B) {n : ℕ} (hn : 0 < n)
      (x : Fin n → S)
    {ε : ℝ} (hε : 0 < ε) :
    speciesPosterior (pitmanYorWeights s) G n x {P | ε ≤ abs (atMeasure f P-posteriorCenter s G f x)} ≤ ENNReal.ofReal (10*B^2/(s.concentration+n)/ε^2) := by
  obtain ⟨h₁,h₂⟩ := posterior_spread s G hf hB hn x
  have h₃ := mul_meas_ge_le_integral_of_nonneg (ae_of_all _ fun P => sq_nonneg _) h₁ (ε^2)
  have h₄ : {P : ProbabilityMeasure S | ε ≤ abs (atMeasure f P-posteriorCenter s G f x)} ⊆ {P | ε^2 ≤ (atMeasure f P-posteriorCenter s G f x)^2} := fun P hP => by
    have h := pow_le_pow_left₀ hε.le (show ε ≤ abs _ from hP) 2
    rwa [sq_abs] at h
  refine (measure_mono h₄).trans ?_
  rw [← ofReal_measureReal]
  refine ENNReal.ofReal_le_ofReal ((le_div_iff₀ (by positivity)).mpr ?_)
  rw [mul_comm]
  exact h₃.trans h₂

end NonparametricBayes.SpeciesSampling
