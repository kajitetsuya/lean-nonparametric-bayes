/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.SpeciesSampling.PitmanYorMixture
public import NonparametricBayes.SpeciesSampling.PosteriorSpread

/-! # The Pitman–Yor posterior as a mixture of independent random measures
Used for GV (2017), Lemma 14.39, p. 471, and for Franssen and van der Vaart (2022), Theorem 1. The posterior distribution is the law of a mixture with Dirichlet weights. The components are the point masses at the observations, one Pitman–Yor process with the concentration `M+σ`, and one fewer Pitman–Yor processes with the concentration `σ` than there are different observations. The parameter of the weight of an observation is `1-σ` for one representative of every group of equal observations, and one for the other observations. All components are independent. If the discount is zero, the formal statement uses the concentration one for the last components, and the parameters of their weights are zero.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal
open NonparametricBayes.RandomMoments NonparametricBayes.RandomMixture NonparametricBayes.HeadSticks
namespace NonparametricBayes.SpeciesSampling
open scoped RandomPartition

variable {S : Type*} [MeasurableSpace S] (s : StickParameters)

/-- The point mass as a probability measure. -/
def pointMass (y : S) : ProbabilityMeasure S := ⟨Measure.dirac y,inferInstance⟩

/-- The components with one new process. -/
def blockLaws (G : Measure S) [IsProbabilityMeasure G] {n : ℕ} (x : Fin n → S) : Fin (distinctCount x+1) → Measure (ProbabilityMeasure S) :=
  Fin.snoc (fun j => Measure.dirac (pointMass (distinctValue x j))) ((advance s (distinctCount x)).law G)

instance (G : Measure S) [IsProbabilityMeasure G] {n : ℕ} (x : Fin n → S) (i : Fin (distinctCount x+1)) : IsProbabilityMeasure (blockLaws s G x i) := by
  induction i using Fin.lastCases with
  | last => simpa [blockLaws] using inferInstanceAs (IsProbabilityMeasure ((advance s (distinctCount x)).law G))
  | cast j => simpa [blockLaws] using inferInstanceAs (IsProbabilityMeasure (Measure.dirac (pointMass (distinctValue x j))))

theorem total_pos {n : ℕ} (hn : 0 < n) : 0 < s.concentration+n := by
  have h : (1 : ℝ) ≤ n := by exact_mod_cast hn
  linarith [concentration_pos s]

/-- The posterior distribution is a mixture of point masses and one process. -/
theorem posterior_blockMixture_eq [MeasurableEq S] (G : Measure S) [IsProbabilityMeasure G] {n : ℕ}
    (hn : 0 < n) (x : Fin n → S) :
    speciesPosterior (pitmanYorWeights s) G n x = mixtureLaw (fullShape s x) (blockLaws s G x) := by
  let K := distinctCount x
  let y := distinctValue x
  let Q := (advance s K).law G
  have hN := total_pos s hn
  have ha : 0 <
      DirichletVariance.totalShape (fullShape s x) := by rwa
                                                           [totalShape_eq_concentration_add s hn x]
  have hlast : blockLaws s G x (Fin.last K) = Q := by unfold blockLaws; exact Fin.snoc_last _ _
  have hcast (j : Fin K) : blockLaws s G x j.castSucc = Measure.dirac (pointMass (y j)) := by unfold blockLaws; exact Fin.snoc_castSucc _ _ j
  refine law_ext_moments fun h hh hB k => ?_
  have hL := measurable_total hh
  have hT : Measurable fun P : ProbabilityMeasure S => total h P^k := hL.pow_const k
  have hd := measurable_headDraw y
  have h₁ : ∫⁻ P, total h P^k ∂speciesPosterior (pitmanYorWeights s) G n x = ∫⁻ w, ∫⁻ P, total h (headDraw y (splitLast w,P))^k ∂Q ∂dirichletLaw (fullShape s x) := by
    have h₂ : Measurable fun p : ((Fin K → ℝ) × ℝ) × ProbabilityMeasure S => total h (headDraw y p)^k := hT.comp hd
    rw [pitmanYor_posterior_dirichlet_eq s G hn x]
    refine (lintegral_map hT hd).trans ((lintegral_prod _ h₂.aemeasurable).trans ?_)
    exact lintegral_map h₂.lintegral_prod_right' measurable_splitLast
  have h₃ : ∫⁻ P, total h P^k ∂mixtureLaw (fullShape s x) (blockLaws s G x) = ∫⁻ w, ∫⁻ P, total h (mixture (w,P))^k ∂Measure.pi (blockLaws s G x) ∂dirichletLaw (fullShape s x) := by
    have h₂ : Measurable fun p : (Fin (K+1) → ℝ) × (Fin (K+1) → ProbabilityMeasure S) => total h (mixture p)^k := hT.comp measurable_mixture
    exact (lintegral_map hT measurable_mixture).trans (lintegral_prod _ h₂.aemeasurable)
  rw [h₁,h₃]
  refine lintegral_congr_ae ?_
  filter_upwards [DirichletVariance.ae_weights_eq_one ha] with w hw
  have hw₀ (i : Fin (K+1)) : 0 ≤ w i := (hw.2 i).1
  have h₄ : ∀ᵐ P ∂Measure.pi (blockLaws s G x), total h (mixture (w,P))^k = total h (headDraw y (splitLast w,P (Fin.last K)))^k := by
    have h₅ : ∀ᵐ P ∂Measure.pi (blockLaws s G x), ∀ j : Fin K, total h (P j.castSucc) = h (y j) := by
      refine ae_all_iff.mpr fun j => ?_
      refine (measurePreserving_eval (blockLaws s G x) j.castSucc).quasiMeasurePreserving.ae (p := fun R : ProbabilityMeasure S => total h R = h (y j)) ?_
      rw [hcast j]
      refine (ae_dirac_iff (p := fun R : ProbabilityMeasure S => total h R = h (y j)) (hL (measurableSet_singleton _))).mpr ?_
      exact lintegral_dirac' _ hh
    filter_upwards [h₅] with P hP
    refine congrArg (·^k) ?_
    rw [total_eq_sum hw₀ hw.1,Fin.sum_univ_castSucc]
    have hu : headMeasure y (splitLast w,P (Fin.last K)) univ = 1 := by
      change (atomicMass y (fun j : Fin K => w j.castSucc)+ENNReal.ofReal (w (Fin.last K)) • (P (Fin.last K) : Measure S)) univ = 1
      rw [add_apply,measure_atomicMass_univ_eq y fun j => hw₀ _,smul_apply,measure_univ,smul_eq_mul,
          mul_one,← ENNReal.ofReal_add (Finset.sum_nonneg fun j _ => hw₀ _) (hw₀ _),←
            Fin.sum_univ_castSucc,hw.1,ENNReal.ofReal_one]
    unfold headDraw
    conv_rhs => rw [RandomMoments.total,orElse_coe hu]
    change _ = ∫⁻ z, h z ∂(atomicMass y (fun j : Fin K => w j.castSucc)+ENNReal.ofReal (w (Fin.last K)) • (P (Fin.last K) : Measure S))
    unfold atomicMass
    rw [lintegral_add_measure,lintegral_finsetSum_measure,lintegral_smul_measure]
    refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun j _ => ?_) rfl
    rw [lintegral_smul_measure,lintegral_dirac' _ hh,hP j]
    rfl
  rw [lintegral_congr_ae h₄]
  have h₇ : Measurable fun P : ProbabilityMeasure S => total h (headDraw y (splitLast w,P))^k := hT.comp (hd.comp measurable_prodMk_left)
  have h₆ := (measurePreserving_eval (blockLaws s G x) (Fin.last K)).lintegral_comp h₇
  rw [hlast] at h₆
  exact h₆.symm

/-- The series of a scaled constant. -/
def powerSeriesOf (c M : ℝ) : PowerSeries ℝ := PowerSeries.mk fun n => rising M n*c^n/(n.factorial : ℝ)

theorem rising_sum (M : ℝ) (n : ℕ) : M*∑ k ∈ Finset.range (n+1), rising M k/(k.factorial : ℝ) = rising M (n+1)/(n.factorial : ℝ) := by
  induction n with
  | zero => simp [rising]
  | succ n ih =>
    have h : rising M (n+2) = rising M (n+1)*(M+((n+1 : ℕ) : ℝ)) := Finset.prod_range_succ _ _
    have h₁ : (((n+1).factorial : ℕ) : ℝ) = ((n : ℝ)+1)*(n.factorial : ℝ) := by push_cast [Nat.factorial_succ]; ring
    have h₂ : (n.factorial : ℝ) ≠ 0 := by positivity
    have h₃ : (n : ℝ)+1 ≠ 0 := by positivity
    rw [Finset.sum_range_succ,mul_add,ih,h,h₁]
    push_cast
    field_simp
    ring

/-- The series of scaled constants are multiplicative in the parameter. -/
theorem powerSeriesOf_prod (c : ℝ) {I : Type*} (t : Finset I) {M : I → ℝ} (hM : ∀ i, 0 ≤ M i) : ∏ i ∈ t, powerSeriesOf c (M i) = powerSeriesOf c (∑ i ∈ t, M i) := by
  refine MomentConvolution.family_prod (σ := 0) (g := PowerSeries.mk fun j => c^(j+1)) le_rfl (fun M _ => ?_) (fun M _ => ?_) t hM
  · rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply,powerSeriesOf,PowerSeries.coeff_mk]
    simp [rising]
  · ext n
    rw [PowerSeries.coeff_derivative,PowerSeries.coeff_C_mul,PowerSeries.coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    simp only [powerSeriesOf,PowerSeries.coeff_mk,add_zero]
    have h : ∑ j ∈ Finset.range (n+1), c^(j+1)*(rising M (n-j)*c^(n-j)/((n-j).factorial : ℝ)) = c^(n+1)*∑ k ∈ Finset.range (n+1), rising M k/(k.factorial : ℝ) := by
      rw [← Finset.sum_range_reflect (fun k => rising M k/(k.factorial : ℝ)),Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hj₁ : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      have h₁ : n+1-1-j = n-j := by omega
      have h₂ : c^(n+1) = c^(j+1)*c^(n-j) := by rw [← pow_add]; congr 1; omega
      rw [h₁,h₂]
      ring
    have h₁ : (((n+1).factorial : ℕ) : ℝ) = ((n : ℝ)+1)*(n.factorial : ℝ) := by push_cast [Nat.factorial_succ]; ring
    have h₂ : (n.factorial : ℝ) ≠ 0 := by positivity
    have h₃ : (n : ℝ)+1 ≠ 0 := by positivity
    rw [h,mul_left_comm,rising_sum,h₁]
    field_simp

theorem cellSeries_eq_powerSeriesOf (a : ℝ) (y : S) {h : S → ℝ≥0∞} (hh : Measurable h) :
    cellSeries a (Measure.dirac (pointMass y)) h = powerSeriesOf (h y).toReal a := by
  ext n
  have h₁ : powerMean (Measure.dirac (pointMass y)) h n = h y^n := by
    unfold powerMean
    rw [lintegral_dirac' _ ((measurable_total hh).pow_const n)]
    exact congrArg (·^n) (lintegral_dirac' _ hh)
  simp only [cellSeries,powerSeriesOf,PowerSeries.coeff_mk]
  rw [h₁,ENNReal.toReal_pow]

/-- An observation that represents a label. -/
def representative {n : ℕ} (x : Fin n → S) (j : Fin (distinctCount x)) : Fin n :=
    ((isPath_blockLabels (Setoid.ker x)).exists_label_eq j.isLt).choose

omit [MeasurableSpace S] in
theorem labels_eq_val {n : ℕ} (x : Fin n → S) (j : Fin (distinctCount x)) :
    labels x (representative x j) = j :=
      ((isPath_blockLabels (Setoid.ker x)).exists_label_eq j.isLt).choose_spec

/-- The label of an observation as an index. -/
def labelIndex {n : ℕ} (x : Fin n → S) (i : Fin n) : Fin (distinctCount x) := ⟨labels x i,lt_height _ i⟩

/-- One observation of every group of equal observations is its representative. -/
def IsRepresentative {n : ℕ} (x : Fin n → S) (i : Fin n) : Prop := representative x (labelIndex x i) = i

omit [MeasurableSpace S] in
open scoped Classical in
/-- A sum over the representatives is a sum over the different observations. -/
theorem sum_representative {n : ℕ} (x : Fin n → S) (f : S → ℝ) : ∑ i, (if IsRepresentative x i then f (x i) else 0) = ∑ j, f (distinctValue x j) := by
  rw [← Finset.sum_filter]
  refine Finset.sum_bij' (fun i _ => labelIndex x i) (fun j _ => representative x j) (fun _ _ => Finset.mem_univ _) (fun j _ => ?_) (fun i hi => (Finset.mem_filter.mp hi).2) (fun j _ => ?_) (fun i hi => ?_)
  · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩
    have h : labelIndex x (representative x j) = j := Fin.ext (labels_eq_val x j)
    unfold IsRepresentative
    rw [h]
  · exact Fin.ext (labels_eq_val x j)
  · exact congrArg f (distinctValue_eq x i).symm

open scoped Classical in
/-- The parameter of the weight of an observation. -/
def observationShape {n : ℕ} (x : Fin n → S) (i : Fin n) : ℝ≥0 := if IsRepresentative x i then (1-s.discount).toNNReal else 1

/-- The parameter of the weight of a process. -/
def processShape {K : ℕ} (i : Fin K) : ℝ≥0 := if (i : ℕ) = 0 then (s.concentration+s.discount).toNNReal else s.discount.toNNReal

/-- The law of a process in the mixture. -/
def processLaw (G : Measure S) [IsProbabilityMeasure G] {K : ℕ} (i : Fin K) : Measure (ProbabilityMeasure S) :=
  if (i : ℕ) = 0 then (withConcentration s (s.concentration+s.discount)).law G else (withConcentration s s.discount).law G

instance (G : Measure S) [IsProbabilityMeasure G] {K : ℕ} (i : Fin K) : IsProbabilityMeasure (processLaw s G i) := by
  unfold processLaw
  split_ifs <;> infer_instance

/-- The parameters of the weights in the mixture with one component for every observation. -/
def cellShape {n : ℕ} (x : Fin n → S) : Fin n ⊕ Fin (distinctCount x) → ℝ≥0 := Sum.elim (observationShape s x) (processShape s)

/-- The components of the mixture with one component for every observation. -/
def cellLaws (G : Measure S) [IsProbabilityMeasure G] {n : ℕ} (x : Fin n → S) : Fin n ⊕ Fin (distinctCount x) → Measure (ProbabilityMeasure S) :=
  Sum.elim (fun i => Measure.dirac (pointMass (x i))) (processLaw s G)

instance (G : Measure S) [IsProbabilityMeasure G] {n : ℕ} (x : Fin n → S) (i : Fin n ⊕ Fin (distinctCount x)) : IsProbabilityMeasure (cellLaws s G x i) := by
  rcases i with j | i
  · exact inferInstanceAs (IsProbabilityMeasure (Measure.dirac _))
  · exact inferInstanceAs (IsProbabilityMeasure (processLaw s G i))

omit [MeasurableSpace S] in
theorem distinctCount_pos {n : ℕ} (hn : 0 < n) (x : Fin n → S) : 0 < distinctCount x := (Nat.zero_le _).trans_lt (lt_height (labels x) ⟨0,hn⟩)

theorem processShape_zero {K : ℕ} {i : Fin K} (hi : (i : ℕ) = 0) : (processShape s i : ℝ) = s.concentration+s.discount := by
  unfold processShape
  rw [ite_eq_left hi,Real.coe_toNNReal _ (by linarith [s.lower])]

theorem processShape_eq_discount {K : ℕ} {i : Fin K} (hi : (i : ℕ) ≠ 0) : (processShape s i : ℝ) =
    s.discount := by
  unfold processShape
  rw [ite_eq_right hi,Real.coe_toNNReal _ s.range.1]

theorem processShape_sum {K : ℕ} (hK : 0 < K) : ∑ i : Fin K, (processShape s i : ℝ) = s.concentration+K*s.discount := by
  obtain ⟨k,rfl⟩ : ∃ k, K = k+1 := ⟨K-1,by omega⟩
  rw [Fin.sum_univ_succ,processShape_zero s (Fin.val_zero _)]
  have h (i : Fin k) : (processShape s i.succ : ℝ) = s.discount :=
      processShape_eq_discount s (by rw [Fin.val_succ]; exact Nat.succ_ne_zero _)
  simp only [h,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  push_cast
  ring

omit [MeasurableSpace S] in
open scoped Classical in
theorem observationShape_coe {n : ℕ} (x : Fin n → S) (i : Fin n) : (observationShape s x i : ℝ) = 1-if IsRepresentative x i then s.discount else 0 := by
  unfold observationShape
  split_ifs
  · exact Real.coe_toNNReal _ (sub_nonneg.mpr s.range.2.le)
  · simp

omit [MeasurableSpace S] in
/-- A weighted sum over the observations. -/
theorem observationShape_sum {n : ℕ} (x : Fin n → S) (f : S → ℝ) : ∑ i, (observationShape s x i : ℝ)*f (x i) = ∑ i, f (x i)-s.discount*∑ j, f (distinctValue x j) := by
  classical
  rw [← sum_representative x f,Finset.mul_sum,← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [observationShape_coe]
  split_ifs <;> ring

omit [MeasurableSpace S] in
theorem cellShape_sum {n : ℕ} (hn : 0 < n) (x : Fin n → S) : ((∑ i, cellShape s x i : ℝ≥0) : ℝ) = s.concentration+n := by
  have h := observationShape_sum s x fun _ => 1
  simp only [mul_one,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at h
  rw [NNReal.coe_sum,Fintype.sum_sum_type]
  change ∑ i, (observationShape s x i : ℝ)+∑ i : Fin (distinctCount x), (processShape s i : ℝ) = _
  rw [h,processShape_sum s (distinctCount_pos hn x)]
  ring

omit [MeasurableSpace S] in
/-- The parameters of the observations with one label have the parameter of the Dirichlet law as sum. -/
theorem sum_filter_eq_eq_dirichletShape {n : ℕ} (x : Fin n → S) (j : Fin (distinctCount x)) :
    ∑ i ∈ Finset.univ.filter (labelIndex x · = j), (observationShape s x i : ℝ) =
      dirichletShape s (labels x) j := by
  classical
  simp only [observationShape_coe]
  rw [Finset.sum_sub_distrib,dirichletShape_coe s (isPath_blockLabels (Setoid.ker x)),Finset.sum_const,nsmul_eq_mul,mul_one]
  refine congrArg₂ (· - ·) (congrArg (fun k : ℕ => (k : ℝ)) (congrArg Finset.card (Finset.filter_congr fun i _ => ?_))) ?_
  · exact Fin.ext_iff (a := labelIndex x i) (b := j)
  · rw [Finset.sum_eq_single (representative x j)]
    · have h : labelIndex x (representative x j) = j := Fin.ext (labels_eq_val x j)
      refine ite_eq_left ?_
      unfold IsRepresentative
      rw [h]
    · intro i hi h
      refine ite_eq_right fun h₁ => h ?_
      rw [← (Finset.mem_filter.mp hi).2]
      exact h₁.symm
    · intro h
      have hm : representative x j ∈ Finset.univ.filter (labelIndex x · = j) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _,Fin.ext (labels_eq_val x j)⟩
      exact absurd hm h

/-- The posterior distribution is a mixture with one independent component for every observation and one for every different observation. -/
theorem posterior_cellMixture_eq [MeasurableEq S] (G : Measure S) [IsProbabilityMeasure G] {n : ℕ}
    (hn : 0 < n) (x : Fin n → S) [Nonempty (Fin n ⊕ Fin (distinctCount x))] :
    speciesPosterior (pitmanYorWeights s) G n x = mixtureLaw (cellShape s x) (cellLaws s G x) := by
  have hK := distinctCount_pos hn x
  have hN := total_pos s hn
  have hb := advance_pos s hK
  have h₀ : ((∑ i, fullShape s x i : ℝ≥0) : ℝ) = s.concentration+n := by
    have := totalShape_eq_concentration_add s hn x
    rw [NNReal.coe_sum]
    exact this
  have h₁ : ∑ i, fullShape s x i = ∑ i, cellShape s x i := NNReal.coe_injective (h₀.trans (cellShape_sum s hn x).symm)
  rw [posterior_blockMixture_eq s G hn x]
  refine mixtureLaw_ext _ _ (NNReal.coe_pos.mp (h₀ ▸ hN)) _ _ h₁ fun h hh hB => ?_
  obtain ⟨B,hB⟩ := hB
  rw [Fin.prod_univ_castSucc,Fintype.prod_sum_type]
  refine congrArg₂ (· * ·) ?_ ?_
  · rw [← Finset.prod_fiberwise Finset.univ (labelIndex x)]
    refine Finset.prod_congr rfl fun j _ => ?_
    unfold fullShape blockLaws
    rw [Fin.snoc_castSucc,Fin.snoc_castSucc,cellSeries_eq_powerSeriesOf _ _ hh,
        ← sum_filter_eq_eq_dirichletShape,← powerSeriesOf_prod _ _ fun i => NNReal.coe_nonneg _]
    refine Finset.prod_congr rfl fun i hi => ?_
    change _ = cellSeries _ (Measure.dirac (pointMass (x i))) h
    rw [cellSeries_eq_powerSeriesOf _ _ hh]
    have h₂ : distinctValue x j =
        x i := by rw [← (Finset.mem_filter.mp hi).2]; exact distinctValue_eq x i
    rw [h₂]
    rfl
  · have h₂ : advance s (distinctCount x) = withConcentration s (s.concentration+distinctCount x*s.discount) := by
      unfold advance withConcentration
      simp only [ite_eq_left hb]
    unfold fullShape blockLaws
    rw [Fin.snoc_last,Fin.snoc_last,Real.coe_toNNReal _ hb.le,h₂]
    change scaledSeries s G h _ = _
    rw [← processShape_sum s hK,← scaledSeries_prod s G hh hB fun i => NNReal.coe_nonneg _]
    refine Finset.prod_congr rfl fun i _ => ?_
    change _ = cellSeries (processShape s i) (processLaw s G i) h
    by_cases hi : (i : ℕ) = 0
    · rw [processShape_zero s hi]
      simp only [processLaw,hi,ite_true,scaledSeries]
    · rw [processShape_eq_discount s hi]
      simp only [processLaw,hi,ite_false,scaledSeries]

end NonparametricBayes.SpeciesSampling
