/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.SpeciesSampling.PitmanYorPartition
public import NonparametricBayes.SpeciesSampling.StickHeads

/-! # The posterior distribution of the Pitman–Yor process
GV (2017), Theorem 14.37, pp. 469–470. The discount is nonnegative. The center measure has no atoms in `pitmanYor_posterior`; the formula for the law does not need this. Given the observations, the posterior is the law of `R*∑ W j δ(X̃ j)+(1-R)*Q`. The variable `R` has a beta law, `W` has a Dirichlet law, `Q` is a Pitman–Yor process with the same discount `σ` and the concentration `M+K*σ`, where `K` is the number of different observations, and the three are independent.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Classical
namespace NonparametricBayes.SpeciesSampling
open scoped RandomPartition

variable {S : Type*} [MeasurableSpace S]

/-- The parameters after `K` different observations. -/
def advance (s : StickParameters) (K : ℕ) : StickParameters where
  discount := s.discount
  concentration := s.concentration+K*s.discount
  range := s.range
  lower := by have := mul_nonneg (Nat.cast_nonneg (α := ℝ) K) s.range.1; linarith [s.lower]

/-- The labels of the observations in order of appearance. -/
abbrev labels {n : ℕ} (x : Fin n → S) : Fin n → ℕ := blockLabels (Setoid.ker x)

/-- The number of different observations. -/
abbrev distinctCount {n : ℕ} (x : Fin n → S) : ℕ := height (labels x)

/-- The different observations in order of appearance. -/
def distinctValue {n : ℕ} (x : Fin n → S) (j : Fin (distinctCount x)) : S :=
    x ((isPath_blockLabels (Setoid.ker x)).exists_label_eq j.isLt).choose

omit [MeasurableSpace S] in
/-- The value with the label of an observation is this observation. -/
theorem distinctValue_eq {n : ℕ} (x : Fin n → S) (i : Fin n) :
    distinctValue x ⟨labels x i,lt_height _ i⟩ = x i := by
  have h :=
      ((isPath_blockLabels (Setoid.ker x)).exists_label_eq (lt_height (labels x) i)).choose_spec
  have h₁ : Setoid.ker (blockLabels (Setoid.ker x)) _ i := h
  rw [ker_blockLabels_eq] at h₁
  exact h₁

/-- The parameters of the Dirichlet law, which are the multiplicities minus the discount. -/
def dirichletShape (s : StickParameters) {n : ℕ} (c : Fin n → ℕ) (j : Fin (height c)) : ℝ≥0 := (labelCount c j-s.discount).toNNReal

/-- The random measure (14.21) as a function of the Dirichlet vector, the beta variable, and the new
process. If the total mass is not one, the value is the new process. This has probability zero under
the laws of Theorem 14.37, by `ae_posteriorDraw_eq`. -/
def posteriorDraw {K : ℕ} (y : Fin K → S) (p : ((Fin K → ℝ) × ℝ) × ProbabilityMeasure S) : ProbabilityMeasure S :=
  orElse (ENNReal.ofReal p.1.2 • atomicMass y p.1.1+ENNReal.ofReal (1-p.1.2) • (p.2 : Measure S),p.2)

variable (s : StickParameters)

theorem dirichletShape_coe {n : ℕ} {c : Fin n → ℕ} (hc : IsPath c) (j : Fin (height c)) : (dirichletShape s c j : ℝ) = labelCount c j-s.discount := by
  have h : (1 : ℝ) ≤ labelCount c j := by exact_mod_cast labelCount_pos hc j.isLt
  exact Real.coe_toNNReal _ (by linarith [s.range.2])

theorem dirichletShape_pos {n : ℕ} {c : Fin n → ℕ} (hc : IsPath c) (j : Fin (height c)) : 0 < dirichletShape s c j := by
  have h : (1 : ℝ) ≤ labelCount c j := by exact_mod_cast labelCount_pos hc j.isLt
  exact Real.toNNReal_pos.mpr (by linarith [s.range.2])

theorem dirichletShape_sum {n : ℕ} {c : Fin n → ℕ} (hc : IsPath c) : ((∑ j, dirichletShape s c j : ℝ≥0) : ℝ) = n-height c*s.discount := by
  have h : (n : ℝ) = ∑ j ∈ Finset.range (height c), (labelCount c j : ℝ) := by
    have h := remainingCount_zero c
    unfold remainingCount at h
    rw [← Finset.range_eq_Ico] at h
    exact_mod_cast h.symm
  rw [NNReal.coe_sum,Finset.sum_congr rfl fun j _ => dirichletShape_coe s hc j,Finset.sum_sub_distrib,Fin.sum_univ_eq_sum_range (fun j => (labelCount c j : ℝ)),← h]
  simp

theorem advance_pos {K : ℕ} (hK : 0 < K) : 0 < s.concentration+K*s.discount := by
  have h := s.second_pos (K-1)
  have h₁ : ((K-1 : ℕ) : ℝ)+1 = K := by exact_mod_cast Nat.succ_pred_eq_of_pos hK
  rwa [h₁] at h

/-- The updated breaks are the breaks of a Dirichlet vector with one more coordinate. -/
theorem updated_breaks_eq {n : ℕ} {c : Fin n → ℕ} (hc : IsPath c) (j : Fin (height c)) :
    updated_breaks s c j = betaMeasure (dirichletShape s c j) (∑ i ∈ Finset.Ioi j, dirichletShape s c i+(s.concentration+height c*s.discount).toNNReal : ℝ≥0) := by
  have hK : 0 < height c := (Nat.zero_le _).trans_lt j.isLt
  have h₁ : (1-s.discount+(labelCount c j-1 : ℕ) : ℝ) = dirichletShape s c j := by
    rw [dirichletShape_coe s hc]
    push_cast [Nat.cast_sub (Nat.succ_le_of_lt (labelCount_pos hc j.isLt))]
    ring
  have h₂ : (∑ i ∈ Finset.Ioi j, (dirichletShape s c i : ℝ)) = laterCount c j-((height c : ℝ)-j-1)*s.discount := by
    have h₃ : ∑ i ∈ Finset.Ioi j, ((labelCount c i : ℝ)-s.discount) = ∑ k ∈ Finset.Ico ((j : ℕ)+1) (height c), ((labelCount c k : ℝ)-s.discount) := by
      have h₄ : Finset.Ico ((j : ℕ)+1) (height c) = (Finset.Ioi j).map Fin.valEmbedding := by
        rw [Fin.map_valEmbedding_Ioi]
        ext k
        simp only [Finset.mem_Ico,Finset.mem_Ioo]
        omega
      rw [h₄,Finset.sum_map]
      rfl
    rw [Finset.sum_congr rfl fun i _ => dirichletShape_coe s hc i,h₃,Finset.sum_sub_distrib,Finset.sum_const,Nat.card_Ico,nsmul_eq_mul]
    unfold laterCount
    push_cast [Nat.cast_sub (Nat.succ_le_of_lt j.isLt)]
    ring
  have h₅ : s.concentration+(((j : ℕ) : ℝ)+1)*s.discount+laterCount c j = ((∑ i ∈ Finset.Ioi j, dirichletShape s c i+(s.concentration+height c*s.discount).toNNReal : ℝ≥0) : ℝ) := by
    rw [NNReal.coe_add,NNReal.coe_sum,h₂,Real.coe_toNNReal _ (advance_pos s hK).le]
    ring
  unfold updated_breaks
  rw [h₁,h₅]

/-- The posterior law of the weights, given the labels of the observations. -/
theorem pitmanYor_weightPosterior_eq {n : ℕ} {c : Fin n → ℕ} (hc : IsPath c) :
    weightPosterior (pitmanYorWeights s) c = stickLaw (replaceFirst (beta_breaks s) (updated_breaks s c) (height c)) :=
  weightPosterior_stick_eq (beta_breaks_mem s) (ae_beta_breaks_total_eq_one s) hc
      (fun l _ => (ENNReal.ofReal_pos.mpr (breakRatio_pos s.range.2 c (s.second_pos l))).ne') fun l
        _ => lintegral_beta_breaks_eq s c l

/-- The posterior law in terms of the shares of independent gamma variables. -/
theorem pitmanYor_posterior_shares_eq [MeasurableEq S] (G : Measure S) [IsProbabilityMeasure G]
    {n : ℕ} (hn : 0 < n) (x : Fin n → S) :
    speciesPosterior (pitmanYorWeights s) G n x =
      (((HeadSticks.gammaBlock (dirichletShape s (labels x)) (s.concentration+distinctCount x*s.discount).toNNReal).map HeadSticks.shares).prod ((advance s (distinctCount x)).law G)).map
        (headDraw (distinctValue x)) := by
  have hc : IsPath (labels x) := isPath_blockLabels (Setoid.ker x)
  have hK : 0 < distinctCount x := (Nat.zero_le _).trans_lt (lt_height (labels x) ⟨0,hn⟩)
  let κ := replaceFirst (beta_breaks s) (updated_breaks s (labels x)) (distinctCount x)
  have hκ (i : ℕ) : ∀ᵐ t ∂κ i, t ∈ Icc (0 : ℝ) 1 := by
    simp only [κ,replaceFirst]
    split_ifs
    · exact (ae_beta_open_interval_mem_Ioo _ _).mono fun _ h => Ioo_subset_Icc_self h
    · exact beta_breaks_mem s i
  have htail : (fun i => κ (distinctCount x+i)) = beta_breaks (advance s (distinctCount x)) := by
    funext i
    have h : κ (distinctCount x+i) = beta_breaks s (distinctCount x+i) := ite_eq_right (not_lt.mpr (Nat.le_add_right _ i))
    have h₁ : s.concentration+(((distinctCount x+i : ℕ) : ℝ)+1)*s.discount = s.concentration+distinctCount x*s.discount+((i : ℝ)+1)*s.discount := by push_cast; ring
    rw [h]
    unfold beta_breaks
    rw [h₁]
    rfl
  have hhead : (fun j : Fin (distinctCount x) => κ j) =
      fun j => betaMeasure (dirichletShape s (labels x) j) (∑ i ∈ Finset.Ioi j, dirichletShape s (labels x) i+(s.concentration+distinctCount x*s.discount).toNNReal : ℝ≥0) :=
    funext fun j => (ite_eq_left j.isLt : κ j = updated_breaks s (labels x) j).trans (updated_breaks_eq s hc j)
  have ht : ∀ᵐ v ∂Measure.infinitePi fun i => κ (distinctCount x+i), ∑' i, stickMass v i = 1 := by
    rw [htail]
    exact ae_beta_breaks_total_eq_one _
  have hy (θ : ℕ → S) (j : Fin (distinctCount x)) : fillIn (Setoid.ker x) x θ j =
      distinctValue x j := dite_eq_left (hc.exists_label_eq j.isLt)
  have hy' (θ : ℕ → S) (i : ℕ) : fillIn (Setoid.ker x) x θ (distinctCount x+i) = θ (distinctCount x+i) := by
    refine dite_eq_right fun h => ?_
    obtain ⟨l,hl⟩ := h
    have h₁ : labels x l < distinctCount x := lt_height (labels x) l
    have h₂ : labels x l = distinctCount x+i := hl
    omega
  refine Measure.ext_of_lintegral _ fun f hf => ?_
  have h := lintegral_split hκ (distinctCount x) ht G (distinctValue x) (g := fillIn (Setoid.ker x) x) ((measurable_fillIn _).comp (measurable_const.prodMk measurable_id)) hy hy' hf
  have hw : weightPosterior (pitmanYorWeights s) (blockLabels (Setoid.ker x)) = stickLaw κ :=
      pitmanYor_weightPosterior_eq s hc
  rw [htail,hhead,
      HeadSticks.map_headSticks_eq_map_shares (dirichletShape_pos s hc)
        (Real.toNNReal_pos.mpr (advance_pos s hK))] at h
  rw [lintegral_speciesPosterior _ G x hf,lintegral_map hf (measurable_headDraw _),
      law_eq_speciesLaw,hw]
  exact h

/-- The posterior is the law of a random measure with a Dirichlet vector of one more coordinate. The last coordinate is the weight of the new process. The vector and the new process are independent (p. 470). -/
theorem pitmanYor_posterior_dirichlet_eq [MeasurableEq S] (G : Measure S) [IsProbabilityMeasure G]
    {n : ℕ} (hn : 0 < n) (x : Fin n → S) :
    speciesPosterior (pitmanYorWeights s) G n x =
      (((dirichletLaw (Fin.snoc (dirichletShape s (labels x)) (s.concentration+distinctCount x*s.discount).toNNReal : Fin (distinctCount x+1) → ℝ≥0)).map HeadSticks.splitLast).prod
        ((advance s (distinctCount x)).law G)).map (headDraw (distinctValue x)) := by
  rw [pitmanYor_posterior_shares_eq s G hn x,HeadSticks.map_shares_eq_map_splitLast]

theorem posteriorDraw_eq {K : ℕ} (y : Fin K → S) {p : ((Fin K → ℝ) × ℝ) × ProbabilityMeasure S} (hp : 0 ≤ p.1.2) :
    headDraw y ((fun j => p.1.2*p.1.1 j,1-p.1.2),p.2) = posteriorDraw y p := by
  refine congrArg (fun μ => orElse (μ,p.2)) (congrArg (· + _) ?_)
  change atomicMass y (fun j => p.1.2*p.1.1 j) = ENNReal.ofReal p.1.2 • atomicMass y p.1.1
  unfold atomicMass
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [ENNReal.ofReal_mul hp,smul_smul]

/-- Theorem 14.37. The posterior is the law of the random measure (14.21). The beta variable, the Dirichlet vector, and the new process are independent. The formula holds for every vector of observations and every center measure. -/
theorem speciesPosterior_eq_map_posteriorDraw [MeasurableEq S] (G : Measure S)
    [IsProbabilityMeasure G] {n : ℕ} (hn : 0 < n) (x : Fin n → S) :
    speciesPosterior (pitmanYorWeights s) G n x =
      (((dirichletLaw (dirichletShape s (labels x))).prod (betaMeasure (n-distinctCount x*s.discount) (s.concentration+distinctCount x*s.discount))).prod ((advance s (distinctCount x)).law G)).map
        (posteriorDraw (distinctValue x)) := by
  have hc : IsPath (labels x) := isPath_blockLabels (Setoid.ker x)
  have hK : 0 < distinctCount x := (Nat.zero_le _).trans_lt (lt_height (labels x) ⟨0,hn⟩)
  have hb : 0 < (s.concentration+distinctCount x*s.discount).toNNReal := Real.toNNReal_pos.mpr (advance_pos s hK)
  have hsum : 0 < ∑ j, dirichletShape s (labels x) j := Finset.sum_pos (fun j _ => dirichletShape_pos s hc j) ⟨⟨0,hK⟩,Finset.mem_univ _⟩
  have hβ : betaMeasure (∑ j, dirichletShape s (labels x) j : ℝ≥0) (s.concentration+distinctCount x*s.discount).toNNReal =
      betaMeasure (n-distinctCount x*s.discount) (s.concentration+distinctCount x*s.discount) := by
    rw [dirichletShape_sum s hc,Real.coe_toNNReal _ (advance_pos s hK).le]
  have hpb : IsProbabilityMeasure (betaMeasure (n-distinctCount x*s.discount) (s.concentration+distinctCount x*s.discount)) :=
    hβ ▸ isProbabilityMeasureBeta (NNReal.coe_pos.mpr hsum) (NNReal.coe_pos.mpr hb)
  have hm : Measurable fun p : (Fin (distinctCount x) → ℝ) × ℝ => ((fun j => p.2*p.1 j,1-p.2) : (Fin (distinctCount x) → ℝ) × ℝ) := (Measurable.of_eval fun j => by fun_prop).prodMk (by fun_prop)
  have h := Measure.map_prod_map ((dirichletLaw (dirichletShape s (labels x))).prod (betaMeasure (n-distinctCount x*s.discount) (s.concentration+distinctCount x*s.discount)))
    ((advance s (distinctCount x)).law G) hm measurable_id
  rw [Measure.map_id] at h
  rw [pitmanYor_posterior_shares_eq s G hn x,HeadSticks.map_shares_eq_map_snd hsum hb,hβ,h,
      Measure.map_map (measurable_headDraw _) (hm.prodMap measurable_id)]
  refine Measure.map_congr ?_
  have hr₀ : ∀ᵐ q ∂(dirichletLaw (dirichletShape s (labels x))).prod (betaMeasure (n-distinctCount x*s.discount) (s.concentration+distinctCount x*s.discount)), q.2 ∈ Ioo (0 : ℝ) 1 :=
    Measure.quasiMeasurePreserving_snd.ae (ae_beta_open_interval_mem_Ioo _ _)
  have hr := (Measure.quasiMeasurePreserving_fst (ν := (advance s (distinctCount x)).law G)).ae hr₀
  filter_upwards [hr] with p hp
  exact posteriorDraw_eq _ hp.1.le

/-- On the simplex and for a beta variable in the unit interval, the default is not used. -/
theorem posteriorDraw_coe {K : ℕ} (y : Fin K → S) {p : ((Fin K → ℝ) × ℝ) × ProbabilityMeasure S} (hw : ∀ j, 0 ≤ p.1.1 j) (h₁ : ∑ j, p.1.1 j = 1) (hr : p.1.2 ∈ Icc (0 : ℝ) 1) :
    (posteriorDraw y p : Measure S) = ENNReal.ofReal p.1.2 • atomicMass y p.1.1+ENNReal.ofReal (1-p.1.2) • (p.2 : Measure S) := by
  refine orElse_coe ?_ _
  rw [add_apply,smul_apply,smul_apply,measure_atomicMass_univ_eq y hw,h₁,measure_univ,smul_eq_mul,
      smul_eq_mul,ENNReal.ofReal_one,mul_one,mul_one,
    ← ENNReal.ofReal_add hr.1 (sub_nonneg.mpr hr.2),add_sub_cancel,ENNReal.ofReal_one]

/-- The random measure in `speciesPosterior_eq_map_posteriorDraw` is almost surely the measure
(14.21). -/
theorem ae_posteriorDraw_eq (G : Measure S) [IsProbabilityMeasure G] {n : ℕ} (hn : 0 < n)
    (x : Fin n → S) :
    ∀ᵐ p ∂((dirichletLaw (dirichletShape s (labels x))).prod (betaMeasure (n-distinctCount x*s.discount) (s.concentration+distinctCount x*s.discount))).prod ((advance s (distinctCount x)).law G),
      (posteriorDraw (distinctValue x) p : Measure S) = ENNReal.ofReal p.1.2 • atomicMass (distinctValue x) p.1.1+ENNReal.ofReal (1-p.1.2) • (p.2 : Measure S) := by
  have hc : IsPath (labels x) := isPath_blockLabels (Setoid.ker x)
  have hK : 0 < distinctCount x := (Nat.zero_le _).trans_lt (lt_height (labels x) ⟨0,hn⟩)
  have hr : ∀ᵐ q ∂(dirichletLaw (dirichletShape s (labels x))).prod (betaMeasure (n-distinctCount x*s.discount) (s.concentration+distinctCount x*s.discount)), q.2 ∈ Ioo (0 : ℝ) 1 :=
    Measure.quasiMeasurePreserving_snd.ae (ae_beta_open_interval_mem_Ioo _ _)
  have hw : ∀ᵐ q ∂(dirichletLaw (dirichletShape s (labels x))).prod (betaMeasure (n-distinctCount x*s.discount) (s.concentration+distinctCount x*s.discount)), OnFace (dirichletShape s (labels x)) q.1 :=
    Measure.quasiMeasurePreserving_fst.ae (dirichletLaw_onFace ⟨⟨0,hK⟩,dirichletShape_pos s hc _⟩)
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae hr,Measure.quasiMeasurePreserving_fst.ae hw] with p h₁ h₂
  exact posteriorDraw_coe _ (fun j => (h₂.2 j).1) h₂.1 (Ioo_subset_Icc_self h₁)

/-- Theorem 14.37. The kernel `speciesPosterior` is a posterior distribution for the Pitman–Yor
process, if the center measure has no atoms. For at least one observation,
`speciesPosterior_eq_map_posteriorDraw` gives its laws. Without observations, it is the prior. -/
theorem pitmanYor_posterior [StandardBorelSpace S] (G : Measure S) [IsProbabilityMeasure G] [NullSingletonClass G] (n : ℕ) :
    IsPosterior (s.law G) (finiteExperiment fun _ : Fin n => sampleOnce S) (speciesPosterior (pitmanYorWeights s) G n) := by
  have h := species_posterior (pitmanYorWeights_swapInvariant s) (ae_tsum_eq_one s) G n
  unfold IsPosterior at h ⊢
  rw [law_eq_speciesLaw]
  exact h

end NonparametricBayes.SpeciesSampling
