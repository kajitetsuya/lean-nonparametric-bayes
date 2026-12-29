/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Mixture.StickMixture
public import NonparametricBayes.SpeciesSampling.FirstPick
public import NonparametricBayes.Dirichlet.ProcessUpdate

/-! # One of the first atoms is small, but later atoms have a large weight
Used for Ascolani (2026), arXiv:2606.29109v1, Proposition 1 of the supplement. The location of each stick, given the earlier sticks and the random measure of the later mass, is a draw from this random measure. So a stick selects an atom with a small mass only with a small probability, if the total mass of such atoms is small. This holds jointly with every event for the mixing measure.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal
namespace NonparametricBayes.LateAtom
open StickMixture SpeciesSampling

section Graft
variable {X : Type*} [MeasurableSpace X]

/-- A sequence with given first terms and given other terms. -/
def graft (K : ℕ) (p : (Fin K → X) × (ℕ → X)) : ℕ → X := fun i => if h : i < K then p.1 ⟨i,h⟩ else p.2 (i-K)

omit [MeasurableSpace X] in
theorem graft_eq_fst {K : ℕ} (p : (Fin K → X) × (ℕ → X)) (j : Fin K) : graft K p j =
    p.1 j := by simp [graft]

omit [MeasurableSpace X] in
theorem graft_eq_snd {K : ℕ} (p : (Fin K → X) × (ℕ → X)) (i : ℕ) : graft K p (K+i) =
    p.2 i := by simp [graft]

theorem measurable_graft (K : ℕ) : Measurable (graft (X := X) K) := by
  refine Measurable.of_eval fun i => ?_
  unfold graft
  by_cases h : i < K
  · simp only [h,dite_true]
    exact (measurable_pi_apply _).comp measurable_fst
  · simp only [h,dite_false]
    exact (measurable_pi_apply _).comp measurable_snd

/-- The first terms and the other terms of an independent sequence. -/
theorem lintegral_graft (η : Measure X) [IsProbabilityMeasure η] (K : ℕ) {F : (ℕ → X) → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ z, F z ∂Measure.infinitePi (fun _ : ℕ => η) = ∫⁻ h, ∫⁻ t, F (graft K (h,t)) ∂Measure.infinitePi (fun _ : ℕ => η) ∂Measure.pi fun _ : Fin K => η := by
  have h₁ := map_infinitePi_eq_prod_pi (fun _ : ℕ => η) K
  have h₂ : Measurable fun p : (Fin K → X) × (ℕ → X) => F (graft K p) := hF.comp (measurable_graft K)
  have h₃ : Measurable fun v : ℕ → X => ((fun j : Fin K => v j),fun i => v (K+i)) := (Measurable.of_eval fun j => measurable_pi_apply _).prodMk (Measurable.of_eval fun i => measurable_pi_apply _)
  rw [← lintegral_prod _ h₂.aemeasurable,← h₁,lintegral_map h₂ h₃]
  refine lintegral_congr fun z => congrArg F (funext fun i => ?_)
  by_cases h : i < K
  · exact (graft_eq_fst (K := K) ((fun j : Fin K => z j),fun i => z (K+i)) ⟨i,h⟩).symm
  · obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (not_lt.mp h)
    exact (graft_eq_snd (K := K) ((fun j : Fin K => z j),fun i => z (K+i)) j).symm
end Graft

variable {E : Type*} [MeasurableSpace E]

/-- The mixing measure after a split of the sticks. -/
theorem mixing_eq_headDraw {K : ℕ} {h : Fin K → ℝ × E} {t : ℕ → ℝ × E}
    (h₁ : ∀ j, (h j).1 ∈ Icc (0 : ℝ) 1) (h₂ : ∀ i, (t i).1 ∈ Icc (0 : ℝ) 1)
      (h₃ : ∑' i, stickMass (fun i => (t i).1) i = 1) :
    mixing (graft K (h,t)) = headDraw (fun j => (h j).2) (HeadSticks.headSticks fun j => (h j).1,mixing t) := by
  have h₄ (i : ℕ) : (graft K (h,t) i).1 ∈ Icc (0 : ℝ) 1 := by
    unfold graft
    split_ifs
    · exact h₁ _
    · exact h₂ _
  have h₅ : (fun i => (graft K (h,t) (K+i)).1) = fun i => (t i).1 :=
      funext fun i => by rw [graft_eq_snd]
  have h₆ :=
      draw_eq_headDraw (v := fun i => (graft K (h,t) i).1) h₄ K (by rw [h₅]; exact h₃) fun i =>
        (graft K (h,t) i).2
  simp only [graft_eq_fst,graft_eq_snd] at h₆
  exact h₆

theorem headDraw_coe {K : ℕ} (y : Fin K → E) {v : Fin K → ℝ} (hv : ∀ j, v j ∈ Icc (0 : ℝ) 1) (Q : ProbabilityMeasure E) : (headDraw y (HeadSticks.headSticks v,Q) : Measure E) = headMeasure y (HeadSticks.headSticks v,Q) := by
  refine orElse_coe ?_ Q
  let u : ℕ → ℝ := fun i => if h : i < K then v ⟨i,h⟩ else 0
  have hu : ∀ i, u i ∈ Icc (0 : ℝ) 1 := fun i => by
    unfold u
    split_ifs
    · exact hv _
    · exact ⟨le_rfl,zero_le_one⟩
  have h₁ : v = fun j : Fin K => u j := funext fun j => by simp [u]
  rw [h₁,headSticks_eq,headMeasure,add_apply,smul_apply,measure_univ (μ := (Q : Measure E)),smul_eq_mul,mul_one]
  have h₂ : atomicMass y (fun j : Fin K => stickWeight u j) univ = ∑ j : Fin K, ENNReal.ofReal (stickWeight u j) := by
    simp [atomicMass]
  change atomicMass y (fun j : Fin K => stickWeight u j) univ+ENNReal.ofReal (stickRemainder u K) = 1
  rw [h₂,Fin.sum_univ_eq_sum_range (fun j => ENNReal.ofReal (stickWeight u j)) K,← ENNReal.ofReal_sum_of_nonneg fun i _ => stickWeight_nonneg hu i,stick_sum,
    ← ENNReal.ofReal_add (sub_nonneg.mpr (stickRemainder_mem hu K).2) (stickRemainder_mem hu K).1,sub_add_cancel,ENNReal.ofReal_one]

variable {m : ℝ≥0} (hm : 0 < m) (G : Measure E) [IsProbabilityMeasure G]

include hm in
theorem ae_full : ∀ᵐ t ∂sticks m G, (∀ i, (t i).1 ∈ Icc (0 : ℝ) 1) ∧ ∑' i, stickMass (fun i => (t i).1) i = 1 := by
  filter_upwards [ae_good G hm (Θ := univ) (ae_of_all _ fun _ => mem_univ _)] with t ht
  have h₁ (i : ℕ) : (t i).1 ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self (ht.break_mem i)
  exact ⟨h₁,tsum_stickMass_eq_one h₁ ht.series.total⟩

include hm in
theorem ae_breaks_mem_Icc (K : ℕ) : ∀ᵐ h ∂Measure.pi fun _ :
    Fin K => (betaMeasure 1 (m : ℝ)).prod G, ∀ j, (h j).1 ∈ Icc (0 : ℝ) 1 := by
  have := isProbabilityMeasure_prod_betaMeasure_one G hm
  have := isProbabilityMeasureBeta zero_lt_one (NNReal.coe_pos.mpr hm)
  refine ae_all_iff.mpr fun j => ?_
  have h₁ : ∀ᵐ p ∂(betaMeasure 1 (m : ℝ)).prod G, p.1 ∈ Icc (0 : ℝ) 1 := (Measure.quasiMeasurePreserving_fst.ae (beta_mem 1 m)).mono fun p hp => Ioo_subset_Icc_self hp
  exact (Measure.quasiMeasurePreserving_eval (fun _ : Fin K => (betaMeasure 1 (m : ℝ)).prod G) j).ae h₁

include hm in
/-- **The first location is a draw from the mixing measure.** -/
theorem first_location_eq {F : ProbabilityMeasure E × E → ℝ≥0∞} (hF : Measurable F) : ∫⁻ z,
    F (mixing z,(z 0).2) ∂sticks m G = ∫⁻ z, ∫⁻ x,
      F (mixing z,x) ∂(mixing z : Measure E) ∂sticks m G := by
  have := isProbabilityMeasure_prod_betaMeasure_one G hm
  have := isProbabilityMeasure_sticks G hm
  have := isProbabilityMeasureBeta zero_lt_one (NNReal.coe_pos.mpr hm)
  have hl : (parameters hm).law G = (sticks m G).map mixing := by rw [StickParameters.law,stream_eq]; rfl
  have ha : (advance (parameters hm) 1).law G = (parameters hm).law G := by
    congr 1
    simp [advance,parameters]
  have hb : betaMeasure (1-(parameters hm).discount) ((parameters hm).concentration+(parameters hm).discount) = betaMeasure 1 (m : ℝ) := by simp [parameters]
  have hF₁ : Measurable fun P : ProbabilityMeasure E => ∫⁻ x, F (P,x) ∂(P : Measure E) := hF.lintegral_kernel_prod_right' (κ := sampleOnce E)
  have h₁ := first_pick_eq (parameters hm) G hF
  rw [ha,hb,hl,lintegral_map hF₁ measurable_mixing] at h₁
  rw [h₁]
  have hF₂ : Measurable fun z : ℕ → ℝ × E => F (mixing z,(z 0).2) := hF.comp (measurable_mixing.prodMk (measurable_pi_apply 0).snd)
  have h₂ := lintegral_graft ((betaMeasure 1 (m : ℝ)).prod G) 1 hF₂
  have hg : Measurable fun p : (ℝ × E) × (ℕ → ℝ × E) => F (mixing (graft 1 (fun _ => p.1,p.2)),p.1.2) := by
    refine hF.comp ((measurable_mixing.comp ((measurable_graft 1).comp ((Measurable.of_eval fun _ => measurable_fst).prodMk measurable_snd))).prodMk measurable_fst.snd)
  have hg₁ : Measurable fun p : ℝ × E => ∫⁻ t, F (mixing (graft 1 (fun _ => p,t)),p.2) ∂sticks m G := hg.lintegral_prod_right'
  have h₃ : ∫⁻ z, F (mixing z,(z 0).2) ∂sticks m G = ∫⁻ p, ∫⁻ t, F (mixing (graft 1 (fun _ => p,t)),p.2) ∂sticks m G ∂(betaMeasure 1 (m : ℝ)).prod G := by
    refine h₂.trans ?_
    rw [← (measurePreserving_eval (fun _ : Fin 1 => (betaMeasure 1 (m : ℝ)).prod G) 0).lintegral_comp hg₁]
    refine lintegral_congr fun h => lintegral_congr fun t => ?_
    have h₄ : (fun _ : Fin 1 => h 0) = h := funext fun j => by rw [Subsingleton.elim j 0]
    have h₅ : graft 1 (h,t) 0 = h 0 := graft_eq_fst (h,t) (0 : Fin 1)
    rw [h₅]
    change _ = F (mixing (graft 1 (fun _ => h 0,t)),(h 0).2)
    rw [h₄]
  rw [h₃,lintegral_prod_symm _ hg₁.aemeasurable]
  refine lintegral_congr fun y => lintegral_congr_ae ?_
  filter_upwards [beta_mem 1 (m : ℝ)] with v hv
  have hF₃ : Measurable fun Q : ProbabilityMeasure E => F (oneStep y (v,Q),y) := hF.comp (((measurable_oneStep y).comp measurable_prodMk_left).prodMk measurable_const)
  rw [lintegral_map hF₃ measurable_mixing]
  refine lintegral_congr_ae ?_
  filter_upwards [ae_full hm G] with t ht
  have h₄ : mixing (graft 1 (fun _ => (v,y),t)) = oneStep y (v,mixing t) := by
    rw [mixing_eq_headDraw (fun _ => Ioo_subset_Icc_self hv) ht.1 ht.2]
    have h₅ := headSticks_eq (fun _ => v) 1
    unfold oneStep
    congr 2
    rw [show (fun j : Fin 1 => ((fun _ : Fin 1 => (v,y)) j).1) = fun j : Fin 1 => (fun _ : ℕ => v) j from rfl,h₅]
    refine Prod.ext (funext fun j => ?_) ?_
    · rw [Subsingleton.elim j 0]
      simp [stickWeight,stickRemainder]
    · simp [stickRemainder]
  rw [h₄]

/-- The total mass of the points with a mass below `c`. -/
def light (c : ℝ≥0∞) (P : ProbabilityMeasure E) : ℝ≥0∞ := (P : Measure E) {x | (P : Measure E) {x} < c}

theorem measurable_atom [MeasurableEq E] : Measurable fun p : ProbabilityMeasure E × E => (p.1 : Measure E) {p.2} := by
  have h₁ : MeasurableSet {q : (ProbabilityMeasure E × E) × E | q.2 = q.1.2} := measurableSet_eq_fun measurable_snd measurable_fst.snd
  exact Kernel.measurable_kernel_prodMk_left (κ := (sampleOnce E).comap Prod.fst measurable_fst) h₁

theorem measurable_light [MeasurableEq E] (c : ℝ≥0∞) : Measurable (light (E := E) c) :=
  Kernel.measurable_kernel_prodMk_left (κ := sampleOnce E) (measurableSet_lt measurable_atom measurable_const)

include hm in
/-- **A stick with a small atom before a large remaining mass.** -/
theorem late_le [MeasurableEq E] {S : Set (ProbabilityMeasure E)} (hS : MeasurableSet S) (j : ℕ) {c : ℝ} (hc : 0 < c) (ρ : ℝ≥0∞) :
    sticks m G {z | mixing z ∈ S ∧ light (ENNReal.ofReal c) (mixing z) ≤ ρ ∧ c ≤ remainder z j ∧ (mixing z : Measure E) {(z j).2} < ENNReal.ofReal c} ≤ ρ/ENNReal.ofReal c*sticks m G {z | mixing z ∈ S} := by
  have := isProbabilityMeasure_prod_betaMeasure_one G hm
  have := isProbabilityMeasure_sticks G hm
  set A : Set (ProbabilityMeasure E × E) := {p | p.1 ∈ S ∧ light (ENNReal.ofReal c) p.1 ≤ ρ ∧ (p.1 : Measure E) {p.2} < ENNReal.ofReal c} with hA
  have mA : MeasurableSet A := (measurable_fst hS).inter ((measurableSet_le ((measurable_light _).comp measurable_fst) measurable_const).inter (measurableSet_lt measurable_atom measurable_const))
  set D := {z : ℕ → ℝ × E | c ≤ remainder z j ∧ (mixing z,(z j).2) ∈ A} with hD
  have mD : MeasurableSet D := (measurableSet_le measurable_const (StickMixture.measurable_remainder j)).inter ((measurable_mixing.prodMk (measurable_pi_apply j).snd) mA)
  have mS : MeasurableSet {z : ℕ → ℝ × E | mixing z ∈ S} := measurable_mixing hS
  have h₀ : {z | mixing z ∈ S ∧ light (ENNReal.ofReal c) (mixing z) ≤ ρ ∧ c ≤ remainder z j ∧ (mixing z : Measure E) {(z j).2} < ENNReal.ofReal c} = D := by
    ext z
    simp only [hD,hA,mem_ofPred_eq]
    tauto
  have mS₁ : Measurable fun h : Fin j → ℝ × E => ∫⁻ t, {z | mixing z ∈ S}.indicator 1 (graft j (h,t)) ∂sticks m G := by
    have h₁ : Measurable fun p : (Fin j → ℝ × E) × (ℕ → ℝ × E) => {z | mixing z ∈ S}.indicator (1 : (ℕ → ℝ × E) → ℝ≥0∞) (graft j p) := (measurable_one.indicator mS).comp (measurable_graft j)
    exact h₁.lintegral_prod_right'
  rw [h₀,← lintegral_indicator_one mD,← lintegral_indicator_one mS]
  have hs {F : (ℕ → ℝ × E) → ℝ≥0∞} (hF : Measurable F) : ∫⁻ z, F z ∂sticks m G = ∫⁻ h, ∫⁻ t, F (graft j (h,t)) ∂sticks m G ∂Measure.pi fun _ : Fin j => (betaMeasure 1 (m : ℝ)).prod G := lintegral_graft _ j hF
  rw [hs (measurable_one.indicator mD),hs (measurable_one.indicator mS),← lintegral_const_mul _ mS₁]
  refine lintegral_mono_ae ?_
  filter_upwards [ae_breaks_mem_Icc hm G j] with h hh
  set Ψ : ProbabilityMeasure E → ProbabilityMeasure E := fun Q => headDraw (fun i => (h i).2) (HeadSticks.headSticks fun i => (h i).1,Q) with hΨ
  have mΨ : Measurable Ψ := (measurable_headDraw _).comp measurable_prodMk_left
  set r := (HeadSticks.headSticks fun i => (h i).1).2 with hr
  have h₁ (t : ℕ → ℝ × E) : remainder (graft j (h,t)) j = r := by
    have h₂ := headSticks_eq (fun i => (graft j (h,t) i).1) j
    simp only [graft_eq_fst] at h₂
    rw [hr,h₂]
    rfl
  have h₂ (t : ℕ → ℝ × E) : (graft j (h,t) j).2 = (t 0).2 := by
    have h₃ := graft_eq_snd (K := j) (h,t) 0
    rw [add_zero] at h₃
    rw [h₃]
  by_cases hcr : c ≤ r
  · have h₃ : ∫⁻ t, D.indicator 1 (graft j (h,t)) ∂sticks m G = ∫⁻ t, A.indicator 1 (Ψ (mixing t),(t 0).2) ∂sticks m G := by
      refine lintegral_congr_ae ?_
      filter_upwards [ae_full hm G] with t ht
      have h₄ := mixing_eq_headDraw hh ht.1 ht.2
      have h₅ : graft j (h,t) ∈ D ↔ (Ψ (mixing t),(t 0).2) ∈ A := by
        change c ≤ remainder (graft j (h,t)) j ∧ (mixing (graft j (h,t)),(graft j (h,t) j).2) ∈ A ↔ _
        rw [h₁,h₂,h₄]
        exact and_iff_right hcr
      by_cases h₆ : (Ψ (mixing t),(t 0).2) ∈ A
      · rw [indicator_of_mem h₆,indicator_of_mem (h₅.mpr h₆)]; rfl
      · rw [indicator_of_notMem h₆,indicator_of_notMem (mt h₅.mp h₆)]
    have h₄ : ∫⁻ t, {z | mixing z ∈ S}.indicator 1 (graft j (h,t)) ∂sticks m G = ∫⁻ t, S.indicator 1 (Ψ (mixing t)) ∂sticks m G := by
      refine lintegral_congr_ae ?_
      filter_upwards [ae_full hm G] with t ht
      have h₄ := mixing_eq_headDraw hh ht.1 ht.2
      have h₅ : graft j (h,t) ∈ {z | mixing z ∈ S} ↔ Ψ (mixing t) ∈ S := by
        change mixing (graft j (h,t)) ∈ S ↔ _
        rw [h₄]
      by_cases h₆ : Ψ (mixing t) ∈ S
      · rw [indicator_of_mem h₆,indicator_of_mem (h₅.mpr h₆)]; rfl
      · rw [indicator_of_notMem h₆,indicator_of_notMem (mt h₅.mp h₆)]
    have mF : Measurable fun p : ProbabilityMeasure E × E => A.indicator (1 : ProbabilityMeasure E × E → ℝ≥0∞) (Ψ p.1,p.2) := (measurable_one.indicator mA).comp ((mΨ.comp measurable_fst).prodMk measurable_snd)
    have mS₂ : Measurable fun t : ℕ → ℝ × E => S.indicator (1 : ProbabilityMeasure E → ℝ≥0∞) (Ψ (mixing t)) := (measurable_one.indicator hS).comp (mΨ.comp measurable_mixing)
    rw [h₃,h₄,first_location_eq hm G mF,← lintegral_const_mul _ mS₂]
    refine lintegral_mono fun t => ?_
    set Q := mixing t
    have mS₃ : MeasurableSet {x | (Ψ Q,x) ∈ A} := measurable_prodMk_left mA
    have h₅ : ∫⁻ x, A.indicator 1 (Ψ Q,x) ∂(Q : Measure E) = (Q : Measure E) {x | (Ψ Q,x) ∈ A} := by
      rw [← lintegral_indicator_one mS₃]
      rfl
    rw [h₅]
    by_cases h₆ : Ψ Q ∈ S ∧ light (ENNReal.ofReal c) (Ψ Q) ≤ ρ
    · rw [indicator_of_mem h₆.1,Pi.one_apply,mul_one,ENNReal.le_div_iff_mul_le (Or.inl (ENNReal.ofReal_pos.mpr hc).ne') (Or.inl ENNReal.ofReal_ne_top)]
      refine le_trans ?_ h₆.2
      calc _ ≤ (Q : Measure E) {x | (Ψ Q : Measure E) {x} < ENNReal.ofReal c}*ENNReal.ofReal r := mul_le_mul' (measure_mono fun x hx => by exact hx.2.2) (ENNReal.ofReal_le_ofReal hcr)
        _ ≤ (Ψ Q : Measure E) {x | (Ψ Q : Measure E) {x} < ENNReal.ofReal c} := by
          have h₇ : (Ψ Q : Measure E) = headMeasure (fun i => (h i).2) (HeadSticks.headSticks fun i => (h i).1,Q) := headDraw_coe _ hh Q
          have h₈ (B : Set E) : (Q : Measure E) B*ENNReal.ofReal r ≤ (Ψ Q : Measure E) B := by
            rw [h₇,headMeasure,add_apply,smul_apply,smul_eq_mul,mul_comm]
            exact le_add_self
          exact h₈ _
    · have h₇ : {x | (Ψ Q,x) ∈ A} = ∅ := eq_empty_of_forall_notMem fun x hx => h₆ ⟨hx.1,hx.2.1⟩
      rw [h₇,measure_empty]
      exact zero_le
  · have h₃ (t : ℕ → ℝ × E) : D.indicator (1 : (ℕ → ℝ × E) → ℝ≥0∞) (graft j (h,t)) = 0 := indicator_of_notMem (show graft j (h,t) ∉ D from fun h₄ => hcr (h₁ t ▸ h₄.1)) _
    simp only [h₃,lintegral_zero]
    exact zero_le

end NonparametricBayes.LateAtom
end
