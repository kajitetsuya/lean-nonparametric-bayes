/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Bracketing.Monotone
import Mathlib.Probability.StrongLaw
import Mathlib.Probability.ProductMeasure
import Mathlib.Probability.Independence.InfinitePi

/-! # Uniform laws of large numbers for weighted risk sums
For independent observations with a time T and a bounded weight g, the means of 1{x ≤ T}g converge almost surely to their expectations, uniformly in x. The law of T may have atoms. The proof brackets the half-lines by a finite grid of quantiles.
-/
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology
noncomputable section
namespace NonparametricBayes.RiskAverages

variable {S : Type*} [MeasurableSpace S] {R : Measure S} [IsProbabilityMeasure R]

/-- The mean of the first n values of a function of the data. -/
def average (f : S → ℝ) (n : ℕ) (ω : ℕ → S) : ℝ := (∑ i : Fin n, f (ω i))/n

theorem ae_tendsto_average {f : S → ℝ} (hf : Measurable f) (hi : Integrable f R) :
    ∀ᵐ ω ∂Measure.infinitePi fun _ : ℕ => R,
      Tendsto (fun n => average f n ω) atTop (𝓝 (∫ z, f z ∂R)) := by
  have hm (i : ℕ) := measurePreserving_eval_infinitePi (fun _ : ℕ => R) i
  have hind := iIndepFun_infinitePi (P := fun _ : ℕ => R) (X := fun _ => f) fun _ => hf
  have hid (i : ℕ) : IdentDistrib (fun ω : ℕ → S => f (ω i)) (fun ω => f (ω 0)) (Measure.infinitePi fun _ : ℕ => R) (Measure.infinitePi fun _ : ℕ => R) := by
    have h₁ : IdentDistrib (fun ω : ℕ → S => ω i) (fun ω => ω 0) (Measure.infinitePi fun _ : ℕ => R) (Measure.infinitePi fun _ : ℕ => R) :=
      ⟨(measurable_pi_apply i).aemeasurable,(measurable_pi_apply 0).aemeasurable,(hm i).map_eq.trans (hm 0).map_eq.symm⟩
    exact h₁.comp hf
  have h₂ := strong_law_ae_real (fun (i : ℕ) (ω : ℕ → S) => f (ω i)) ((hm 0).integrable_comp_of_integrable hi) (fun i j hij => hind.indepFun hij) hid
  have h₃ : ∫ ω, f (ω 0) ∂(Measure.infinitePi fun _ : ℕ => R) = ∫ z, f z ∂R := by
    have h₄ := integral_map (hm 0).measurable.aemeasurable (f := f) (μ := Measure.infinitePi fun _ : ℕ => R) hf.aestronglyMeasurable
    rw [(hm 0).map_eq] at h₄
    exact h₄.symm
  filter_upwards [h₂] with ω hω
  rw [h₃] at hω
  refine hω.congr fun n => ?_
  rw [average,Finset.sum_range]

omit [MeasurableSpace S] in
theorem average_mono {f g : S → ℝ} (h : ∀ z, f z ≤ g z) (n : ℕ) (ω : ℕ → S) : average f n ω ≤ average g n ω :=
  div_le_div_of_nonneg_right (Finset.sum_le_sum fun _ _ => h _) (Nat.cast_nonneg n)

variable {T g : S → ℝ} {M : ℝ}

theorem integrable_part (hg : Measurable g) (hM : ∀ z, |g z| ≤ M) {A : Set S} (hA : MeasurableSet A) : Integrable (A.indicator g) R :=
  (Integrable.of_bound hg.aestronglyMeasurable M (ae_of_all _ hM)).indicator hA

theorem uniform_nonneg (hT : Measurable T) (hg : Measurable g) (h₀ : ∀ z, 0 ≤ g z) (hM : ∀ z, g z ≤ M) :
    ∀ᵐ ω ∂Measure.infinitePi fun _ : ℕ => R, ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, ∀ x : ℝ, |average ({z | x ≤ T z}.indicator g) n ω-∫ z, {z | x ≤ T z}.indicator g z ∂R| ≤ ε := by
  have : IsProbabilityMeasure (R.map T) := (Measure.isProbabilityMeasure_map_iff hT.aemeasurable).mpr inferInstance
  have hb (z : S) : |g z| ≤ M := by rw [abs_of_nonneg (h₀ z)]; exact hM z
  have m₁ (x : ℝ) : MeasurableSet {z | x ≤ T z} := hT measurableSet_Ici
  have m₂ (x : ℝ) : MeasurableSet {z | x < T z} := hT measurableSet_Ioi
  choose! G hG hG' using fun (m : ℕ) (hm : 0 < m) => EmpiricalProcess.exists_quantile_grid (Q := R.map T) m hm
  have h₁ : ∀ᵐ ω ∂Measure.infinitePi fun _ : ℕ => R, ∀ m : ℕ, ∀ s ∈ G m, Tendsto (fun n => average ({z | s ≤ T z}.indicator g) n ω) atTop (𝓝 (∫ z, {z | s ≤ T z}.indicator g z ∂R)) ∧ Tendsto (fun n => average ({z | s < T z}.indicator g) n ω) atTop (𝓝 (∫ z, {z | s < T z}.indicator g z ∂R)) :=
    ae_all_iff.mpr fun m => (Finset.eventually_all (G m)).mpr fun s _ =>
      (ae_tendsto_average (hg.indicator (m₁ s)) (integrable_part hg hb (m₁ s))).and
        (ae_tendsto_average (hg.indicator (m₂ s)) (integrable_part hg hb (m₂ s)))
  filter_upwards
      [h₁,ae_tendsto_average hg (Integrable.of_bound hg.aestronglyMeasurable M (ae_of_all _ hb))]
        with ω h₁ h₂ ε hε
  have hM₀ : 0 ≤ M := by
    obtain ⟨z⟩ := nonempty_of_isProbabilityMeasure R
    exact (h₀ z).trans (hM z)
  obtain ⟨m,hm⟩ := exists_nat_gt (2*M/ε)
  have hm₀ : 0 < m := by
    have : (0 : ℝ) < m := (div_nonneg (by linarith) hε.le).trans_lt hm
    exact_mod_cast this
  have hm₁ : (0 : ℝ) < m := by exact_mod_cast hm₀
  have hm₂ : M*(m : ℝ)⁻¹ ≤ ε/2 := by
    rw [← div_eq_mul_inv,div_le_iff₀ hm₁]
    rw [div_lt_iff₀ hε] at hm
    linarith
  have h₃ : ∀ᶠ n : ℕ in atTop, ∀ s ∈ G m, |average ({z | s ≤ T z}.indicator g) n ω-∫ z, {z | s ≤ T z}.indicator g z ∂R| < ε/2 ∧ |average ({z | s < T z}.indicator g) n ω-∫ z, {z | s < T z}.indicator g z ∂R| < ε/2 :=
    (Finset.eventually_all (G m)).mpr fun s hs => by
      have k₁ := Metric.tendsto_nhds.mp (h₁ m s hs).1 (ε/2) (half_pos hε)
      have k₂ := Metric.tendsto_nhds.mp (h₁ m s hs).2 (ε/2) (half_pos hε)
      exact k₁.and k₂
  have h₄ : ∀ᶠ n : ℕ in atTop, |average g n ω-∫ z, g z ∂R| < ε/2 := Metric.tendsto_nhds.mp h₂ (ε/2) (half_pos hε)
  filter_upwards [h₃,h₄] with n h₃ h₄ x
  /- A lower bracket and an upper bracket. -/
  obtain ⟨A,hA,hA₁,hA₂⟩ : ∃ A : Set S, MeasurableSet A ∧ A ⊆ {z | x ≤ T z} ∧ |average (A.indicator g) n ω-∫ z, A.indicator g z ∂R| ≤ ε/2 ∧ ∀ z ∉ A, ∀ s ∈ G m, x ≤ s → T z < s := by
    by_cases hx : ((G m).filter fun s => x ≤ s).Nonempty
    · have k₁ := Finset.min'_mem _ hx
      rw [Finset.mem_filter] at k₁
      exact ⟨_,m₁ _,fun z hz => k₁.2.trans hz,(h₃ _ k₁.1).1.le,fun z hz s hs hs' => (not_le.mp hz).trans_le (Finset.min'_le _ _ (Finset.mem_filter.mpr ⟨hs,hs'⟩))⟩
    · refine ⟨∅,MeasurableSet.empty,empty_subset _,?_,fun z _ s hs hs' => absurd ⟨s,Finset.mem_filter.mpr ⟨hs,hs'⟩⟩ hx⟩
      simp only [indicator_empty,average,Finset.sum_const_zero,zero_div,integral_zero,sub_zero,abs_zero]
      positivity
  obtain ⟨B,hB,hB₁,hB₂⟩ : ∃ B : Set S, MeasurableSet B ∧ {z | x ≤ T z} ⊆ B ∧ |average (B.indicator g) n ω-∫ z, B.indicator g z ∂R| ≤ ε/2 ∧ ∀ z ∈ B, ∀ s ∈ G m, s < x → s < T z := by
    by_cases hx : ((G m).filter fun s => s < x).Nonempty
    · have k₁ := Finset.max'_mem _ hx
      rw [Finset.mem_filter] at k₁
      exact ⟨_,m₂ _,fun z hz => k₁.2.trans_le hz,(h₃ _ k₁.1).2.le,fun z hz s hs hs' => (Finset.le_max' _ _ (Finset.mem_filter.mpr ⟨hs,hs'⟩)).trans_lt hz⟩
    · refine ⟨univ,MeasurableSet.univ,subset_univ _,?_,fun z _ s hs hs' => absurd ⟨s,Finset.mem_filter.mpr ⟨hs,hs'⟩⟩ hx⟩
      simp only [indicator_univ]
      exact h₄.le
  have i₁ := integrable_part (R := R) hg hb hA
  have i₂ := integrable_part (R := R) hg hb hB
  have i₃ := integrable_part (R := R) hg hb (m₁ x)
  have o₁ (z : S) : A.indicator g z ≤ {z | x ≤ T z}.indicator g z := indicator_le_indicator_of_subset hA₁ h₀ z
  have o₂ (z : S) : {z | x ≤ T z}.indicator g z ≤ B.indicator g z := indicator_le_indicator_of_subset hB₁ h₀ z
  have h₅ : (∫ z, B.indicator g z ∂R)-∫ z, A.indicator g z ∂R ≤ ε/2 := by
    rw [← integral_sub i₂ i₁]
    have e₁ (z : S) : B.indicator g z-A.indicator g z ≤ (B \ A).indicator (fun _ => M) z := by
      by_cases hz : z ∈ A
      · rw [indicator_of_mem hz,indicator_of_mem (hB₁ (hA₁ hz)),sub_self]
        exact indicator_nonneg (fun _ _ => hM₀) z
      · rw [indicator_of_notMem hz,sub_zero]
        by_cases hz' : z ∈ B
        · rw [indicator_of_mem hz',indicator_of_mem (s := B \ A) ⟨hz',hz⟩]
          exact hM z
        · rw [indicator_of_notMem hz']
          exact indicator_nonneg (fun _ _ => hM₀) z
    refine (integral_mono (i₂.sub i₁) ((integrable_const M).indicator (hB.diff hA)) e₁).trans ?_
    rw [integral_indicator_const _ (hB.diff hA),smul_eq_mul,mul_comm]
    refine (mul_le_mul_of_nonneg_left ?_ hM₀).trans hm₂
    let O : Set ℝ := {y | (∀ s ∈ G m, x ≤ s → y < s) ∧ ∀ s ∈ G m, s < x → s < y}
    have hO : O.OrdConnected := ⟨fun y hy y' hy' u hu => ⟨fun s hs hs' => hu.2.trans_lt (hy'.1 s hs hs'),fun s hs hs' => (hy.2 s hs hs').trans_le hu.1⟩⟩
    have hO' : ∀ s ∈ G m, s ∉ O := fun s hs hs' => by
      rcases le_or_gt x s with h | h
      · exact lt_irrefl _ (hs'.1 s hs h)
      · exact lt_irrefl _ (hs'.2 s hs h)
    have k₁ : R (B \ A) ≤ (m : ℝ≥0∞)⁻¹ := by
      refine le_trans (measure_mono fun z hz => ?_) ((Measure.map_apply hT hO.measurableSet).symm.trans_le (hG' m hm₀ O hO hO'))
      exact ⟨hA₂.2 z hz.2,hB₂.2 z hz.1⟩
    have k₂ := ENNReal.toReal_mono (by simp [hm₀.ne']) k₁
    rwa [ENNReal.toReal_inv,ENNReal.toReal_natCast] at k₂
  have a₁ := average_mono o₁ n ω
  have a₂ := average_mono o₂ n ω
  have a₃ := integral_mono i₁ i₃ o₁
  have a₄ := integral_mono i₃ i₂ o₂
  have b₁ := abs_le.mp hA₂.1
  have b₂ := abs_le.mp hB₂.1
  rw [abs_le]
  constructor <;> linarith [b₁.1,b₂.2]

/-- The uniform law of large numbers for the means of 1{x ≤ T}g with a bounded weight g. -/
theorem ae_eventually_abs_average_le (hT : Measurable T) (hg : Measurable g) (hM : ∀ z, |g z| ≤ M) :
    ∀ᵐ ω ∂Measure.infinitePi fun _ : ℕ => R, ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, ∀ x : ℝ, |average ({z | x ≤ T z}.indicator g) n ω-∫ z, {z | x ≤ T z}.indicator g z ∂R| ≤ ε := by
  have h₁ := uniform_nonneg (R := R) (M := 2*M) hT (hg.add_const M) (fun z => by linarith [(abs_le.mp (hM z)).1]) fun z => by linarith [(abs_le.mp (hM z)).2]
  have h₂ := uniform_nonneg (R := R) (M := |M|) hT (measurable_const (a := |M|)) (fun _ => abs_nonneg M) fun _ => le_rfl
  filter_upwards [h₁,h₂] with ω h₁ h₂ ε hε
  filter_upwards [h₁ _ (half_pos hε),h₂ _ (half_pos hε)] with n h₁ h₂ x
  have m₁ : MeasurableSet {z | x ≤ T z} := hT measurableSet_Ici
  have i₁ := integrable_part (R := R) hg hM m₁
  have i₂ : Integrable ({z | x ≤ T z}.indicator fun _ => |M|) R := (integrable_const |M|).indicator m₁
  have hM₀ (z : S) : |M| = M := abs_of_nonneg ((abs_nonneg _).trans (hM z))
  have e₁ : ({z | x ≤ T z}.indicator fun z => g z+M) = fun z => {z | x ≤ T z}.indicator g z+{z | x ≤ T z}.indicator (fun _ => |M|) z := by
    funext z
    by_cases hz : z ∈ {z | x ≤ T z}
    · rw [indicator_of_mem hz,indicator_of_mem hz,indicator_of_mem hz,hM₀ z]
    · rw [indicator_of_notMem hz,indicator_of_notMem hz,indicator_of_notMem hz,add_zero]
  have e₂ : average ({z | x ≤ T z}.indicator fun z => g z+M) n ω = average ({z | x ≤ T z}.indicator g) n ω+average ({z | x ≤ T z}.indicator fun _ => |M|) n ω := by
    rw [e₁,average,average,average,← add_div,← Finset.sum_add_distrib]
  have e₃ : ∫ z, {z | x ≤ T z}.indicator (fun z => g z+M) z ∂R = (∫ z, {z | x ≤ T z}.indicator g z ∂R)+∫ z, {z | x ≤ T z}.indicator (fun _ => |M|) z ∂R := by
    rw [e₁]
    exact integral_add i₁ i₂
  have k₁ := h₁ x
  rw [e₂,e₃] at k₁
  have k₁ := abs_le.mp k₁
  have k₂ := abs_le.mp (h₂ x)
  rw [abs_le]
  constructor <;> linarith [k₁.1,k₁.2,k₂.1,k₂.2]

theorem ae_tendstoUniformly_average (hT : Measurable T) (hg : Measurable g)
    (hM : ∀ᵐ z ∂R, |g z| ≤ M) :
    ∀ᵐ ω ∂Measure.infinitePi fun _ : ℕ => R, TendstoUniformly (fun (n : ℕ) (x : ℝ) => average ({z | x ≤ T z}.indicator g) n ω) (fun x => ∫ z, {z | x ≤ T z}.indicator g z ∂R) atTop := by
  have hA : MeasurableSet {z | |g z| ≤ M} := (continuous_abs.measurable.comp hg) measurableSet_Iic
  have hb (z : S) : |{z | |g z| ≤ M}.indicator g z| ≤ |M| := by
    by_cases hz : z ∈ {z | |g z| ≤ M}
    · rw [indicator_of_mem hz]
      exact le_trans hz (le_abs_self M)
    · rw [indicator_of_notMem hz,abs_zero]
      exact abs_nonneg M
  have h₁ : ∀ᵐ ω ∂Measure.infinitePi fun _ : ℕ => R, ∀ i, |g (ω i)| ≤ M := ae_all_iff.mpr fun i => (measurePreserving_eval_infinitePi (fun _ : ℕ => R) i).quasiMeasurePreserving.ae hM
  filter_upwards [ae_eventually_abs_average_le (R := R) hT (hg.indicator hA) hb,h₁] with ω hω h₁
  refine Metric.tendstoUniformly_iff.mpr fun ε hε => ?_
  filter_upwards [hω _ (half_pos hε)] with n hn x
  have e₁ (z : S) (hz : |g z| ≤ M) : {z | x ≤ T z}.indicator ({z | |g z| ≤ M}.indicator g) z = {z | x ≤ T z}.indicator g z := by
    have : {z | |g z| ≤ M}.indicator g z = g z := indicator_of_mem (s := {z | |g z| ≤ M}) hz g
    by_cases hx : z ∈ {z | x ≤ T z}
    · rw [indicator_of_mem hx,indicator_of_mem hx,this]
    · rw [indicator_of_notMem hx,indicator_of_notMem hx]
  have e₂ : average ({z | x ≤ T z}.indicator ({z | |g z| ≤ M}.indicator g)) n ω = average ({z | x ≤ T z}.indicator g) n ω :=
    congrArg (· / (n : ℝ)) (Finset.sum_congr rfl fun i _ => e₁ _ (h₁ i))
  have e₃ : ∫ z, {z | x ≤ T z}.indicator ({z | |g z| ≤ M}.indicator g) z ∂R = ∫ z, {z | x ≤ T z}.indicator g z ∂R := integral_congr_ae (hM.mono e₁)
  have := hn x
  rw [e₂,e₃] at this
  rw [Real.dist_eq,abs_sub_comm]
  exact this.trans_lt (half_lt_self hε)

omit [MeasurableSpace S] in
theorem average_add (f g : S → ℝ) (n : ℕ) (ω : ℕ → S) : average (f+g) n ω = average f n ω+average g n ω := by
  rw [average,average,average,← add_div,← Finset.sum_add_distrib]
  rfl

omit [MeasurableSpace S] in
theorem average_smul (c : ℝ) (f : S → ℝ) (n : ℕ) (ω : ℕ → S) : average (c • f) n ω = c*average f n ω := by
  rw [average,average,← mul_div_assoc,Finset.mul_sum]
  rfl

variable (R) in
omit [IsProbabilityMeasure R] in
/-- The linear space of the weights for which the uniform law of large numbers holds along a data sequence. -/
def space (hT : Measurable T) (ω : ℕ → S) : Submodule ℝ (S → ℝ) where
  carrier := {g | Integrable g R ∧ TendstoUniformly (fun (n : ℕ) (x : ℝ) => average ({z | x ≤ T z}.indicator g) n ω) (fun x => ∫ z, {z | x ≤ T z}.indicator g z ∂R) atTop}
  zero_mem' := by
    refine ⟨integrable_zero _ _ _,Metric.tendstoUniformly_iff.mpr fun ε hε => Eventually.of_forall fun n x => ?_⟩
    simp only [indicator_zero',average,Pi.zero_apply,Finset.sum_const_zero,zero_div,integral_zero,dist_self]
    exact hε
  add_mem' := by
    rintro f g ⟨hf,hf'⟩ ⟨hg,hg'⟩
    refine ⟨hf.add hg,?_⟩
    have e₁ : (fun (n : ℕ) (x : ℝ) => average ({z | x ≤ T z}.indicator (f+g)) n ω) = (fun (n : ℕ) (x : ℝ) => average ({z | x ≤ T z}.indicator f) n ω)+fun (n : ℕ) (x : ℝ) => average ({z | x ≤ T z}.indicator g) n ω := by
      funext n x
      rw [indicator_add',average_add]
      rfl
    have e₂ : (fun x => ∫ z, {z | x ≤ T z}.indicator (f+g) z ∂R) = (fun x => ∫ z, {z | x ≤ T z}.indicator f z ∂R)+fun x => ∫ z, {z | x ≤ T z}.indicator g z ∂R := by
      funext x
      rw [indicator_add']
      exact integral_add (hf.indicator (hT measurableSet_Ici)) (hg.indicator (hT measurableSet_Ici))
    rw [e₁,e₂]
    exact hf'.add hg'
  smul_mem' := by
    rintro c f ⟨hf,hf'⟩
    refine ⟨hf.smul c,?_⟩
    have e₁ (n : ℕ) (x : ℝ) : average ({z | x ≤ T z}.indicator (c • f)) n ω = c*average ({z | x ≤ T z}.indicator f) n ω := by
      rw [← average_smul]
      exact congrArg (fun f => average f n ω) (indicator_const_smul _ c f)
    have e₂ (x : ℝ) : ∫ z, {z | x ≤ T z}.indicator (c • f) z ∂R = c*∫ z, {z | x ≤ T z}.indicator f z ∂R := by
      rw [← integral_const_mul]
      exact integral_congr_ae (ae_of_all _ fun z => congrFun (indicator_const_smul _ c f) z)
    simp only [e₁,e₂]
    exact (uniformContinuous_const_smul c).comp_tendstoUniformly hf'

theorem ae_mem_space (hT : Measurable T) (hg : Measurable g) (hM : ∀ᵐ z ∂R, |g z| ≤ M) : ∀ᵐ ω ∂Measure.infinitePi fun _ : ℕ => R, g ∈ space R hT ω :=
  (ae_tendstoUniformly_average hT hg hM).mono fun _ hω =>
      ⟨Integrable.of_bound hg.aestronglyMeasurable M hM,hω⟩

end NonparametricBayes.RiskAverages
end
