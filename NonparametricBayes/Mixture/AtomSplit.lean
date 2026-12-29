/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Mixture.MixtureGeometry
public import NonparametricBayes.Mixture.AtomMoves
public import NonparametricBayes.Mixture.LateAtom
public import NonparametricBayes.Mixture.CellMasses

/-! # Two ways to have a large extra weight
Used for Ascolani (2026), arXiv:2606.29109v1, Proposition 1 of the supplement. A mixing measure from sticks is close to a measure with `K+1` atoms, but the weight after the first `K+1` sticks is at least `ρ`. Then one ball contains two of the first `N` atoms, and the second one is close to the center, or one of the first `K+1` sticks has a small atom before a large remaining weight.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal
namespace NonparametricBayes.AtomSplit
open StickMixture AtomicMixture AtomMoves LateAtom MixtureGeometry

section Vector
variable {X F : Type*} [MeasurableSpace X] [MeasurableSingletonClass X] [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

/-- The integral of a vector function that is bounded on the atoms, and the error of a finite sum. -/
theorem series_tail_le {P : Measure X} {w : ℕ → ℝ} {θ : ℕ → X} (h : Series P w θ) {g : X → F}
    (hg : StronglyMeasurable g) {B : ℝ} (hB : ∀ i, ‖g (θ i)‖ ≤ B) (N : ℕ) :
    ‖∫ x, g x ∂P-∑ i ∈ Finset.range N, w i • g (θ i)‖ ≤ B*(1-∑ i ∈ Finset.range N, w i) := by
  have := h.isProbabilityMeasure_probability
  have h₁ : Integrable g P := Integrable.of_bound hg.aestronglyMeasurable B (h.ae hB)
  have h₂ : Integrable g (Measure.sum fun i => ENNReal.ofReal (w i) • Measure.dirac (θ i)) := by
    rw [h.eq,atomicSeries] at h₁
    exact h₁
  have h₃ := hasSum_integral_measure h₂
  rw [show Measure.sum (fun i => ENNReal.ofReal (w i) • Measure.dirac (θ i)) = P from h.eq.symm] at h₃
  have h₄ : HasSum (fun i => w i • g (θ i)) (∫ x, g x ∂P) := by
    convert h₃ using 2 with i
    rw [integral_smul_measure,integral_dirac,ENNReal.toReal_ofReal (h.nonneg i)]
  refine HasSum.norm_le_of_bounded ((hasSum_nat_add_iff' N).mpr h₄) (((hasSum_nat_add_iff' N).mpr h.total).mul_left B) fun i => ?_
  rw [norm_smul,Real.norm_of_nonneg (h.nonneg _),mul_comm]
  exact mul_le_mul_of_nonneg_right (hB _) (h.nonneg _)
end Vector

section Mass
variable {X : Type*} [MeasurableSpace X] [MeasurableSingletonClass X] {P : Measure X} {w : ℕ → ℝ} {θ : ℕ → X}

theorem mass_hasSum (h : Series P w θ) {s : Set X} (hs : MeasurableSet s) : HasSum (fun i => w i*s.indicator (1 : X → ℝ) (θ i)) (P.real s) := by
  have h₁ := h.hasSum (g := s.indicator 1) (measurable_one.indicator hs) (B := 1) fun i => by
    by_cases hi : θ i ∈ s
    · rw [indicator_of_mem hi,Pi.one_apply,abs_one]
    · rw [indicator_of_notMem hi,abs_zero]; exact zero_le_one
  rwa [integral_indicator_one hs] at h₁

omit [MeasurableSpace X] [MeasurableSingletonClass X] in
theorem indicator_one_nonneg (s : Set X) (x : X) : 0 ≤ s.indicator (1 : X → ℝ) x :=
    indicator_nonneg (fun _ _ => zero_le_one) x

/-- Finitely many atoms in a set have at most the mass of the set. -/
theorem sum_le_mass (h : Series P w θ) {s : Set X} (hs : MeasurableSet s) {S : Finset ℕ} (hS : ∀ i ∈ S, θ i ∈ s) : ∑ i ∈ S, w i ≤ P.real s := by
  refine le_trans (le_of_eq (Finset.sum_congr rfl fun i hi => ?_))
      (sum_le_hasSum S (fun i _ => mul_nonneg (h.nonneg i) (indicator_one_nonneg s _))
        (mass_hasSum h hs))
  rw [indicator_of_mem (hS i hi),Pi.one_apply,mul_one]

/-- The mass of a set is at most the sum of the first atoms in the set and the mass of the later atoms. -/
theorem mass_le_sum (h : Series P w θ) {s : Set X} (hs : MeasurableSet s) (N : ℕ) : P.real s ≤ ∑ i ∈ Finset.range N, w i*s.indicator (1 : X → ℝ) (θ i)+(1-∑ i ∈ Finset.range N, w i) := by
  have h₁ := hasSum_le (fun i => ?_) ((hasSum_nat_add_iff' N).mpr (mass_hasSum h hs)) ((hasSum_nat_add_iff' N).mpr h.total)
  · linarith
  · refine mul_le_of_le_one_right (h.nonneg _) ?_
    by_cases hi : θ (i+N) ∈ s
    · rw [indicator_of_mem hi,Pi.one_apply]
    · rw [indicator_of_notMem hi]; exact zero_le_one
end Mass

universe v
variable {E : Type v} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
variable {K : ℕ} {a : Fin (K+1) → E} {w : Fin (K+1) → ℝ} {δ e c ρ : ℝ} {Θ : Set E} {z : ℕ → ℝ × E} {N : ℕ}

/-- **Each ball contains an atom with a large weight.** -/
theorem exists_pins (hz : Good Θ z) (hmass : ∀ k, abs ((mixing z : Measure E).real (Metric.ball (a k) δ)-w k) ≤ e) (hmean : ∀ k, ‖∫ θ in Metric.ball (a k) δ, (θ-a k) ∂(mixing z : Measure E)‖ ≤ e) (hδ : 0 < δ) (hN : 0 < N) (hR : remainder z N ≤ e) (hc : 0 < c) (hw : ∀ k, 4*c ≤ w k) (he : e ≤ c) :
    ∃ ι : Fin (K+1) → Fin N, ∀ k, z ∈ pin (a k) δ N (c/N) ((1+δ)*e) (ι k) := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have h₁ (k : Fin (K+1)) : ∃ i : Fin N, z ∈ pin (a k) δ N (c/N) ((1+δ)*e) i := by
    have h₂ := mass_le_sum hz.series (Metric.isOpen_ball (x := a k) (ε := δ)).measurableSet N
    rw [sum_weight,sub_sub_cancel] at h₂
    have h₃ := (abs_le.mp (hmass k)).1
    have h₄ : ∑ _i ∈ Finset.range N, c/N < ∑ i ∈ Finset.range N, weight z i*(Metric.ball (a k) δ).indicator (1 : E → ℝ) (z i).2 := by
      rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul,mul_div_cancel₀ _ hN'.ne']
      linarith [hw k]
    obtain ⟨i,hi,h₅⟩ := Finset.exists_lt_of_sum_lt h₄
    have h₆ : (z i).2 ∈ Metric.ball (a k) δ := by
      by_contra h₇
      rw [indicator_of_notMem h₇,mul_zero] at h₅
      exact absurd h₅ (not_lt.mpr (by positivity))
    rw [indicator_of_mem h₆,Pi.one_apply,mul_one] at h₅
    refine ⟨⟨i,Finset.mem_range.mp hi⟩,h₆,h₅.le,?_⟩
    have hg : StronglyMeasurable ((Metric.ball (a k) δ).indicator fun θ => θ-a k) := ((measurable_id.sub_const _).stronglyMeasurable).indicator Metric.isOpen_ball.measurableSet
    have h₇ := series_tail_le hz.series hg (B := δ) (fun j => by
      by_cases hj : (z j).2 ∈ Metric.ball (a k) δ
      · rw [indicator_of_mem hj]; exact (mem_ball_iff_norm.mp hj).le
      · rw [indicator_of_notMem hj,norm_zero]; exact hδ.le) N
    rw [integral_indicator Metric.isOpen_ball.measurableSet,sum_weight,sub_sub_cancel] at h₇
    have h₈ : part (a k) δ N z = ∑ j ∈ Finset.range N, weight z j • (Metric.ball (a k) δ).indicator (fun θ => θ-a k) (z j).2 := by
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases hj : (z j).2 ∈ Metric.ball (a k) δ
      · rw [indicator_of_mem hj,indicator_of_mem hj]
      · rw [indicator_of_notMem hj,indicator_of_notMem hj,smul_zero]
    rw [← h₈] at h₇
    have h₉ := norm_sub_norm_le (part (a k) δ N z) (∫ θ in Metric.ball (a k) δ, (θ-a k) ∂(mixing z : Measure E))
    rw [norm_sub_rev] at h₉
    have h₁₀ : δ*remainder z N ≤ δ*e := mul_le_mul_of_nonneg_left hR hδ.le
    linarith [hmean k]
  choose ι hι using h₁
  exact ⟨ι,hι⟩

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] in
theorem weight_le_remainder (hz : Good Θ z) {i j : ℕ} (hij : j ≤ i) : weight z i ≤
    remainder z j := by
  have h₁ := sum_weight z (i+1)
  have h₂ := sum_weight z j
  have h₃ := (hz.remainder_mem (i+1)).1
  have h₄ : ∑ k ∈ Finset.range j, weight z k ≤ ∑ k ∈ Finset.range i, weight z k := Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hij) fun k _ _ => hz.series.nonneg k
  rw [Finset.sum_range_succ] at h₁
  linarith

/-- **Two atoms in one ball, or a small atom before a large remaining weight.** -/
theorem two_ways (hz : Good Θ z) (hdis : ∀ i j, i ≠ j → (z i).2 ≠ (z j).2) (hcl : Close (mixing z : Measure E) a w δ e) (hd : ∀ j k, j ≠ k → Disjoint (Metric.ball (a j) δ) (Metric.ball (a k) δ))
    (hN : 0 < N) (hR : remainder z N ≤ e) (hc : 0 < c) (hw : ∀ k, 4*c ≤ w k) (he₀ : 0 < e) (he : 8*e ≤ ρ) (hρ : ρ ≤ c) (hρ₁ : ρ ≤ remainder z (K+1))
    {ι : Fin (K+1) → Fin N} (hι : ∀ k, (z (ι k)).2 ∈ Metric.ball (a k) δ) :
    (∃ k, ∃ i : Fin N, i ≠ ι k ∧ (z i).2 ∈ Metric.ball (a k) δ ∧ ‖(z i).2-a k‖^2 ≤ 4*N*e/ρ) ∨
      light (ENNReal.ofReal c) (mixing z) ≤ ENNReal.ofReal ρ ∧ ∃ j < K+1, c ≤ remainder z j ∧ (mixing z : Measure E) {(z j).2} < ENNReal.ofReal c := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have hρ₀ : 0 < ρ := by linarith
  have hb (k : Fin (K+1)) : MeasurableSet (Metric.ball (a k) δ) := Metric.isOpen_ball.measurableSet
  have hs := hz.series
  by_cases hB : ∃ k, ∃ i : Fin N, i ≠ ι k ∧ (z i).2 ∈ Metric.ball (a k) δ ∧ ρ/(4*N) ≤ weight z i
  · left
    obtain ⟨k,i,h₁,h₂,h₃⟩ := hB
    refine ⟨k,i,h₁,h₂,?_⟩
    have h₄ : Measurable ((Metric.ball (a k) δ).indicator fun θ => ‖θ-a k‖^2) := (((measurable_id.sub_const _).norm).pow_const 2).indicator (hb k)
    have h₀ (θ : E) : 0 ≤ (Metric.ball (a k) δ).indicator (fun θ => ‖θ-a k‖^2) θ := indicator_nonneg (fun _ _ => sq_nonneg _) θ
    have h₅ := hs.hasSum h₄ (B := δ^2) fun j => by
      rw [abs_of_nonneg (h₀ _)]
      by_cases hj : (z j).2 ∈ Metric.ball (a k) δ
      · rw [indicator_of_mem hj]; exact pow_le_pow_left₀ (norm_nonneg _) (mem_ball_iff_norm.mp hj).le 2
      · rw [indicator_of_notMem hj]; exact sq_nonneg _
    have h₆ := le_hasSum h₅ i fun j _ => mul_nonneg (hs.nonneg j) (h₀ _)
    rw [integral_indicator (hb k),indicator_of_mem h₂] at h₆
    have h₇ := (mul_le_mul_of_nonneg_right h₃ (sq_nonneg _)).trans (h₆.trans (hcl.spread k))
    rw [le_div_iff₀ hρ₀]
    rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)] at h₇
    linarith
  right
  push Not at hB
  have hinj : Function.Injective fun k => (ι k : ℕ) := by
    intro j k hjk
    by_contra h
    have h₁ : ι j = ι k := Fin.ext hjk
    exact Set.disjoint_left.mp (hd j k h) (hι j) (h₁ ▸ hι k)
  set S : Finset ℕ := Finset.univ.image fun k => (ι k : ℕ) with hS
  have hSc : S.card = K+1 := by rw [hS,Finset.card_image_of_injective _ hinj,Finset.card_univ,Fintype.card_fin]
  have hSN : S ⊆ Finset.range N := fun i hi => by
    obtain ⟨k,-,rfl⟩ := Finset.mem_image.mp hi
    exact Finset.mem_range.mpr (ι k).2
  have hO := CellMasses.measurableSet_outside a δ
  have h₁ : ∑ i ∈ Finset.range N \ S, weight z i ≤ ρ/4+e := by
    have h₂ : ∀ i ∈ Finset.range N \ S, weight z i ≤ ρ/(4*N)+weight z i*(CellMasses.outside a δ).indicator (1 : E → ℝ) (z i).2 := by
      intro i hi
      obtain ⟨hi₁,hi₂⟩ := Finset.mem_sdiff.mp hi
      by_cases hi₃ : (z i).2 ∈ CellMasses.outside a δ
      · rw [indicator_of_mem hi₃,Pi.one_apply,mul_one]
        have : 0 < ρ/(4*N) := by positivity
        linarith
      · rw [indicator_of_notMem hi₃,mul_zero,add_zero]
        rw [CellMasses.mem_outside_iff_notMem_ball] at hi₃
        push Not at hi₃
        obtain ⟨k,hk⟩ := hi₃
        refine (hB k ⟨i,Finset.mem_range.mp hi₁⟩ (fun h => hi₂ ?_) hk).le
        rw [hS,Finset.mem_image]
        exact ⟨k,Finset.mem_univ _,(congrArg Fin.val h).symm⟩
    refine (Finset.sum_le_sum h₂).trans ?_
    rw [Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul]
    refine add_le_add ?_
        ((sum_le_hasSum _ (fun i _ => mul_nonneg (hs.nonneg i) (indicator_one_nonneg _ _))
          (mass_hasSum hs hO)).trans hcl.outside)
    have h₃ : ((Finset.range N \ S).card : ℝ) ≤ N := by
      have h₄ := Finset.card_le_card (Finset.sdiff_subset (s := Finset.range N) (t := S))
      rw [Finset.card_range] at h₄
      exact_mod_cast h₄
    calc _ ≤ (N : ℝ)*(ρ/(4*N)) := mul_le_mul_of_nonneg_right h₃ (by positivity)
      _ = ρ/4 := by field_simp
  have h₂ : 1-ρ/2 ≤ ∑ i ∈ S, weight z i := by
    have h₃ := Finset.sum_sdiff (f := weight z) hSN
    have h₄ := sum_weight z N
    linarith
  have h₃ (k : Fin (K+1)) : c ≤ weight z (ι k) := by
    have h₄ := mass_le_sum hs (hb k) N
    rw [sum_weight,sub_sub_cancel] at h₄
    have h₅ : ∑ i ∈ Finset.range N, weight z i*(Metric.ball (a k) δ).indicator (1 : E → ℝ) (z i).2 ≤ ∑ i ∈ Finset.range N, (ρ/(4*N)+if i = ι k then weight z i else 0) := by
      refine Finset.sum_le_sum fun i hi => ?_
      have hτ : 0 < ρ/(4*N) := by positivity
      by_cases hik : i = ι k
      · rw [ite_eq_left hik]
        have h₆ : weight z i*(Metric.ball (a k) δ).indicator (1 : E → ℝ) (z i).2 ≤ weight z i := by
          rw [hik,indicator_of_mem (hι k),Pi.one_apply,mul_one]
        linarith
      · rw [ite_eq_right hik,add_zero]
        by_cases hi₁ : (z i).2 ∈ Metric.ball (a k) δ
        · rw [indicator_of_mem hi₁,Pi.one_apply,mul_one]
          exact (hB k ⟨i,Finset.mem_range.mp hi⟩ (fun h => hik (congrArg Fin.val h)) hi₁).le
        · rw [indicator_of_notMem hi₁,mul_zero]
          exact hτ.le
    rw [Finset.sum_add_distrib,Finset.sum_const,Finset.card_range,nsmul_eq_mul,Finset.sum_ite_eq' (Finset.range N) (ι k : ℕ) (weight z),ite_eq_left (Finset.mem_range.mpr (ι k).2)] at h₅
    have h₆ : (N : ℝ)*(ρ/(4*N)) = ρ/4 := by field_simp
    linarith [hw k,(abs_le.mp (hcl.mass k)).1]
  have := hs.isProbabilityMeasure_probability
  have h₄ (i : ℕ) (hi : i ∈ S) : c ≤ (mixing z : Measure E).real {(z i).2} := by
    obtain ⟨k,-,rfl⟩ := Finset.mem_image.mp hi
    refine (h₃ k).trans ?_
    have h₅ := sum_le_mass hs (measurableSet_singleton (z (ι k)).2) (S := {(ι k : ℕ)}) fun i hi => by rw [Finset.mem_singleton.mp hi]; rfl
    rwa [Finset.sum_singleton] at h₅
  refine ⟨?_,?_⟩
  · set T : Set E := (fun i => (z i).2) '' (S : Set ℕ) with hT
    have mT : MeasurableSet T := (S.finite_toSet.image _).measurableSet
    have h₅ := sum_le_mass hs mT (S := S) fun i hi => mem_image_of_mem _ hi
    have h₆ : {x | (mixing z : Measure E) {x} < ENNReal.ofReal c} ⊆ Tᶜ := by
      rintro x hx ⟨i,hi,rfl⟩
      exact absurd (ENNReal.ofReal_le_of_le_toReal (h₄ i hi)) (not_le.mpr hx)
    refine (measure_mono h₆).trans ?_
    rw [← ENNReal.ofReal_toReal (measure_ne_top (mixing z : Measure E) Tᶜ)]
    refine ENNReal.ofReal_le_ofReal ?_
    have h₇ := probReal_compl_eq_one_sub (μ := (mixing z : Measure E)) mT
    change (mixing z : Measure E).real Tᶜ ≤ ρ
    linarith
  · obtain ⟨j,hj,hjS⟩ : ∃ j ∈ Finset.range (K+1), j ∉ S := by
      by_contra! h
      have h₅ : Finset.range (K+1) = S := Finset.eq_of_subset_of_card_le h (by rw [hSc,Finset.card_range])
      have h₆ := sum_weight z (K+1)
      rw [h₅] at h₆
      linarith
    obtain ⟨i,hi,hij⟩ : ∃ i ∈ S, j ≤ i := by
      by_contra! h
      have h₅ := Finset.card_le_card (show S ⊆ Finset.range j from fun i hi => Finset.mem_range.mpr (h i hi))
      rw [hSc,Finset.card_range] at h₅
      exact absurd (Finset.mem_range.mp hj) (not_lt.mpr h₅)
    refine ⟨j,Finset.mem_range.mp hj,?_,?_⟩
    · obtain ⟨k,-,rfl⟩ := Finset.mem_image.mp hi
      exact (h₃ k).trans (weight_le_remainder hz hij)
    · have h₅ : (mixing z : Measure E).real {(z j).2} = weight z j := by
        refine (mass_hasSum hs (measurableSet_singleton _)).unique ?_
        have h₆ := hasSum_ite_eq j (weight z j)
        convert h₆ using 2 with i
        split_ifs with h
        · rw [h,indicator_of_mem (mem_singleton _),Pi.one_apply,mul_one]
        · rw [indicator_of_notMem (fun h₇ => hdis i j h (mem_singleton_iff.mp h₇)),mul_zero]
      have h₆ : weight z j+∑ i ∈ S, weight z i ≤ 1 := by
        rw [← Finset.sum_insert hjS]
        exact sum_le_hasSum _ (fun i _ => hs.nonneg i) hs.total
      rw [← ENNReal.ofReal_toReal (measure_ne_top (mixing z : Measure E) {(z j).2})]
      refine (ENNReal.ofReal_lt_ofReal_iff hc).mpr ?_
      change (mixing z : Measure E).real {(z j).2} < c
      linarith

end NonparametricBayes.AtomSplit
end
