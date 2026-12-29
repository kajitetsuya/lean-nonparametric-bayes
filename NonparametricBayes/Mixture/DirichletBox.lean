/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Mixture.StickRefresh
public import NonparametricBayes.Dirichlet.GammaTilt
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! # Small boxes under a Dirichlet law
Used for Ascolani (2026), arXiv:2606.29109v1, Proposition 1 of the supplement. Let one cell have a mass at most `t`, and let the masses of the other `K+1` cells be within `t` of given positive numbers with the sum one. The Dirichlet probability of this event is at most of the order `t^(a+K)`, where `a` is the parameter of the first cell. The parameter `a` can be zero.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal
namespace NonparametricBayes.DirichletBox
open StickRefresh

/-- A gamma variable is at most `x` with probability of the order `x^a`. -/
theorem exists_measure_gammaCell_Iic_le_ofReal_rpow (a : ℝ≥0) : ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 0 < x →
    gammaCell a (Iic x) ≤ ENNReal.ofReal (C*x^(a : ℝ)) := by
  by_cases ha : a = 0
  · refine ⟨1,one_pos,fun x _ => ?_⟩
    rw [ha,NNReal.coe_zero,Real.rpow_zero,mul_one,ENNReal.ofReal_one]
    exact prob_le_one
  have ha' : 0 < (a : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr ha)
  have hg := Real.Gamma_pos_of_pos ha'
  refine ⟨1/Real.Gamma a/a,by positivity,fun x hx => ?_⟩
  have h₁ : IntervalIntegrable (fun y : ℝ => 1/Real.Gamma a*y^((a : ℝ)-1)) volume 0 x := (intervalIntegral.intervalIntegrable_rpow' (by linarith)).const_mul _
  have h₂ : ∫ y in Ioc 0 x, 1/Real.Gamma a*y^((a : ℝ)-1) = 1/Real.Gamma a/a*x^(a : ℝ) := by
    rw [← intervalIntegral.integral_of_le hx.le,intervalIntegral.integral_const_mul,integral_rpow (Or.inl (by linarith)),sub_add_cancel,Real.zero_rpow ha'.ne',sub_zero]
    ring
  rw [gammaCell,ite_eq_right ha,gammaMeasure,withDensity_apply _ measurableSet_Iic,← h₂,ofReal_integral_eq_lintegral_ofReal h₁.1 ((ae_restrict_iff' measurableSet_Ioc).mpr (ae_of_all _ fun y hy => mul_nonneg (by positivity) (Real.rpow_nonneg hy.1.le _)))]
  have h₃ : ∫⁻ y in Iic (0 : ℝ), gammaPDF a 1 y = 0 := by
    rw [← setLIntegral_congr Iio_ae_eq_Iic]
    exact lintegral_gammaPDF_of_nonpos le_rfl
  rw [← Iic_union_Ioc_eq_Iic hx.le,lintegral_union measurableSet_Ioc (Iic_disjoint_Ioc le_rfl),h₃,zero_add]
  refine setLIntegral_mono' measurableSet_Ioc fun y hy => ?_
  rw [gammaPDF_eq,ite_eq_left hy.1.le]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [Real.one_rpow]
  exact mul_le_of_le_one_right (mul_nonneg (by positivity) (Real.rpow_nonneg hy.1.le _)) (Real.exp_le_one_iff.mpr (by linarith [hy.1]))

/-- Away from zero, a gamma variable is in an interval with probability at most a multiple of the length. -/
theorem exists_measure_gammaCell_Icc_le_ofReal_sub {a : ℝ≥0} (ha : 0 < a) {κ : ℝ} (hκ : 0 < κ)
    (r : ℝ) : ∃ C : ℝ, 0 < C ∧ ∀ c d : ℝ, c ≤ d → gammaCell a (Icc κ r ∩ Icc c d) ≤
      ENNReal.ofReal (C*(d-c)) := by
  have h₁ : ContinuousOn (fun x : ℝ => 1^(a : ℝ)/Real.Gamma a*x^((a : ℝ)-1)*Real.exp (-(1*x))) (Icc κ r) := by
    refine ContinuousOn.mul (continuousOn_const.mul fun x hx => ?_) (by fun_prop)
    exact (Real.continuousAt_rpow_const x _ (Or.inl (hκ.trans_le hx.1).ne')).continuousWithinAt
  obtain ⟨C,hC⟩ := isCompact_Icc.exists_bound_of_continuousOn h₁
  refine ⟨max C 1,by positivity,fun c d hcd => ?_⟩
  rw [gammaCell,ite_eq_right ha.ne',gammaMeasure,withDensity_apply _ (measurableSet_Icc.inter measurableSet_Icc)]
  calc _ ≤ ∫⁻ _ in Icc κ r ∩ Icc c d, ENNReal.ofReal (max C 1) := by
        refine setLIntegral_mono' (measurableSet_Icc.inter measurableSet_Icc) fun x hx => ?_
        rw [gammaPDF_eq,ite_eq_left (hκ.le.trans hx.1.1)]
        exact ENNReal.ofReal_le_ofReal ((le_abs_self _).trans ((hC x hx.1).trans (le_max_left _ _)))
    _ ≤ ENNReal.ofReal (max C 1)*volume (Icc c d) := by
        rw [setLIntegral_const]
        exact mul_le_mul_right (measure_mono inter_subset_right) _
    _ = _ := by rw [Real.volume_Icc,ENNReal.ofReal_mul (by positivity)]

variable {K : ℕ}

/-- The constraints on independent gamma variables. -/
def slab (c : Fin (K+1) → ℝ) (κ r t₀ t : ℝ) (s : Finset (Fin (K+1))) : Set (Option (Fin (K+1)) → ℝ) :=
  {y | y none ≤ t₀ ∧ ∀ k ∈ s, y (some k) ∈ Icc κ r ∧ abs (y (some k)-c k*y (some (Fin.last K))) ≤ t}

theorem measurableSet_slab (c : Fin (K+1) → ℝ) (κ r t₀ t : ℝ) (s : Finset (Fin (K+1))) : MeasurableSet (slab c κ r t₀ t s) := by
  change MeasurableSet ({y : Option (Fin (K+1)) → ℝ | y none ≤ t₀} ∩ {y | ∀ k ∈ s, y (some k) ∈ Icc κ r ∧ abs (y (some k)-c k*y (some (Fin.last K))) ≤ t})
  refine (measurableSet_le (measurable_pi_apply _) measurable_const).inter ?_
  simp only [ofPred_forall]
  refine MeasurableSet.iInter fun k => MeasurableSet.iInter fun _ => ?_
  have h₁ : MeasurableSet {y : Option (Fin (K+1)) → ℝ | y (some k) ∈ Icc κ r} := measurable_pi_apply (some k) measurableSet_Icc
  have h₃ : Measurable fun y : Option (Fin (K+1)) → ℝ => y (some k)-c k*y (some (Fin.last K)) := by fun_prop
  have h₂ : MeasurableSet {y : Option (Fin (K+1)) → ℝ | abs (y (some k)-c k*y (some (Fin.last K))) ≤ t} :=
    measurableSet_le (continuous_abs.measurable.comp h₃) measurable_const
  exact h₁.inter h₂

theorem slab_le (a : Option (Fin (K+1)) → ℝ≥0) (c : Fin (K+1) → ℝ) {κ r t₀ t : ℝ} (ht : 0 ≤ t) {M : ℝ} (hM : ∀ k, ∀ x y : ℝ, x ≤ y → gammaCell (a (some k)) (Icc κ r ∩ Icc x y) ≤ ENNReal.ofReal (M*(y-x))) (s : Finset (Fin (K+1))) (hs : Fin.last K ∉ s) :
    Measure.pi (fun i => gammaCell (a i)) (slab c κ r t₀ t s) ≤ ENNReal.ofReal (M*(2*t))^s.card*gammaCell (a none) (Iic t₀) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have h : slab c κ r t₀ t ∅ = (Function.eval none) ⁻¹' (Iic t₀) := by ext y; simp [slab]
    rw [h,(measurePreserving_eval (fun i => gammaCell (a i)) none).measure_preimage measurableSet_Iic.nullMeasurableSet,Finset.card_empty,pow_zero,one_mul]
  | insert k s hk ih =>
    have h₁ : k ≠ Fin.last K := fun h => hs (h ▸ Finset.mem_insert_self k s)
    have h₂ := ih fun h => hs (Finset.mem_insert_of_mem h)
    have h₃ := StickRefresh.map_update_fst_eq_infinitePi (fun i => gammaCell (a i)) (some k)
    rw [Measure.infinitePi_eq_pi] at h₃
    have h₄ := fiber_le (measurable_set (some k)) h₃ (measurableSet_slab c κ r t₀ t (insert k s)) (measurableSet_slab c κ r t₀ t s) (B := univ) (b := 1) (β := ENNReal.ofReal (M*(2*t))) one_ne_zero ENNReal.one_ne_top (by rw [measure_univ]) ?_
    · rw [div_one] at h₄
      rw [Finset.card_insert_of_notMem hk,pow_succ',mul_assoc]
      exact h₄.trans (mul_le_mul_right h₂ _)
    · intro y x hx
      have e₁ (x : ℝ) : Function.update y (some k) x none = y none := Function.update_of_ne (by simp) _ _
      have e₂ (x : ℝ) : Function.update y (some k) x (some (Fin.last K)) = y (some (Fin.last K)) := Function.update_of_ne (by simpa using h₁.symm) _ _
      have e₃ (x : ℝ) (j : Fin (K+1)) (hj : j ≠ k) : Function.update y (some k) x (some j) = y (some j) := Function.update_of_ne (by simpa using hj) _ _
      constructor
      · refine (measure_mono (t := Icc κ r ∩ Icc (c k*y (some (Fin.last K))-t) (c k*y (some (Fin.last K))+t)) fun x hx => ?_).trans ((hM k _ _ (by linarith)).trans (le_of_eq (congrArg (fun x => ENNReal.ofReal (M*x)) (by ring))))
        have h₅ := hx.2 k (Finset.mem_insert_self k s)
        simp only [Function.update_self,e₂] at h₅
        have h₆ := abs_le.mp h₅.2
        exact ⟨h₅.1,by linarith [h₆.1],by linarith [h₆.2]⟩
      · intro x' _
        refine ⟨?_,fun j hj => ?_⟩
        · have h₅ := hx.1
          simp only [e₁] at h₅ ⊢
          exact h₅
        · have h₅ := hx.2 j (Finset.mem_insert_of_mem hj)
          have h₆ : j ≠ k := fun h => hk (h ▸ hj)
          simp only [e₂,e₃ _ j h₆] at h₅ ⊢
          exact h₅

/-- **The probability of a small box under a Dirichlet law.** -/
theorem box_le (a : Option (Fin (K+1)) → ℝ≥0) (ha : ∀ k, 0 < a (some k)) {w : Fin (K+1) → ℝ} (hw : ∀ k, 0 < w k) (h₁ : ∑ k, w k = 1) :
    ∃ C : ℝ, 0 < C ∧ ∃ t₀ : ℝ, 0 < t₀ ∧ ∀ t ∈ Ioc 0 t₀, dirichletLaw a {p | p none ≤ t ∧ ∀ k, abs (p (some k)-w k) ≤ t} ≤ ENNReal.ofReal (C*t^((a none : ℝ)+K)) := by
  obtain ⟨κ,hκ,hκw⟩ : ∃ κ > 0, ∀ k, 2*κ ≤ w k := by
    refine ⟨Finset.univ.inf' ⟨0,Finset.mem_univ 0⟩ w/2,half_pos ((Finset.lt_inf'_iff _).mpr fun k _ => hw k),fun k => ?_⟩
    rw [mul_div_cancel₀ _ two_ne_zero]
    exact Finset.inf'_le _ (Finset.mem_univ k)
  have hM : ∀ k, ∃ C : ℝ, 0 < C ∧ ∀ c d : ℝ, c ≤ d → gammaCell (a (some k)) (Icc κ 2 ∩ Icc c d) ≤
      ENNReal.ofReal (C*(d-c)) := fun k => exists_measure_gammaCell_Icc_le_ofReal_sub (ha k) hκ 2
  choose M' hM' hM using hM
  set M := ∑ k, M' k with hMd
  have hM₀ : 0 < M := Finset.sum_pos (fun k _ => hM' k) ⟨0,Finset.mem_univ 0⟩
  have hM₁ : ∀ k, ∀ x y : ℝ, x ≤ y → gammaCell (a (some k)) (Icc κ 2 ∩ Icc x y) ≤ ENNReal.ofReal (M*(y-x)) := fun k x y hxy =>
    (hM k x y hxy).trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (Finset.single_le_sum (fun j _ => (hM' j).le) (Finset.mem_univ k)) (sub_nonneg.mpr hxy)))
  obtain ⟨C₀,hC₀,h₂⟩ := exists_measure_gammaCell_Iic_le_ofReal_rpow (a none)
  set A := 2*(1+1/w (Fin.last K)) with hA
  have hA₀ : 0 < A := by have := hw (Fin.last K); positivity
  set S := ∑ i, a i with hS
  have hS₀ : 0 < S := (ha 0).trans_le (Finset.single_le_sum (fun _ _ => zero_le) (Finset.mem_univ (some (0 : Fin (K+1)))))
  set q := gammaCell S (Icc 1 2) with hq
  have hq₀ : q ≠ 0 := by
    rw [hq,gammaCell,ite_eq_right hS₀.ne',gammaMeasure,withDensity_apply _ measurableSet_Icc]
    intro h
    rw [setLIntegral_eq_zero_iff measurableSet_Icc (by unfold gammaPDF; exact (measurable_gammaPDFReal _ _).ennreal_ofReal)] at h
    have h₃ : (volume : Measure ℝ) (Icc 1 2) = 0 := by
      refine measure_mono_null (fun x hx => ?_) (ae_iff.mp h)
      intro h₄
      have h₅ := gammaPDFReal_pos (NNReal.coe_pos.mpr hS₀) one_pos (zero_lt_one.trans_le hx.1)
      exact (ENNReal.ofReal_pos.mpr h₅).ne' (h₄ hx)
    rw [Real.volume_Icc] at h₃
    norm_num at h₃
  have hq₁ : q ≠ ∞ := measure_ne_top _ _
  refine ⟨(q⁻¹).toReal*((M*(2*A))^K*(C₀*2^(a none : ℝ))),?_,κ/2,half_pos hκ,fun t ht => ?_⟩
  · have := ENNReal.toReal_pos (ENNReal.inv_ne_zero.mpr hq₁) (ENNReal.inv_ne_top.mpr hq₀)
    positivity
  set Bx := {p : Option (Fin (K+1)) → ℝ | p none ≤ t ∧ ∀ k, abs (p (some k)-w k) ≤ t} with hBx
  have mBx : MeasurableSet Bx := by
    change MeasurableSet ({p : Option (Fin (K+1)) → ℝ | p none ≤ t} ∩ {p | ∀ k, abs (p (some k)-w k) ≤ t})
    refine (measurableSet_le (measurable_pi_apply _) measurable_const).inter ?_
    simp only [ofPred_forall]
    exact MeasurableSet.iInter fun k => measurableSet_le (continuous_abs.measurable.comp ((measurable_pi_apply _).sub_const _)) measurable_const
  have h₃ : dirichletLaw a Bx*q ≤ ENNReal.ofReal (M*(2*(A*t)))^K*gammaCell (a none) (Iic (2*t)) := by
    set P := Measure.pi fun i => gammaCell (a i) with hP
    have h₄ : P ((fun x => ∑ i, x i) ⁻¹' Icc 1 2) = q := by
      rw [← Measure.map_apply (by fun_prop) measurableSet_Icc,hP,map_sum_eq_gammaCell]
    have h₅ : dirichletLaw a Bx*q = P (proportions ⁻¹' Bx ∩ (fun x => ∑ i, x i) ⁻¹' Icc 1 2) := by
      rw [(indepFun_proportions a).measure_inter_preimage_eq_mul _ _ mBx measurableSet_Icc,h₄,
          dirichletLaw,Measure.map_apply measurable_proportions mBx]
    have h₆ : ∀ᵐ y ∂P, ∀ i, 0 ≤ y i := ae_all_iff.mpr fun i => (Measure.quasiMeasurePreserving_eval (fun i => gammaCell (a i)) i).ae ((gammaCell_support _).mono fun _ h => h.1)
    have h₇ := slab_le a (fun k => w k/w (Fin.last K)) (κ := κ) (r := 2) (t₀ := 2*t) (t := A*t) (by have := ht.1; positivity) hM₁ (Finset.univ.erase (Fin.last K)) (Finset.notMem_erase _ _)
    rw [Finset.card_erase_of_mem (Finset.mem_univ _),Finset.card_univ,Fintype.card_fin,Nat.add_sub_cancel] at h₇
    rw [h₅]
    refine (measure_mono_ae ?_).trans h₇
    filter_upwards [h₆] with y hy hyB
    obtain ⟨⟨h₈,h₉⟩,h₁₀⟩ := hyB
    set T := ∑ i, y i with hT
    have hT₁ : 1 ≤ T := h₁₀.1
    have hT₂ : T ≤ 2 := h₁₀.2
    have hT₀ : 0 < T := by linarith
    have ht₀ := ht.1
    have h₁₁ (k : Fin (K+1)) : abs (y (some k)-T*w k) ≤ 2*t := by
      have h₁₂ := h₉ k
      change abs (y (some k)/T-w k) ≤ t at h₁₂
      have h₁₃ : y (some k)-T*w k = T*(y (some k)/T-w k) := by field_simp
      rw [h₁₃,abs_mul,abs_of_pos hT₀]
      exact mul_le_mul hT₂ h₁₂ (abs_nonneg _) zero_le_two
    have h₁₂ : y none ≤ 2*t := by
      change y none/T ≤ t at h₈
      rw [div_le_iff₀ hT₀] at h₈
      exact h₈.trans (by rw [mul_comm]; exact mul_le_mul_of_nonneg_right hT₂ ht₀.le)
    refine ⟨h₁₂,fun k _ => ⟨⟨?_,?_⟩,?_⟩⟩
    · have h₁₃ := (abs_le.mp (h₁₁ k)).1
      have h₁₄ : w k ≤ T*w k := le_mul_of_one_le_left (hw k).le hT₁
      linarith [hκw k,ht.2]
    · exact (Finset.single_le_sum (fun i _ => hy i) (Finset.mem_univ (some k))).trans hT₂
    · have hL := hw (Fin.last K)
      have hk : w k ≤ 1 := h₁ ▸ Finset.single_le_sum (fun j _ => (hw j).le) (Finset.mem_univ k)
      have h₁₃ : y (some k)-w k/w (Fin.last K)*y (some (Fin.last K)) = (y (some k)-T*w k)-w k/w (Fin.last K)*(y (some (Fin.last K))-T*w (Fin.last K)) := by field_simp; ring
      rw [h₁₃]
      refine (abs_sub _ _).trans ?_
      rw [abs_mul,abs_of_pos (div_pos (hw k) hL)]
      calc _ ≤ 2*t+1/w (Fin.last K)*(2*t) := add_le_add (h₁₁ k) (mul_le_mul (div_le_div_of_nonneg_right hk hL.le) (h₁₁ _) (abs_nonneg _) (by positivity))
        _ = A*t := by rw [hA]; ring
  have ht₀ := ht.1
  have h₄ : dirichletLaw a Bx = q⁻¹*(dirichletLaw a Bx*q) := by rw [mul_comm (dirichletLaw a Bx),← mul_assoc,ENNReal.inv_mul_cancel hq₀ hq₁,one_mul]
  have h₅ : ENNReal.ofReal (M*(2*(A*t)))^K*gammaCell (a none) (Iic (2*t)) ≤ ENNReal.ofReal ((M*(2*(A*t)))^K*(C₀*(2*t)^(a none : ℝ))) := by
    have h₆ : 0 ≤ M*(2*(A*t)) := by positivity
    rw [ENNReal.ofReal_mul (pow_nonneg h₆ K),ENNReal.ofReal_pow h₆]
    exact mul_le_mul_right (h₂ _ (by positivity)) _
  rw [h₄]
  refine (mul_le_mul_right (h₃.trans h₅) _).trans (le_of_eq ?_)
  conv_lhs => rw [← ENNReal.ofReal_toReal (ENNReal.inv_ne_top.mpr hq₀)]
  rw [← ENNReal.ofReal_mul ENNReal.toReal_nonneg,Real.mul_rpow zero_le_two ht₀.le,Real.rpow_add ht₀,Real.rpow_natCast]
  rw [show M*(2*(A*t)) = M*(2*A)*t by ring,mul_pow]
  congr 1
  ring

end NonparametricBayes.DirichletBox
end
