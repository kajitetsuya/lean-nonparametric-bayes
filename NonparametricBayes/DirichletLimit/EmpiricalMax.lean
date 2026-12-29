/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import NonparametricBayes.DirichletLimit.MaximalCdf
import EmpiricalProcess.Donsker.Sequential
import EmpiricalProcess.Donsker.GlivenkoCantelliEnvelope
import EmpiricalProcess.Symmetrization.MomentConvergence
import EmpiricalProcess.Probability.BoundedDifference

/-! # A maximal bound for the empirical distribution function
GV (2017), Theorem 12.5, p. 366. Sequential tightness supplies one
quantile. Bounded differences turn it into a uniform tail bound.
-/
open MeasureTheory ProbabilityTheory EmpiricalProcess Set Filter Real
open EmpiricalProcess.BoundedDifference
open scoped Topology ENNReal NNReal BoundedContinuousFunction Classical
noncomputable section
namespace NonparametricBayes.CdfMax

variable {n : ℕ}

def upper (q : ℚ) := (Ici (q:ℝ)).indicator fun _ => (1:ℝ)

def extend (x : Fin n → ℝ) (i : ℕ) := if h : i < n then x ⟨i,h⟩ else 0

def partialGap (P : Measure ℝ) (u : Fin (n+1) × ℚ) (x : Fin n → ℝ) :=
  centeredPartialSum P (upper u.2) (extend x) u.1.val

def maxGap (P : Measure ℝ) (n : ℕ) (x : Fin n → ℝ) :=
  ⨆ u, |partialGap P u x|

theorem upper_measurable (q : ℚ) : Measurable (upper q) :=
  measurable_const.indicator measurableSet_Ici

theorem abs_upper_le_one (q : ℚ) (x y : ℝ) : |upper q x-upper q y| ≤ 1 := by
  simp only [upper,indicator]
  split_ifs <;> norm_num

theorem hasBoundedDifferences_partialGap (P : Measure ℝ) (u : Fin (n+1) × ℚ) :
    HasBoundedDifferences (partialGap P u) (fun _ => 1) := by
  intro i x y h
  unfold partialGap centeredPartialSum
  rw [← Finset.sum_sub_distrib]
  have he : ∀ j ∈ Finset.range u.1.val, j ≠ i.val → extend x j = extend y j := by
    intro j hj hji
    have hj' : j < n := by have := Finset.mem_range.mp hj;omega
    simp only [extend,dite_eq_left hj']
    exact h _ fun h' => hji (congrArg Fin.val h')
  by_cases hn : i.val ∈ Finset.range u.1.val
  · rw [Finset.sum_eq_single_of_mem i.val hn,sub_sub_sub_cancel_right]
    · exact abs_upper_le_one _ _ _
    intro j hj hji
    rw [he j hj hji,sub_self]
  rw [Finset.sum_eq_zero]
  · norm_num
  intro j hj
  rw [he j hj (by rintro rfl;exact hn hj),sub_self]

theorem maxGap_measurable (P : Measure ℝ) (n : ℕ) : Measurable (maxGap P n) := by
  have hm (i : ℕ) : Measurable (fun x : Fin n → ℝ => extend x i) := by
    unfold extend
    split_ifs <;> fun_prop
  unfold maxGap partialGap centeredPartialSum
  refine Measurable.iSup fun u => ?_
  simpa only [Real.norm_eq_abs,Pi.sub_apply,Function.comp_apply] using (Finset.measurable_sum (Finset.range u.1.val)
    fun i _ => ((upper_measurable u.2).comp (hm i)).sub
      (measurable_const (a := ∫ z, upper u.2 z ∂P))).norm

variable (P : Measure ℝ) [IsProbabilityMeasure P]

omit [IsProbabilityMeasure P] in
theorem integral_upper_eq_measureReal_Ici (q : ℚ) : (∫ z, upper q z ∂P) = P.real (Ici (q:ℝ)) := by
  exact integral_indicator_one measurableSet_Ici

theorem partial_le (u : Fin (n+1) × ℚ) (x : Fin n → ℝ) :
    |partialGap P u x| ≤ (n:ℝ) := by
  have h (z : ℝ) : |upper u.2 z - ∫ t, upper u.2 t ∂P| ≤ 1 := by
    rw [integral_upper_eq_measureReal_Ici]
    have h₁ : P.real (Ici (u.2:ℝ)) ≤ 1 := measureReal_le_one
    have h₂ : 0 ≤ P.real (Ici (u.2:ℝ)) := measureReal_nonneg
    simp only [upper,indicator]
    split_ifs <;> exact abs_le.mpr ⟨by linarith,by linarith⟩
  unfold partialGap centeredPartialSum
  refine (Finset.abs_sum_le_sum_abs _ (Finset.range u.1.val)).trans ((Finset.sum_le_sum fun i _ => h (extend x i)).trans ?_)
  simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul,mul_one]
  exact Nat.cast_le.mpr (Nat.le_of_lt_succ u.1.isLt)

theorem hasBoundedDifferences_maxGap (n : ℕ) : HasBoundedDifferences (maxGap P n) (fun _ => 1) :=
  hasBoundedDifferences_ciSup (fun _ => zero_le_one)
      (fun u => (hasBoundedDifferences_partialGap P u).abs)
    (partial_le P)

omit [IsProbabilityMeasure P] in
theorem partial_eq (u : Fin (n+1) × ℚ) (ω : ℕ → ℝ) :
    partialGap P u (fun i : Fin n => ω i) = centeredPartialSum P (upper u.2) ω u.1.val := by
  unfold partialGap centeredPartialSum
  apply Finset.sum_congr rfl
  intro i hi
  have h : i < n := by have := Finset.mem_range.mp hi;omega
  simp [extend,h]

def points (n : ℕ) (ω : ℕ → ℝ) :=
  seqEmpProcLInf P ((memLp_const (1:ℝ)).integrable one_le_two) ratHalfLineClass_le_one n ω

theorem abs_partialGap_le_sqrt (hn : 0 < n) (ω : ℕ → ℝ) (u : Fin (n+1) × ℚ) :
    |partialGap P u (fun i : Fin n => ω i)| ≤ √n*‖points P n ω‖ := by
  let s : Icc (0:ℝ) 1 :=
    ⟨(u.1.val:ℝ)/n,div_nonneg (by positivity) (by positivity),
      (div_le_one (by positivity)).mpr (by exact_mod_cast Nat.le_of_lt_succ u.1.isLt)⟩
  let f : ratHalfLineClass := ⟨upper u.2,⟨u.2,rfl⟩⟩
  have ht : ⌊(n:ℝ)*(s:ℝ)⌋₊ = u.1.val := by
    change ⌊(n:ℝ)*((u.1.val:ℝ)/n)⌋₊ = _
    rw [mul_div_cancel₀ _ (by positivity : (n:ℝ) ≠ 0),Nat.floor_natCast]
  have he := lp.norm_apply_le_norm ENNReal.top_ne_zero (points P n ω) (s,f)
  change ‖seqEmpProc P n ω s (upper u.2)‖ ≤ _ at he
  rw [seqEmpProc,ht,Real.norm_eq_abs,abs_mul,abs_of_nonneg (by positivity : 0 ≤ (√(n:ℝ))⁻¹),
    inv_mul_le_iff₀ (by positivity : 0 < √(n:ℝ))] at he
  rw [partial_eq]
  exact he

theorem exists_quantile :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ᶠ n : ℕ in atTop,
      (Measure.pi fun _ : Fin n => P).real {x | √n*M < maxGap P n x} ≤ 1/4 := by
  obtain ⟨ν,hν,_,hw,_⟩ := exists_weakConv_seqEmpProcLInf_ratHalfLine P
  obtain ⟨M,hM⟩ := hw.exists_eventually_measure_lt_enorm_le
    (by positivity : (0:ℝ≥0∞) < ENNReal.ofReal (1/4))
  refine ⟨M,M.coe_nonneg,?_⟩
  filter_upwards [hM,eventually_gt_atTop 0] with n hn hn'
  have hh : MeasurableSet {x | √(n:ℝ)*M < maxGap P n x} :=
    measurableSet_lt measurable_const (maxGap_measurable P n)
  rw [measureReal_def,← (measurePreserving_canonLaw_init P n).measure_preimage hh.nullMeasurableSet]
  refine (ENNReal.toReal_le_of_le_ofReal (by norm_num) ?_)
  refine (measure_mono ?_).trans hn
  intro ω hω
  have he := ciSup_le (abs_partialGap_le_sqrt P hn' ω)
  change (M:ℝ≥0∞) < ‖points P n ω‖ₑ
  have hl : (M:ℝ) < ‖points P n ω‖ :=
    lt_of_mul_lt_mul_left (lt_of_lt_of_le hω he) (sqrt_nonneg _)
  rw [← ofReal_norm,← ENNReal.ofReal_coe_nnreal,
    ENNReal.ofReal_lt_ofReal_iff (M.coe_nonneg.trans_lt hl)]
  exact hl

def meanGap (n : ℕ) := ∫ x, maxGap P n x ∂Measure.pi (fun _ : Fin n => P)

theorem mean_le {M : ℝ} (hn : 0 < n)
    (h : (Measure.pi fun _ : Fin n => P).real {x | √n*M < maxGap P n x} ≤ 1/4) :
    meanGap P n ≤ √n*(M+1) := by
  let Q := Measure.pi fun _ : Fin n => P
  let A := {x | √(n:ℝ)*M < maxGap P n x}
  have hm : MeasurableSet A := measurableSet_lt measurable_const (maxGap_measurable P n)
  have hl := measureReal_sub_integral_le_neg_le (fun _ : Fin n => P)
    (maxGap_measurable P n) (hasBoundedDifferences_maxGap P n) (sqrt_nonneg (n:ℝ))
  have h₁ : -2*(n:ℝ)/n = -2 := mul_div_cancel_right₀ _ (by positivity)
  simp only [sq_sqrt (Nat.cast_nonneg _),one_pow,Finset.sum_const,Finset.card_univ,
    Fintype.card_fin,nsmul_eq_mul,mul_one,h₁] at hl
  have hp : exp (-2) ≤ 1/2 := by
    rw [exp_neg,inv_le_iff_one_le_mul₀ (exp_pos _)]
    linarith [add_one_le_exp 2]
  by_contra! h'
  have hc : Q.real Aᶜ ≤ exp (-2) := by
    apply le_trans _ hl
    refine measureReal_mono ?_ (measure_ne_top _ _)
    intro x hx
    have he : maxGap P n x ≤ √n*M := le_of_not_gt hx
    change maxGap P n x-meanGap P n ≤ -√n
    linarith
  rw [probReal_compl_eq_one_sub hm] at hc
  change Q.real A ≤ 1/4 at h
  linarith

theorem exists_eventually_measure_canonLaw_le :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop, ∀ t : ℝ, 0 ≤ t →
      canonLaw P {ω | √n*(C+t) ≤ maxGap P n (fun i => ω i)} ≤ ENNReal.ofReal (exp (-2*t^2)) := by
  obtain ⟨M,hM,h⟩ := exists_quantile P
  refine ⟨M+1,by positivity,?_⟩
  filter_upwards [h,eventually_gt_atTop 0] with n hn hp
  intro t ht
  have he := mean_le P hp hn
  have hs := measureReal_sub_integral_ge_le (fun _ : Fin n => P)
    (maxGap_measurable P n) (hasBoundedDifferences_maxGap P n) (mul_nonneg (sqrt_nonneg (n:ℝ)) ht)
  simp only [mul_pow,sq_sqrt (Nat.cast_nonneg _),one_pow,Finset.sum_const,Finset.card_univ,
    Fintype.card_fin,nsmul_eq_mul,mul_one] at hs
  rw [show -2*((n:ℝ)*t^2)/n = -2*t^2 by field_simp] at hs
  let B := {x | √(n:ℝ)*(M+1+t) ≤ maxGap P n x}
  have hm : MeasurableSet B := measurableSet_le measurable_const (maxGap_measurable P n)
  let Q := Measure.pi fun _ : Fin n => P
  change canonLaw P ((fun ω (i : Fin n) => ω i) ⁻¹' B) ≤ _
  rw [(measurePreserving_canonLaw_init P n).measure_preimage hm.nullMeasurableSet]
  have hu : Q.real B ≤ exp (-2*t^2) := by
    refine (measureReal_mono ?_).trans hs
    intro x hx
    change √(n:ℝ)*(M+1+t) ≤ maxGap P n x at hx
    change √(n:ℝ)*t ≤ maxGap P n x-meanGap P n
    linarith
  exact (ENNReal.ofReal_toReal (measure_ne_top Q B)).symm.trans_le (ENNReal.ofReal_le_ofReal hu)


theorem exists_maximalBound_canonLaw :
    ∃ C : ℝ, 0 < C ∧ KieferCoupling.MaximalBound (canonLaw P) P id C := by
  obtain ⟨C,hC,h⟩ := exists_eventually_measure_canonLaw_le P
  refine ⟨C,hC,?_⟩
  filter_upwards [h] with n hn
  intro t ht
  refine (measure_mono ?_).trans (hn t ht)
  rintro ω ⟨k,hk,q,hq⟩
  let u : Fin (n+1) × ℚ := (⟨k,Nat.lt_succ_of_le hk⟩,q)
  have he : BddAbove (range fun v => |partialGap P v (fun i : Fin n => ω i)|) :=
    ⟨n,forall_mem_range.mpr fun v => partial_le P v _⟩
  refine le_trans ?_ (le_ciSup he u)
  rw [partial_eq]
  exact hq

theorem exists_ae_eventually_abs_empiricalCdf_le_frequency :
    ∃ C : ℝ, 0 < C ∧ ∀ᵐ ω ∂canonLaw P, ∀ᶠ n : ℕ in atTop, ∀ t : ℝ,
      |(KieferCoupling.empiricalCdf (KieferCoupling.observed ω n) t:ℝ)-(KieferCoupling.populationCdf P t:ℝ)| ≤
        C*KieferCoupling.frequency n := by
  obtain ⟨C,hC,h⟩ := exists_maximalBound_canonLaw P
  exact ⟨2*(C+2),by positivity,KieferCoupling.ae_eventually_empiricalCdf_error_le h hC.le⟩

end NonparametricBayes.CdfMax
end
