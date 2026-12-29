/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.GaussianProcess.Avoidance

/-! # A second moment estimate for negatively correlated flags
Rosa, arXiv:2512.20503v1, Theorem 3. Bound the probability that a finite family has
no occurring event by the inverse expected event count.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Classical
namespace NonparametricBayes.UnseenBasis

variable {I Ω : Type*} [Fintype I] [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {A : I → Set Ω}

def flag (A : Set Ω) := A.indicator (fun _ => (1:ℝ))

theorem flag_integrable (P : Measure Ω) [IsProbabilityMeasure P]
    {S : Set Ω} (hs : MeasurableSet S) : Integrable (flag S) P :=
  (integrable_const _).indicator hs

theorem integral_flag_eq_measureReal (P : Measure Ω) [IsProbabilityMeasure P]
    {S : Set Ω} (hs : MeasurableSet S) : (∫ x, flag S x ∂P) = P.real S := by
  rw [flag,integral_indicator hs,setIntegral_const,smul_eq_mul,mul_one]

omit [MeasurableSpace Ω] in
theorem flag_mul_flag_eq_flag (S T : Set Ω) : (fun x => flag S x * flag T x) = flag (S ∩ T) := by
  funext x
  by_cases hx : x ∈ S <;> by_cases hy : x ∈ T <;> simp [flag,hx,hy]

theorem no_flag_le (ha : ∀ i, MeasurableSet (A i))
    (hc : ∀ i j, i ≠ j → P.real (A i ∩ A j) ≤ P.real (A i)*P.real (A j))
    (hp : 0 < ∑ i, P.real (A i)) :
    P.real (⋃ i, A i)ᶜ ≤ 1/(∑ i, P.real (A i)) := by
  let W (x : Ω) := ∑ i, flag (A i) x
  let m := ∑ i, P.real (A i)
  have hi : Integrable W P := integrable_finsetSum _ fun i _ => flag_integrable P (ha i)
  have hw : (∫ x, W x ∂P) = m := by
    unfold W m
    rw [integral_finsetSum _ fun i _ => flag_integrable P (ha i)]
    exact Finset.sum_congr rfl fun i _ => integral_flag_eq_measureReal P (ha i)
  have hg (i) : Integrable (fun x => flag (A i) x*W x) P := by
    simp only [W,Finset.mul_sum]
    refine integrable_finsetSum _ fun j _ => ?_
    rw [flag_mul_flag_eq_flag]
    exact flag_integrable P ((ha i).inter (ha j))
  have h₂ (i) : (∫ x, flag (A i) x*W x ∂P) ≤ P.real (A i) + P.real (A i)*m := by
    simp only [W,m,Finset.mul_sum]
    rw [integral_finsetSum _ (fun j _ => by
      rw [flag_mul_flag_eq_flag];exact flag_integrable P ((ha i).inter (ha j)))]
    refine le_trans (b := ∑ j, ((if i = j then P.real (A i) else 0) +
      P.real (A i)*P.real (A j))) (Finset.sum_le_sum fun j _ => ?_) ?_
    · rw [flag_mul_flag_eq_flag,integral_flag_eq_measureReal P ((ha i).inter (ha j))]
      by_cases h : i = j
      · subst j
        rw [inter_self,ite_eq_left rfl]
        exact le_add_of_nonneg_right (mul_self_nonneg _)
      rw [ite_eq_right h,zero_add];exact hc i j h
    simp [Finset.sum_add_distrib]
  have he (x) : W x ^ 2 = ∑ i, flag (A i) x*W x := by
    rw [sq,← Finset.sum_mul]
  have hi' : Integrable (fun x => W x ^ 2) P := by
    simp_rw [he]
    exact integrable_finsetSum _ fun i _ => hg i
  have hh : (∫ x, W x ^ 2 ∂P) ≤ m+m*m := by
    simp_rw [he]
    rw [integral_finsetSum _ fun i _ => hg i]
    refine (Finset.sum_le_sum (fun i _ => h₂ i)).trans_eq ?_
    rw [Finset.sum_add_distrib,← Finset.sum_mul]
  have ht := (MeasurableSet.iUnion ha).compl
  have hu (x) : m^2*flag (⋃ i, A i)ᶜ x ≤ W x ^ 2 - 2*m*W x + m^2 := by
    by_cases hx : x ∈ (⋃ i, A i)ᶜ
    · have hz : W x = 0 := Finset.sum_eq_zero fun i _ =>
        indicator_of_notMem (fun h => hx (mem_iUnion.mpr ⟨i,h⟩)) _
      rw [flag,indicator_of_mem hx,hz];simp
    rw [flag,indicator_of_notMem hx,mul_zero]
    nlinarith [sq_nonneg (W x-m)]
  have hl := integral_mono ((flag_integrable P ht).const_mul (m^2))
    ((hi'.sub (hi.const_mul (2*m))).add (integrable_const (m^2))) hu
  simp only [Pi.add_apply] at hl
  rw [integral_const_mul,integral_flag_eq_measureReal P ht,
      integral_add (hi'.sub (hi.const_mul _)) (integrable_const _)] at hl
  simp only [Pi.sub_apply] at hl
  rw [integral_sub hi' (hi.const_mul _),integral_const_mul,hw,integral_const,probReal_univ,one_smul] at hl
  apply (le_div_iff₀ hp).mpr
  apply le_of_mul_le_mul_left _ hp
  change m * (P.real (⋃ i, A i)ᶜ * m) ≤ m*1
  linarith

end NonparametricBayes.UnseenBasis
