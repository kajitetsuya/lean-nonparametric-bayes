/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Fractional.WitnessPrices

/-! # Paying only once for the entire frequency tail
Agapiou, Castillo, and Egels, arXiv:2606.20480v2, Theorems 1 and 3, PDF pp. 6–8. The head may use a
separate price for each coordinate. A power envelope on the
second moments is needed only beyond the cutoff.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Classical
namespace NonparametricBayes.TemperedPosterior

open HeavyTailedSeries
attribute [local instance] isProbabilityMeasure_scaleLaw isProbabilityMeasure_productPrior

theorem pays_add {M : ℕ → Measure ℝ} {ρ : ℝ} {g : ℕ → ℝ} {n J : ℕ}
    {h l : ℕ → ℝ} {H L : ℝ}
    (hh : ∀ i < J, 0 ≤ h i ∧ e (-h i) ≤ comparisonMass (M i) ρ (√(n:ℝ)) (g i))
    (hl : ∀ i ≥ J, 0 ≤ l i ∧ e (-l i) ≤ comparisonMass (M i) ρ (√(n:ℝ)) (g i))
    (hH : (∑ i ∈ Finset.range J, h i) ≤ H)
    (hL : ∀ j, (∑ i ∈ Finset.range j, if i < J then 0 else l i) ≤ L) :
    Pays M ρ n g (H+L) := by
  intro j
  let H₀ := fun i => if i < J then h i else 0
  let L₀ := fun i => if i < J then 0 else l i
  have he : (∑ i ∈ Finset.range j, H₀ i) ≤ H := by
    by_cases hj : j ≤ J
    · rw [Finset.sum_congr rfl (fun i hi => show H₀ i = h i from
        ite_eq_left ((Finset.mem_range.mp hi).trans_le hj))]
      exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hj)
        (fun i hi _ => (hh i (Finset.mem_range.mp hi)).1)).trans hH
    rw [← Finset.sum_subset (Finset.range_mono (le_of_not_ge hj)) (fun i _ hi =>
      show H₀ i = 0 from ite_eq_right (mt Finset.mem_range.mpr hi)),
      Finset.sum_congr rfl fun i hi => show H₀ i = h i from ite_eq_left (Finset.mem_range.mp hi)]
    exact hH
  have hs : -(H+L) ≤ ∑ i ∈ Finset.range j, -(H₀ i+L₀ i) := by
    rw [Finset.sum_neg_distrib,Finset.sum_add_distrib]
    exact neg_le_neg (add_le_add he (hL j))
  refine (e_mono hs).trans ?_
  unfold e
  rw [exp_sum,ENNReal.ofReal_prod_of_nonneg (fun _ _ => (exp_pos _).le)]
  refine Finset.prod_le_prod fun i _ => ?_
  by_cases hi : i < J
  · simp only [H₀,L₀,ite_eq_left hi,add_zero];exact (hh i hi).2
  simp only [H₀,L₀,ite_eq_right hi,zero_add];exact (hl i (le_of_not_gt hi)).2

theorem power_prefix_le {J : ℕ} (hj : 0 < J) {s : ℝ} (hs : 0 < s) (j : ℕ) :
    (∑ i ∈ Finset.range j, if i < J then 0 else freq i ^ (-(2*s)-1)) ≤
      (J:ℝ)^(-(2*s))/(2*s) := by
  let w := fun i => if i < J then 0 else freq i ^ (-(2*s)-1)
  have hn (i) : 0 ≤ w i := by unfold w freq;split <;> positivity
  have ht := tsum_le (by positivity : 0 < 2*s) J hj (fun i => ENNReal.ofReal (w i))
    (fun i h => by simp [w,h]) (fun i h => by unfold w;rw [ite_eq_right (not_lt.mpr h)];exact le_rfl)
  have he := (sum_le_tsum (f := fun i => ENNReal.ofReal (w i))
    (Finset.range j)).trans ht
  rwa [← ENNReal.ofReal_sum_of_nonneg (fun i _ => hn i),
    ENNReal.ofReal_le_ofReal_iff (by positivity)] at he

theorem pays_scaleLaw {J n : ℕ} (hj : 0 < J) {ρ s V : ℝ}
    (hr : 0 < ρ) (hu : ρ < 1) (hs : 0 < s) (hv : 0 ≤ V)
    {H : ℕ → Measure ℝ} [∀ i, IsProbabilityMeasure (H i)]
    {σ g : ℕ → ℝ} {v h : ℕ → ℝ} {B : ℝ}
    (hh : ∀ i < J, 0 ≤ h i ∧ e (-h i) ≤ comparisonMass (scaleLaw (H i) (σ i)) ρ
      (√(n:ℝ)) (g i))
    (hB : (∑ i ∈ Finset.range J, h i) ≤ B)
    (hm : ∀ i ≥ J, 0 ≤ v i ∧ moment (H i) 2 ≤ ENNReal.ofReal (v i) ∧
      (σ i)^2*v i+(g i)^2 ≤ V*freq i^(-(2*s)-1)) :
    Pays (fun i => scaleLaw (H i) (σ i)) ρ n g
      (B + price ρ*n*V*((J:ℝ)^(-(2*s))/(2*s))) := by
  have hp := price_pos hr hu
  refine pays_add (l := fun i => price ρ*n*V*freq i^(-(2*s)-1)) hh ?_ hB ?_
  · intro i hi
    have hx := zero_lt_one.trans_le (freq_ge i)
    obtain ⟨ha,hb,hc⟩ := hm i hi
    refine ⟨by positivity,le_trans (e_mono (neg_le_neg ?_)) (coordinate_mean_le hr hu hb ha)⟩
    rw [sq_sqrt (by positivity),mul_assoc (price ρ*n)]
    exact mul_le_mul_of_nonneg_left hc (by positivity)
  intro j
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (power_prefix_le hj hs j) (by positivity))
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ => by split <;> simp

end NonparametricBayes.TemperedPosterior
