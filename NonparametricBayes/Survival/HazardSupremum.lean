/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Survival.HazardLevels

/-! # The supremum distance of a step hazard rate to the true one
The supremum distance on the unit interval is at most the approximation error of the true hazard rate on the cells, the difference of the integrals, and the weighted sum of the largest Haar coefficients of the levels. The means of these coefficients under a restricted posterior law give a bound that is not asymptotic. This is the first part of the proof of Theorem 4 (a) of Castillo and van der Pas, arXiv:2005.02889v3, pp. 31–32 of the PDF.
-/
@[expose] public section
noncomputable section
open MeasureTheory Set
open scoped ENNReal
namespace NonparametricBayes.HazardSupremum
open DyadicMean HaarDensity HaarBias HazardExpansion HazardCoefficient HazardPath PosteriorMass HazardBounds HazardLevels TentTail

/-- The weighted sum of the largest absolute values of the levels below K. -/
def weighted (z : List Bool → ℝ) (K : ℕ) : ℝ := ∑ k ∈ Finset.range K, (√2)^k*levelMax z k

theorem weighted_nonneg (z : List Bool → ℝ) (K : ℕ) : 0 ≤ weighted z K := Finset.sum_nonneg fun k _ => mul_nonneg (by positivity) (levelMax_nonneg z k)

variable {g l l₀ m : ℝ → ℝ} {K : ℕ}

/-- Every point of the unit interval is in a cell of every level. -/
theorem exists_length_eq_and_mem_wordCell {x : ℝ} (hx : x ∈ Ioc (0 : ℝ) 1) (k : ℕ) : ∃ w :
    List Bool, w.length = k ∧ x ∈ wordCell w := by
  by_contra hn
  push Not at hn
  have h := sum_wordCell k x
  rw [indicator_of_mem (s := Ioc (0 : ℝ) 1) hx,
      Finset.sum_eq_zero fun w hw => indicator_of_notMem
        (hn w (mem_binaryLevel_iff_length_eq.mp hw)) _] at h
  exact zero_ne_one h

/-- The difference of the means over two consecutive levels is a Haar term. -/
theorem exists_length_eq_and_cellMean_eq_cellMean (hg : IntegrableOn g (Ioc 0 1)) {x : ℝ}
    (hx : x ∈ Ioc (0 : ℝ) 1) (k : ℕ) :
    ∃ w : List Bool, w.length = k ∧ cellMean (k+1) g x = cellMean k g x+(∫ y in Ioc (0 : ℝ) 1, g y*haar w y)*haar w x := by
  obtain ⟨w,rfl,hw⟩ := exists_length_eq_and_mem_wordCell hx k
  refine ⟨w,rfl,?_⟩
  have h₀ : cellMean w.length g x = 2^w.length*(cellMass g (false::w)+cellMass g (true::w)) := by
    rw [cellMass_add_cellMass_eq_cellMass hg,cellMean,← wordCell_eq hw,cellMass]
  have h₁ (b : Bool) (hb : x ∈ wordCell (b::w)) : cellMean (w.length+1) g x = 2^(w.length+1)*cellMass g (b::w) := by
    have e : cell (w.length+1) x = wordCell (b::w) := (wordCell_eq hb).symm
    rw [cellMean,e,cellMass]
  have h₂ : (√2 : ℝ)^w.length*(√2)^w.length = 2^w.length := by rw [← mul_pow,Real.mul_self_sqrt zero_le_two]
  have hs := wordCell_split_eq w x
  rw [indicator_of_mem (s := wordCell w) hw,Pi.one_apply] at hs
  rw [← haarMass_eq hg,haarMass,h₀,haar]
  by_cases b₀ : x ∈ wordCell (false::w)
  · rw [indicator_of_mem (s := wordCell (false::w)) b₀,Pi.one_apply] at hs ⊢
    have b₁ : (wordCell (true::w)).indicator (1 : ℝ → ℝ) x = 0 := by linarith
    rw [h₁ _ b₀,b₁,pow_succ]
    linear_combination -(cellMass g (false::w)-cellMass g (true::w))*h₂
  · rw [indicator_of_notMem (s := wordCell (false::w)) b₀] at hs ⊢
    have b₁ : x ∈ wordCell (true::w) := by
      by_contra hn
      rw [indicator_of_notMem (s := wordCell (true::w)) hn] at hs
      norm_num at hs
    rw [zero_add] at hs
    rw [h₁ _ b₁,hs,pow_succ]
    linear_combination (cellMass g (false::w)-cellMass g (true::w))*h₂

/-- The mean over a cell is at most the absolute integral and the weighted sum of the Haar coefficients. -/
theorem cellMean_le (hg : IntegrableOn g (Ioc 0 1)) {x : ℝ} (hx : x ∈ Ioc (0 : ℝ) 1) (K : ℕ) :
    |cellMean K g x| ≤ |∫ y in Ioc (0 : ℝ) 1, g y|+weighted (fun w => ∫ y in Ioc (0 : ℝ) 1, g y*haar w y) K := by
  induction K with
  | zero =>
    have hw : x ∈ wordCell [] := by rwa [wordCell_nil]
    have e : cell 0 x = Ioc 0 1 := (wordCell_eq hw).symm.trans wordCell_nil
    rw [cellMean,e,weighted,Finset.range_zero,Finset.sum_empty,pow_zero,one_mul,add_zero]
  | succ k ih =>
    obtain ⟨w,hw,h⟩ := exists_length_eq_and_cellMean_eq_cellMean hg hx k
    rw [h,weighted,Finset.sum_range_succ,← add_assoc]
    refine (abs_add_le _ _).trans (add_le_add ih ?_)
    rw [abs_mul,mul_comm]
    have h₁ := abs_haar_le_sqrt w x
    rw [hw] at h₁
    exact mul_le_mul h₁ (le_levelMax (fun w => ∫ y in Ioc (0 : ℝ) 1, g y*haar w y) hw) (abs_nonneg _) (by positivity)

/-- The scores of the projected directions. -/
def scoreLevels {n : ℕ} (K : ℕ) (l₀ m : ℝ → ℝ) (d : Fin n → ℝ × Bool) (w : List Bool) : ℝ := if w.length < K then scoreAt unit l₀ d (direction K m (haar w)) else 0

theorem levelMax_le {z : List Bool → ℝ} {k : ℕ} {a : ℝ} (h : ∀ w : List Bool, w.length = k → |z w| ≤ a) : levelMax z k ≤ a := by
  obtain ⟨w,hw⟩ := exists_levelMax_le_abs z k
  exact hw.trans (h w (mem_binaryLevel_iff_length_eq.mp w.2))

/-- The bound for the supremum distance. -/
theorem supremum_le {n : ℕ} (hn : 0 < n) (d : Fin n → ℝ × Bool) (hs : IsStep K l) (hl : Integrable l unit) (hl₀ : Integrable l₀ unit) {b ε : ℝ} {x : ℝ} (hx : x ∈ Ioc (0 : ℝ) 1) (hb : ∀ y ∈ cell K x, |l₀ y-l₀ x| ≤ b) (hε : ∫ x, |l x-l₀ x| ∂unit ≤ ε) :
    |l x-l₀ x| ≤ b+ε+(weighted (projected K l₀ m d l) K+weighted (scoreLevels K l₀ m d) K)/√(n : ℝ) := by
  have hr : 0 < √(n : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)
  have hc := cell_unit_le (J := K) hx
  have hg : IntegrableOn (fun y => l y-l₀ y) (Ioc 0 1) := hl.sub hl₀
  have e₁ : cellMean K (fun y => l y-l₀ y) x = l x-cellMean K l₀ x := by
    have i₁ : IntegrableOn l (cell K x) := IntegrableOn.mono_set hl hc
    have i₂ : IntegrableOn l₀ (cell K x) := IntegrableOn.mono_set hl₀ hc
    conv_rhs => rw [← hs.cellMean_eq x]
    rw [cellMean,integral_sub i₁ i₂,mul_sub]
    rfl
  have h₁ : |cellMean K l₀ x-l₀ x| ≤ b := cellMean_sub_le (IntegrableOn.mono_set hl₀ hc) hb
  have h₂ := cellMean_le hg hx K
  have h₃ : |∫ y in Ioc (0 : ℝ) 1, (l y-l₀ y)| ≤ ε := (abs_integral_le_integral_abs).trans hε
  have h₄ : weighted (fun w => ∫ y in Ioc (0 : ℝ) 1, (l y-l₀ y)*haar w y) K ≤ (weighted (projected K l₀ m d l) K+weighted (scoreLevels K l₀ m d) K)/√(n : ℝ) := by
    rw [weighted,weighted,weighted,← Finset.sum_add_distrib,Finset.sum_div]
    refine Finset.sum_le_sum fun k hk => ?_
    rw [← mul_add,mul_div_assoc]
    refine mul_le_mul_of_nonneg_left (levelMax_le fun w hw => ?_) (by positivity)
    have hk' : w.length < K := hw ▸ Finset.mem_range.mp hk
    have e : √(n : ℝ)*(∫ y in Ioc (0 : ℝ) 1, (l y-l₀ y)*haar w y) = projected K l₀ m d l w+scoreLevels K l₀ m d w := by
      rw [projected,scoreLevels,ite_eq_left hk',ite_eq_left hk',coefficient,sub_add_cancel]
      rfl
    rw [le_div_iff₀ hr]
    calc abs (∫ y in Ioc (0 : ℝ) 1, (l y-l₀ y)*haar w y)*√(n : ℝ) = abs (√(n : ℝ)*(∫ y in Ioc (0 : ℝ) 1, (l y-l₀ y)*haar w y)) := by rw [abs_mul,abs_of_pos hr,mul_comm]
      _ ≤ |projected K l₀ m d l w|+|scoreLevels K l₀ m d w| := by
        rw [e]
        exact abs_add_le _ _
      _ ≤ _ := add_le_add (le_levelMax _ hw) (le_levelMax _ hw)
  have h₅ : l x-l₀ x = cellMean K (fun y => l y-l₀ y) x+(cellMean K l₀ x-l₀ x) := by
    rw [e₁]
    ring
  rw [h₅]
  refine (abs_add_le _ _).trans ?_
  linarith

/-- The mean of a weighted sum from the means of the levels. -/
theorem lintegral_ofReal_weighted_le {Θ : Type*} [MeasurableSpace Θ] {μ : Measure Θ}
    {X : Θ → List Bool → ℝ} (hX : ∀ w, Measurable fun θ => X θ w) {Q β : ℝ} (hQ : 0 ≤ Q)
      (hβ : 0 ≤ β)
    (h : ∀ k < K, ∫⁻ θ, ENNReal.ofReal (levelMax (X θ) k) ∂μ ≤ ENNReal.ofReal (Q*√(k+1 : ℝ)+β*(√2)^k)) :
    ∫⁻ θ, ENNReal.ofReal (weighted (X θ) K) ∂μ ≤ ENNReal.ofReal (3*Q*√((K : ℝ)*2^K)+β*2^K) := by
  have mX (k : ℕ) : Measurable fun θ => levelMax (X θ) k := measurable_levelMax (X := fun w θ => X θ w) hX k
  have e (θ : Θ) : ENNReal.ofReal (weighted (X θ) K) = ∑ k ∈ Finset.range K, ENNReal.ofReal ((√2)^k)*ENNReal.ofReal (levelMax (X θ) k) := by
    rw [weighted,ENNReal.ofReal_sum_of_nonneg fun k _ => mul_nonneg (by positivity) (levelMax_nonneg _ k)]
    exact Finset.sum_congr rfl fun k _ => ENNReal.ofReal_mul (by positivity)
  simp only [e]
  rw [lintegral_finsetSum _ fun k _ => (mX k).ennreal_ofReal.const_mul _]
  have h₁ : ∀ k ∈ Finset.range K, ∫⁻ θ, ENNReal.ofReal ((√2)^k)*ENNReal.ofReal (levelMax (X θ) k) ∂μ ≤ ENNReal.ofReal (Q*√(K : ℝ)*(√2)^k+β*2^k) := fun k hk => by
    rw [lintegral_const_mul _ (mX k).ennreal_ofReal]
    refine (mul_le_mul' le_rfl (h k (Finset.mem_range.mp hk))).trans ?_
    rw [← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have h₂ : (√2 : ℝ)^k*(√2)^k = 2^k := by rw [← mul_pow,Real.mul_self_sqrt zero_le_two]
    have h₃ : √(k+1 : ℝ) ≤ √(K : ℝ) := Real.sqrt_le_sqrt (by exact_mod_cast Finset.mem_range.mp hk)
    have h₄ := mul_le_mul_of_nonneg_left h₃ (mul_nonneg hQ (by positivity : (0 : ℝ) ≤ (√2)^k))
    calc (√2)^k*(Q*√(k+1 : ℝ)+β*(√2)^k) = Q*(√2)^k*√(k+1 : ℝ)+β*((√2)^k*(√2)^k) := by ring
      _ ≤ Q*(√2)^k*√(K : ℝ)+β*((√2)^k*(√2)^k) := by linarith
      _ = _ := by rw [h₂]; ring
  refine (Finset.sum_le_sum h₁).trans ?_
  rw [← ENNReal.ofReal_sum_of_nonneg fun k _ => by positivity]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum]
  have s₀ : (7/5 : ℝ) ≤ √2 := Real.le_sqrt_of_sq_le (by norm_num)
  have s₁ : ∑ k ∈ Finset.range K, (√2 : ℝ)^k ≤ 3*(√2)^K := by
    rw [geom_sum_eq (by linarith),div_le_iff₀ (by linarith)]
    have : (1 : ℝ) ≤ (√2)^K := one_le_pow₀ (by linarith)
    nlinarith
  have s₂ : ∑ k ∈ Finset.range K, (2 : ℝ)^k ≤ 2^K := by
    rw [geom_sum_eq (by norm_num)]
    norm_num
  have s₃ : √((K : ℝ)*2^K) = √(K : ℝ)*(√2)^K := by
    rw [Real.sqrt_mul (Nat.cast_nonneg K)]
    congr 1
    rw [Real.sqrt_eq_iff_mul_self_eq (by positivity) (by positivity),← mul_pow,Real.mul_self_sqrt zero_le_two]
  rw [s₃]
  have s₄ := mul_le_mul_of_nonneg_left s₁ (mul_nonneg hQ (Real.sqrt_nonneg (K : ℝ)))
  have s₅ := mul_le_mul_of_nonneg_left s₂ hβ
  linarith

/-- The mean of the weighted sum of the centered coefficients under the restricted posterior law. -/
theorem lintegral_localLaw_le {Θ : Type*} [MeasurableSpace Θ] {n : ℕ} {Pi : Measure Θ} {A : Set Θ}
    {d : Fin n → ℝ × Bool} {lam : Θ → ℝ → ℝ} {c C M ε ζ δ S R : ℝ}
      (h : Near K Pi A d lam l₀ m c C M ε ζ δ S R) :
    ∫⁻ θ, ENNReal.ofReal (weighted (projected K l₀ m d (lam θ)) K) ∂localLaw Pi A unit d lam ≤ ENNReal.ofReal (3*(boundConstant c M ζ δ S R+2)*√((K : ℝ)*2^K)+biasRate n K c C ε*2^K) := by
  have hr := h.rate_bound_nonneg
  have hc := h.constant_nonneg
  have a (t : ℝ) (ht : 0 ≤ t) : |-t| = t := by rw [abs_neg,abs_of_nonneg ht]
  refine lintegral_ofReal_weighted_le h.measurable_projected (by linarith) hr fun k hk => ?_
  exact lintegral_ofReal_levelMax_le (μ := localLaw Pi A unit d lam) localLaw_le
      (X := fun w θ => projected K l₀ m d (lam θ) w) h.measurable_projected (k := k) hc
        (b := biasRate n K c C ε*(√2)^k) (by positivity)
    (fun l hl => by
      subst hl
      exact h.projected_laplace_le hk (abs_of_nonneg (Real.sqrt_nonneg _)))
    (fun l hl => by
      subst hl
      have := h.projected_laplace_le hk (a _ (Real.sqrt_nonneg (l.length+1 : ℝ)))
      simpa only [neg_mul] using this)

end NonparametricBayes.HazardSupremum
end
