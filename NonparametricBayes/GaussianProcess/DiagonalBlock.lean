/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.GaussianProcess.DiagonalVariance

/-! # Lower tails after averaging over the true responses
Rosa, arXiv:2512.20503v1, Theorem 1. Work with the conditional law of a posterior draw
averaged over responses given the design. Only its coordinate
marginals on regular count events are needed.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Classical
namespace NonparametricBayes.RidgeRegression

open UnseenBasis EmpiricalGram
attribute [local instance] isProbabilityMeasure_design isProbabilityMeasure_sample

abbrev Values := ℕ → ℝ

def blockLoss (m : ℕ) (w : ℕ → ℝ) (u : Values) :=
  ∑ i : Fin m, w (block m i)*u (block m i)^2

def priceFloor (m : ℕ) (V : ℝ) := m*(3/64)*(unitCost V*signalPrice m)

variable {m : ℕ} {V : ℝ} {w r : ℕ → ℝ}
    {Q : Kernel (Draw (m^4)) Values} [IsMarkovKernel Q]

def Averaged (m : ℕ) (V : ℝ) (r : ℕ → ℝ) (Q : Kernel (Draw (m^4)) Values) :=
  ∀ i : Fin m, ∀ᵐ x ∂sample design (m^4), regular m (block m i) x →
    ∃ v : ℝ≥0, (v:ℝ) = dispersion V (hits (cell (block m i)) x)
        (scale (block m i)) (r (block m i)) ∧
      (Q x).map (fun u => u (block m i)) = gaussianReal 0 v

theorem le_coordinate (hm : 400 ≤ m) (hv : 0 < V) (hq : Averaged m V r Q)
    (i : Fin m) (hw : 0 < w (block m i)) (hr : 0 ≤ r (block m i))
    (hp : log m / scale (block m i) ≤ w (block m i)*r (block m i)) :
    3/32 ≤ ((sample design (m^4)) ⊗ₘ Q).real
      {z | unitCost V*signalPrice m ≤ w (block m i) * z.2 (block m i)^2} := by
  let j := block m i
  let G := {x | regular m j x}
  let P := sample design (m^4)
  let δ := unitCost V*signalPrice m
  have hm' : 1 < m := by omega
  have hl : 0 < signalPrice m := div_pos (log_pos (by exact_mod_cast hm')) (by positivity)
  have ht := measurableSet_le (measurable_const (a := δ))
    (show Measurable (fun z : Draw (m^4) × Values => w j*z.2 j^2) by fun_prop)
  have hG : MeasurableSet G := measurableSet_setOf_regular _ _
  apply (ENNReal.ofReal_le_iff_le_toReal (measure_ne_top _ _)).mp
  rw [Measure.compProd_apply ht]
  refine le_trans (b := ∫⁻ _x in G, ENNReal.ofReal (3/16) ∂P) ?_
    (le_trans ?_ (setLIntegral_le_lintegral G _))
  · rw [setLIntegral_const]
    have hh : ENNReal.ofReal (1/2) ≤ P G :=
      (ENNReal.ofReal_le_iff_le_toReal (measure_ne_top _ _)).mpr
        (one_div_two_le_measureReal_sample hm i)
    refine le_trans ?_ (mul_le_mul' le_rfl hh)
    rw [← ENNReal.ofReal_mul (by norm_num)]
    norm_num
  apply lintegral_mono_ae
  filter_upwards [ae_restrict_of_ae (hq i),ae_restrict_mem hG] with x hx hg
  obtain ⟨v,he,hv'⟩ := hx hg
  have hh : 4*unitCost V*signalPrice m ≤ w j*v := by
    rw [he];exact unitCost_mul_signalPrice_le_dispersion hv hm' i hw hr hp hg.1 hg.2
  have hp' : 0 < (v:ℝ) := pos_of_mul_pos_right
    (lt_of_lt_of_le (by have := unitCost_pos hv;positivity) hh) hw.le
  have hq' := le_gaussian_quarter (show 0 < v by exact_mod_cast hp')
  rw [← hv',measureReal_def,Measure.map_apply (measurable_pi_apply _)
    (measurableSet_le measurable_const (by fun_prop))] at hq'
  refine ((ENNReal.ofReal_le_iff_le_toReal (measure_ne_top _ _)).mpr hq').trans ?_
  apply measure_mono
  intro u hu
  change (v:ℝ)/4 ≤ u j^2 at hu
  change unitCost V*signalPrice m ≤ w j*u j^2
  linarith [mul_le_mul_of_nonneg_left hu hw.le]

theorem le_block_failure (hm : 400 ≤ m) (hv : 0 < V) (hq : Averaged m V r Q)
    (hw : ∀ j, 0 < w j) (hr : ∀ j, 0 ≤ r j)
    (hp : ∀ i : Fin m, log m / scale (block m i) ≤ w (block m i)*r (block m i)) :
    3/64 ≤ ((sample design (m^4)) ⊗ₘ Q).real {z | priceFloor m V < blockLoss m w z.2} := by
  let P := (sample design (m^4)) ⊗ₘ Q
  let Y := fun (i : Fin m) (z : Draw (m^4) × Values) => w (block m i)*z.2 (block m i)^2
  have hl : 0 < signalPrice m :=
    div_pos (log_pos (by exact_mod_cast show 1 < m by omega)) (by exact pow_pos (by exact_mod_cast show 0 < m by omega) 4)
  have hj (i : Fin m) : 3/32 ≤ P.real {z | unitCost V*signalPrice m ≤ Y i z} :=
    le_coordinate hm hv hq i (hw _) (hr _) (hp i)
  rw [show (3/64:ℝ) = 3/32/2 by norm_num]
  refine block_mass_le (Y := Y) (by rw [Fintype.card_fin];omega) (by norm_num : (0:ℝ) ≤ 3/32)
    (by intro i;unfold Y;fun_prop) hj (measurableSet_lt measurable_const
      (by unfold blockLoss;fun_prop)) (fun i z => mul_nonneg (hw _).le (sq_nonneg _))
      (mul_pos (unitCost_pos hv) hl) ?_
  intro z hz
  rw [Fintype.card_fin,show (3/32/2:ℝ) = 3/64 by norm_num]
  exact le_of_not_gt hz

end NonparametricBayes.RidgeRegression
