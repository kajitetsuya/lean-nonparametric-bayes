/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.GaussianProcess.ConditionedLayer
public import Mathlib.Analysis.MeanInequalitiesPow
public import Mathlib.Algebra.BigOperators.Intervals

/-! # Error propagation with downstream Hölder exponents
Finocchio and Schmidt-Hieber, arXiv:2105.07410v3, Lemma 13, pp. 27–28. The multiplier is enlarged to one when
necessary. The local errors may use unrelated radii and exponents.
The numerical recursion applies to arbitrary intermediate spaces.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Classical
namespace NonparametricBayes.DeepGaussianProcess

def downstream (β : ℕ → ℝ) (i n : ℕ) := ∏ j ∈ Finset.Ico (i+1) n, β j

theorem propagation_le {K ε : ℝ} {d e β : ℕ → ℝ} (hK : 1 ≤ K) (hε : 0 ≤ ε)
    (hd : ∀ i, 0 ≤ d i) (h₀ : d 0 = 0)
    (n : ℕ) (hb : ∀ i < n, β i ∈ Ioc (0:ℝ) 1)
    (he : ∀ i < n, 0 ≤ e i)
    (hw : ∀ i < n, d (i+1) ≤ e i + K*(d i)^(β i))
    {a : ℝ} (ha : a ∈ Ioc (0:ℝ) 1)
    (hp : ∀ i < n, (e i)^(downstream β i n*a) ≤ ε) :
    (d n)^a ≤ n*K^n*ε := by
  induction n generalizing a with
  | zero => simp [h₀,Real.zero_rpow ha.1.ne']
  | succ n ih =>
    have h := hb n n.lt_succ_self
    have h' : β n*a ∈ Ioc (0:ℝ) 1 :=
      ⟨mul_pos h.1 ha.1,(mul_le_mul_of_nonneg_right h.2 ha.1.le).trans (by simpa using ha.2)⟩
    have hrec := ih (fun i hi => hb i (by omega)) (fun i hi => he i (by omega))
      (fun i hi => hw i (by omega)) h' (by
        intro i hi
        have hh := hp i (by omega)
        unfold downstream at hh ⊢
        rwa [Finset.prod_Ico_succ_top hi,mul_assoc] at hh)
    have hn := he n n.lt_succ_self
    have hloc : (e n)^a ≤ ε := by
      simpa [downstream] using hp n n.lt_succ_self
    have hk := zero_lt_one.trans_le hK
    have hpow : K^a ≤ K := by simpa using rpow_le_rpow_of_exponent_le hK ha.2
    refine (rpow_le_rpow (hd _) (hw n n.lt_succ_self) ha.1.le).trans ?_
    refine (Real.rpow_add_le_add_rpow hn
      (mul_nonneg hk.le (rpow_nonneg (hd n) _)) ha.1.le ha.2).trans ?_
    rw [Real.mul_rpow hk.le (rpow_nonneg (hd n) _),← Real.rpow_mul (hd n)]
    refine (add_le_add hloc (mul_le_mul hpow hrec (rpow_nonneg (hd n) _) hk.le)).trans ?_
    have hh := mul_le_mul_of_nonneg_right (one_le_pow₀ hK (n := n+1)) hε
    rw [pow_succ] at hh ⊢
    push_cast
    linarith

theorem stack_error_le {K ε : ℝ} {d e β : ℕ → ℝ} (hε : 0 ≤ ε)
    (hd : ∀ i, 0 ≤ d i) (h₀ : d 0 = 0)
    (n : ℕ) (hb : ∀ i < n, β i ∈ Ioc (0:ℝ) 1)
    (he : ∀ i < n, 0 ≤ e i)
    (hw : ∀ i < n, d (i+1) ≤ e i + K*(d i)^(β i))
    (hp : ∀ i < n, (e i)^(downstream β i n) ≤ ε) :
    d n ≤ n*(max 1 K)^n*ε := by
  have h := propagation_le (le_max_left 1 K) hε hd h₀ n hb he
    (fun i hi => (hw i hi).trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right
      (le_max_right _ _) (rpow_nonneg (hd i) _))))
    (show (1:ℝ) ∈ Ioc (0:ℝ) 1 from ⟨zero_lt_one,le_rfl⟩) (by simpa using hp)
  simpa using h

end NonparametricBayes.DeepGaussianProcess
