/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.PolyaTree.RegularizedMaximal
public import Mathlib.MeasureTheory.Integral.Layercake
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-! # Expected maximal squared ratio error
Auxiliary result for GV (2017), Theorem 7.16, pp. 175–176.
No minimum expected number of visits to a cell is required.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal
namespace NonparametricBayes
variable {X : Type*} {f g : X → ℝ} {a : ℝ}

def ratioEnvelope (f g : X → ℝ) (a : ℝ) (x : ℕ → X) :=
  ⨆ n, (regularizedAverage f g a n x)^2

theorem ratioEnvelope_bound (hf : ∀ x, |f x| ≤ g x) (ha : 0 < a) (x : ℕ → X) :
    ratioEnvelope f g a x ≤ 1 ∧
      ∀ n, (regularizedAverage f g a n x)^2 ≤ ratioEnvelope f g a x := by
  have h (n : ℕ) : (regularizedAverage f g a n x)^2 ≤ 1 := by
    simpa only [sq_abs,one_pow] using pow_le_pow_left₀ (abs_nonneg _)
      (abs_regularizedAverage_le_one hf ha n x) 2
  exact ⟨ciSup_le h,fun n => le_ciSup (show BddAbove (range (fun m =>
    (regularizedAverage f g a m x)^2)) from ⟨1,by rintro _ ⟨m,rfl⟩;exact h m⟩) n⟩

theorem ratioEnvelope_nonneg (hf : ∀ x, |f x| ≤ g x) (ha : 0 < a) (x : ℕ → X) :
    0 ≤ ratioEnvelope f g a x := (sq_nonneg _).trans ((ratioEnvelope_bound hf ha x).2 0)

variable [MeasurableSpace X] {P : Measure X} [IsProbabilityMeasure P]

theorem ratioEnvelope_measurable (hf : Measurable f) (hg : Measurable g) (a : ℝ) :
    Measurable (ratioEnvelope f g a) := by
  refine Measurable.iSup (f := fun n x => (regularizedAverage f g a n x)^2) fun n => ?_
  unfold regularizedAverage
  fun_prop

theorem ratioEnvelope_tail_le (hf : ∀ x, |f x| ≤ g x) (hg : ∀ x, g x ≤ 1)
    (hm : Measurable f) (he : (∫ x, f x ∂P) = 0) (ha : 0 < a)
    {t : ℝ} (ht : 0 < t) :
    Measure.infinitePi (fun _ : ℕ => P) {x | t < ratioEnvelope f g a x} ≤
      ENNReal.ofReal (Real.exp (-a*t)) + ENNReal.ofReal (Real.exp (-a*t)) := by
  by_cases hu : 1 < t
  · rw [show {x | t < ratioEnvelope f g a x} = ∅ from eq_empty_iff_forall_notMem.mpr
      fun x => not_lt.mpr ((ratioEnvelope_bound hf ha x).1.trans hu.le),measure_empty]
    exact bot_le
  have hb : Real.sqrt t ∈ Ioc (0:ℝ) 1 :=
    ⟨Real.sqrt_pos.mpr ht,(Real.sqrt_le_sqrt (le_of_not_gt hu)).trans_eq Real.sqrt_one⟩
  have h1 := regularized_maximal_le hf hg hm he ha hb
  have h2 := regularized_maximal_le (f := fun x => -f x) (P := P)
    (fun x => (abs_neg _).trans_le (hf x)) hg hm.neg (by rw [integral_neg,he,neg_zero]) ha hb
  rw [Real.sq_sqrt ht.le,← neg_mul] at h1 h2
  refine le_trans (measure_mono ?_) ((measure_union_le _ _).trans (add_le_add h1 h2))
  intro x hx
  have hv : BddAbove (range (fun n => (regularizedAverage f g a n x)^2)) := by
    refine ⟨ratioEnvelope f g a x,?_⟩
    rintro _ ⟨n,rfl⟩
    exact (ratioEnvelope_bound hf ha x).2 n
  obtain ⟨n,hn⟩ := (lt_ciSup_iff hv).mp hx
  have hj := Real.sqrt_le_sqrt hn.le
  rw [Real.sqrt_sq_eq_abs] at hj
  rcases le_abs.mp hj with h|h
  · exact Or.inl ⟨n,h⟩
  refine Or.inr ⟨n,?_⟩
  simpa only [regularizedAverage,Finset.sum_neg_distrib,neg_div] using h

theorem ratioEnvelope_mean_le (hf : ∀ x, |f x| ≤ g x) (hg : ∀ x, g x ≤ 1)
    (hm : Measurable f) (hn : Measurable g) (he : (∫ x, f x ∂P) = 0) (ha : 0 < a) :
    (∫⁻ x, ENNReal.ofReal (ratioEnvelope f g a x) ∂Measure.infinitePi (fun _ : ℕ => P)) ≤
      ENNReal.ofReal (2/a) := by
  have hu : -a < 0 := neg_neg_of_pos ha
  let k := fun t : ℝ => ENNReal.ofReal (Real.exp (-a*t))
  have hi : (∫⁻ t in Ioi 0, k t) = ENNReal.ofReal (1/a) := by
    unfold k
    rw [← ofReal_integral_eq_lintegral_ofReal (integrableOn_exp_mul_Ioi hu 0)
      (ae_of_all _ fun _ => (Real.exp_pos _).le),integral_exp_mul_Ioi hu]
    simp
  rw [lintegral_eq_lintegral_meas_lt _ (ae_of_all _ (ratioEnvelope_nonneg hf ha))
    (ratioEnvelope_measurable hm hn a).aemeasurable]
  refine le_trans (setLIntegral_mono' (g := fun t => k t + k t) measurableSet_Ioi
    (fun _ ht => ratioEnvelope_tail_le hf hg hm he ha ht)) ?_
  rw [lintegral_add_left (show Measurable k by unfold k;fun_prop),hi,
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  exact ENNReal.ofReal_le_ofReal (by ring_nf;exact le_rfl)

end NonparametricBayes
