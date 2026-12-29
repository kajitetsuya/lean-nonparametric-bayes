/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayesExamples.TwoAtoms
public import NonparametricBayesExamples.InteriorGeometry
public import NonparametricBayes.Divergence.LogWitness
public import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

/-! # A two-point counterexample stated with measures
GV (2017), equation (8.8), p. 199. The likelihood ratio is bounded
everywhere by a positive constant. Failure occurs already in the KL
component of the order-two region.
-/
@[expose] public section
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal
namespace NonparametricBayes.Examples
open Hellinger

theorem coin_dominated {p q : ℝ} (hq : q ∈ Ioo 0 1) : coin p ≪ coin q := by
  have hu : q ∈ Icc (0:ℝ) 1 := ⟨hq.1.le,hq.2.le⟩
  have hp (x : Bool) : coin q {x} ≠ 0 := by
    cases x
    · rw [coin_false hu]
      exact (ENNReal.ofReal_pos.mpr (sub_pos.mpr hq.2)).ne'
    · rw [coin_true hu]
      exact (ENNReal.ofReal_pos.mpr hq.1).ne'
  intro s hs
  have he : s = ∅ := eq_empty_of_forall_notMem
    fun x hx => hp x (measure_mono_null (singleton_subset_iff.mpr hx) hs)
  rw [he,measure_empty]

theorem coin_rn_values {p q : ℝ} (hp : p ∈ Icc 0 1) (hq : q ∈ Ioo 0 1) :
    ((coin p).rnDeriv (coin q) true).toReal = p/q ∧
    ((coin p).rnDeriv (coin q) false).toReal = (1-p)/(1-q) := by
  have hu : q ∈ Icc (0:ℝ) 1 := ⟨hq.1.le,hq.2.le⟩
  have h₁ : coin q {true} ≠ 0 := by rw [coin_true hu]; exact (ENNReal.ofReal_pos.mpr hq.1).ne'
  have h₂ : coin q {false} ≠ 0 := by
    rw [coin_false hu]
    exact (ENNReal.ofReal_pos.mpr (sub_pos.mpr hq.2)).ne'
  rw [rnDeriv_at_atom_eq (coin_dominated hq) h₁ (measure_ne_top _ _),
    rnDeriv_at_atom_eq (coin_dominated hq) h₂ (measure_ne_top _ _),
    ENNReal.toReal_div, ENNReal.toReal_div, coin_true hp, coin_true hu, coin_false hp, coin_false hu,
    ENNReal.toReal_ofReal hp.1, ENNReal.toReal_ofReal hq.1.le,
    ENNReal.toReal_ofReal (sub_nonneg.mpr hp.2), ENNReal.toReal_ofReal (sub_pos.mpr hq.2).le]
  exact ⟨rfl,rfl⟩

theorem two_atom_prior_ball_obstruction :
    ∃ p q ε C : ℝ, p ∈ Ioo 0 1 ∧ q ∈ Ioo 0 1 ∧ 0 < ε ∧ 0 < C ∧
      coin p ≪ coin q ∧ coin q ≪ coin p ∧
      (∀ x, ((coin p).rnDeriv (coin q) x).toReal ≤ C) ∧
      Real.sqrt (hellingerSq (coin p) (coin q)).toReal * C < 2*ε ∧
      ¬ InPriorBall (coin p) (coin q) 2 ε := by
  obtain ⟨p,u,q,v,ε,hp,hu,hq,hv,hpu,hqv,he,hd,hk⟩ := two_atom_obstruction
  have h₁ : p ∈ Ioo (0:ℝ) 1 := ⟨hp,by linarith⟩
  have h₂ : q ∈ Ioo (0:ℝ) 1 := ⟨hq,by linarith⟩
  have hp' : p ∈ Icc (0:ℝ) 1 := ⟨hp.le,h₁.2.le⟩
  have hq' : q ∈ Icc (0:ℝ) 1 := ⟨hq.le,h₂.2.le⟩
  have ha : u = 1-p := by linarith
  have hb : v = 1-q := by linarith
  subst u
  subst v
  obtain ⟨ht,hf⟩ := coin_rn_values hp' h₂
  refine ⟨p,q,ε,max (p/q) ((1-p)/(1-q)),h₁,h₂,he,
    (div_pos hp hq).trans_le (le_max_left _ _),coin_dominated h₂,coin_dominated h₁,?_,?_,?_⟩
  · intro x
    cases x
    · exact hf.trans_le (le_max_right _ _)
    · exact ht.trans_le (le_max_left _ _)
  · rwa [coin_sq hp' hq']
  intro h
  have hfin := h.finiteKL_finite
  have hh := (inPriorBall_two_iff_inKLRegion_ofReal_sq he).mp h
  have he' := (ENNReal.toReal_lt_toReal hfin.ne ENNReal.ofReal_ne_top).mpr hh.1
  rw [ENNReal.toReal_ofReal (sq_nonneg _), kl_toReal_eq_integral_llr _ _ hfin,
    integral_fintype (finiteKL_integrable_llr hfin), Fintype.sum_bool,
    smul_eq_mul,smul_eq_mul,Measure.real,Measure.real,coin_true hp',coin_false hp',
    ENNReal.toReal_ofReal hp.le,ENNReal.toReal_ofReal (sub_nonneg.mpr hp'.2)] at he'
  simp only [llr_def,ht,hf] at he'
  exact hk.not_ge he'.le

end NonparametricBayes.Examples
