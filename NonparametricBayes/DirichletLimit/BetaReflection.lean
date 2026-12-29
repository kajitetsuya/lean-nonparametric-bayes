/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Dirichlet.DirichletBeta

/-! # Reflection of a beta share and a symmetric double shift
Ray and van der Vaart, EJS 15 (2021), Theorems 2–3, pp. 2228–2229. A coupling through beta and gamma variables.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Classical
namespace NonparametricBayes.KieferCoupling

theorem map_one_sub_eq_betaMeasure {a b : ℝ≥0} (ha : 0 < a) (hb : 0 < b) :
    (betaMeasure a b).map (fun x => 1-x) = betaMeasure b a := by
  let s : Fin 2 → ℝ≥0 := ![a,b]
  have h₁ := map_dirichletLaw_eq_betaMeasure s 0 ha hb (by simp [s,Fin.sum_univ_two])
  have h₂ := map_dirichletLaw_eq_betaMeasure s 1 hb ha (by simp [s,Fin.sum_univ_two,add_comm])
  change (dirichletLaw s).map (fun p => p 0) = betaMeasure a b at h₁
  change (dirichletLaw s).map (fun p => p 1) = betaMeasure b a at h₂
  have hl : Measurable (fun p : Fin 2 → ℝ => p 0) := measurable_pi_apply _
  rw [← h₁,Measure.map_map (by fun_prop) hl]
  refine (Measure.map_congr ?_).trans h₂
  filter_upwards [dirichletLaw_onFace (a := s) ⟨0,ha⟩] with p hp
  have ht := hp.1
  rw [Fin.sum_univ_two] at ht
  exact sub_eq_of_eq_add' ht.symm

theorem betaPDF_flip_eq (a b x : ℝ) : betaPDF a b x = betaPDF b a (1-x) := by
  by_cases hx : 0 < x ∧ x < 1
  · rw [betaPDF_of_pos_lt_one hx.1 hx.2,betaPDF_of_pos_lt_one
      (by linarith [hx.2] : 0 < 1-x) (by linarith [hx.1]),sub_sub_cancel]
    unfold beta
    rw [add_comm b a,mul_comm (Gamma b)]
    congr 1
    ring
  have hy : ¬ (x < 1 ∧ 0 < x) := fun h => hx h.symm
  simp [betaPDF_eq,hx,hy]

def complement (x : ℝ) := 4*x*(1-x)

theorem complement_mem_Icc_zero {x : ℝ} (h : x ∈ Icc (0:ℝ) 1) :
    complement x ∈ Icc (0:ℝ) 1 := by
  unfold complement
  exact ⟨by nlinarith [h.1,h.2],by nlinarith [sq_nonneg (2*x-1)]⟩

theorem betaPDF_double_eq {a : ℝ} (ha : 0 < a) (x : ℝ) :
    betaPDF a a x * ENNReal.ofReal (complement x) * ENNReal.ofReal (a+1/2) =
      betaPDF (a+1) (a+1) x * ENNReal.ofReal a := by
  by_cases h : 0 < x ∧ x < 1
  · have h₁ := betaPDF_shift_eq ha ha x
    have h₂ := betaPDF_shift_eq ha (show 0 < a+1 by positivity) (1-x)
    rw [← betaPDF_flip_eq,← betaPDF_flip_eq] at h₂
    have hc : ENNReal.ofReal (complement x) =
        4*ENNReal.ofReal x*ENNReal.ofReal (1-x) := by
      unfold complement
      rw [ENNReal.ofReal_mul' (sub_nonneg.mpr h.2.le),ENNReal.ofReal_mul' h.1.le]
      norm_num
    have he : ENNReal.ofReal (a+a) = 2*ENNReal.ofReal a := by
      rw [ENNReal.ofReal_add ha.le ha.le,two_mul]
    have hf : ENNReal.ofReal (a+(a+1)) = 2*ENNReal.ofReal (a+1/2) := by
      rw [show a+(a+1) = 2*(a+1/2) by ring,ENNReal.ofReal_mul (by norm_num)]
      norm_num
    rw [he,← mul_assoc] at h₁
    have hh : betaPDF a a x * ENNReal.ofReal x * 2 = betaPDF (a+1) a x := by
      apply (ENNReal.mul_left_inj (ENNReal.ofReal_pos.mpr ha).ne'
        ENNReal.ofReal_ne_top).mp
      exact h₁
    rw [hf,← hh] at h₂
    rw [hc,← h₂]
    ring
  simp [betaPDF_eq,h]

end NonparametricBayes.KieferCoupling
