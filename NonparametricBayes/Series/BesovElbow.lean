/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Series.BesovBlock

/-! # Rates and two balancing scales for mismatched losses
Agapiou, Castillo, and Egels, arXiv:2505.15543v2, Equations (19)–(22), PDF pp. 10–11. P denotes the finite
loss exponent. The regular and sparse choices meet at the
boundary. The embedding assumption makes the sparse denominator
strictly positive in the region where it is used.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Classical
namespace NonparametricBayes.BesovSeries

/-- The smoothness `s - 1/p + 1/P` that remains when a Besov ball of index `p` is embedded in the
space with index `P`. -/
def residual (s p P : ℝ) := s - 1/p + 1/P
def decay (s p : ℝ) := s + 1/2 - 1/p
def eta (s p P : ℝ) := s*p - (P-p)/2
/-- The regular exponent `s / (1 + 2 * s)`. -/
def dense (s : ℝ) := s/(1+2*s)
def sparse (s p P : ℝ) := residual s p P / (1+2*(s-1/p))
/-- The exponent of the rate: `dense s` in the regular zone and `sparse s p P` otherwise. -/
def rate (s p P : ℝ) := if 0 < eta s p P then dense s else sparse s p P
def coarse (s p P : ℝ) := 1-2*rate s p P
def fine (s p P : ℝ) := rate s p P / residual s p P

/-- The exponents `a ≤ b` of the two cutoffs balance bias and variance at the rate exponent `r`.
-/
def Balanced (s p P r a b : ℝ) : Prop :=
  0 < r ∧ 0 < a ∧ a ≤ b ∧ a=1-2*r ∧ b*residual s p P=r ∧
  ((0 ≤ eta s p P ∧ (P-p)/2+eta s p P*a = r*P) ∨
   (eta s p P ≤ 0 ∧ (P-p)/2+eta s p P*b = r*P))

variable {s p P : ℝ}

theorem dense_balance (hs : 0 < s) (hp : 1 ≤ p) (hl : p ≤ P)
    (he : 0 < residual s p P) (hz : 0 ≤ eta s p P) :
    Balanced s p P (dense s) (1-2*dense s) (dense s/residual s p P) := by
  have hp' : 0 < p := by linarith
  have hd : 0 < 1+2*s := by positivity
  have hr : 0 < dense s := by unfold dense;positivity
  have ha : 1-2*dense s = 1/(1+2*s) := by unfold dense;field_simp;ring
  have hx : 0 < 1-2*dense s := by rw [ha];positivity
  refine ⟨hr,hx,(le_div_iff₀ he).mpr ?_,rfl,div_mul_cancel₀ _ he.ne',.inl ⟨hz,?_⟩⟩
  · have hu : residual s p P ≤ s := by
      unfold residual
      linarith [one_div_le_one_div_of_le hp' hl]
    refine (mul_le_mul_of_nonneg_left hu hx.le).trans_eq ?_
    rw [ha,dense];ring
  rw [ha,dense,eta]
  field_simp
  ring

theorem sparse_comparison (_hs : 0 < s) (hp : 1 ≤ p) (hl : p ≤ P)
    (hz : eta s p P ≤ 0) :
    (1+2*s)*residual s p P ≤ s*(1+2*(s-1/p)) := by
  have hp' : 0 < p := by linarith
  have hP : 0 < P := by linarith
  have hu : (1+2*s)/P ≤ 1/p := (div_le_div_iff₀ hP hp').mpr (by unfold eta at hz;linarith)
  unfold residual
  rw [div_eq_mul_inv] at hu
  simp only [one_div]
  simp only [one_div] at hu
  linarith

theorem sparse_balance (hs : 0 < s) (hp : 1 ≤ p) (hl : p ≤ P)
    (he : 0 < residual s p P) (hz : eta s p P ≤ 0) :
    Balanced s p P (sparse s p P) (1-2*sparse s p P)
      (sparse s p P/residual s p P) := by
  have hP : 0 < P := by linarith
  have hp' : 0 < p := by linarith
  have hu := sparse_comparison hs hp hl hz
  have hd : 0 < 1+2*(s-1/p) := pos_of_mul_pos_right
    ((by positivity : 0 < (1+2*s)*residual s p P).trans_le hu) hs.le
  have hr : 0 < sparse s p P := div_pos he hd
  have hc : sparse s p P ≤ dense s := by
    rw [sparse,dense,div_le_div_iff₀ hd (by positivity),mul_comm]
    exact hu
  have ha : 2*dense s < 1 := by
    rw [dense,← mul_div_assoc,div_lt_one (by positivity)];linarith
  have hb : sparse s p P/residual s p P = 1/(1+2*(s-1/p)) := by
    unfold sparse
    field_simp
  refine ⟨hr,by linarith,?_,rfl,div_mul_cancel₀ _ he.ne',.inr ⟨hz,?_⟩⟩
  · rw [hb,sparse,sub_le_iff_le_add,← mul_div_assoc,← add_div,le_div_iff₀ hd]
    unfold residual
    linarith [one_div_pos.mpr hP]
  rw [hb,sparse]
  apply mul_right_cancel₀ hd.ne'
  rw [add_mul,mul_assoc (eta s p P),one_div_mul_cancel hd.ne',mul_one,
    mul_right_comm (_/_) P,div_mul_cancel₀ _ hd.ne']
  unfold residual eta
  field_simp
  ring

theorem exact_balance (hs : 0 < s) (hp : 1 ≤ p) (hl : p ≤ P)
    (he : 0 < residual s p P) :
    Balanced s p P (rate s p P) (coarse s p P) (fine s p P) := by
  unfold fine coarse rate
  split
  · exact dense_balance hs hp hl he (by linarith)
  exact sparse_balance hs hp hl he (by linarith)

end NonparametricBayes.BesovSeries
