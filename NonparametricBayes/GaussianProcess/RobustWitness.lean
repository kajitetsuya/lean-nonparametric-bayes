/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.GaussianProcess.ChangedPairs

/-! # A single inverse score works for all deleted sets
Castillo, Egels, Lazzarini, and Szabó, arXiv:2611.11582v1, Theorems 1–2. Keep the full negative score, even for deleted
clean points. The extra charge is proportional to the number
of changed pairs and is paid only on the local witness.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Classical
namespace NonparametricBayes.RobustRegression

variable {X Θ : Type*} {n : ℕ}
    {w : ℝ → ℝ} {q : Θ → X → ℝ} {s : X → ℝ}
    {x y : Fin n → X × ℝ} {J : Finset (Fin n)}
    {B F T h b t : ℝ}

def backward (w : ℝ → ℝ) (s : X → ℝ) (q : Θ → X → ℝ)
    (z : X × ℝ) (θ : Θ) := normalScore (-(w (s z.1)*(q θ z.1-s z.1))) z.2

def bill (T F h B : ℝ) := T^2+(F+h)^2+h*B
/-- The evidence cost of `m` corrupted observations plus the cost of the local approximation over
the sample. -/
def evidenceCost (n m : ℕ) (T F h B b : ℝ) :=
  m*bill T F h B+n*(2*h^2+b^2)

theorem neg_le_normalScore {a d z : ℝ} (ha : a ∈ Icc (0:ℝ) 1)
    (hd : |d| ≤ h) (hz : |z| ≤ B) :
    -(h*B+h^2/2) ≤ normalScore (-(a*d)) z := by
  have he : |a*d| ≤ h := by
    rw [abs_mul,abs_of_nonneg ha.1]
    exact (mul_le_of_le_one_left (abs_nonneg d) ha.2).trans hd
  have hh := pow_le_pow_left₀ (abs_nonneg _) he 2
  rw [sq_abs] at hh
  have hu := mul_le_mul he hz (abs_nonneg _) ((abs_nonneg _).trans hd)
  rw [← abs_mul] at hu
  unfold normalScore
  linarith [(abs_le.mp hu).2]

theorem neg_le_adjusted (he : retained s x y J)
    (hw : ∀ z, w z ∈ Icc (0:ℝ) 1) (hc : ∀ z, w z*z^2 ≤ T^2)
    (hs : ∀ z, |s z| ≤ F) (hz : ∀ i, |(x i).2| ≤ B)
    (hu : ∀ i, |(w (s (x i).1+(x i).2)-w (s (x i).1))*(x i).2| ≤ b)
    {θ : Θ} (hh : ∀ z, |q θ z-s z| ≤ h)
    (ht : evidenceCost n J.card T F h B b ≤ t) :
    -t ≤ adjusted w q s x y J θ + ∑ i, backward w s q (x i) θ := by
  let e := 2*h^2+b^2
  have h₁ : -((J.card:ℝ)*(bill T F h B+e)) ≤
      (∑ i ∈ J, penalty (w (y i).2) (q θ (y i).1) (y i).2)+
        (∑ i ∈ J, backward w s q (x i) θ) := by
    rw [← Finset.sum_add_distrib,← mul_neg,← nsmul_eq_mul,← Finset.sum_const]
    refine Finset.sum_le_sum fun i _ => ?_
    have hq : |q θ (y i).1| ≤ F+h :=
      by
        have hx := abs_sub_le (q θ (y i).1) (s (y i).1) 0
        rw [sub_zero,sub_zero] at hx
        linarith [hs (y i).1,hh (y i).1]
    have h' := neg_le_penalty (hw _) (hc (y i).2) hq
    unfold bill e backward
    linarith [neg_le_normalScore (hw (s (x i).1)) (hh (x i).1) (hz i),sq_nonneg b,sq_nonneg h]
  have h₂ : -(((Jᶜ).card:ℝ)*e) ≤ (∑ i ∈ Jᶜ, score (w (s (x i).1+(x i).2))
      (q θ (x i).1-s (x i).1) (x i).2) + ∑ i ∈ Jᶜ, backward w s q (x i) θ := by
    rw [← Finset.sum_add_distrib,← mul_neg,← nsmul_eq_mul,← Finset.sum_const]
    exact Finset.sum_le_sum fun i _ => neg_le_score (hw _) (hw _) (hh _) (hu i)
  have hn : (J.card:ℝ)+(Jᶜ).card = n := by
    exact_mod_cast (Finset.card_add_card_compl J).trans (Fintype.card_fin n)
  rw [adjusted_eq he,← Finset.sum_add_sum_compl J (fun i => backward w s q (x i) θ)]
  change J.card*bill T F h B+n*e ≤ t at ht
  linarith [congrArg (fun a : ℝ => a*e) hn]

end NonparametricBayes.RobustRegression
