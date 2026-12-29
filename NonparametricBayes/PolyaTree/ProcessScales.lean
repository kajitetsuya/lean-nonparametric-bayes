/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.PolyaTree.SplitScales
public import NonparametricBayes.PolyaTree.FlowUniform

/-! # Deterministic scales for multiscale fluctuations
Castillo (2017), Theorem 3, pp. 2080–2081. The growth of
scaled posterior mass differences up to depth j is controlled
by the last term of a finite geometric sum.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Finset
open scoped NNReal
namespace NonparametricBayes
variable {b d c C H : ℝ} {n : ℕ}

def flowEnvelope (b d c C H : ℝ) (j : ℕ) := C*b^j+2*priorScale d c H j

theorem flowEnvelope_nonneg (hb : 0 < b) (hd : 0 < d) (hc : 0 < c)
    (hC : 0 ≤ C) (hh : 0 < H) (j : ℕ) : 0 ≤ flowEnvelope b d c C H j := by
  unfold flowEnvelope priorScale
  positivity

theorem flowEnvelope_summable (hb : b ∈ Ioo (0:ℝ) 1) (hd : d ∈ Ioo (0:ℝ) 1) (c C H : ℝ) :
    Summable (flowEnvelope b d c C H) :=
  ((summable_geometric_of_lt_one hb.1.le hb.2).mul_left C).add
    ((priorScale_summable hd c H).mul_left 2)

theorem root_geometric_sum_le (k : ℕ) :
    ∑ i ∈ range k, √(i+1:ℝ)*(√2)^i ≤ 3*√(k+1:ℝ)*(√2)^k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [sum_range_succ,pow_succ,Nat.cast_succ]
    have he : 4 ≤ 3*√2 := by nlinarith [sq_sqrt (by norm_num : (0:ℝ) ≤ 2),sqrt_nonneg 2]
    calc
      _ ≤ 4*(√(k+1:ℝ)*(√2)^k) := by linarith
      _ ≤ (3*√2)*(√(k+1:ℝ)*(√2)^k) := mul_le_mul_of_nonneg_right he (by positivity)
      _ = 3*√(k+1:ℝ)*((√2)^k*√2) := by ring
      _ ≤ _ := by gcongr;linarith

theorem splitScale_sum_le (hc : 0 < c) (hh : 0 < H) (hn : 0 < n) (d : ℝ) (k : ℕ) :
    √(n:ℝ)*(∑ i ∈ range k, 4*splitScale n d c H i) ≤
      12*(H/√c)*√(k+1:ℝ)*(√2)^k := by
  calc
    _ ≤ ∑ i ∈ range k, 4*(H/√c)*(√(i+1:ℝ)*(√2)^i) := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun i _ => by linarith [splitScale_scaled_le hc hh hn d i]
    _ = 4*(H/√c)*(∑ i ∈ range k, √(i+1:ℝ)*(√2)^i) := (Finset.mul_sum _ _ _).symm
    _ ≤ _ := by linarith
                  [mul_le_mul_of_nonneg_left (root_geometric_sum_le k)
                    (by positivity : 0 ≤ 4*(H/√c))]

theorem BinaryFlow.scaled_mass_le {q u : List Bool → ℝ} (h : BinaryFlow q u)
    {d : ℕ → ℝ} (hd : ∀ i, 0 ≤ d i) (hu : ∀ l, |u l-1/2| ≤ d l.length) (l : List Bool) :
    2^l.length*q l ≤ exp (∑ i ∈ range l.length, 2*d i) := by
  induction l with
  | nil => simp [h.1]
  | cons i l ih =>
    obtain ⟨hp,ht,he,hf⟩ := h.2 l
    have hh : q (i::l) ≤ q l*(1/2+d l.length) := by
      cases i
      · rw [he]
        exact mul_le_mul_of_nonneg_left (by linarith [(abs_le.mp (hu l)).2]) hp
      rw [hf]
      exact mul_le_mul_of_nonneg_left (by linarith [(abs_le.mp (hu l)).1]) hp
    rw [List.length_cons,sum_range_succ,exp_add]
    calc
      _ ≤ 2^(l.length+1)*(q l*(1/2+d l.length)) := mul_le_mul_of_nonneg_left hh (by positivity)
      _ = (2^l.length*q l)*(2*d l.length+1) := by rw [pow_succ];ring
      _ ≤ _ := mul_le_mul ih (add_one_le_exp _) (by linarith [hd l.length]) (exp_pos _).le

end NonparametricBayes
