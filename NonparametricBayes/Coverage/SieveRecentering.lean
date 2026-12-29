/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Coverage.SieveVolume
public import NonparametricBayes.Coverage.SieveEvents

/-! # Moving a random ball center into a sieve
Rousseau and Szabó, arXiv:1609.05067v4, Assumption A4(iii), PDF p. 9. Only the existence of a point in the intersection is used. The point need not be a measurable function of the data.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Classical
namespace NonparametricBayes.SieveCoverage

variable {X : Type*} [MeasurableSpace X] {P : Measure X}
    {d : X → X → ℝ} {s R r : ℝ} {x c : X} {S : Set X}

def inside (d : X → X → ℝ) (c : X) (s : ℝ) (S : Set X) :=
  {z | d z c ≤ s} ∩ S

theorem measure_inside_le (ht : ∀ y z w, d y w ≤ d y z+d z w)
    (hs : ∀ z, d c z = d z c) (hc : d x c ≤ R) (hr : 2*s ≤ r)
    {b : ℝ≥0∞} (h : ∀ y ∈ S, d x y ≤ R+s → P (inside d y r S) ≤ b) :
    P (inside d c s S) ≤ b := by
  rcases (inside d c s S).eq_empty_or_nonempty with he|⟨y,hy⟩
  · rw [he,measure_empty];exact bot_le
  have he : d c y ≤ s := (hs y).trans_le hy.1
  refine (measure_mono ?_).trans (h y hy.2 ((ht x c y).trans (add_le_add hc he)))
  exact fun z hz => ⟨(ht z c y).trans ((add_le_add hz.1 he).trans
    (by rw [← two_mul];exact hr)),hz.2⟩

theorem relative_radius_le {k n K c δ e : ℝ} (_hk : 0 < k) (hn : 1 < n)
    (hc : 0 < c) (hd : 0 ≤ δ) (_he : 0 ≤ e)
    (h : n*e^2 ≤ 2*K*log n) (hb : c*K ≤ k) :
    2*(δ*e/√(log n)) ≤ 2*δ*√(2/c)*√(k/n) := by
  have hl := log_pos hn
  have hp := zero_lt_one.trans hn
  have ht : e/√(log n) ≤ √(2/c)*√(k/n) := by
    rw [← sqrt_mul (by positivity)]
    refine le_sqrt_of_sq_le ?_
    rw [div_pow,sq_sqrt hl.le,div_mul_div_comm,div_le_div_iff₀ hl (by positivity)]
    linarith only [mul_le_mul_of_nonneg_left h hc.le,
      mul_le_mul_of_nonneg_right hb hl.le]
  exact (show 2*(δ*e/√(log n)) = 2*δ*(e/√(log n)) by ring).trans_le
    ((mul_le_mul_of_nonneg_left ht (by positivity : 0 ≤ 2*δ)).trans_eq (by ring))

theorem measure_weightedUpdate_inside_le {w : X → ℝ≥0∞} {W : Set X} {F : Measure X}
    {b u v : ℝ} (hS : MeasurableSet S) (hm : Measurable (fun z => d z c))
    (ht : ∀ y z w, d y w ≤ d y z+d z w) (hs : ∀ z, d c z = d z c)
    (hc : d x c ≤ R) (hr : 2*s ≤ r)
    (hn : (∫⁻ z, w z ∂P) ∈ Ioo (0:ℝ≥0∞) ∞)
    (hd : ENNReal.ofReal (exp (-u))*P W ≤ ∫⁻ z, w z ∂P)
    (hw : ∀ z ∈ S, d x z ≤ R+s → w z ≤ ENNReal.ofReal (exp b))
    (hp : ∀ y ∈ S, d x y ≤ R+s →
      P (inside d y r S) ≤ ENNReal.ofReal (exp v)*P W) :
    weightedUpdate P w F (inside d c s S) ≤ ENNReal.ofReal (exp (b+v+u)) := by
  refine measure_weightedUpdate_le ((measurableSet_le hm measurable_const).inter hS) hn hd ?_
    (measure_inside_le ht hs hc hr hp)
  exact fun z hz => hw z hz.2 ((ht x c z).trans (add_le_add hc ((hs z).trans_le hz.1)))

end NonparametricBayes.SieveCoverage
