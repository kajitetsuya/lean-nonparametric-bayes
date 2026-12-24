/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayesExamples.InteriorGeometry
public import NonparametricBayes.Contraction.LocalBands

/-! # Uniform local entropy for the entire Bernoulli interval
An application of GV (2017), Theorem 8.11, pp. 200–202. At an interior truth
the number of cells per distance band is bounded independently of the
radius. The sieve still includes both singular endpoints.
-/
@[expose] public section
open MeasureTheory Set
namespace NonparametricBayes.Examples
open Hellinger

theorem sqrt_difference_local {a x y : ℝ} (ha : 0 < a) (hx : a ≤ x) (hy : 0 ≤ y) :
    a * (Real.sqrt x - Real.sqrt y)^2 ≤ (x-y)^2 := by
  have h₁ := Real.sq_sqrt (ha.le.trans hx)
  have h₂ := Real.sq_sqrt hy
  have h₃ : a ≤ (Real.sqrt x + Real.sqrt y)^2 := by
    nlinarith [mul_nonneg (Real.sqrt_nonneg x) (Real.sqrt_nonneg y)]
  have h : x-y = (Real.sqrt x + Real.sqrt y)*(Real.sqrt x - Real.sqrt y) := by
    rw [← sq_sub_sq,h₁,h₂]
  rw [h,mul_pow]
  exact mul_le_mul_of_nonneg_right h₃ (sq_nonneg _)

theorem coin_local_quadratic {a x y : ℝ} (ha : 0 < a)
    (hx : a ≤ x) (hx' : a ≤ 1-x) (hy : y ∈ Icc (0:ℝ) 1) :
    a * (hellingerSq (coin x) (coin y)).toReal ≤ 2 * (x-y)^2 := by
  rw [coin_sq ⟨ha.le.trans hx,by linarith⟩ hy,mul_add]
  have h := sqrt_difference_local ha hx' (sub_nonneg.mpr hy.2)
  rw [show 1-x-(1-y) = -(x-y) by ring, neg_sq] at h
  rw [two_mul]
  exact add_le_add (sqrt_difference_local ha hx hy.1) h

theorem coin_band_diameter {a p t x y : ℝ} (ha : 0 < a)
    (hp : 2*a ≤ p) (hp' : 2*a ≤ 1-p) (ht : 0 < t)
    (hx : x ∈ Icc (0:ℝ) 1) (hy : y ∈ Icc (0:ℝ) 1) (hpx : |p-x| ≤ 2*t)
    (hd : |x-y| ≤ a*t/200) :
    (hellingerSq (coin x) (coin y)).toReal ≤ t^2/48 := by
  rcases le_total a (2*t) with h|h
  · apply (coin_sq_le hx hy).trans
    nlinarith [mul_le_mul_of_nonneg_right h ht.le]
  have hl := abs_le.mp hpx
  have h₁ := coin_local_quadratic ha (x := x) (by linarith [hl.2]) (by linarith [hl.1]) hy
  have h₂ := pow_le_pow_left₀ (abs_nonneg _) hd 2
  rw [sq_abs] at h₂
  apply (mul_le_mul_iff_right₀ ha).mp
  have hu : a ≤ 1 := by linarith
  have he := mul_le_mul_of_nonneg_right (show a^2 ≤ a by nlinarith) (sq_nonneg t)
  nlinarith [mul_nonneg ha.le (sq_nonneg t)]

/-- N+1 cells per band. Only N depends on the distance from the truth
to the boundary. -/
theorem coin_band_cells {a p t H : ℝ} (ha : 0 < a)
    (hp : 2*a ≤ p) (hp' : 2*a ≤ 1-p) (ht : 0 < t)
    {N : ℕ} (hn : 800 ≤ N*a) (hh : (N:ℝ)+1 ≤ Real.exp H) :
    HasCells (band (Icc 0 1) (fun x => |p-x|) t)
      (fun x y => (hellingerSq (coin x) (coin y)).toReal) (t^2/48) H := by
  let S := band (Icc 0 1) (fun x => |p-x|) t
  let u := fun x : ℝ => N * (x-(p-2*t)) / (4*t)
  let U := fun j : Fin (N+1) => {x | ⌊u x⌋₊ = j.val}
  have hn' : 0 < (N : ℝ) := pos_of_mul_pos_left (by linarith : 0 < (N:ℝ)*a) ha.le
  have hbox (x) (hx : x ∈ S) : 0 ≤ u x ∧ u x ≤ N := by
    have hm := abs_le.mp hx.2.2
    unfold u
    constructor
    · exact div_nonneg (mul_nonneg hn'.le (by linarith [hm.2])) (by positivity)
    rw [div_le_iff₀ (by positivity : 0 < 4*t)]
    exact mul_le_mul_of_nonneg_left (by linarith [hm.1]) hn'.le
  refine ⟨N+1,U,by simpa using hh,?_,?_⟩
  · intro x hx
    exact ⟨⟨_,Nat.lt_succ_of_le (Nat.floor_le_of_le (hbox x hx).2)⟩,rfl⟩
  intro j x hx y hy
  have hcut (z) (hz : z ∈ S ∩ U j) :
      (j.val:ℝ)*(4*t) ≤ N*(z-(p-2*t)) ∧ N*(z-(p-2*t)) < (j.val+1)*(4*t) := by
    have h₀ := (hbox z hz.1).1
    have he : ⌊u z⌋₊ = j.val := hz.2
    rw [← he]
    exact ⟨(le_div_iff₀ (by positivity : 0 < 4*t)).mp (Nat.floor_le h₀),
      (div_lt_iff₀ (by positivity : 0 < 4*t)).mp (Nat.lt_floor_add_one (u z))⟩
  apply coin_band_diameter ha hp hp' ht hx.1.1 hy.1.1 hx.1.2.2
  have h₁ := hcut x hx
  have h₂ := hcut y hy
  have h₃ := mul_le_mul_of_nonneg_right hn ht.le
  apply (mul_le_mul_iff_right₀ hn').mp
  rcases le_total x y with h|h
  · rw [abs_of_nonpos (sub_nonpos.mpr h)]
    linarith
  rw [abs_of_nonneg (sub_nonneg.mpr h)]
  linarith

end NonparametricBayes.Examples
