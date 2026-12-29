/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Survival.HazardFunctional

/-! # Dyadic times and their linear combinations
The dyadic times are countable and dense in the unit interval, and the indicators of the times up to a dyadic time are step functions. The combinations with rational coefficients form a countable family, which determines the weak limits of paths.
-/
@[expose] public section
noncomputable section
open MeasureTheory Set unitInterval
namespace NonparametricBayes.DyadicTime
open DyadicMean HazardPath HazardFunctional

/-- The time k/2^J, for k at most 2^J. -/
def time (p : ℕ × ℕ) : I := ⟨((min p.2 (2^p.1) : ℕ) : ℝ)/2^p.1,by positivity,div_le_one_of_le₀ (by exact_mod_cast min_le_right p.2 (2^p.1)) (by positivity)⟩

theorem time_one : time (0,1) = 1 := Subtype.ext (by simp [time])

theorem before_isStep (p : ℕ × ℕ) : IsStep p.1 (before (time p)) := by
  have hp : (0 : ℝ) < 2^p.1 := by positivity
  have h (y : ℝ) : y ∈ Ioc (0 : ℝ) (time p) ↔ 0 < ⌈(2 : ℝ)^p.1*y⌉ ∧ ⌈(2 : ℝ)^p.1*y⌉ ≤ ((min p.2 (2^p.1) : ℕ) : ℤ) := by
    rw [mem_Ioc,Int.ceil_pos,Int.ceil_le,mul_pos_iff_of_pos_left hp]
    change 0 < y ∧ y ≤ ((min p.2 (2^p.1) : ℕ) : ℝ)/2^p.1 ↔ _
    rw [le_div_iff₀ hp,mul_comm y,Int.cast_natCast]
  intro x y hy
  have e : ⌈(2 : ℝ)^p.1*y⌉ = ⌈(2 : ℝ)^p.1*x⌉ := hy
  have h' : y ∈ Ioc (0 : ℝ) (time p) ↔ x ∈ Ioc (0 : ℝ) (time p) := by rw [h,h,e]
  unfold before
  by_cases hx : x ∈ Ioc (0 : ℝ) (time p)
  · rw [indicator_of_mem (s := Ioc (0 : ℝ) (time p)) hx,indicator_of_mem (s := Ioc (0 : ℝ) (time p)) (h'.mpr hx),Pi.one_apply,Pi.one_apply]
  · rw [indicator_of_notMem (s := Ioc (0 : ℝ) (time p)) hx,indicator_of_notMem (s := Ioc (0 : ℝ) (time p)) (mt h'.mp hx)]

theorem denseRange_time : DenseRange time := by
  intro x
  rw [Metric.mem_closure_range_iff]
  intro ε hε
  obtain ⟨J,hJ⟩ := exists_pow_lt_of_lt_one hε (by norm_num : (1/2 : ℝ) < 1)
  have hp : (0 : ℝ) < 2^J := by positivity
  have hx₀ : 0 ≤ (x : ℝ)*2^J := mul_nonneg x.2.1 hp.le
  have hf : ⌊(x : ℝ)*2^J⌋₊ ≤ 2^J := by
    have h₁ := Nat.floor_le hx₀
    have h₂ : (x : ℝ)*2^J ≤ 2^J := mul_le_of_le_one_left hp.le x.2.2
    exact_mod_cast h₁.trans h₂
  refine ⟨(J,⌊(x : ℝ)*2^J⌋₊),?_⟩
  rw [Subtype.dist_eq,Real.dist_eq]
  change |(x : ℝ)-((min ⌊(x : ℝ)*2^J⌋₊ (2^J) : ℕ) : ℝ)/2^J| < ε
  rw [min_eq_left hf]
  have h₁ := Nat.floor_le hx₀
  have h₂ := Nat.lt_floor_add_one ((x : ℝ)*2^J)
  have e : (x : ℝ)-(⌊(x : ℝ)*2^J⌋₊ : ℝ)/2^J = ((x : ℝ)*2^J-⌊(x : ℝ)*2^J⌋₊)*(1/2)^J := by
    rw [one_div,inv_pow]
    field_simp
  rw [e,abs_of_nonneg (mul_nonneg (by linarith) (by positivity))]
  exact (mul_le_of_le_one_left (by positivity) (by linarith)).trans_lt hJ

/-- An index of a linear combination: the number of the times, the times, and the rational coefficients. -/
abbrev Index : Type := Σ k : ℕ, (Fin k → ℕ × ℕ) × (Fin k → ℚ)

/-- The linear combination of indicators. -/
def combine {k : ℕ} (p : Fin k → ℕ × ℕ) (v : Fin k → ℝ) (x : ℝ) : ℝ := ∑ i, v i*before (time (p i)) x

theorem abs_before_le_one (s : I) (x : ℝ) : |before s x| ≤ 1 := by
  unfold before
  by_cases h : x ∈ Ioc (0 : ℝ) s <;> simp [h]

theorem before_zero (s : I) {x : ℝ} (hx : x ∉ Ioc (0 : ℝ) 1) : before s x = 0 := indicator_of_notMem (s := Ioc (0 : ℝ) s) (fun h => hx ⟨h.1,h.2.trans s.2.2⟩) _

variable {k : ℕ} (p : Fin k → ℕ × ℕ) (v : Fin k → ℝ)

theorem combine_isStep : IsStep (∑ i, (p i).1) (combine p v) := fun x y hy =>
  Finset.sum_congr rfl fun i _ => by
    rw [((before_isStep (p i)).mono (Finset.single_le_sum (f := fun i => (p i).1) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i))) x y hy]

theorem combine_zero {x : ℝ} (hx : x ∉ Ioc (0 : ℝ) 1) : combine p v x = 0 := Finset.sum_eq_zero fun i _ => by rw [before_zero _ hx,mul_zero]

theorem abs_combine_le_sum (x : ℝ) : |combine p v x| ≤ ∑ i, |v i| :=
    (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => by
  rw [abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) (abs_before_le_one _ x))

/-- The constant function is a combination. -/
theorem combine_eq_base (r : ℝ) : combine (k := 1) (fun _ => (0,1)) (fun _ => r) =
    fun x => r*base x := by
  funext x
  rw [combine,Fin.sum_univ_one,time_one]
  rfl

/-- The square of a combination. -/
theorem combine_sq (x : ℝ) : combine p v x^2 = ∑ i, ∑ j, v i*v j*before (min (time (p i)) (time (p j))) x := by
  rw [combine,sq,Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  have e : before (min (time (p i)) (time (p j))) x = before (time (p i)) x*before (time (p j)) x := by
    have hm : ((min (time (p i)) (time (p j)) : I) : ℝ) = min (time (p i) : ℝ) (time (p j)) := by
      rcases le_total (time (p i)) (time (p j)) with h | h
      · rw [min_eq_left h,min_eq_left (Subtype.coe_le_coe.mpr h)]
      · rw [min_eq_right h,min_eq_right (Subtype.coe_le_coe.mpr h)]
    unfold before
    rw [hm]
    by_cases h₁ : x ∈ Ioc (0 : ℝ) (time (p i))
    · by_cases h₂ : x ∈ Ioc (0 : ℝ) (time (p j))
      · have h₃ : x ∈ Ioc (0 : ℝ) (min (time (p i) : ℝ) (time (p j))) := ⟨h₁.1,le_min h₁.2 h₂.2⟩
        simp only [indicator_of_mem h₁,indicator_of_mem h₂,indicator_of_mem h₃,Pi.one_apply,mul_one]
      · have h₃ : x ∉ Ioc (0 : ℝ) (min (time (p i) : ℝ) (time (p j))) := fun h => h₂ ⟨h.1,h.2.trans (min_le_right _ _)⟩
        rw [indicator_of_notMem h₂,indicator_of_notMem h₃,mul_zero]
    · have h₃ : x ∉ Ioc (0 : ℝ) (min (time (p i) : ℝ) (time (p j))) := fun h => h₁ ⟨h.1,h.2.trans (min_le_left _ _)⟩
      rw [indicator_of_notMem h₁,indicator_of_notMem h₃,zero_mul]
  rw [e]
  ring

end NonparametricBayes.DyadicTime
end
