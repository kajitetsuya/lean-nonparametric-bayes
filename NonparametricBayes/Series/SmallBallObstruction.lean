/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Series.SeriesGrid
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.Analysis.SpecificLimits.Basic

/-! # No dimension-uniform Euclidean small-ball bound on a fixed cube
GV (2017), condition (A2), p. 289. For every fixed positive
radius and positive base r, all sufficiently large dimensions
have a center with probability below r^j. The law can vary
arbitrarily with j. The obstruction also holds on a positive cube.
-/
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Real Finset
open scoped Topology
namespace NonparametricBayes

/-- The closed Euclidean ball of radius `R` around the coefficients `x`. -/
def seriesBall {j : ℕ} (x : Fin j → ℝ) (R : ℝ) :=
  {y | squareError y x ≤ R^2}

theorem measurableSet_seriesBall {j : ℕ} (x : Fin j → ℝ) (R : ℝ) :
    MeasurableSet (seriesBall x R) := by
  unfold seriesBall squareError
  exact measurableSet_le (by fun_prop) measurable_const

theorem sum_le_exp_meshPenalty {m j : ℕ} (hm : 0 < m) {δ : ℝ} (hd : 0 < δ)
    (P : Measure (Fin j → ℝ)) [IsProbabilityMeasure P] (R : ℝ) :
    (∑ s : Fin j → Fin m, P.real (seriesBall (gridVector δ s) R)) ≤
      exp (meshPenalty m δ * R^2) * 2^j := by
  let f := fun s : Fin j → Fin m =>
    (seriesBall (gridVector δ s) R).indicator (1 : (Fin j → ℝ) → ℝ)
  have h (y : Fin j → ℝ) (s : Fin j → Fin m) :
      f s y ≤ exp (meshPenalty m δ * R^2) *
        exp (-meshPenalty m δ * squareError y (gridVector δ s)) := by
    by_cases he : y ∈ seriesBall (gridVector δ s) R
    · unfold f
      rw [indicator_of_mem he,Pi.one_apply,← exp_add,one_le_exp_iff]
      have ht := mul_le_mul_of_nonneg_left
        (show squareError y (gridVector δ s) ≤ R^2 from he) (meshPenalty_nonneg hm δ)
      linarith
    simp only [f,indicator_of_notMem he]
    positivity
  have hi (s) : Integrable (f s) P :=
    (integrable_const _).indicator (measurableSet_seriesBall _ _)
  have he (s) : P.real (seriesBall (gridVector δ s) R) = ∫ y, f s y ∂P :=
    (integral_indicator_one (measurableSet_seriesBall _ _)).symm
  simp_rw [he]
  rw [← integral_finsetSum _ (fun s _ => hi s)]
  refine (integral_mono (integrable_finsetSum _ (fun s _ => hi s))
    (integrable_const (exp (meshPenalty m δ * R^2) * 2^j)) ?_).trans_eq ?_
  · intro y
    refine (sum_le_sum fun s _ => h y s).trans ?_
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (gridVector_product_le hm hd y) (exp_pos _).le
  rw [integral_const,probReal_univ,one_smul]

theorem squareBall_small_center {r H : ℝ} (hr : 0 < r) (hH : 0 < H) (R : ℝ) :
    ∀ᶠ j : ℕ in atTop, ∀ P : Measure (Fin j → ℝ), IsProbabilityMeasure P →
      ∃ x : Fin j → ℝ, (∀ i, x i ∈ Set.Icc 0 H) ∧ P.real (seriesBall x R) < r^j := by
  obtain ⟨m,hm⟩ := exists_nat_gt (2/r)
  have hm' : 0 < m := by exact_mod_cast (lt_trans (by positivity : 0 < 2/r) hm)
  let δ := H/m
  have hd : 0 < δ := by unfold δ; positivity
  have ht : 1 < (m:ℝ)*r/2 := (one_lt_div (by norm_num)).mpr ((div_lt_iff₀ hr).mp hm)
  filter_upwards [(tendsto_pow_atTop_atTop_of_one_lt ht).eventually
    (eventually_gt_atTop (exp (meshPenalty m δ*R^2)))] with j hj
  intro P hP
  by_contra! h
  have hx (s : Fin j → Fin m) (i : Fin j) : gridVector δ s i ∈ Set.Icc 0 H := by
    unfold gridVector gridEntry
    refine ⟨by positivity,?_⟩
    unfold δ
    rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
    have hi : ((s i).val:ℝ) ≤ m := by exact_mod_cast (s i).isLt.le
    simpa only [mul_comm H] using mul_le_mul_of_nonneg_right hi hH.le
  have hu :=
      (sum_le_sum (s := univ) (fun s _ => h _ (hx s))).trans (sum_le_exp_meshPenalty hm' hd P R)
  rw [sum_const,card_univ,Fintype.card_fun,Fintype.card_fin,Fintype.card_fin,nsmul_eq_mul,
    Nat.cast_pow,← mul_pow] at hu
  rw [div_pow,lt_div_iff₀ (by positivity)] at hj
  exact hj.not_ge hu

theorem no_uniform_smallBall_lower_bound {H : ℝ} (hH : 0 < H) (c ε : ℝ) :
    ∀ᶠ j : ℕ in atTop, ∀ P : Measure (Fin j → ℝ), IsProbabilityMeasure P →
      ∃ x : Fin j → ℝ, (∀ i, |x i| ≤ H) ∧
        P.real (seriesBall x ε) < exp (-c*j*max 0 (-log ε)) := by
  filter_upwards [squareBall_small_center (exp_pos (-c*max 0 (-log ε))) hH ε] with j hj
  intro P hp
  obtain ⟨x,hx,he⟩ := hj P hp
  refine ⟨x,fun i => by rw [abs_of_nonneg (hx i).1];exact (hx i).2,?_⟩
  rw [← exp_natCast_mul] at he
  exact he.trans_eq (by congr 1; ring)

end NonparametricBayes
