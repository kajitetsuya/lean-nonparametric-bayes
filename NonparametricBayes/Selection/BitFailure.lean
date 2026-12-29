/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Selection.BitSchedule

/-! # A singleton hierarchy satisfying the printed adaptive bounds
GV (2017), Theorem 10.3, pp. 272–275. With one model the
index weight is one, and the larger-model sum in (10.8) is
empty. The local testing and covering radii cannot be chosen
independently.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Real
open scoped ENNReal Topology
namespace NonparametricBayes.BitModel

attribute [local instance] isProbabilityMeasure_prior isProbabilityMeasure_law
    isMarkovKernel_observations

def density (i : ℕ) : Point → ℝ≥0∞ :=
  Nat.casesOn i 1 (fun j => (bit j).indicator (fun _ => 2))

theorem measurable_density : Measurable (Function.uncurry density) := by
  refine measurable_from_prod_countable_right fun i => ?_
  cases i
  · exact measurable_const
  exact measurable_const.indicator (measurableSet_bit _)

theorem withDensity_base_eq_law (i : ℕ) : base.withDensity (density i) = law i := by
  cases i with
  | zero =>
    change base.withDensity (fun _ => 1) = base
    rw [withDensity_const,one_smul]
  | succ j =>
    change base.withDensity ((bit j).indicator (fun _ => 2)) = fixedBit j
    rw [withDensity_indicator (measurableSet_bit j),withDensity_const]
    rfl

theorem testable_sampleLaw (P Q : Measure Point) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (hp : P ≪ base) (n : ℕ) (ε : ℝ) (he : 0 < ε) (hd : ε < radialVariation base P Q)
    (c : ℝ) (hc : 0 < c) :
    Testable (sampleLaw P n) (fun R => sampleLaw R n)
      {R : Measure Point | (IsProbabilityMeasure R ∧ R ≪ base) ∧
        radialVariation base R Q < ε/64}
      (ENNReal.ofReal (c * exp (-(n*ε^2)/8)))
      (ENNReal.ofReal (c⁻¹ * exp (-(n*ε^2)/8))) :=
  testable_radialVariation_test base hp n he hc hd.le

theorem adaptive_hypotheses (n : ℕ) (hn : 0 < n) :
    0 < radius n ∧ n*(radius n)^2 = √(n:ℝ) ∧
    (1/8:ℝ)*20^2/3^2 > 1+1 ∧ (20:ℝ)^2*1*(1/8-2*(1/32)) > 3 ∧
    √2 ≤ exp (n*(radius n)^2) ∧
    (∀ s ≥ radius n, ∃ F : Finset ℕ, (F.card:ℝ) ≤ exp (n*(radius n)^2) ∧
      (∀ i ∈ F, loss i ≤ 2*s) ∧ StrictNet {i | loss i ≤ 2*s} metric (s/3) F) ∧
    0 < prior n (witness (radius n)) ∧
    ∀ i : ℝ, 3 ≤ i → prior n {j | loss j ≤ i*radius n} ≤
      prior n (witness (radius n)) * ENNReal.ofReal (2*exp ((1/32)*i^2*(n*(radius n)^2))) := by
  have he : 0 < radius n := by unfold radius; positivity
  have hv : 1 ≤ (n:ℝ)*(radius n)^2 := by
    rw [sq_radius_eq_sqrt hn,one_le_sqrt]
    exact_mod_cast hn
  refine ⟨he,sq_radius_eq_sqrt hn,by norm_num,by norm_num,?_,
    fun _ hs => exists_internal_entropy hv (he.trans_le hs),
    lt_of_lt_of_le (by positivity) (le_witness_mass n),fun _ _ => prior_ratio_le n _ _⟩
  exact (show √2 ≤ (2:ℝ) from sqrt_le_iff.mpr ⟨by norm_num,by norm_num⟩).trans
    (by linarith [add_one_le_exp ((n:ℝ)*(radius n)^2)])

theorem eventually_le_adaptive_failure (R : ∀ n : ℕ, Kernel (Fin n → Point) ℕ)
    [∀ n, IsMarkovKernel (R n)]
    (hR : ∀ n, IsPosterior (prior n) (observations n) (R n))
    (M : ℝ) :
    ∀ᶠ n in atTop, ENNReal.ofReal (1/4) ≤
      ∫⁻ x, R n x {i | M*radius n ≤ loss i} ∂sampleLaw base n := by
  have ht := tendsto_radius.const_mul M
  rw [mul_zero] at ht
  filter_upwards [ht.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1/2))] with n hn
  refine (le_posterior (hR n)).trans (lintegral_mono fun x => measure_mono ?_)
  intro i hi
  cases i with
  | zero => exact (hi (mem_singleton _)).elim
  | succ i => exact (le_of_lt hn).trans_eq (loss_succ i).symm

theorem adaptive_not_tendsto (R : ∀ n : ℕ, Kernel (Fin n → Point) ℕ) [∀ n, IsMarkovKernel (R n)]
    (hR : ∀ n, IsPosterior (prior n) (observations n) (R n)) :
    ¬ Tendsto (fun n => ∫⁻ x, R n x {i | 20*radius n ≤ loss i} ∂sampleLaw base n)
      atTop (𝓝 0) :=
  fun ht => (show 0 < ENNReal.ofReal (1/4) by positivity).not_ge
    (ge_of_tendsto ht (eventually_le_adaptive_failure R hR 20))

end NonparametricBayes.BitModel
