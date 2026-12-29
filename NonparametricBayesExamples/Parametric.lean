/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayesExamples.CoinWitness
public import NonparametricBayes.Contraction.NullPrior

/-! # Parametric-rate contraction for every interior Bernoulli truth
Application of the refined testing principle of GV (2017), Theorem 8.11,
pp. 200–202. The global example in Examples.Interior loses a logarithm.
The uniform prior, the full closed sieve, and the experiment are unchanged.
-/
@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology
namespace NonparametricBayes.Examples
open Hellinger

/-- A fixed budget works on every sufficiently distant band. -/
theorem coin_test_band {a p v c : ℝ} (ha : 0 < a) (hp : 2*a ≤ p) (hq : 2*a ≤ 1-p)
    {N : ℕ} (hn : 800 ≤ N*a) (he : (N:ℝ)+1 ≤ Real.exp v)
    (hc : c*v = 1/288)
    {n j : ℕ} (hn' : 0 < n) (hj : 0 < j) :
    HasTestCover (flips n p) (flips n)
      (band (Icc 0 1) (fun x => |p-x|) (j*coinRadius n)) v (6*c*v*j^2) := by
  let t := (j:ℝ)*coinRadius n
  have ht : 0 < t := mul_pos (by positivity) (coinRadius_pos hn')
  have hd := coin_band_cells ha hp hq ht hn he
  refine hasTestCover_iid_band (P := coin p) (M := Measure.count) (n := n) coin
    (fun _ _ => rfl) (absolutelyContinuous_count _) (fun _ _ => absolutelyContinuous_count _)
      (by positivity) ?_ hd ?_
  · have hu : (n:ℝ)*t^2 = (j:ℝ)^2 := by
      unfold t
      rw [mul_pow, mul_left_comm, coinRadius_information hn', mul_one]
    rw [mul_assoc 6 c v, hc]
    linarith
  intro x hx
  have h₁ := coin_sq_lower (p := p) ⟨by linarith, by linarith⟩ hx.1
  have h₂ := pow_le_pow_left₀ ht.le (show t ≤ |p-x| from hx.2.1.le) 2
  linarith

/-- The 1/√n rate for any reverse disintegration of the full prior and
experiment. The assertion quantifies over all diverging multipliers. -/
theorem coin_parametric_of_posterior {p : ℝ} (hp : p ∈ Ioo (0:ℝ) 1)
    {R : ∀ n : ℕ, Kernel (Fin n → Bool) ℝ} [∀ n, IsMarkovKernel (R n)]
    (hR : ∀ n, IsPosterior uniformPrior (flips n) (R n)) :
    Contracts atTop (fun n => flips n p) R (fun _ θ => ENNReal.ofReal |p-θ|)
      (fun n => ENNReal.ofReal (coinRadius n)) := by
  let a := min (p/2) ((1-p)/2)
  have ha : 0 < a := lt_min (half_pos hp.1) (half_pos (sub_pos.mpr hp.2))
  have h₁ : 2*a ≤ p := by linarith [show a ≤ p/2 from min_le_left _ _]
  have h₂ : 2*a ≤ 1-p := by linarith [show a ≤ (1-p)/2 from min_le_right _ _]
  obtain ⟨N,hN⟩ := exists_nat_gt (800/a)
  have hn : 800 ≤ (N:ℝ)*a := ((div_lt_iff₀ ha).mp hN).le
  obtain ⟨v,hv⟩ := exists_gt (max (N:ℝ) (max (klUpperCoeff a⁻¹ * (2/a))
    (variationUpperCoeff a⁻¹ 2 * (2/a))))
  obtain ⟨hv',hk,hvar⟩ := (show (N:ℝ) < v ∧ klUpperCoeff a⁻¹ * (2/a) < v ∧
      variationUpperCoeff a⁻¹ 2 * (2/a) < v by simpa only [max_lt_iff] using hv)
  have hv₀ := (Nat.cast_nonneg N).trans_lt hv'
  have he := (add_le_add_left hv'.le 1).trans (Real.add_one_le_exp v)
  let c := (1/288)/v
  have hc : 0 < c := by unfold c; positivity
  have hcv : c*v = 1/288 := div_mul_cancel₀ _ hv₀.ne'
  let W := fun n => Icc p (p + coinRadius n)
  have hw : ∀ᶠ n in atTop, 0 < n ∧ coinRadius n ≤ a ∧
      uniformPrior (W n) = ENNReal.ofReal (coinRadius n) := by
    filter_upwards [eventually_gt_atTop 0,coinRadius_tendsto.eventually (gt_mem_nhds ha)]
      with n h hn'
    exact ⟨h,hn'.le,coin_witness_mass hp.1.le (by linarith)⟩
  have hoff : Rejects atTop (fun n => flips n p) R (fun _ => (Icc (0:ℝ) 1)ᶜ) := by
    apply rejects_prior_null hR
    filter_upwards [hw] with n h
    refine ⟨measurableSet_Icc.compl,by simp [uniformPrior, Measure.restrict_apply
      measurableSet_Icc.compl],?_⟩
    apply ne_of_gt
    refine lt_of_lt_of_le (show 0 < uniformPrior (W n) from h.2.2.symm ▸
      ENNReal.ofReal_pos.mpr (coinRadius_pos h.1)) (measure_mono ?_)
    intro θ hθ
    obtain ⟨hf,_⟩ := coin_local_witness ha h₁ h₂ hk hvar h.1 h.2.1 hθ
    exact absolutelyContinuous_finiteKL hf
  refine contracts_of_local_bands hR (fun _ θ => |p-θ|) (fun _ => by fun_prop)
    (fun _ => Icc 0 1) (fun _ => measurableSet_Icc) hoff hc hv₀
    ((eventually_gt_atTop 0).mono (fun _ h => coinRadius_pos h))
    (v := fun _ => v) (.of_forall fun _ => le_rfl) 384 ?_
  filter_upwards [hw] with n h
  refine ⟨W n,measurableSet_Icc,?_,fun _ hθ => coin_local_witness ha h₁ h₂ hk hvar
    h.1 h.2.1 hθ,fun j hj => coin_test_band ha h₁ h₂ hn he hcv h.1 (by omega),?_⟩
  · rw [h.2.2]
    exact ENNReal.ofReal_pos.mpr (coinRadius_pos h.1)
  intro j hj
  rw [show 3*c*v*(j:ℝ)^2 = (j:ℝ)^2/96 by rw [mul_assoc 3 c v,hcv]; ring]
  exact coin_band_mass hp.1.le (by linarith [h.2.1]) (coinRadius_pos h.1) j hj

theorem coin_interior_parametric {p : ℝ} (hp : p ∈ Ioo (0:ℝ) 1) :
    Contracts atTop (fun n => flips n p) (fun n => posterior (flips n) uniformPrior)
      (fun _ θ => ENNReal.ofReal |p-θ|)
      (fun n => ENNReal.ofReal ((Real.sqrt n)⁻¹)) :=
  coin_parametric_of_posterior hp fun _ => isPosterior_canonical

end NonparametricBayes.Examples
