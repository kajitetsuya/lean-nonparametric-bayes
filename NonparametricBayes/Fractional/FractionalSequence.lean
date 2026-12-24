/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Fractional.PowerPrices

/-! # Exact polynomial rates without a logarithmic loss
Agapiou, Castillo, and Egels, arXiv:2606.20480v2, Theorem 1, PDF p. 6. The fixed multiplier is chosen
from a finite information inequality. The optimization includes
the matching case and both strict smoothness regimes.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Classical
namespace NonparametricBayes.TemperedPosterior

open HeavyTailedSeries
open scoped Topology
attribute [local instance] scale_probability productPrior_prob direct_markov array_markov posterior_markov

variable {b α β p C L V ρ : ℝ} {H : Measure ℝ} [IsProbabilityMeasure H] {g : ℕ → ℝ}

def scaleRate (α b p : ℝ) (n : ℕ) := (dimension α b p n)^(-b)

/-- The product prior whose coordinates are scaled copies of `H`, with scales `freq i ^ (-(1/2 +
α))`. -/
def polynomialPrior (H : Measure ℝ) (α : ℝ) := productPrior H (fun i => powerScale α (freq i))

theorem polynomial_probability (H : Measure ℝ) [IsProbabilityMeasure H] (α : ℝ) (i) :
    IsProbabilityMeasure (polynomialPrior H α i) := scale_probability H _

attribute [local instance] polynomial_probability

theorem balance_power (hb : 0 < b) (ha : b ≤ α) (hp : 0 < p) {n : ℝ} (hn : 0 < n) :
    let x := dimension α b p n
    x^(1+p*(α-b)) = n*x^(-(2*b)) := by
  intro x
  have hx : 0 < x := by unfold x dimension effective;positivity
  have he : 0 < 2*complexity α b p+2*0+1 := by have := dim_pos hb ha hp;positivity
  have hi : x^(2*complexity α b p+2*0+1) = n := by
    unfold x dimension effective
    rw [← rpow_mul hn.le,one_div_mul_cancel he.ne',rpow_one]
  conv_rhs => lhs;rw [← hi]
  rw [← rpow_add hx]
  unfold complexity
  congr 1;ring

theorem scale_information (hb : 0 < b) (ha : b ≤ α) (hp : 0 < p) :
    Tendsto (fun n : ℕ => n*(scaleRate α b p n)^2) atTop atTop := by
  have h := effective_top (dim_pos hb ha hp) (le_refl 0)
  have hv : 0 ≤ p*(α-b) := mul_nonneg hp.le (sub_nonneg.mpr ha)
  refine ((tendsto_rpow_atTop (by positivity : 0 < 1+p*(α-b))).comp h).congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  have he := balance_power hb ha hp (by positivity : 0 < (n:ℝ))
  change dimension α b p n ^ (1+p*(α-b)) = _
  have hx : 0 < dimension α b p n := by unfold dimension effective;positivity
  rw [he,scaleRate,← rpow_mul_natCast hx.le]
  push_cast
  rw [show -b*2 = -(2*b) by ring]

theorem polynomial_price (hf : LowerDensity H C p) (hc : 0 ≤ C)
    (hp : 0 < p) (hl : 0 ≤ L) (hb : 0 < b) (ha : b ≤ α)
    (hr : 0 < ρ) (hu : ρ < 1) (hv : 0 ≤ V) (hm : moment H 2 ≤ ENNReal.ofReal V)
    (hg : Hyper g b L) {n : ℕ} (hn : 0 < n) :
    Pays (polynomialPrior H α) ρ n g (costBound C p L α b ρ V * (n*(scaleRate α b p n)^2)) := by
  let J := cutoff (complexity α b p) 0 n
  obtain ⟨hj,_,hx,hh⟩ := cutoff_bounds (dim_pos hb ha hp) (le_refl 0) hn
  have h₀ : 1 ≤ (J:ℝ) := by exact_mod_cast show 1 ≤ J from hj
  have ht : 0 < dimension α b p n := by unfold dimension effective;positivity
  have hhead (i) (hi : i < J) := head_mass hf hc hb ha hl hr hu n i
    (show freq i ≤ (J:ℝ) by simpa [freq] using (Nat.cast_le (α := ℝ)).mpr (show i+1 ≤ J from hi)) (hg i)
  have hc' := second_prefix (J := J) (H := fun _ => H) (v := fun _ => V)
    (σ := fun i => powerScale α (freq i)) (g := g) hj hr hu hb
    (by positivity : 0 ≤ V+L^2) hhead (head_sum hb ha hj n C p L ρ)
    (fun i _ => ⟨hv,hm,high_energy ha hv hl (freq_ge i) (hg i)⟩)
  intro j
  refine le_trans (e_mono (neg_le_neg ?_)) (hc' j)
  rw [scaleRate,← rpow_mul_natCast ht.le,show -b*((2:ℕ):ℝ) = -(2*b) by push_cast;ring]
  exact price_at_cut hc hp hl hb ha hr hu hv ht (by positivity)
    (balance_power hb ha hp (by positivity)) h₀ hx hh

theorem polynomial_limit (hf : LowerDensity H C p) (hc : 0 ≤ C)
    (hp : 0 < p) (hl : 0 ≤ L) (hb : 0 < b) (ha : b ≤ α)
    (hr : 0 < ρ) (hu : ρ < 1) (hv : 0 ≤ V) (hm : moment H 2 ≤ ENNReal.ofReal V)
    (hg : Hyper g b L) {B : ℝ} (hB : 0 < B)
    (hcost : 2*costBound C p L α b ρ V < benefit ρ*B^2) :
    Tendsto (fun n => ∫⁻ y, posterior (polynomialPrior H α) ρ n y
      {f | ENNReal.ofReal (B*scaleRate α b p n) < sequenceDistance g f} ∂directData n g)
      atTop (𝓝 0) := by
  refine norm_limit hr hu (b := fun n => costBound C p L α b ρ V * (n*(scaleRate α b p n)^2))
    ?_ ?_ ?_
  · exact (eventually_gt_atTop (0:ℕ)).mono fun _ h =>
      polynomial_price hf hc hp hl hb ha hr hu hv hm hg h
  · exact .of_forall fun n => by unfold scaleRate dimension effective;positivity
  refine ((scale_information hb ha hp).const_mul_atTop (sub_pos.mpr hcost)).congr fun n => ?_
  ring

end NonparametricBayes.TemperedPosterior
