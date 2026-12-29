/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Coverage.CoreBias

/-! # Uniform exclusion at the printed inflation rate
Szabó, van der Vaart, and van Zanten, arXiv:1310.4489v5, Theorem 3.1, PDF pp. 7–8. The implicit multiplicative constant can be arbitrary and the inflation need not be bounded away from zero.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Classical
namespace NonparametricBayes.AdaptiveCredibleBall

open HeavyTailedSeries (effective)
open WhiteNoise (standard)
open scoped Topology
variable {I : Type*} {l : Filter I} {ρ L : I → ℝ} {p β B M u : ℝ}

theorem eventually_two_lt_corePrice (hp : 0 ≤ p) (hb : 0 < β) (hB : 0 < B) (hM : 0 < M)
    (hu : u ∈ Ioo (0:ℝ) 1) (hr : Tendsto ρ l atTop)
    {D : ℝ} (_hD : 0 < D) (hL : ∀ᶠ j in l, |L j| ≤ D*√M*(ρ j)^(allowance β p)) :
    ∀ᶠ j in l, 2*((L j)^2*radiusPrice B β u+8*B) < corePrice B β*M*(ρ j)^(span β p) := by
  obtain ⟨hx,hy⟩ := allowance_pos_and_two_mul_allowance_lt_span hb hp
  have hd := radiusPrice_pos hB hb hu
  have hc := mul_pos (corePrice_pos hB β) hM
  have ht := ((tendsto_rpow_atTop (sub_pos.mpr hy)).comp hr).const_mul_atTop hc
  filter_upwards [hr.eventually (eventually_ge_atTop 1),hL,ht.eventually
    (eventually_gt_atTop (2*((D*√M)^2*radiusPrice B β u+8*B)))] with j hj hl he
  have hv := zero_lt_one.trans_le hj
  have hf := pow_le_pow_left₀ (abs_nonneg _) hl 2
  rw [sq_abs,mul_pow,← rpow_mul_natCast hv.le,show allowance β p*(↑(2:ℕ):ℝ) =
    2*allowance β p by push_cast;ring] at hf
  have hg := one_le_rpow hj (show 0 ≤ 2*allowance β p by positivity)
  have h₁ := mul_lt_mul_of_pos_right he (zero_lt_one.trans_le hg)
  simp only [Function.comp_apply,mul_assoc,← rpow_add hv,sub_add_cancel] at h₁
  linarith only [h₁,mul_le_mul_of_nonneg_right hf hd.le,mul_le_mul_of_nonneg_left hg hB.le]

variable {k t : Seq} {n r A U : ℝ} {K : ℕ}

theorem measure_experiment_coverage_le (h : mild k p B) (hn : 1 ≤ n) (hb : 0 < β)
    (ht : rectangle β M t) (hm : 0 < M) (hc : M*chargePrice B ≤ tolerance B/4)
    (hg : gap t r (effective β p n)) (hr : 1 ≤ r) (he : r^2 ≤ effective β p n)
    (hd : 4 ≤ effective (β+1/8) p n) (hl : 1 ≤ log (effective (β+1/8) p n))
    (hA : liftBy β r (effective β p n) ≤ A)
    (h₀ : core t M β (effective β p n)) (hu : u ∈ Ioo (0:ℝ) 1)
    (hk : (K:ℝ) ≤ effective (β+1/8) p n)
    (hL : 2*(U^2*radiusPrice B β u+8*B) < corePrice B β*M*r^(span β p))
    {f : Seq → ℝ} (hf : rule k n A f) :
    experiment k (noise n) t (coverage k t n u U f) ≤
      2*errorProb B n p (liftBy β r (effective β p n)) (tolerance B) +
        standard ℕ (balanced K)ᶜ := by
  have hh := hd.trans (dimension_anti hb.le h.1 hn (by linarith : β ≤ β+1/8))
  have hT : 1 < effective β p n := by linarith
  have ha := hb.le.trans (lift_bounds hr hT he β).1
  rw [← (measurePreserving_readings k t (zero_lt_one.trans_le hn)).map_eq,
    Measure.map_apply (measurePreserving_readings k t (zero_lt_one.trans_le hn)).measurable
      (coverage_measurable _ _ _ _ hu hf.1)]
  refine le_trans (measure_mono ?_) ((measure_union_le _ _).trans
    (add_le_add (measure_standard_le h hn ha (rect_summable ht hb))
      (le_refl (standard ℕ (balanced K)ᶜ))))
  intro z hz
  by_cases hy : z ∈ goodScore k t n p B (liftBy β r (effective β p n))
  · have ht' := liftBy_le h hn hb ht hm.le hc hg hr he hd hl hA hy (hf.2 _ hy.1)
    exact Or.inr fun hw => notMem_region h hn hb hm hr hh he h₀ hu ht' hw hk hL hz
  exact Or.inl hy

end NonparametricBayes.AdaptiveCredibleBall
