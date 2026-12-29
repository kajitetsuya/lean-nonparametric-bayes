/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.PolyaTree.PowerDepth
public import NonparametricBayes.PolyaTree.ProfileSum
public import NonparametricBayes.PolyaTree.CastilloShapes

/-! # Matching the shape profile to the empirical cutoff
Castillo (2017), (12)–(13), p. 2080 and pp. 2091–2092.
The logarithmic schedule has a factor j+1 in the squared
profile. At the boundary this is comparable to log n.
-/
@[expose] public section
noncomputable section
open Real Filter Set
open scoped Topology
namespace NonparametricBayes

variable {d D B : ℝ} {s : ℕ → ℝ} {k n : ℕ}

theorem ProfileCut.of_squared (hd : 0 < d) (hD : D = 2/d^2)
    (hs : ∀ j, 0 ≤ s j) (hB : 0 < B)
    (hl : ∀ j ≤ k, D^j * (s j)^2 ≤ B*n)
    (hu : ∀ j > k, (n:ℝ) ≤ B*(D^j * (s j)^2)) :
    ProfileCut d s (√B) n k := by
  have he (j : ℕ) : D^j = ((√2)^j)^2/(d^j)^2 := by
    rw [hD,div_pow,← pow_mul d,mul_comm 2 j,pow_mul,← pow_mul (√2),mul_comm j 2,pow_mul,
      Real.sq_sqrt zero_le_two]
  constructor
  · intro j hj
    have ht := hl j hj
    rw [he,div_mul_eq_mul_div,div_le_iff₀ (by positivity)] at ht
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,mul_pow,mul_pow,sq_sqrt hB.le,sq_sqrt (Nat.cast_nonneg n)]
    exact ht
  intro j hj
  have ht := hu j hj
  rw [he,div_mul_eq_mul_div,← mul_div_assoc,le_div_iff₀ (by positivity)] at ht
  have hj' := hs j
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,sq_sqrt (Nat.cast_nonneg n),mul_pow,mul_pow,sq_sqrt hB.le,mul_assoc B]
  exact ht

theorem eventually_profileCut_pureDepth {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, ProfileCut ((2:ℝ)^(-δ)) (fun _ => 1) 1 n (pureDepth δ n) := by
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hi (j) := powerDepth_iff (depthBase_gt hδ) (by exact_mod_cast hn : (1:ℝ) ≤ n) j
  conv => arg 3; rw [← sqrt_one]
  refine ProfileCut.of_squared (dyadic_decay_mem_Ioo hδ).1 (depthBase_eq δ)
    (fun _ => zero_le_one) zero_lt_one ?_ ?_
  · intro j hj
    simpa only [one_pow,mul_one,one_mul] using (hi j).mp hj
  intro j hj
  simpa only [one_pow,mul_one,one_mul] using (lt_of_not_ge (mt (hi j).mpr hj.not_ge)).le

def depthCost (D : ℝ) := max ((log D)⁻¹+1) (2*log D)

theorem depthCost_pos (hD : 1 < D) : 0 < depthCost D :=
  lt_of_lt_of_le (mul_pos zero_lt_two (log_pos hD)) (le_max_right _ _)

theorem pow_le_depthCost_mul (hD : 1 < D) (hn : 0 < (n:ℝ)) (hl : 1 ≤ log n)
    (hx : 1 ≤ (n:ℝ)/log n) (j : ℕ) (hj : j ≤ powerDepth D (n/log n)) :
    D^j * (j+1:ℝ) ≤ depthCost D*n := by
  have hd := log_pos hD
  have hv := zero_lt_one.trans hD
  have ht := (powerDepth_iff hD hx j).mp hj
  have he := log_le_log (by positivity) (ht.trans (div_le_self hn.le hl))
  rw [log_pow] at he
  have hb : (j+1:ℝ) ≤ depthCost D*log n := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_left _ _) (zero_le_one.trans hl))
    rw [add_mul,one_mul,inv_mul_eq_div]
    exact add_le_add ((le_div_iff₀ hd).mpr he) hl
  have hl' := zero_lt_one.trans_le hl
  have hm := mul_le_mul_of_nonneg_left ((le_div_iff₀ hl').mp ht) (depthCost_pos hD).le
  exact (mul_le_mul_of_nonneg_left hb (by positivity)).trans (by linarith)

theorem le_depthCost (hD : 1 < D) (hn : 0 < (n:ℝ)) (hl : 1 ≤ log n)
    (hx : 1 ≤ (n:ℝ)/log n) (hs : log (log n) ≤ log n/2)
    (j : ℕ) (hj : powerDepth D (n/log n) < j) :
    (n:ℝ) ≤ depthCost D*(D^j*(j+1:ℝ)) := by
  have hd := log_pos hD
  have hv := zero_lt_one.trans hD
  have hl' := zero_lt_one.trans_le hl
  have ht := lt_of_not_ge (mt (powerDepth_iff hD hx j).mpr hj.not_ge)
  have he := log_le_log (by positivity) ht.le
  rw [log_div hn.ne' hl'.ne',log_pow] at he
  have hb : log n ≤ depthCost D*(j+1:ℝ) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))
    linarith
  refine ((div_le_iff₀ hl').mp ht.le).trans ?_
  exact (mul_le_mul_of_nonneg_left hb (by positivity)).trans_eq (by ring)

theorem eventually_profileCut_logDepth {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, ProfileCut ((2:ℝ)^(-δ)) (fun j => √(j+1:ℝ))
      (√(depthCost (depthBase δ))) n (logDepth δ n) := by
  have ht := tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have hh := isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp ht
  filter_upwards [ht.eventually (eventually_ge_atTop 1),tendsto_div_log_atTop.eventually
    (eventually_ge_atTop 1),hh.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1/2)),
    eventually_gt_atTop 0] with n hl hx hu hn
  change 1 ≤ log n at hl
  change log (log n)/log n < 1/2 at hu
  rw [div_lt_iff₀ (zero_lt_one.trans_le hl)] at hu
  have hp : 0 < (n:ℝ) := by exact_mod_cast hn
  have hD := depthBase_gt hδ
  refine ProfileCut.of_squared (dyadic_decay_mem_Ioo hδ).1 (depthBase_eq δ) (fun _ => sqrt_nonneg _)
    (depthCost_pos hD) ?_ ?_
  · intro j hj
    rw [sq_sqrt (by positivity)]
    exact pow_le_depthCost_mul hD hp hl hx j hj
  intro j hj
  rw [sq_sqrt (by positivity)]
  exact le_depthCost hD hp hl hx (by linarith) j hj

end NonparametricBayes
