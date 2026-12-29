/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.GaussianProcess.ScaleEscape
public import NonparametricBayes.Mixture.PowerLogRate

/-! # The entropy price of a random inverse length scale
GV (2017), Theorem 11.57(ii), p. 345. In dimension one, for
a squared exponential covariance and an exponential mixing
law, an inflation by less than half a logarithmic power is
insufficient for the nearly parametric radii on p. 345.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal Topology
namespace NonparametricBayes

theorem entropy_price_le {L t H C p : ℝ} (hl : 1 ≤ L) (ht : 8 ≤ t) (hp : 0 ≤ p)
    (hg : 8192*(C^2+1) ≤ L^(1-2*p)) (hu : H ≤ C^2*t*(L^p)^2) :
    8*(H+log 2) ≤ t*(L/1024) := by
  have hl' := zero_lt_one.trans_le hl
  have ht' : 0 < t := by linarith
  have h₁ := one_le_rpow hl hp
  have h₂ : 1 ≤ (L^p)^2 := by nlinarith
  have he : L^(1-2*p)*(L^p)^2 = L := by
    rw [← rpow_mul_natCast hl'.le,← rpow_add hl']
    norm_num
    rw [show 1-2*p+p*2 = 1 by ring,rpow_one]
  have hh := mul_le_mul_of_nonneg_right hg (sq_nonneg (L^p))
  rw [he] at hh
  linarith [mul_le_mul_of_nonneg_right hh ht'.le,
    mul_le_mul_of_nonneg_left h₂ ht'.le,log_le_sub_one_of_pos zero_lt_two]

theorem entropy_price_eventually {p : ℝ} (hp : p < 1/2) (C : ℝ) :
    ∀ᶠ n : ℕ in atTop, 1 ≤ log n ∧ 8192*(C^2+1) ≤ (log n)^(1-2*p) := by
  have ht := tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  exact (ht.eventually (eventually_ge_atTop 1)).and
    (((tendsto_rpow_atTop (by linarith : 0 < 1-2*p)).comp ht).eventually (eventually_ge_atTop _))

theorem box_resolution {n : ℕ} {r : ℝ} (hn : 1 ≤ log n)
    (hr : 0 < r) (h : boxConstant*r ≤ mixingRadius n) :
    boxConstant*r ≤ 1 ∧ log n/1024 ≤ -log (boxConstant*r) := by
  have hp : 0 < (n:ℝ) := by
    by_contra! hh
    have he := le_antisymm hh (Nat.cast_nonneg n)
    rw [he,log_zero] at hn
    linarith
  have hu := log_le_log (mul_pos boxConstant_pos hr) h
  rw [mixingRadius,log_rpow hp] at hu
  exact ⟨(log_nonpos_iff (mul_pos boxConstant_pos hr).le).mp (by linarith),by linarith⟩

variable {Ω E : Type*} [MeasurableSpace Ω] [PseudoMetricSpace E]
    {P : Measure Ω} [IsProbabilityMeasure P] {W : ℝ → Ω → ℝ}

def MixedSieve (P : Measure Ω) (X : ℝ × Ω → E) (n : ℕ) (r t : ℝ) :=
  ∃ (S : Set E) (F : Finset E), MeasurableSet (X ⁻¹' S) ∧
    (∀ x ∈ S, ∃ y ∈ F, dist y x ≤ r) ∧ (F.card:ℝ) ≤ exp (n*r^2) ∧
    (expMeasure 1).prod P (X ⁻¹' S)ᶜ ≤ ENNReal.ofReal (exp (-(4*t)))

theorem SquaredExpField.eventually_not_mixedSieve_sieve (h : SquaredExpField P W)
    (u : E → Icc (0:ℝ) 1 → ℝ) (hu : ∀ x y i, |u x i - u y i| ≤ dist y x)
    (X : ℝ × Ω → E) (hx : ∀ a, ∀ᵐ ω ∂P, ∀ t, u (X (a,ω)) t = W (a*(t:ℝ)) ω)
    {r t : ℕ → ℝ} {C p : ℝ} (hp : 0 ≤ p) (hp' : p < 1/2)
    (hr : ∀ᶠ n in atTop, 0 < r n ∧ boxConstant*r n ≤ mixingRadius n)
    (ht : ∀ᶠ n in atTop, 8 ≤ t n)
    (he : ∀ᶠ n in atTop, n*(r n)^2 ≤ C^2*t n*((log n)^p)^2) :
    ∀ᶠ n in atTop, ¬MixedSieve P X n (r n) (t n) := by
  filter_upwards [entropy_price_eventually hp' C,hr,ht,he] with n hn hr' ht' he'
  rintro ⟨S,F,hs,hf,hF,hP⟩
  have hk : 0 < ⌊t n/4⌋₊ := Nat.floor_pos.mpr (by linarith)
  have hkt : 4*(⌊t n/4⌋₊:ℝ) ≤ t n := by linarith [Nat.floor_le (by linarith : 0 ≤ t n/4)]
  have hv := h.sieve_tradeoff_lt u hu X hx hs hk (by linarith : 1 ≤ t n) hkt hr'.1 F hf hF hP
  obtain ⟨h₁,h₂⟩ := box_resolution hn.1 hr'.1 hr'.2
  exact (neg_log_boxConstant_lt ht' hr'.1 h₁ hv).not_ge
    ((entropy_price_le hn.1 ht' hp hn.2 he').trans
      (mul_le_mul_of_nonneg_left h₂ (by linarith)))

theorem SquaredExpField.eventually_not_mixedSieve_sq (h : SquaredExpField P W)
    (u : E → Icc (0:ℝ) 1 → ℝ) (hu : ∀ x y i, |u x i - u y i| ≤ dist y x)
    (X : ℝ × Ω → E) (hx : ∀ a, ∀ᵐ ω ∂P, ∀ t, u (X (a,ω)) t = W (a*(t:ℝ)) ω)
    {r w : ℕ → ℝ} {C B p : ℝ} (hc : 0 < C) (_hb : 0 < B) (hp : 0 ≤ p) (hp' : p < 1/2)
    (hw : ∀ᶠ n in atTop, 0 < w n ∧ w n ≤ B*powerLogRate (1/2) 1 n)
    (hr : ∀ᶠ n in atTop, 0 < r n ∧ r n ≤ C*w n*(log n)^p)
    (ht : ∀ᶠ n : ℕ in atTop, 8 ≤ n*(w n)^2) :
    ∀ᶠ n in atTop, ¬MixedSieve P X n (r n) (n*(w n)^2) := by
  refine h.eventually_not_mixedSieve_sieve u hu X hx (C := C) hp hp' ?_ ht ?_
  · filter_upwards [hw,hr,eventually_gt_atTop 1,
      eventually_powerLogRate_le_mixingRadius (by norm_num : (1:ℝ)/1024 < 1/2) (1+p)
        (boxConstant*C*B)]
      with n hn hi hn' he
    have hl := log_pos (show (1:ℝ) < n by exact_mod_cast hn')
    have hu' := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hn.2 hc.le)
      (rpow_nonneg hl.le p)
    refine ⟨hi.1,(mul_le_mul_of_nonneg_left (hi.2.trans hu') boxConstant_pos.le).trans ?_⟩
    refine le_trans ?_ he
    rw [powerLogRate,powerLogRate,rpow_add hl]
    exact le_of_eq (by ring)
  filter_upwards [hr] with n hn
  exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hn.1.le hn.2 2)
    (Nat.cast_nonneg _)).trans_eq (by ring)

end NonparametricBayes
