/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Mixture.LogRate

/-! # The extra weight in comparison with the evidence
Used for Ascolani (2026), arXiv:2606.29109v1, equation (9), PDF p. 7, and Proposition 1 of the supplement. The prior probability that the mixing measure is close to the true one at the scale `(log n/n)^(1/2)`, but has an extra weight of at least `n^(-1/2+γ)`, is negligible in comparison with the lower bound for the evidence. Here `0 < γ ≤ 1/4` and `D ≥ 1`, and the prior mass `m` times the center's probability of the balls around the true atoms must be less than `γ`.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology
namespace NonparametricBayes.ExtraRate
open StickMixture MixtureGeometry CellMasses ExtraWeight LogRate

universe v
variable {E : Type v} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
variable {K : ℕ} {a : Fin (K+1) → E} {w : Fin (K+1) → ℝ} {δ : ℝ} {Θ : Set E} {m : ℝ≥0} {G : Measure E} [IsProbabilityMeasure G] {q M : ℝ} {D : ℕ}

/-- **The extra weight is negligible.** The prior probability of closeness at the scale `A*(log n/n)^(1/2)` together with an extra weight of at least `n^(-(1/2-γ))` is of smaller order than `n^(-(K+m+(K+1)D)/2)`. -/
theorem extra_rate [NullSingletonClass G] (hm : 0 < m) (hΘ : ∀ᵐ x ∂G, x ∈ Θ) (hG : Base G a δ q M D) (hd : ∀ j k, j ≠ k → Disjoint (Metric.ball (a j) δ) (Metric.ball (a k) δ)) (hδ : 0 < δ) (hw : ∀ k, 0 < w k) (hw₁ : ∑ k, w k = 1) (hD : 1 ≤ D)
    {γ : ℝ} (hγ : 0 < γ) (hγ₁ : γ ≤ 1/4) (hs : (m : ℝ)*(1-G.real (outside a δ)) < γ) {A : ℝ} (hA : 0 < A) :
    Tendsto (fun n : ℕ => ENNReal.ofReal ((n : ℝ)^(((K : ℝ)+m+(K+1)*D)/2))*sticks m G {z | Close (mixing z : Measure E) a w δ (scale A n) ∧ (n : ℝ)^(-(1/2-γ)) ≤ remainder z (K+1)}) atTop (𝓝 0) := by
  have hm' : (0 : ℝ) < m := NNReal.coe_pos.mpr hm
  have hq := hG.lower_pos
  have hM := hG.upper_pos
  obtain ⟨c,hc,hcw⟩ : ∃ c > 0, ∀ k, 4*c ≤ w k := by
    refine ⟨Finset.univ.inf' ⟨0,Finset.mem_univ 0⟩ w/4,div_pos ((Finset.lt_inf'_iff _).mpr fun k _ => hw k) (by norm_num),fun k => ?_⟩
    rw [mul_div_cancel₀ _ (by norm_num)]
    exact Finset.inf'_le _ (Finset.mem_univ k)
  obtain ⟨C,hC,t₀,ht₀,hbox⟩ :=
      exists_box_prior hm G hd (fun k => ((ENNReal.ofReal_pos.mpr hq).trans_le (hG.lower k)).ne') hw
        hw₁
  set p := (K : ℝ)+m+(K+1)*D with hp
  have hp₀ : 0 < p := by positivity
  set b := Real.log ((m+1)/m) with hb
  have hb₀ : 0 < b := Real.log_pos ((one_lt_div hm').mpr (by linarith))
  set κ := (p/2+2)/b with hκ
  have hκ₀ : 0 < κ := by positivity
  let N : ℕ → ℕ := fun n => ⌈κ*Real.log n⌉₊
  have oN : Order (fun n => (N n : ℝ)) 0 := by
    have h₁ := ((order_const hκ₀.le).mul order_log).add (by simpa using order_const zero_le_one)
    rw [add_zero] at h₁
    exact h₁.of_le (Eventually.of_forall fun n => Nat.cast_nonneg _) (Eventually.of_forall fun n => (Nat.ceil_lt_add_one (mul_nonneg hκ₀.le (Real.log_natCast_nonneg n))).le)
  have oe := scale_order hA.le
  have oρ := order_power (1/2-γ)
  have oρ' : Order (fun n => ((n : ℝ)^(-(1/2-γ)))⁻¹) (-(1/2-γ)) := by
    have h₁ : (fun n : ℕ => ((n : ℝ)^(-(1/2-γ)))⁻¹) = fun n : ℕ => (n : ℝ)^(-(-(1/2-γ))) := funext fun n => by rw [Real.rpow_neg (Nat.cast_nonneg n) (-(1/2-γ))]
    rw [h₁]
    exact order_power _
  -- the tail of the sticks
  have oT : Order (fun n => ((m : ℝ)/(m+1))^N n*(scale A n)⁻¹) (p/2+2+-(1/2)) := by
    refine Order.mul ((order_power (p/2+2)).of_le (Eventually.of_forall fun n => by positivity) ?_) (scale_inv_order hA)
    filter_upwards [eventually_gt_atTop 0] with n hn
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    have h₁ : (m : ℝ)/(m+1) = Real.exp (-b) := by rw [Real.exp_neg,hb,Real.exp_log (by positivity),inv_div]
    rw [h₁,← Real.exp_natCast_mul,Real.rpow_def_of_pos hn']
    refine Real.exp_le_exp.mpr ?_
    have h₂ : κ*Real.log n ≤ N n := Nat.le_ceil _
    have h₃ : κ*b = p/2+2 := div_mul_cancel₀ _ hb₀.ne'
    calc (N n : ℝ)*(-b) ≤ κ*Real.log n*(-b) := mul_le_mul_of_nonpos_right h₂ (by linarith)
      _ = Real.log n*(-(κ*b)) := by ring
      _ = _ := by rw [h₃]
  -- the main term
  have o₁ : Order (fun n => (N n : ℝ)*scale A n) (0+1/2) := oN.mul oe
  have o₂ := (((order_const (show 0 ≤ M*((1+δ)/c)^D/q by positivity)).mul (o₁.pow D)).pow (K+1))
  have hG₁ : G.real (outside a δ) ≤ 1 := measureReal_le_one
  have o₃ := (order_const hC.le).mul (oe.rpow (r := (m : ℝ)*G.real (outside a δ)+K) (by positivity))
  have o₄ := (oN.pow (K+1)).mul (o₂.mul o₃)
  have o₅ : Order (fun n => Real.sqrt (4*N n*scale A n/(n : ℝ)^(-(1/2-γ)))) (γ/2) := by
    have h₁ := (((order_const (show (0 : ℝ) ≤ 4 by norm_num)).mul o₁).mul oρ').sqrt
    have h₂ : (0+(0+1/2)+-(1/2-γ))/2 = γ/2 := by ring
    rw [h₂] at h₁
    simpa only [div_eq_mul_inv,mul_assoc] using h₁
  have hD' : (1 : ℝ) ≤ D := by exact_mod_cast hD
  have o₆ : Order (fun n => ((K : ℝ)+1)*(N n*(M/q*Real.sqrt (4*N n*scale A n/(n : ℝ)^(-(1/2-γ)))^D)+(n : ℝ)^(-(1/2-γ))/c)) (γ/2) := by
    have h₁ := (oN.mul ((order_const (show 0 ≤ M/q by positivity)).mul (o₅.pow D))).mono (t := γ/2) (by nlinarith)
    have h₂ := (oρ.mul (order_const (inv_nonneg.mpr hc.le))).mono (t := γ/2) (by linarith)
    have h₃ := (order_const (show (0 : ℝ) ≤ K+1 by positivity)).mul (h₁.add h₂)
    rw [zero_add] at h₃
    simpa only [div_eq_mul_inv] using h₃
  have o₇ := o₆.mul o₄
  have t₁ := oT.tendsto (t := p/2) (by linarith)
  have t₂ := o₇.tendsto (t := p/2) (by
    rw [hp]
    push_cast
    nlinarith)
  have t₃ : Tendsto (fun n : ℕ => ((K+2 : ℕ) : ℝ≥0∞)*(ENNReal.ofReal ((n : ℝ)^(p/2))*ENNReal.ofReal (((m : ℝ)/(m+1))^N n*(scale A n)⁻¹))+
      ENNReal.ofReal ((n : ℝ)^(p/2))*ENNReal.ofReal (((K : ℝ)+1)*(N n*(M/q*Real.sqrt (4*N n*scale A n/(n : ℝ)^(-(1/2-γ)))^D)+(n : ℝ)^(-(1/2-γ))/c)*((N n : ℝ)^(K+1)*((M*((1+δ)/c)^D/q*(N n*scale A n)^D)^(K+1)*(C*scale A n^((m : ℝ)*G.real (outside a δ)+K)))))) atTop (𝓝 0) := by
    have h₁ := (ENNReal.Tendsto.const_mul t₁ (Or.inr (ENNReal.natCast_ne_top (K+2)))).add t₂
    rwa [mul_zero,add_zero] at h₁
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds t₃ (Eventually.of_forall fun _ => zero_le) ?_
  have oq : Order (fun n => 8*(scale A n*((n : ℝ)^(-(1/2-γ)))⁻¹)) γ := by
    have h₁ := (order_const (show (0 : ℝ) ≤ 8 by norm_num)).mul (oe.mul oρ')
    have h₂ : 0+(1/2+-(1/2-γ)) = γ := by ring
    rwa [h₂] at h₁
  filter_upwards
      [oe.eventually_le (by norm_num) ht₀,oq.eventually_le hγ one_pos,
        oρ.eventually_le (by linarith) hc,eventually_one_le_log,eventually_gt_atTop 0] with n h₁ h₂
          h₃ h₄ hn
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have he : 0 < scale A n := mul_pos hA (Real.sqrt_pos.mpr (div_pos (by linarith) hn'))
  have hρ : 0 < (n : ℝ)^(-(1/2-γ)) := by positivity
  have hN : 0 < N n := Nat.ceil_pos.mpr (mul_pos hκ₀ (by linarith))
  have h₅ : 8*scale A n ≤ (n : ℝ)^(-(1/2-γ)) := by
    rw [← mul_assoc,← div_eq_mul_inv,div_le_one hρ] at h₂
    exact h₂
  have h₆ := extra_prior hm hΘ hG hd hδ hc hcw he h₅ h₃ hN
  have h₇ : sticks m G {z | scale A n < remainder z (N n)} ≤ ENNReal.ofReal (((m : ℝ)/(m+1))^N n*(scale A n)⁻¹) := by
    have := isProbabilityMeasure_sticks G hm
    refine (measure_mono (show {z | scale A n < remainder z (N n)} ⊆ {z | scale A n ≤ remainder z (N n)} from
      fun z (hz : scale A n < remainder z (N n)) => hz.le)).trans ?_
    rw [← ENNReal.ofReal_toReal (measure_ne_top (sticks m G) {z | scale A n ≤ remainder z (N n)}),← div_eq_mul_inv]
    exact ENNReal.ofReal_le_ofReal (measureReal_sticks_le G hm he (N n))
  have h₈ := hbox _ ⟨he,h₁⟩
  refine (mul_le_mul_right (h₆.trans (add_le_add (mul_le_mul_right h₇ _) (mul_le_mul_right (mul_le_mul_right (mul_le_mul_right h₈ _) _) _))) _).trans (le_of_eq ?_)
  have hN' : (((N n)^(K+1) : ℕ) : ℝ≥0∞) = ENNReal.ofReal ((N n : ℝ)^(K+1)) := by
    rw [← ENNReal.ofReal_natCast]
    push_cast
    rfl
  have hN₁ : (0 : ℝ) < N n := by exact_mod_cast hN
  rw [hN',mul_add,← ENNReal.ofReal_mul (by positivity),← ENNReal.ofReal_mul (by positivity),← ENNReal.ofReal_mul (by positivity)]
  congr 1
  rw [← mul_assoc,← mul_assoc,mul_comm (ENNReal.ofReal _) ((K+2 : ℕ) : ℝ≥0∞)]

end NonparametricBayes.ExtraRate
end
