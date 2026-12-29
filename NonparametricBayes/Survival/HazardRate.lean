/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import NonparametricBayes.Survival.HazardDonsker
import NonparametricBayes.Survival.HazardContraction
import NonparametricBayes.Survival.ScoreLaplace

/-! # The supremum-norm rate for step hazard rates
Theorem 4 (a) of Castillo and van der Pas, arXiv:2005.02889v3, p. 12 of the PDF, for the Haar basis. The logarithm of the true hazard rate is Hölder continuous with an exponent β of at most one, which is the largest regularity that the Haar basis can use. The posterior law contracts to the true hazard rate in the supremum norm at the rate (16) of the paper.
-/
open MeasureTheory ProbabilityTheory EmpiricalProcess Set Filter unitInterval
open scoped ENNReal Topology
noncomputable section
namespace NonparametricBayes.HazardRate
open DyadicMean HaarDensity HaarBias HazardExpansion HazardScore HazardPath PosteriorMass HazardBounds HazardLevels HazardSupremum ScoreLaplace HazardContraction RiskProcess

/-- The rate (16) for the regularity β, the sample size n, and the cutoff L. -/
def rate (β : ℝ) (n L : ℕ) : ℝ := √((L : ℝ)*2^L/n)+(2 : ℝ)^(-(β*L))

theorem rate_pos (β : ℝ) (n L : ℕ) : 0 < rate β n L := add_pos_of_nonneg_of_pos (Real.sqrt_nonneg _) (Real.rpow_pos_of_pos two_pos _)

/-- The conditions on the prior laws, the true hazard rate, and the cutoffs L n. The hazard rates are step functions on the dyadic cells of depth L n + 1. -/
structure Setting {Θ : ℕ → Type*} [∀ n, MeasurableSpace (Θ n)] (Pi : ∀ n, Measure (Θ n)) (lam : ∀ n, Θ n → ℝ → ℝ) (A : ∀ n, Set (Θ n)) (L : ℕ → ℕ) (l₀ m : ℝ → ℝ) (c C M D E β : ℝ) (ε : ℕ → ℝ) : Prop where
  regular : Regular m c C
  measurable_true : Measurable l₀
  integrable_true : Integrable l₀ unit
  nonneg_true : ∀ x, 0 ≤ l₀ x
  positive : ∀ x ∈ Ioc (0 : ℝ) 1, 0 < l₀ x
  bound_nonneg : 0 ≤ M
  bound : ∀ x ∈ Ioc (0 : ℝ) 1, l₀ x ≤ M
  exponent_pos : 0 < β
  exponent_le : β ≤ 1
  holder_nonneg : 0 ≤ D
  holder : ∀ x ∈ Ioc (0 : ℝ) 1, ∀ y ∈ Ioc (0 : ℝ) 1, |Real.log (l₀ y)-Real.log (l₀ x)| ≤ D*|y-x|^β
  prior_ne_zero : ∀ n, Pi n ≠ 0
  measurable : ∀ n, Measurable (Function.uncurry (lam n))
  integrable : ∀ n θ, Integrable (lam n θ) unit
  pos : ∀ n θ x, 0 < lam n θ x
  step : ∀ n θ, IsStep (L n+1) (lam n θ)
  measurable_close : ∀ n, MeasurableSet (A n)
  close : ∀ n, ∀ θ ∈ A n, ∫ x, |lam n θ x-l₀ x| ∂unit ≤ ε n
  rate_nonneg : ∀ n, 0 ≤ ε n
  constant_nonneg : 0 ≤ E
  rate_le : ∀ᶠ n in atTop, ε n ≤ E*rate β n (L n)
  cutoff : Tendsto L atTop atTop
  small : Tendsto (fun n : ℕ => (L n : ℝ)*2^(L n)/n) atTop (𝓝 0)

/-- The conditions (P1) and (T) of the paper, in probability under the law P of an observation. -/
structure Conditions {Θ : ℕ → Type*} [∀ n, MeasurableSpace (Θ n)] (P : Measure (ℝ × Bool)) (Pi : ∀ n, Measure (Θ n)) (lam : ∀ n, Θ n → ℝ → ℝ) (A : ∀ n, Set (Θ n)) (L : ℕ → ℕ) (m : ℝ → ℝ) (R : ℝ) : Prop where
  close : ∀ η : ℝ, 0 < η → Tendsto (fun n => (Measure.pi fun _ : Fin n => P) {d | posterior (Pi n) unit d (lam n) (A n) < ENNReal.ofReal (1-η)}) atTop (𝓝 0)
  shift_nonneg : 0 ≤ R
  shift : Tendsto (fun n => (Measure.pi fun _ : Fin n => P) {d | ∃ w : List Bool, w.length < L n+1 ∧ ∃ t : ℝ, |t| ≤ Real.log n ∧ ENNReal.ofReal (Real.exp (R*(1+t^2))) < fullRatio (Pi n) (A n) unit d (lam n) (direction (L n+1) m (haar w)) t}) atTop (𝓝 0)

variable {Θ : ℕ → Type*} [∀ n, MeasurableSpace (Θ n)] {Pi : ∀ n, Measure (Θ n)} {lam : ∀ n, Θ n → ℝ → ℝ} {A : ∀ n, Set (Θ n)} {L : ℕ → ℕ} {l₀ m : ℝ → ℝ} {c C M D E β R : ℝ} {ε : ℕ → ℝ} {P : Measure (ℝ × Bool)}

theorem exp_diff_le {a b s : ℝ} (ha : Real.exp a ≤ s) (hb : Real.exp b ≤ s) :
    |Real.exp a-Real.exp b| ≤ s*|a-b| := by
  have key {x y : ℝ} (hxy : x ≤ y) (hy : Real.exp y ≤ s) : |Real.exp x-Real.exp y| ≤ s*|x-y| := by
    rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr hxy)),abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr hxy)]
    have h₁ := Real.add_one_le_exp (x-y)
    have h₂ : Real.exp x = Real.exp y*Real.exp (x-y) := by rw [← Real.exp_add]; congr 1; ring
    have h₃ := Real.exp_pos y
    have h₄ := mul_le_mul_of_nonneg_left h₁ h₃.le
    have h₅ := mul_le_mul_of_nonneg_right hy (sub_nonneg.mpr hxy)
    rw [h₂]
    linarith
  rcases le_total a b with h | h
  · exact key h hb
  · rw [abs_sub_comm,abs_sub_comm a b]
    exact key h ha

/-- The approximation error of the true hazard rate on the cells. -/
theorem Setting.oscillation_le (h : Setting Pi lam A L l₀ m c C M D E β ε) (n : ℕ) :
    ∀ x ∈ Ioc (0 : ℝ) 1, ∀ y ∈ cell (L n+1) x, |l₀ y-l₀ x| ≤ M*D*rate β n (L n) := by
  intro x hx y hy
  have hy' := cell_unit_le hx hy
  have e (z : ℝ) (hz : z ∈ Ioc (0 : ℝ) 1) : Real.exp (Real.log (l₀ z)) = l₀ z := Real.exp_log (h.positive z hz)
  have h₁ :=
      exp_diff_le (s := M) (a := Real.log (l₀ y)) (b := Real.log (l₀ x))
        ((e y hy').trans_le (h.bound y hy')) ((e x hx).trans_le (h.bound x hx))
  rw [e y hy',e x hx] at h₁
  have h₂ : |y-x|^β ≤ rate β n (L n) := by
    have h₃ : |y-x| ≤ (2 : ℝ)^(-(L n : ℝ)) := by
      refine (dist_cell_le hy).trans ?_
      rw [Real.rpow_neg zero_le_two,Real.rpow_natCast]
      exact inv_anti₀ (by positivity) (pow_le_pow_right₀ one_le_two (Nat.le_succ _))
    refine (Real.rpow_le_rpow (abs_nonneg _) h₃ h.exponent_pos.le).trans ?_
    rw [← Real.rpow_mul zero_le_two,show -(L n : ℝ)*β = -(β*L n) by ring]
    exact le_add_of_nonneg_left (Real.sqrt_nonneg _)
  calc |l₀ y-l₀ x| ≤ M*(D*|y-x|^β) := h₁.trans (mul_le_mul_of_nonneg_left (h.holder x hx y hy') h.bound_nonneg)
    _ ≤ M*(D*rate β n (L n)) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h₂ h.holder_nonneg) h.bound_nonneg
    _ = _ := by ring

theorem Setting.rate_tendsto (h : Setting Pi lam A L l₀ m c C M D E β ε) : Tendsto (fun n => rate β n (L n)) atTop (𝓝 0) := by
  have h₁ : Tendsto (fun n : ℕ => √((L n : ℝ)*2^(L n)/n)) atTop (𝓝 0) := by simpa using h.small.sqrt
  have h₂ : Tendsto (fun n => (2 : ℝ)^(-(β*L n))) atTop (𝓝 0) := by
    have h₃ : Tendsto (fun n => -(β*(L n : ℝ))) atTop atBot := tendsto_neg_atTop_atBot.comp ((tendsto_natCast_atTop_atTop.comp h.cutoff).const_mul_atTop h.exponent_pos)
    have h₄ : (fun n => (2 : ℝ)^(-(β*(L n : ℝ)))) = fun n => Real.exp (Real.log 2*(-(β*(L n : ℝ)))) := funext fun n => Real.rpow_def_of_pos two_pos _
    rw [h₄]
    exact Real.tendsto_exp_atBot.comp (h₃.const_mul_atBot (Real.log_pos one_lt_two))
  have h₅ := h₁.add h₂
  rw [add_zero] at h₅
  exact h₅

/-- The scale of the last level relative to the rate. -/
theorem level_scale_le {n l : ℕ} (hn : 0 < n) (hl : 1 ≤ l) (β : ℝ) : √(((l+1 : ℕ) : ℝ)*2^(l+1)) ≤
    2*rate β n l*√(n : ℝ) := by
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hl' : (1 : ℝ) ≤ l := by exact_mod_cast hl
  have h₁ : ((l+1 : ℕ) : ℝ)*2^(l+1) ≤ 2^2*((l : ℝ)*2^l/n*n) := by
    rw [div_mul_cancel₀ _ hn'.ne',pow_succ]
    push_cast
    have := mul_le_mul_of_nonneg_right hl' (by positivity : (0 : ℝ) ≤ 2^l)
    nlinarith
  refine (Real.sqrt_le_sqrt h₁).trans ?_
  rw [Real.sqrt_mul (by positivity),Real.sqrt_sq zero_le_two,Real.sqrt_mul (by positivity),mul_assoc]
  refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _)) zero_le_two
  exact le_add_of_nonneg_right (Real.rpow_nonneg zero_le_two _)

/-- The constant of the iteration. -/
def rateConstant (c C M D E δ R : ℝ) : ℝ := M*D+E+(6*(Real.exp (1/c)*(M*(c⁻¹)^2)+2*(R+1)+(δ/c+Real.exp (1/c)*(c⁻¹)^2)+2)+E*(C/c^2))+1

/-- The bound for one step of the iteration. -/
theorem rate_add_meanBound_le_rateConstant {n l : ℕ} (hn : 0 < n) (hl : 1 ≤ l) (hc : 0 < c)
    (hC : 0 ≤ C) (hM : 0 ≤ M) (hD : 0 ≤ D) (hE : 0 ≤ E) {δ : ℝ} (hδ : 0 ≤ δ) (hR : 0 ≤ R)
      {e t Z v : ℝ} (he : e ≤ E*rate β n l) (ht : 1 ≤ t) (hZ : Z/√(n : ℝ) ≤ t*rate β n l)
        (hv : 0 ≤ v) :
    M*D*rate β n l+e+(t*meanBound n (l+1) c C M e δ 1 (R+1) v+Z/√(n : ℝ)) ≤ t*rateConstant c C M D E δ R*rate β n l*(1+v) := by
  have hr : 0 < √(n : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)
  set ρ := rate β n l
  have hρ : 0 < ρ := rate_pos β n l
  have ht₀ : 0 < t := by linarith
  let a : ℝ := Real.exp (1/c)*(M*(c⁻¹)^2)+2*(R+1)
  let b : ℝ := δ/c+Real.exp (1/c)*(c⁻¹)^2
  have ha : 0 ≤ a := by positivity
  have hb : 0 ≤ b := by positivity
  have e₁ : boundConstant c M v δ 1 (R+1) = a+b*v := by
    simp only [boundConstant,a,b]
    ring
  have hs := level_scale_le hn hl β
  have m₁ : meanBound n (l+1) c C M e δ 1 (R+1) v ≤ (6*(a+b+2)+E*(C/c^2))*ρ*(1+v) := by
    have p₁ : 0 ≤ 3*(a+b*v+2) := by positivity
    have h₁ : 3*(a+b*v+2)*√(((l+1 : ℕ) : ℝ)*2^(l+1))/√(n : ℝ) ≤ 6*(a+b*v+2)*ρ := by
      rw [div_le_iff₀ hr]
      have := mul_le_mul_of_nonneg_left hs p₁
      linarith
    have h₂ : biasRate n (l+1) c C e*2^(l+1)/√(n : ℝ) = e*(C/c^2) := by
      rw [biasRate]
      field_simp
    have h₃ : e*(C/c^2) ≤ E*(C/c^2)*ρ := by
      have := mul_le_mul_of_nonneg_right he (by positivity : 0 ≤ C/c^2)
      linarith
    rw [meanBound,add_div,e₁,h₂]
    refine (add_le_add h₁ h₃).trans ?_
    have q₁ : 0 ≤ ρ*(6*(a+2)*v+6*b) := by positivity
    have q₂ : 0 ≤ E*(C/c^2)*ρ*v := by positivity
    linarith
  have m₂ := mul_le_mul_of_nonneg_left m₁ ht₀.le
  have w₁ : M*D*ρ+e ≤ t*((M*D+E)*ρ*(1+v)) := by
    have p₂ : 0 ≤ (M*D+E)*ρ := by positivity
    have p₃ : (M*D+E)*ρ ≤ t*((M*D+E)*ρ) := le_mul_of_one_le_left p₂ ht
    have p₄ : 0 ≤ t*((M*D+E)*ρ)*v := by positivity
    linarith
  have w₂ : t*ρ ≤ t*(ρ*(1+v)) := by
    have : 0 ≤ t*(ρ*v) := by positivity
    linarith
  have e₂ : t*rateConstant c C M D E δ R*ρ*(1+v) = t*((M*D+E)*ρ*(1+v))+(t*((6*(a+b+2)+E*(C/c^2))*ρ*(1+v))+t*(ρ*(1+v))) := by
    simp only [rateConstant,a,b]
    ring
  rw [e₂]
  linarith

/-- The mean of the scores at the scale of the rate gives a bound in probability. -/
theorem scores_likely_le [IsProbabilityMeasure P] {S : ℝ} {n l : ℕ} (hn : 0 < n) (hl : 1 ≤ l)
    (hP : Compensated P unit l₀) (h : Regular m c C) (hl₀ : Integrable l₀ unit) (hp : ∀ x, 0 ≤ l₀ x)
      (hM₀ : 0 ≤ M) (hM : ∀ x ∈ Ioc (0 : ℝ) 1, l₀ x ≤ M) (hS₀ : 0 ≤ S)
        (hS : ((l+1 : ℕ) : ℝ)*2^(l+1) ≤ S^2*n) (β : ℝ) {t : ℝ} (ht : 0 < t) :
    (Measure.pi fun _ : Fin n => P) {d | t*rate β n l < weighted (scoreLevels (l+1) l₀ m d) (l+1)/√(n : ℝ)} ≤ ENNReal.ofReal (6*(scoreConstant c M S+2)/t) := by
  have hr : 0 < √(n : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)
  have hρ := rate_pos β n l
  have hU := scoreConstant_nonneg (c := c) (S := S) hM₀
  have hw : 0 < t*rate β n l*√(n : ℝ) := by positivity
  have ms : Measurable fun d : Fin n → ℝ × Bool => weighted (scoreLevels (l+1) l₀ m d) (l+1) := by
    unfold weighted
    exact Finset.measurable_fun_sum _ fun k _ => (TentTail.measurable_levelMax (X := fun w d => scoreLevels (l+1) l₀ m d w) (measurable_scoreLevels h hl₀ hp) k).const_mul _
  refine (measure_mono fun d hd => ?_).trans
      ((meas_ge_le_lintegral_div ms.ennreal_ofReal.aemeasurable (ENNReal.ofReal_pos.mpr hw).ne'
        ENNReal.ofReal_ne_top).trans
          ((ENNReal.div_le_div_right (scores_mean_le (S := S) hn hP h hl₀ hp hM₀ hM hS₀ hS) _).trans
            ?_))
  · exact ENNReal.ofReal_le_ofReal ((lt_div_iff₀ hr).mp hd).le
  · rw [← ENNReal.ofReal_div_of_pos hw]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [div_le_div_iff₀ hw ht]
    have := mul_le_mul_of_nonneg_left (level_scale_le hn hl β)
        (by positivity : 0 ≤ 3*(scoreConstant c M S+2)*t)
    linarith

/-- For fixed data that satisfy the conditions, the posterior mass outside the ball is small. -/
theorem mass_le (h : Setting Pi lam A L l₀ m c C M D E β ε) (hR : 0 ≤ R) {n : ℕ} (hn : 0 < n)
    (hl : 1 ≤ L n) (hε : ε n ≤ E*rate β n (L n)) (hS : ((L n+1 : ℕ) : ℝ)*2^(L n+1) ≤ 1^2*n)
      {d : Fin n → ℝ × Bool} {δ : ℝ} (hd : ∀ x, √(n : ℝ)*|atRisk d x-m x| ≤ δ)
    (hT : ∀ w : List Bool, w.length < L n+1 → ∀ t : ℝ, |t| = √(w.length+1 : ℝ) → fullRatio (Pi n) (A n) unit d (lam n) (direction (L n+1) m (haar w)) t ≤ ENNReal.ofReal (Real.exp (R*(1+t^2)))) (hf : total (Pi n) univ unit d (lam n) ≠ ⊤)
    {t a : ℝ} (ht : 1 ≤ t) (hZ : weighted (scoreLevels (L n+1) l₀ m d) (L n+1)/√(n : ℝ) ≤ t*rate β n (L n)) (ha : 0 ≤ a) (hA : posterior (Pi n) unit d (lam n) (A n)ᶜ ≤ ENNReal.ofReal a) (J : ℕ) {κ : ℝ} (hκ : J*(a+1/t)+a ≤ κ) (hκ' : κ ≤ 1/2)
    (hq : 2*(t*rateConstant c C M D E δ R*rate β n (L n)) ≤ 1) {r : ℝ} (hr : 2*(t*rateConstant c C M D E δ R*rate β n (L n))+(2*(t*rateConstant c C M D E δ R*rate β n (L n)))^J*(2^(L n+1)*ε n+M*D*rate β n (L n)) ≤ r) :
    posterior (Pi n) unit d (lam n) {θ | ∃ x ∈ Ioc (0 : ℝ) 1, r < |lam n θ x-l₀ x|} ≤ ENNReal.ofReal κ := by
  have hρ := rate_pos β n (L n)
  have hc := h.regular.lower_pos
  have hC := h.regular.constant_nonneg
  have hM := h.bound_nonneg
  have hD := h.holder_nonneg
  have hE := h.constant_nonneg
  have hδ : 0 ≤ δ := (mul_nonneg (Real.sqrt_nonneg _) (abs_nonneg _)).trans (hd 0)
  have ht₀ : 0 < t := by linarith
  have hQ : 0 ≤ rateConstant c C M D E δ R := by
    unfold rateConstant
    positivity
  have hF : Frame (L n+1) (Pi n) (A n) d (lam n) l₀ m c C M (ε n) δ 1 R :=
    ⟨hn,h.regular,h.measurable_true,h.integrable_true,hM,h.bound,h.measurable_close n,h.measurable n,h.integrable n,h.pos n,h.step n,h.close n,h.rate_nonneg n,hd,zero_le_one,hS,hR,hT,HazardScheme.total_ne_zero (h.prior_ne_zero n) (h.measurable n) d,hf⟩
  have hb₀ : 0 ≤ M*D*rate β n (L n) := by positivity
  have hq₀ : 0 ≤ t*rateConstant c C M D E δ R*rate β n (L n) := by positivity
  have hm : (J : ℝ≥0∞)*(posterior (Pi n) unit d (lam n) (A n)ᶜ+ENNReal.ofReal (1/t))+posterior (Pi n) unit d (lam n) (A n)ᶜ ≤ ENNReal.ofReal κ := by
    refine (add_le_add (mul_le_mul' le_rfl (add_le_add hA le_rfl)) hA).trans ?_
    rw [← ENNReal.ofReal_add ha (by positivity),← ENNReal.ofReal_natCast,← ENNReal.ofReal_mul (Nat.cast_nonneg J),← ENNReal.ofReal_add (by positivity) ha]
    exact ENNReal.ofReal_le_ofReal hκ
  have hh : ENNReal.ofReal κ ≤ 2⁻¹ := by
    refine (ENNReal.ofReal_le_ofReal hκ').trans (le_of_eq ?_)
    rw [one_div,ENNReal.ofReal_inv_of_pos two_pos,ENNReal.ofReal_ofNat]
  obtain ⟨A',-,-,hu,hm'⟩ :=
      hF.exists_iterate hb₀ (h.oscillation_le n) ht₀ hq₀
        (fun v hv => rate_add_meanBound_le_rateConstant hn hl hc hC hM hD hE hδ hR hε ht hZ hv) J
          (hm.trans hh)
  refine (measure_mono (t := A'ᶜ) fun θ hθ hθ' => ?_).trans (hm'.trans hm)
  obtain ⟨x,hx,hx'⟩ := hθ
  have h₁ := (hu θ hθ' x hx).trans ((Frame.radii_le hq₀ hq (add_nonneg (mul_nonneg (by positivity) (h.rate_nonneg n)) hb₀) J).trans hr)
  exact absurd hx' (not_lt.mpr h₁)

theorem eventually_index_le {f : ℕ → ℝ≥0∞} (h : Tendsto f atTop (𝓝 0)) {ρ : ℝ≥0∞} (hρ : 0 < ρ) :
    ∀ᶠ n in atTop, f n ≤ ρ := h.eventually (ge_mem_nhds hρ)

/-- Castillo and van der Pas, Theorem 4 (a), for the Haar basis and a law of an observation with the compensator of the hazard rate. A power of the rate compensates the growth of the number of cells. -/
theorem contraction [IsProbabilityMeasure P] (hs : ∀ᵐ z ∂P, z.1 ∈ Icc (0 : ℝ) 1) (hP : Compensated P unit l₀) (h : Setting Pi lam A L l₀ (riskMean P) c C M D E β ε) (hc : Conditions P Pi lam A L (riskMean P) R) {J : ℕ} {G : ℝ} (hJ : ∀ᶠ n in atTop, rate β n (L n)^J*2^(L n) ≤ G)
    {Mn : ℕ → ℝ} (hMn : Tendsto Mn atTop atTop) {η : ℝ} (hη : 0 < η) :
    Tendsto (fun n => (Measure.pi fun _ : Fin n => P) {d | ENNReal.ofReal η < posterior (Pi n) unit d (lam n) {θ | ∃ x ∈ Ioc (0 : ℝ) 1, Mn n*rate β n (L n) < |lam n θ x-l₀ x|}}) atTop (𝓝 0) := by
  refine ENNReal.tendsto_nhds_zero.mpr fun ρ₀ hρ₀ => ?_
  obtain ⟨r,hr,hr'⟩ : ∃ r : ℝ, 0 < r ∧ ENNReal.ofReal (riskConstant/r) ≤ ρ₀/2 := by
    have h₁ : Tendsto (fun r : ℝ => ENNReal.ofReal (riskConstant/r)) atTop (𝓝 0) := by
      have := (ENNReal.continuous_ofReal.tendsto 0).comp (tendsto_const_nhds (x := riskConstant).div_atTop tendsto_id)
      rw [ENNReal.ofReal_zero] at this
      exact this
    exact ((eventually_gt_atTop 0).and (h₁.eventually (ge_mem_nhds (ENNReal.half_pos hρ₀.ne')))).exists
  let Q : ℝ := rateConstant c C M D E r R
  have hcp := h.regular.lower_pos
  have hC := h.regular.constant_nonneg
  have hM := h.bound_nonneg
  have hD := h.holder_nonneg
  have hE := h.constant_nonneg
  have hR := hc.shift_nonneg
  have hQ : 1 ≤ Q := by
    have : 0 ≤ M*D+E+(6*(Real.exp (1/c)*(M*(c⁻¹)^2)+2*(R+1)+(r/c+Real.exp (1/c)*(c⁻¹)^2)+2)+E*(C/c^2)) := by positivity
    change 1 ≤ rateConstant c C M D E r R
    unfold rateConstant
    linarith
  have hQ₀ : 0 < Q := by linarith
  let κ : ℝ := min η (1/2)
  have hκ : 0 < κ := lt_min hη (by norm_num)
  let a : ℝ := κ/(2*(2*J+1))
  have ha : 0 < a := by positivity
  let t : ℕ → ℝ := fun n => min (Mn n/(4*Q)) (√(rate β n (L n)))⁻¹
  have hrate := h.rate_tendsto
  have hsr : Tendsto (fun n => √(rate β n (L n))) atTop (𝓝 0) := by simpa using hrate.sqrt
  have ht : Tendsto t atTop atTop := by
    refine tendsto_atTop.mpr fun b => ?_
    have h₁ : Tendsto (fun n => Mn n/(4*Q)) atTop atTop := hMn.atTop_div_const (by positivity)
    have h₂ : Tendsto (fun n => (√(rate β n (L n)))⁻¹) atTop atTop := tendsto_inv_nhdsGT_zero.comp (tendsto_nhdsWithin_iff.mpr ⟨hsr,Eventually.of_forall fun n => Real.sqrt_pos.mpr (rate_pos β n (L n))⟩)
    filter_upwards [h₁.eventually_ge_atTop b,h₂.eventually_ge_atTop b] with n h₁ h₂
    exact le_min h₁ h₂
  have hscale : ∀ᶠ n : ℕ in atTop, ((L n+1 : ℕ) : ℝ)*2^(L n+1) ≤ 1^2*n := by
    filter_upwards [hrate.eventually (ge_mem_nhds (by norm_num : (0 : ℝ) < 1/2)),eventually_gt_atTop 0,h.cutoff.eventually_ge_atTop 1] with n h₁ h₂ h₃
    have h₄ := level_scale_le h₂ h₃ β
    have h₅ : 2*rate β n (L n)*√(n : ℝ) ≤ √(n : ℝ) := mul_le_of_le_one_left (Real.sqrt_nonneg _) (by linarith)
    rw [one_pow,one_mul]
    exact (Real.sqrt_le_sqrt_iff (Nat.cast_nonneg n)).mp (h₄.trans h₅)
  have hlog :=
      HazardDonsker.eventually_depth_log_le (K := fun n => L n+1) (S := 1) hscale
        (tendsto_atTop_mono (fun n => Nat.le_succ _) h.cutoff)
  let G' : ℝ := (2*Q)^(2*J)*(2*E*G+M*D)
  -- the probabilities of the exceptional events
  have t₁ := hc.close a ha
  have t₂ := hc.shift
  have t₃ : Tendsto (fun n => ENNReal.ofReal (6*(scoreConstant c M 1+2)/t n)) atTop (𝓝 0) := by
    have := (ENNReal.continuous_ofReal.tendsto 0).comp (tendsto_const_nhds (x := 6*(scoreConstant c M 1+2)).div_atTop ht)
    rw [ENNReal.ofReal_zero] at this
    exact this
  have t₄ := (t₁.add t₂).add t₃
  rw [add_zero,add_zero] at t₄
  filter_upwards
      [eventually_index_le t₄ (ENNReal.half_pos hρ₀.ne'),hJ,h.rate_le,hscale,hlog,
        eventually_gt_atTop 0,h.cutoff.eventually_ge_atTop 1,ht.eventually_ge_atTop
          1,ht.eventually_ge_atTop (4*J/κ),hsr.eventually
            (ge_mem_nhds (by positivity : 0 < 1/(2*Q))),hrate.eventually
              (ge_mem_nhds one_pos),hMn.eventually_ge_atTop (2*G'),hMn.eventually_ge_atTop 0] with n
                hp hJ hε hS hl hn hL ht₁ ht₂ hq hρ₁ hM₁ hM₂
  have hρ := rate_pos β n (L n)
  set ρ := rate β n (L n)
  have ht₀ : 0 < t n := by linarith
  let U : Set (Fin n → ℝ × Bool) := {d | ∃ x, r < √(n : ℝ)*|atRisk d x-riskMean P x|}
  let V₁ : Set (Fin n → ℝ × Bool) := {d | posterior (Pi n) unit d (lam n) (A n) < ENNReal.ofReal (1-a)}
  let V₂ : Set (Fin n → ℝ × Bool) := {d | ∃ w : List Bool, w.length < L n+1 ∧ ∃ t : ℝ, |t| ≤ Real.log n ∧ ENNReal.ofReal (Real.exp (R*(1+t^2))) < fullRatio (Pi n) (A n) unit d (lam n) (direction (L n+1) (riskMean P) (haar w)) t}
  let V₃ : Set (Fin n → ℝ × Bool) := {d | t n*ρ < weighted (scoreLevels (L n+1) l₀ (riskMean P) d) (L n+1)/√(n : ℝ)}
  have hsub : {d | ENNReal.ofReal η < posterior (Pi n) unit d (lam n) {θ | ∃ x ∈ Ioc (0 : ℝ) 1, Mn n*ρ < |lam n θ x-l₀ x|}} ⊆ U ∪ (V₁ ∪ V₂ ∪ V₃) := by
    intro d hd
    by_contra hn'
    simp only [mem_union,not_or] at hn'
    obtain ⟨u,⟨v₁,v₂⟩,v₃⟩ := hn'
    have u' : ∀ x, √(n : ℝ)*|atRisk d x-riskMean P x| ≤ r := fun x => not_lt.mp fun hx => u ⟨x,hx⟩
    have v₁' : ENNReal.ofReal (1-a) ≤ posterior (Pi n) unit d (lam n) (A n) := not_lt.mp v₁
    have v₃' : weighted (scoreLevels (L n+1) l₀ (riskMean P) d) (L n+1)/√(n : ℝ) ≤ t n*ρ := not_lt.mp v₃
    have a₁ : a ≤ 1/4 := by
      have : κ ≤ 1/2 := min_le_right _ _
      rw [div_le_iff₀ (by positivity)]
      have : (0 : ℝ) ≤ J := Nat.cast_nonneg J
      linarith
    have hf : total (Pi n) univ unit d (lam n) ≠ ⊤ := fun hT => by
      rw [posterior_apply (h.measurable_close _),hT,ENNReal.inv_top,zero_mul,nonpos_iff_eq_zero,ENNReal.ofReal_eq_zero] at v₁'
      linarith
    have hpr :=
        isProbabilityMeasure_posterior
          (HazardScheme.total_ne_zero (h.prior_ne_zero n) (h.measurable n) d) hf
    have hA : posterior (Pi n) unit d (lam n) (A n)ᶜ ≤ ENNReal.ofReal a := by
      rw [prob_compl_eq_one_sub (h.measurable_close n)]
      refine tsub_le_iff_right.mpr (le_trans (le_of_eq ?_) (add_le_add le_rfl v₁'))
      rw [← ENNReal.ofReal_add ha.le (by linarith),add_sub_cancel,ENNReal.ofReal_one]
    have hT : ∀ w : List Bool, w.length < L n+1 → ∀ s : ℝ, |s| = √(w.length+1 : ℝ) → fullRatio (Pi n) (A n) unit d (lam n) (direction (L n+1) (riskMean P) (haar w)) s ≤ ENNReal.ofReal (Real.exp (R*(1+s^2))) := fun w hw s hs => by
      refine not_lt.mp fun hx => v₂ ⟨w,hw,s,?_,hx⟩
      rw [hs]
      refine (Real.sqrt_le_sqrt ?_).trans hl
      exact_mod_cast hw
    have k₁ : ((2*J : ℕ) : ℝ)*(a+1/t n)+a ≤ κ := by
      have h₁ : (2*J+1)*a = κ/2 := by
        change (2*J+1)*(κ/(2*(2*J+1))) = κ/2
        have : (2*(J : ℝ)+1) ≠ 0 := by positivity
        field_simp
      have h₂ : 2*J*(1/t n) ≤ κ/2 := by
        rw [mul_one_div,div_le_iff₀ ht₀]
        rw [div_le_iff₀ hκ] at ht₂
        linarith
      push_cast
      linarith
    have k₂ : t n*ρ ≤ √ρ := by
      have h₁ : t n ≤ (√ρ)⁻¹ := min_le_right _ _
      have h₂ := mul_le_mul_of_nonneg_right h₁ hρ.le
      refine h₂.trans (le_of_eq ?_)
      have h₃ : √ρ ≠ 0 := (Real.sqrt_pos.mpr hρ).ne'
      rw [inv_mul_eq_iff_eq_mul₀ h₃,Real.mul_self_sqrt hρ.le]
    have k₃ : 2*(t n*Q*ρ) ≤ 2*Q*√ρ := by
      have := mul_le_mul_of_nonneg_left k₂ (by positivity : 0 ≤ 2*Q)
      linarith
    have k₄ : 2*(t n*Q*ρ) ≤ 1 := by
      refine k₃.trans ?_
      rw [le_div_iff₀ (by positivity)] at hq
      linarith
    have k₅ : 2*(t n*Q*ρ) ≤ Mn n*ρ/2 := by
      have h₁ : t n ≤ Mn n/(4*Q) := min_le_left _ _
      rw [le_div_iff₀ (by positivity)] at h₁
      have := mul_le_mul_of_nonneg_right h₁ hρ.le
      linarith
    have k₆ : (2*(t n*Q*ρ))^(2*J)*(2^(L n+1)*ε n+M*D*ρ) ≤ Mn n*ρ/2 := by
      have h₁ : (2*(t n*Q*ρ))^(2*J) ≤ (2*Q)^(2*J)*ρ^J := by
        refine (pow_le_pow_left₀ (by positivity) k₃ _).trans (le_of_eq ?_)
        rw [mul_pow,pow_mul (√ρ),Real.sq_sqrt hρ.le]
      have h₂ : 2^(L n+1)*ε n+M*D*ρ ≤ ρ*(2*E*2^(L n)+M*D) := by
        have := mul_le_mul_of_nonneg_left hε (by positivity : (0 : ℝ) ≤ 2^(L n+1))
        rw [pow_succ] at this ⊢
        linarith
      have h₃ : ρ^J*(2*E*2^(L n)+M*D) ≤ 2*E*G+M*D := by
        have s₁ := mul_le_mul_of_nonneg_left hJ (by positivity : 0 ≤ 2*E)
        have s₂ := mul_le_mul_of_nonneg_right (pow_le_one₀ (n := J) hρ.le hρ₁) (by positivity : 0 ≤ M*D)
        linarith
      have h₄ : 0 ≤ 2^(L n+1)*ε n+M*D*ρ := add_nonneg (mul_nonneg (by positivity) (h.rate_nonneg n)) (by positivity)
      calc (2*(t n*Q*ρ))^(2*J)*(2^(L n+1)*ε n+M*D*ρ) ≤ ((2*Q)^(2*J)*ρ^J)*(ρ*(2*E*2^(L n)+M*D)) := mul_le_mul h₁ h₂ h₄ (by positivity)
        _ = (2*Q)^(2*J)*ρ*(ρ^J*(2*E*2^(L n)+M*D)) := by ring
        _ ≤ (2*Q)^(2*J)*ρ*(2*E*G+M*D) := mul_le_mul_of_nonneg_left h₃ (by positivity)
        _ = G'*ρ := by
          simp only [G']
          ring
        _ ≤ Mn n*ρ/2 := by
          have := mul_le_mul_of_nonneg_right hM₁ hρ.le
          linarith
    have hb :=
        mass_le h hR hn hL hε hS u' hT hf ht₁ v₃' ha.le hA (2*J) k₁ (min_le_right _ _) k₄
          (r := Mn n*ρ) (by linarith [k₅,k₆])
    exact absurd hd (not_lt.mpr (hb.trans (ENNReal.ofReal_le_ofReal (min_le_left _ _))))
  refine (measure_mono hsub).trans ((measure_union_le _ _).trans ?_)
  have p₀ : (Measure.pi fun _ : Fin n => P) U ≤ ρ₀/2 := (risk_le zero_le_one hs hn hr).trans hr'
  have p₃ :=
      scores_likely_le hn hL hP h.regular h.integrable_true h.nonneg_true hM h.bound zero_le_one hS
        β ht₀
  have p₁ : (Measure.pi fun _ : Fin n => P) (V₁ ∪ V₂ ∪ V₃) ≤ ρ₀/2 := (measure_union_le _ _).trans ((add_le_add (measure_union_le _ _) p₃).trans hp)
  exact (add_le_add p₀ p₁).trans_eq (ENNReal.add_halves ρ₀)

/-- The cutoffs (10) of the paper satisfy the conditions of the theorem. Only the upper bound in (10) is necessary here, and the theorem also needs that the cutoffs tend to infinity. The exponent γ need not be the regularity β. -/
theorem cutoff_rate {β γ a : ℝ} (hβ : 0 < β) (hγ : 0 < γ) (ha : 0 < a) (hL : ∀ᶠ n : ℕ in atTop, (2 : ℝ)^(L n) ≤ a*((n : ℝ)/Real.log n)^(1/(1+2*γ))) :
    Tendsto (fun n : ℕ => (L n : ℝ)*2^(L n)/n) atTop (𝓝 0) ∧ ∃ (J : ℕ) (G : ℝ), ∀ᶠ n in atTop, rate β n (L n)^J*2^(L n) ≤ G := by
  set s : ℝ := 1/(1+2*γ)
  have hs₀ : 0 < s := by positivity
  have hs₁ : s < 1 := (div_lt_one (by positivity)).mpr (by linarith)
  have hlog : Tendsto (fun n : ℕ => Real.log n) atTop atTop := Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hx : Tendsto (fun n : ℕ => (n : ℝ)/Real.log n) atTop atTop := by
    have h₁ : Tendsto (fun x : ℝ => x/Real.log x) atTop atTop := by
      have h₂ := (Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero)
      have h₃ : Tendsto (fun x : ℝ => (Real.log x/x)⁻¹) atTop atTop := by
        refine tendsto_inv_nhdsGT_zero.comp (tendsto_nhdsWithin_iff.mpr ⟨h₂,?_⟩)
        filter_upwards [eventually_gt_atTop 1] with x hx
        exact div_pos (Real.log_pos hx) (by linarith)
      exact h₃.congr fun x => inv_div _ _
    exact h₁.comp tendsto_natCast_atTop_atTop
  have key : ∀ᶠ n : ℕ in atTop, (L n : ℝ)*2^(L n)/n ≤ 3*a*((n : ℝ)/Real.log n)^(-(1-s)) := by
    filter_upwards [hL,hlog.eventually_ge_atTop 1,hlog.eventually_ge_atTop (Real.log a),eventually_gt_atTop 0,hx.eventually_ge_atTop 1] with n h₁ h₂ h₃ h₄ h₅
    have hn : (0 : ℝ) < n := Nat.cast_pos.mpr h₄
    have hl : 0 < Real.log n := by linarith
    set x : ℝ := (n : ℝ)/Real.log n
    have x₀ : 0 < x := by linarith
    have xn : x ≤ n := div_le_self hn.le h₂
    have b₁ := Real.log_le_log (by positivity) h₁
    rw [Real.log_pow,Real.log_mul ha.ne' (Real.rpow_pos_of_pos x₀ _).ne',Real.log_rpow x₀] at b₁
    have b₂ : s*Real.log x ≤ Real.log n := (mul_le_of_le_one_left (Real.log_nonneg h₅) hs₁.le).trans (Real.log_le_log x₀ xn)
    have b₃ : (L n : ℝ) ≤ 3*Real.log n := by
      have := Real.log_two_gt_d9
      have : (0 : ℝ) ≤ L n := Nat.cast_nonneg _
      nlinarith
    have b₄ : (n : ℝ) = x*Real.log n := (div_mul_cancel₀ _ hl.ne').symm
    have b₅ : x^(-(1-s)) = x^s/x := by
      rw [show -(1-s) = s-1 by ring,Real.rpow_sub_one x₀.ne']
    rw [div_le_iff₀ hn]
    calc (L n : ℝ)*2^(L n) ≤ 3*Real.log n*(a*x^s) := mul_le_mul b₃ h₁ (by positivity) (by positivity)
      _ = 3*a*(x^s/x)*(x*Real.log n) := by field_simp
      _ = _ := by rw [b₅,← b₄]
  have hsmall : Tendsto (fun n : ℕ => (L n : ℝ)*2^(L n)/n) atTop (𝓝 0) := by
    have h₁ := ((tendsto_rpow_neg_atTop (sub_pos.mpr hs₁)).comp hx).const_mul (3*a)
    rw [mul_zero] at h₁
    exact squeeze_zero' (Eventually.of_forall fun n => by positivity) key h₁
  refine ⟨hsmall,?_⟩
  obtain ⟨J,hJ⟩ := exists_nat_ge (max (2*s/(1-s)) (1/β))
  have j₁ : 2*s ≤ J*(1-s) := (div_le_iff₀ (sub_pos.mpr hs₁)).mp ((le_max_left _ _).trans hJ)
  have j₂ : 1 ≤ J*β := (div_le_iff₀ hβ).mp ((le_max_right _ _).trans hJ)
  refine ⟨J,2^J*((√(3*a))^J*a+1),?_⟩
  filter_upwards [hL,key,hx.eventually_ge_atTop 1] with n h₁ h₂ h₃
  set x : ℝ := (n : ℝ)/Real.log n
  have x₀ : 0 < x := by linarith
  set u : ℝ := √((L n : ℝ)*2^(L n)/n)
  set v : ℝ := (2 : ℝ)^(-(β*L n))
  have hu : 0 ≤ u := Real.sqrt_nonneg _
  have hv : 0 ≤ v := Real.rpow_nonneg zero_le_two _
  have e₁ : (u+v)^J ≤ 2^J*(u^J+v^J) := by
    rcases le_total u v with huv | huv
    · calc (u+v)^J ≤ (2*v)^J := pow_le_pow_left₀ (by positivity) (by linarith) _
        _ = 2^J*v^J := mul_pow _ _ _
        _ ≤ _ := mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (by positivity)) (by positivity)
    · calc (u+v)^J ≤ (2*u)^J := pow_le_pow_left₀ (by positivity) (by linarith) _
        _ = 2^J*u^J := mul_pow _ _ _
        _ ≤ _ := mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity)) (by positivity)
  have e₂ : u^J*2^(L n) ≤ (√(3*a))^J*a := by
    have f₁ : u ≤ √(3*a)*x^(-((1-s)/2)) := by
      refine (Real.sqrt_le_sqrt h₂).trans (le_of_eq ?_)
      rw [Real.sqrt_mul (by positivity),Real.sqrt_eq_rpow (x^(-(1-s))),← Real.rpow_mul x₀.le]
      congr 2
      ring
    have f₂ : (x^(-((1-s)/2)))^J*x^s ≤ 1 := by
      rw [← Real.rpow_natCast,← Real.rpow_mul x₀.le,← Real.rpow_add x₀]
      refine Real.rpow_le_one_of_one_le_of_nonpos h₃ ?_
      linarith
    calc u^J*2^(L n) ≤ (√(3*a)*x^(-((1-s)/2)))^J*(a*x^s) := mul_le_mul (pow_le_pow_left₀ hu f₁ _) h₁ (by positivity) (by positivity)
      _ = (√(3*a))^J*a*((x^(-((1-s)/2)))^J*x^s) := by rw [mul_pow]; ring
      _ ≤ _ := mul_le_of_le_one_right (by positivity) f₂
  have e₃ : v^J*2^(L n) ≤ 1 := by
    have f₁ : v^J*2^(L n) = (2 : ℝ)^(-(β*L n)*J+L n) := by
      rw [Real.rpow_add two_pos,Real.rpow_mul zero_le_two,Real.rpow_natCast,Real.rpow_natCast]
    rw [f₁]
    refine Real.rpow_le_one_of_one_le_of_nonpos one_le_two ?_
    have := mul_le_mul_of_nonneg_right j₂ (Nat.cast_nonneg (L n) : (0 : ℝ) ≤ L n)
    linarith
  change (u+v)^J*2^(L n) ≤ _
  refine (mul_le_mul_of_nonneg_right e₁ (by positivity)).trans ?_
  have := mul_le_mul_of_nonneg_left (add_le_add e₂ e₃) (by positivity : (0 : ℝ) ≤ 2^J)
  linarith

/-- Castillo and van der Pas, Theorem 4 (a), for the Haar basis, in the model (M) with independent censoring and with the cutoffs (10). -/
theorem hazardRate_contraction_sup {F G : Measure ℝ} {M' D' : ℝ}
    (hM : SurvivalStudy.Model F G l₀ M' D')
      (h : Setting Pi lam A L l₀ (SurvivalStudy.risk F G) c C M D E β ε)
        (hc : Conditions (dataLaw F G) Pi lam A L (SurvivalStudy.risk F G) R)
    {γ a : ℝ} (hγ : 0 < γ) (ha : 0 < a) (hL : ∀ᶠ n : ℕ in atTop, (2 : ℝ)^(L n) ≤ a*((n : ℝ)/Real.log n)^(1/(1+2*γ))) {Mn : ℕ → ℝ} (hMn : Tendsto Mn atTop atTop) {η : ℝ} (hη : 0 < η) :
    Tendsto (fun n => (Measure.pi fun _ : Fin n => dataLaw F G) {d | ENNReal.ofReal η < posterior (Pi n) unit d (lam n) {θ | ∃ x ∈ Ioc (0 : ℝ) 1, Mn n*rate β n (L n) < |lam n θ x-l₀ x|}}) atTop (𝓝 0) := by
  have := hM.survival
  have := hM.censoring
  have := SurvivalStudy.isProbabilityMeasure_dataLaw (F := F) (G := G)
  obtain ⟨-,J,B,hJ⟩ := cutoff_rate h.exponent_pos hγ ha hL
  exact contraction hM.data_support hM.compensated h hc hJ hMn hη

end NonparametricBayes.HazardRate
