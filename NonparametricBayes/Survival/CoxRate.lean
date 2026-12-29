/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import NonparametricBayes.Survival.CoxDonsker
import NonparametricBayes.Survival.HazardRate
import NonparametricBayes.Survival.CoxSupremum

/-! # The supremum-norm rate for the hazard rate in the Cox model
Theorem 3 of Ning and Castillo, arXiv:2205.12489v3, p. 15 of the PDF. The posterior law of the hazard rate for a fixed covariate contracts to the true one in the supremum norm. The logarithm of the true baseline hazard rate is Hölder continuous.
-/
open MeasureTheory ProbabilityTheory EmpiricalProcess Set Filter unitInterval
open scoped ENNReal Topology
noncomputable section
namespace NonparametricBayes.CoxRate
open DyadicMean HaarDensity HazardExpansion HazardPath HazardLaplace HazardSupremum TentTail CoxExpansion CoxPairing CoxFunctional CoxDirection CoxMarginal CoxFamily CoxHaar CoxLevels CoxEfficient CoxScore CoxMoments CoxSequence CoxTypicality CoxTightness CoxDonsker CoxSupremum LimitTransfer

/-- The rate of the theorem, for the regularity β, the sample size n, the depth K of the step functions, and the rate ε in the mean. -/
def rate (β : ℝ) (n K : ℕ) (ε : ℝ) : ℝ := √((K : ℝ)*2^K/n)+(2 : ℝ)^(-(β*K))+ε

theorem rate_pos (β : ℝ) (n K : ℕ) {ε : ℝ} (hε : 0 ≤ ε) : 0 < rate β n K ε :=
  add_pos_of_pos_of_nonneg (add_pos_of_nonneg_of_pos (Real.sqrt_nonneg _) (Real.rpow_pos_of_pos two_pos _)) hε

/-- The smoothness of the true baseline hazard rate, and the further conditions on the rates. The conditions balance and uniform_level follow from (20), where ζ is at least a multiple of 2^(K/2)ε. -/
structure Regularity (K : ℕ → ℕ) (l₀ : ℝ → ℝ) (D β B : ℝ) (ε ζ : ℕ → ℝ) : Prop where
  positive : ∀ x ∈ Ioc (0 : ℝ) 1, 0 < l₀ x
  exponent_pos : 0 < β
  holder_nonneg : 0 ≤ D
  holder : ∀ x ∈ Ioc (0 : ℝ) 1, ∀ y ∈ Ioc (0 : ℝ) 1, |Real.log (l₀ y)-Real.log (l₀ x)| ≤ D*|y-x|^β
  balance : ∀ᶠ n in atTop, ε n*(√2)^(K n) ≤ B
  uniform_level : ∀ᶠ n in atTop, ζ n*K n ≤ B

/-- The approximation error of the true baseline hazard rate on the cells. -/
theorem Regularity.oscillation_le {K : ℕ → ℕ} {l₀ : ℝ → ℝ} {D β B F : ℝ} {ε ζ : ℕ → ℝ}
    (h : Regularity K l₀ D β B ε ζ) (hF : ∀ x ∈ Ioc (0 : ℝ) 1, l₀ x ≤ F) {n : ℕ} (hε : 0 ≤ ε n)
      {x : ℝ} (hx : x ∈ Ioc (0 : ℝ) 1) : ∀ y ∈ cell (K n) x, |l₀ y-l₀ x| ≤
        F*D*rate β n (K n) (ε n) := by
  intro y hy
  have hF₀ : 0 ≤ F := (h.positive 1 ⟨one_pos,le_rfl⟩).le.trans (hF 1 ⟨one_pos,le_rfl⟩)
  have hy' := cell_unit_le hx hy
  have e (z : ℝ) (hz : z ∈ Ioc (0 : ℝ) 1) : Real.exp (Real.log (l₀ z)) = l₀ z := Real.exp_log (h.positive z hz)
  have h₁ :=
      HazardRate.exp_diff_le (s := F) (a := Real.log (l₀ y)) (b := Real.log (l₀ x))
        ((e y hy').trans_le (hF y hy')) ((e x hx).trans_le (hF x hx))
  rw [e y hy',e x hx] at h₁
  have h₂ : |y-x|^β ≤ rate β n (K n) (ε n) := by
    have h₃ : |y-x| ≤ (2 : ℝ)^(-(K n : ℝ)) := by
      refine (dist_cell_le hy).trans (le_of_eq ?_)
      rw [Real.rpow_neg zero_le_two,Real.rpow_natCast]
    refine (Real.rpow_le_rpow (abs_nonneg _) h₃ h.exponent_pos.le).trans ?_
    rw [← Real.rpow_mul zero_le_two,show -(K n : ℝ)*β = -(β*K n) by ring]
    exact (le_add_of_nonneg_left (Real.sqrt_nonneg _)).trans (le_add_of_nonneg_right hε)
  calc |l₀ y-l₀ x| ≤ F*(D*|y-x|^β) := h₁.trans (mul_le_mul_of_nonneg_left (h.holder x hx y hy') hF₀)
    _ ≤ F*(D*rate β n (K n) (ε n)) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h₂ h.holder_nonneg) hF₀
    _ = _ := by ring

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- The constant for the mean of the weighted sum. -/
def meanConstant (θ₀ : V) (C m L F H c δ S R B : ℝ) : ℝ :=
  3*(quadraticConstant θ₀ C m F H c S+2*R+2)+((1+C*H)*(L/m^2)+L*H*m⁻¹)*C*(1+F)+3*(δ*directionConstant C m H c*(1+F)*S+B*(linkBound θ₀ c*directionConstant C m H c*(c+c^2*F)))+B*(δ*m⁻¹+linkBound θ₀ c*c*m⁻¹)

omit [InnerProductSpace ℝ V] in
/-- The mean of the weighted sum is at most a multiple of the rate. -/
theorem mean_le {θ₀ : V} {C m L F H c δ S R B β ε ζ : ℝ} {n K : ℕ} (hn : 0 < n) (hK : 1 ≤ K) (hC : 0 ≤ C) (hm : 0 < m) (hL : 0 ≤ L) (hF : 0 ≤ F) (hH : 0 ≤ H) (hc : 0 ≤ c) (hδ : 0 ≤ δ) (hS : 0 ≤ S) (hR : 0 ≤ R) (hε : 0 ≤ ε) (hB : ε*(√2)^K ≤ B) (hB' : ζ*K ≤ B) (hs : (K : ℝ)*2^K ≤ S^2*n) :
    3*(quadraticConstant θ₀ C m F H c S+2*R+2)*√((K : ℝ)*2^K)+growRate C m L F H n K ε*2^K+3*flatRate θ₀ C m F H c δ n ε*(√2)^K+fallRate θ₀ m c δ n ε ζ*K ≤ meanConstant θ₀ C m L F H c δ S R B*(√(n : ℝ)*rate β n K ε) := by
  have hr : 0 < √(n : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hG := slopeConstant_nonneg hC hm hH
  have hU : 0 ≤ directionConstant C m H c := by unfold directionConstant; positivity
  have hW : 0 ≤ linkBound θ₀ c := mul_nonneg (Real.exp_nonneg _) (Real.exp_nonneg _)
  have hQ : 0 ≤ quadraticConstant θ₀ C m F H c S+2*R+2 := by unfold quadraticConstant; positivity
  have hB₀ : 0 ≤ B := (by positivity : 0 ≤ ε*(√2)^K).trans hB
  have hK' : (1 : ℝ) ≤ K := by exact_mod_cast hK
  have hv : 0 ≤ (2 : ℝ)^(-(β*K)) := Real.rpow_nonneg zero_le_two _
  set u : ℝ := √((K : ℝ)*2^K)
  have hu : 0 ≤ u := Real.sqrt_nonneg _
  have e₁ : √(n : ℝ)*√((K : ℝ)*2^K/n) = u := by
    rw [← Real.sqrt_mul hn'.le,mul_div_cancel₀ _ hn'.ne']
  have q₁ : u ≤ √(n : ℝ)*rate β n K ε := by
    rw [← e₁,rate]
    exact mul_le_mul_of_nonneg_left (by linarith) hr.le
  have q₂ : √(n : ℝ)*ε ≤ √(n : ℝ)*rate β n K ε := by
    rw [rate]
    exact mul_le_mul_of_nonneg_left (by linarith [Real.sqrt_nonneg ((K : ℝ)*2^K/n)]) hr.le
  have q₃ : u ≤ S*√(n : ℝ) := by
    refine (Real.sqrt_le_sqrt hs).trans (le_of_eq ?_)
    rw [Real.sqrt_mul (sq_nonneg S),Real.sqrt_sq hS]
  have q₄ : (√2 : ℝ)^K ≤ u := by
    refine Real.le_sqrt_of_sq_le ?_
    rw [← pow_mul,mul_comm K 2,pow_mul,Real.sq_sqrt zero_le_two]
    exact le_mul_of_one_le_left (by positivity) hK'
  have q₅ : 1 ≤ u := (one_le_root K).trans q₄
  have hy : 0 ≤ √(n : ℝ)*rate β n K ε := hu.trans q₁
  set y : ℝ := √(n : ℝ)*rate β n K ε
  have t₁ := mul_le_mul_of_nonneg_left q₁ (by positivity : 0 ≤ 3*(quadraticConstant θ₀ C m F H c S+2*R+2))
  have t₂ : growRate C m L F H n K ε*2^K ≤ ((1+C*H)*(L/m^2)+L*H*m⁻¹)*C*(1+F)*y := by
    have e₂ : growRate C m L F H n K ε*2^K = ((1+C*H)*(L/m^2)+L*H*m⁻¹)*C*(1+F)*(√(n : ℝ)*ε) := by
      rw [growRate]
      have : (2 : ℝ)^K ≠ 0 := by positivity
      field_simp
    rw [e₂]
    exact mul_le_mul_of_nonneg_left q₂ (by positivity)
  have t₃ : 3*flatRate θ₀ C m F H c δ n ε*(√2)^K ≤ 3*(δ*directionConstant C m H c*(1+F)*S+B*(linkBound θ₀ c*directionConstant C m H c*(c+c^2*F)))*y := by
    have a₁ : ε*(√2)^K ≤ S*y := by
      calc ε*(√2)^K ≤ ε*(S*√(n : ℝ)) := mul_le_mul_of_nonneg_left (q₄.trans q₃) hε
        _ = S*(√(n : ℝ)*ε) := by ring
        _ ≤ S*y := mul_le_mul_of_nonneg_left q₂ hS
    have a₂ : √(n : ℝ)*ε^2*(√2)^K ≤ B*y := by
      calc √(n : ℝ)*ε^2*(√2)^K = ε*(√2)^K*(√(n : ℝ)*ε) := by ring
        _ ≤ B*y := mul_le_mul hB q₂ (by positivity) hB₀
    have b₁ := mul_le_mul_of_nonneg_left a₁ (by positivity : 0 ≤ δ*directionConstant C m H c*(1+F))
    have b₂ := mul_le_mul_of_nonneg_left a₂ (by positivity : 0 ≤ linkBound θ₀ c*directionConstant C m H c*(c+c^2*F))
    rw [flatRate]
    linarith
  have t₄ : fallRate θ₀ m c δ n ε ζ*K ≤ B*(δ*m⁻¹+linkBound θ₀ c*c*m⁻¹)*y := by
    have a₁ : δ*m⁻¹+√(n : ℝ)*ε*(linkBound θ₀ c*c*m⁻¹) ≤ (δ*m⁻¹+linkBound θ₀ c*c*m⁻¹)*y := by
      have b₁ := mul_le_mul_of_nonneg_left (q₅.trans q₁) (by positivity : 0 ≤ δ*m⁻¹)
      have b₂ := mul_le_mul_of_nonneg_right q₂ (by positivity : 0 ≤ linkBound θ₀ c*c*m⁻¹)
      linarith
    calc fallRate θ₀ m c δ n ε ζ*K = ζ*K*(δ*m⁻¹+√(n : ℝ)*ε*(linkBound θ₀ c*c*m⁻¹)) := by rw [fallRate]; ring
      _ ≤ B*((δ*m⁻¹+linkBound θ₀ c*c*m⁻¹)*y) := mul_le_mul hB' a₁ (by positivity) hB₀
      _ = _ := by ring
  rw [meanConstant]
  linarith

variable [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] {Θ : ℕ → Type*} [∀ n, MeasurableSpace (Θ n)] {Pi : ∀ n, Measure (Θ n)} {th : ∀ n, Θ n → V} {lam : ∀ n, Θ n → ℝ → ℝ} {A : ∀ n, Set (Θ n)} {K : ℕ → ℕ} {θ₀ : V} {l₀ : ℝ → ℝ} {M : Moments V} {C m L c κ F S D β B : ℝ} {ε ζ : ℕ → ℝ} {δ R : ℝ} {P : Measure (ℝ × Bool × V)}

omit [FiniteDimensional ℝ V] [BorelSpace V] in
/-- With no functionals, the condition (C1) follows from the condition on the posterior mass. -/
theorem conditions_empty (h : Scheme Pi th lam A K θ₀ l₀ M C m L c κ ε) (hc : ∀ η : ℝ, 0 < η → Tendsto (fun n => (Measure.pi fun _ : Fin n => P) {d | TiltPosterior.posterior (Pi n) (logLikelihood d (th n) (lam n)) (A n) < ENNReal.ofReal (1-η)}) atTop (𝓝 0)) :
    Conditions P Pi th lam A K M (∅ : Set Unit) (fun _ => 0) := by
  refine ⟨hc,fun o η hη => ?_⟩
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hc η hη) (fun _ => zero_le) fun n => measure_mono fun d hd => ?_
  have e₁ : combined (fun _ : Unit => (0 : CoxFamily.Index V)) o = (0 : ℝ) • (0 : CoxFamily.Index V) := by
    rw [zero_smul]
    exact Finset.sum_eq_zero fun i _ => smul_zero _
  have e₂ : ratioAt (Pi n) (th n) (lam n) (A n) (K n) M d (combined (fun _ : Unit => (0 : CoxFamily.Index V)) o) = TiltPosterior.posterior (Pi n) (logLikelihood d (th n) (lam n)) (A n) := by
    rw [e₁,ratioAt,moved_smul_eq h.smooth,TiltPosterior.posterior_apply (h.measurable_close n),
        TiltPosterior.changeRatio]
    congr 2
    funext θ
    rw [movedLikelihood,logLikelihood,zero_div,zero_smul,sub_zero]
    congr 1
    funext x
    rw [tilt,zero_mul,neg_zero,Real.exp_zero,mul_one]
  change _ ∉ _ at hd
  rw [e₂,mem_Icc,not_and_or,not_le,not_le] at hd
  change TiltPosterior.posterior (Pi n) (logLikelihood d (th n) (lam n)) (A n) < ENNReal.ofReal (1-η)
  rcases hd with hd | hd
  · refine lt_of_lt_of_eq hd ?_
    rw [ENNReal.ofReal_sub _ hη.le,ENNReal.ofReal_one]
  · exact absurd hd (not_lt.mpr (((measure_mono (subset_univ _)).trans TiltPosterior.restricted_le).trans le_self_add))

/-- The data with small scores, with a tolerance r. -/
def smallScores (K : ℕ → ℕ) (θ₀ : V) (l₀ : ℝ → ℝ) (M : Moments V) (r n : ℕ) : Set (Fin n → ℝ × Bool × V) := {d | weighted (scores θ₀ l₀ M (haarVector l₀ M) (K n) d) (K n) ≤ (r+1)*√((K n : ℝ)*2^(K n))}

theorem exists_eventually_scores_likely_le [IsProbabilityMeasure P]
    (h : Scheme Pi th lam A K θ₀ l₀ M C m L c κ ε) (hf : Fine lam A K l₀ F S ε ζ)
      (hP : Compensated P unit θ₀ l₀) (hz : ∀ᵐ z ∂P, ‖z.2.2‖ ≤ c) {η : ℝ≥0∞} (hη : 0 < η) : ∃ r : ℕ,
        ∀ᶠ n in atTop, (Measure.pi fun _ : Fin n => P) (smallScores K θ₀ l₀ M r n)ᶜ ≤ η := by
  let s : ℝ := 3*(scoreConstant θ₀ C m F (F*C*m⁻¹/κ) c S+2)
  have t : Tendsto (fun r : ℕ => ENNReal.ofReal (s/((r : ℝ)+1))) atTop (𝓝 0) := by
    have h₁ : Tendsto (fun r : ℕ => s/((r : ℝ)+1)) atTop (𝓝 0) := tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have h₂ := (ENNReal.continuous_ofReal.tendsto 0).comp h₁
    rw [ENNReal.ofReal_zero] at h₂
    exact h₂
  obtain ⟨r,hr⟩ := (t.eventually (ge_mem_nhds hη)).exists
  refine ⟨r,?_⟩
  filter_upwards [hf.scale,eventually_gt_atTop 0,hf.depth.eventually_ge_atTop 1] with n h₁ h₂ h₃
  obtain ⟨ms,k⟩ :=
      measurable_scores_and_lintegral_pi_le (P := P) (a := haarVector l₀ M) h.smooth h₂ hP
        h.integrable_true h.nonneg_true hf.bound h.covariate_nonneg hz
          (fun w => norm_leastVector_le_inv_div h.smooth h.integrable_true h.information_pos
            h.information h.nonneg_true hf.bound (haar_isStep w).measurable (abs_haar_le_sqrt w)
              (HazardBounds.integral_haar_abs_le w)) hf.scale_nonneg h₁
  have hu : 0 < √((K n : ℝ)*2^(K n)) := Real.sqrt_pos.mpr (mul_pos (Nat.cast_pos.mpr h₃) (by positivity))
  have hw : 0 < ((r : ℝ)+1)*√((K n : ℝ)*2^(K n)) := by positivity
  have mw : Measurable fun d : Fin n → ℝ × Bool × V => weighted (scores θ₀ l₀ M (haarVector l₀ M) (K n) d) (K n) := by
    unfold weighted
    exact Finset.measurable_fun_sum _ fun i _ => (measurable_levelMax (X := fun w d => scores θ₀ l₀ M (haarVector l₀ M) (K n) d w) ms i).const_mul _
  refine (measure_mono fun d hd => ?_).trans ((meas_ge_le_lintegral_div mw.ennreal_ofReal.aemeasurable (ENNReal.ofReal_pos.mpr hw).ne' ENNReal.ofReal_ne_top).trans ((ENNReal.div_le_div_right k _).trans (le_trans ?_ hr)))
  · exact ENNReal.ofReal_le_ofReal (le_of_lt (not_le.mp (show ¬weighted (scores θ₀ l₀ M (haarVector l₀ M) (K n) d) (K n) ≤ ((r : ℝ)+1)*√((K n : ℝ)*2^(K n)) from hd)))
  · rw [← ENNReal.ofReal_div_of_pos hw]
    refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
    change s*√((K n : ℝ)*2^(K n))/(((r : ℝ)+1)*√((K n : ℝ)*2^(K n))) = s/((r : ℝ)+1)
    rw [mul_div_mul_right _ _ hu.ne']

/-- The posterior mass outside the ball tends to zero for a typical sequence of data. -/
theorem tendsto_sequence_rate {N : ℕ → ℕ} {d : ∀ j, Fin (N j) → ℝ × Bool × V}
    (h : Scheme Pi th lam A K θ₀ l₀ M C m L c κ ε) (hf : Fine lam A K l₀ F S ε ζ)
      (hr : Regularity K l₀ D β B ε ζ) (hd : Typical Pi th lam A θ₀ M c δ N d)
        (hs : Shifted Pi th lam A K θ₀ l₀ M R N d) {r : ℕ}
          (hz : ∀ j, d j ∈ smallScores K θ₀ l₀ M r (N j)) (z : V) {Mn : ℕ → ℝ}
            (hMn : Tendsto Mn atTop atTop) :
    Tendsto (fun j => TiltPosterior.posterior (Pi (N j)) (logLikelihood (d j) (th (N j)) (lam (N j))) {θ | ∃ x ∈ Ioc (0 : ℝ) 1, Mn (N j)*rate β (N j) (K (N j)) (ε (N j)) < |link (th (N j) θ) z*lam (N j) θ x-link θ₀ z*l₀ x|}) atTop (𝓝 0) := by
  let H : ℝ := F*C*m⁻¹/κ
  let c₀ : ℝ := meanConstant θ₀ C m L F H c δ S (R+1) B
  let Λ : ℝ := linkBound θ₀ ‖z‖*(‖z‖+1)
  let Γ : ℝ := F*D+2+r+‖z‖*F
  have hΛ : 0 < Λ := mul_pos (mul_pos (Real.exp_pos _) (Real.exp_pos _)) (by positivity)
  let s : ℕ → ℝ := fun j => Mn (N j)/Λ-Γ
  have hS : Tendsto s atTop atTop := tendsto_atTop_add_const_right _ _ ((hMn.comp hd.size).atTop_div_const hΛ)
  have t : Tendsto (fun j => ENNReal.ofReal (c₀/s j)+(TiltPosterior.posterior (Pi (N j)) (logLikelihood (d j) (th (N j)) (lam (N j))) (A (N j))ᶜ+TiltPosterior.posterior (Pi (N j)) (logLikelihood (d j) (th (N j)) (lam (N j))) (A (N j))ᶜ)) atTop (𝓝 0) := by
    have h₁ := (ENNReal.continuous_ofReal.tendsto 0).comp (tendsto_const_nhds (x := c₀).div_atTop hS)
    rw [ENNReal.ofReal_zero] at h₁
    simpa using h₁.add (hd.close_mass.add hd.close_mass)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds t (Eventually.of_forall fun _ => zero_le) ?_
  filter_upwards [eventually_near h hf hd hs,hd.size.eventually hr.balance,hd.size.eventually hr.uniform_level,(hf.depth.comp hd.size).eventually_ge_atTop 1,hS.eventually_gt_atTop 0] with j hj h₁ h₂ h₃ hs₀
  have hn := hd.size_pos j
  have hrn : 0 < √(N j : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)
  have hε := h.rate_nonneg (N j)
  have hρ := rate_pos β (N j) (K (N j)) hε
  set ρ := rate β (N j) (K (N j)) (ε (N j))
  have hF : 0 ≤ F := (h.nonneg_true 1).trans (hf.bound 1 ⟨one_pos,le_rfl⟩)
  have hH : 0 ≤ H := (norm_nonneg _).trans (hj.vector [])
  let W : Θ (N j) → ℝ := fun θ => weighted (cut (K (N j)) fun w => projectedValue θ₀ l₀ M (K (N j)) (d j) (haar w) (haarVector l₀ M w) (th (N j) θ) (lam (N j) θ)) (K (N j))
  have mW : Measurable W := by
    unfold W weighted
    exact Finset.measurable_fun_sum _ fun i _ => (measurable_levelMax (X := fun w θ => cut (K (N j)) (fun w => projectedValue θ₀ l₀ M (K (N j)) (d j) (haar w) (haarVector l₀ M w) (th (N j) θ) (lam (N j) θ)) w) (measurable_cut hj.moderate) i).const_mul _
  have hy : 0 < s j*(√(N j : ℝ)*ρ) := by positivity
  let E : Set (Θ (N j)) := {θ | s j*(√(N j : ℝ)*ρ) < W θ}
  have mE : MeasurableSet E := measurableSet_lt measurable_const mW
  -- the mass of the event under the law on A
  have k₁ : TiltPosterior.restricted (Pi (N j)) (logLikelihood (d j) (th (N j)) (lam (N j))) (A (N j)) E ≤ ENNReal.ofReal (c₀/s j) := by
    by_cases hA : (A (N j)).Nonempty
    · obtain ⟨θ₁,hθ₁⟩ := hA
      have hζ : 0 ≤ ζ (N j) := (abs_nonneg _).trans (hf.uniform _ θ₁ hθ₁ 1 ⟨one_pos,le_rfl⟩)
      have b :=
          (lintegral_restricted_le hj (hf.uniform (N j)) hζ).trans
            (ENNReal.ofReal_le_ofReal
              (mean_le (β := β) hn h₃ h.smooth.bound_nonneg h.smooth.lower_pos
                h.smooth.constant_nonneg hF hH h.covariate_nonneg hd.error_nonneg hf.scale_nonneg
                  hj.shift_nonneg hε h₁ h₂ hj.scale))
      refine (measure_mono fun θ hθ => ENNReal.ofReal_le_ofReal (le_of_lt hθ)).trans ((meas_ge_le_lintegral_div mW.ennreal_ofReal.aemeasurable (ENNReal.ofReal_pos.mpr hy).ne' ENNReal.ofReal_ne_top).trans ((ENNReal.div_le_div_right b _).trans ?_))
      rw [← ENNReal.ofReal_div_of_pos hy]
      refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
      exact mul_div_mul_right _ _ (mul_pos hrn hρ).ne'
    · rw [not_nonempty_iff_eq_empty] at hA
      rw [TiltPosterior.restricted_apply mE,hA,inter_empty]
      simp [TiltPosterior.mass]
  -- the event outside the ball
  have k₂ : {θ | ∃ x ∈ Ioc (0 : ℝ) 1, Mn (N j)*ρ < |link (th (N j) θ) z*lam (N j) θ x-link θ₀ z*l₀ x|} ⊆ E ∪ (A (N j))ᶜ := by
    rintro θ ⟨x,hx,hθ⟩
    by_contra hn'
    rw [mem_union,not_or] at hn'
    have hA : θ ∈ A (N j) := not_not.mp hn'.2
    have hW : W θ ≤ s j*(√(N j : ℝ)*ρ) := not_lt.mp hn'.1
    have b₁ :=
        CoxSupremum.supremum_le (θ₀ := θ₀) (θ := th (N j) θ) (M := M) (d := d j)
          (a := haarVector l₀ M) hn (hf.step _ θ) (h.integrable _ θ) h.integrable_true hx
            (hr.oscillation_le hf.bound hε hx) (h.close _ θ hA)
    have b₂ : √((K (N j) : ℝ)*2^(K (N j))) ≤ √(N j : ℝ)*ρ := by
      have hn'' : (0 : ℝ) < N j := Nat.cast_pos.mpr hn
      have e₁ : √(N j : ℝ)*√((K (N j) : ℝ)*2^(K (N j))/N j) = √((K (N j) : ℝ)*2^(K (N j))) := by rw [← Real.sqrt_mul hn''.le,mul_div_cancel₀ _ hn''.ne']
      rw [← e₁]
      refine mul_le_mul_of_nonneg_left ?_ hrn.le
      have := Real.rpow_nonneg zero_le_two (-(β*K (N j)))
      change _ ≤ √((K (N j) : ℝ)*2^(K (N j))/N j)+(2 : ℝ)^(-(β*K (N j)))+ε (N j)
      linarith
    have b₃ : weighted (scores θ₀ l₀ M (haarVector l₀ M) (K (N j)) (d j)) (K (N j)) ≤ (r+1)*(√(N j : ℝ)*ρ) := le_trans (hz j) (mul_le_mul_of_nonneg_left b₂ (by positivity))
    have b₄ : (W θ+weighted (scores θ₀ l₀ M (haarVector l₀ M) (K (N j)) (d j)) (K (N j)))/√(N j : ℝ) ≤ (s j+(r+1))*ρ := by
      rw [div_le_iff₀ hrn]
      linarith
    have hερ : ε (N j) ≤ ρ := by
      have := Real.rpow_nonneg zero_le_two (-(β*K (N j)))
      have := Real.sqrt_nonneg ((K (N j) : ℝ)*2^(K (N j))/N j)
      change _ ≤ √((K (N j) : ℝ)*2^(K (N j))/N j)+(2 : ℝ)^(-(β*K (N j)))+ε (N j)
      linarith
    have b₅ : |lam (N j) θ x-l₀ x| ≤ (F*D+1+(s j+(r+1)))*ρ := by
      refine b₁.trans ?_
      have := add_le_add (add_le_add (le_refl (F*D*ρ)) hερ) b₄
      refine this.trans (le_of_eq ?_)
      ring
    have b₆ :=
        abs_link_le_linkBound (θ := th (N j) θ) (θ₀ := θ₀) (norm_nonneg z) le_rfl
          (h.close_vector _ θ hA) hj.rate_le (y := lam (N j) θ x) (h.nonneg_true x)
    have hL : 0 ≤ linkBound θ₀ ‖z‖ := mul_nonneg (Real.exp_nonneg _) (Real.exp_nonneg _)
    have b₇ : linkBound θ₀ ‖z‖*((‖z‖+1)*|lam (N j) θ x-l₀ x|+ε (N j)*(‖z‖^2+‖z‖)*l₀ x) ≤ Λ*(s j+Γ)*ρ := by
      have a₁ : ε (N j)*(‖z‖^2+‖z‖)*l₀ x ≤ ρ*(‖z‖^2+‖z‖)*F := mul_le_mul (mul_le_mul_of_nonneg_right hερ (by positivity)) (hf.bound x hx) (h.nonneg_true x) (by positivity)
      have a₂ := mul_le_mul_of_nonneg_left b₅ (by positivity : 0 ≤ ‖z‖+1)
      refine (mul_le_mul_of_nonneg_left (add_le_add a₂ a₁) hL).trans (le_of_eq ?_)
      simp only [Λ,Γ]
      ring
    have b₈ : Λ*(s j+Γ) = Mn (N j) := by
      simp only [s]
      rw [sub_add_cancel,mul_div_cancel₀ _ hΛ.ne']
    rw [b₈] at b₇
    exact absurd hθ (not_lt.mpr (b₆.trans b₇))
  refine (measure_mono k₂).trans ((measure_union_le _ _).trans ?_)
  refine (add_le_add ((TiltPosterior.posterior_le (h.measurable_close _) mE).trans (add_le_add k₁ le_rfl)) le_rfl).trans (le_of_eq ?_)
  rw [add_assoc]

/-- Ning and Castillo, Theorem 3. The depth K n is L n + 1 in the notation of the paper, which changes the rate only by a constant factor. The condition (C1) is not necessary. -/
theorem hazardRate_contraction_sup [IsProbabilityMeasure P] {ρ G : ℝ} (hD : Design P c G ρ)
    (hP : Compensated P unit θ₀ l₀) (h : Scheme Pi th lam A K θ₀ l₀ (population θ₀ P) C m L c κ ε)
      (hf : Fine lam A K l₀ F S ε ζ) (hr : Regularity K l₀ D β B ε ζ)
    (hc : ∀ η : ℝ, 0 < η → Tendsto (fun n => (Measure.pi fun _ : Fin n => P) {d | TiltPosterior.posterior (Pi n) (logLikelihood d (th n) (lam n)) (A n) < ENNReal.ofReal (1-η)}) atTop (𝓝 0)) (hl : Levels P Pi th lam A K l₀ (population θ₀ P) R)
    (z : V) {Mn : ℕ → ℝ} (hMn : Tendsto Mn atTop atTop) {η : ℝ} (hη : 0 < η) :
    Tendsto (fun n => (Measure.pi fun _ : Fin n => P) {d | ENNReal.ofReal η < TiltPosterior.posterior (Pi n) (logLikelihood d (th n) (lam n)) {θ | ∃ x ∈ Ioc (0 : ℝ) 1, Mn n*rate β n (K n) (ε n) < |link (th n θ) z*lam n θ x-link θ₀ z*l₀ x|}}) atTop (𝓝 0) := by
  have hC :=
      tendsto_measure_pi_compl_goodAll (T := Unit) (D := ∅) (x := fun _ => 0) h hf hP hD.covariate
        (fun t ht => absurd ht (notMem_empty t)) (conditions_empty h hc) hl
  refine tendsto_transfer (P := P)
      (C := fun (o : Kind (∅ : Set Unit) ⊕ Option ℕ) n => goodAll Pi th lam A K θ₀ l₀
        (population θ₀ P) c R (fun _ => 0) n o)
          (U := fun r n => closeData θ₀ P r.unpair.1 n ∩ smallScores K θ₀ l₀ (population θ₀ P)
            r.unpair.2 n) hC (fun q hq => ?_) fun r N hN d hd hu => ?_
  · obtain ⟨r₁,h₁⟩ := exists_eventually_close_likely_le hD θ₀ (ENNReal.half_pos hq.ne')
    obtain ⟨r₂,h₂⟩ :=
        exists_eventually_scores_likely_le h hf hP hD.covariate (ENNReal.half_pos hq.ne')
    refine ⟨Nat.pair r₁ r₂,?_⟩
    filter_upwards [h₁,h₂] with n k₁ k₂
    rw [Nat.unpair_pair,compl_inter]
    exact (measure_union_le _ _).trans ((add_le_add k₁ k₂).trans_eq (ENNReal.add_halves q))
  · obtain ⟨a,h₁,h₂,-,-⟩ := typical_all h hf hl.shift_nonneg hN hd (by positivity) fun j => (hu j).1
    obtain ⟨j,hj⟩ :=
        ((tendsto_sequence_rate h hf hr h₁ h₂ (fun j => (hu (j+a)).2) z hMn).eventually
          (gt_mem_nhds (ENNReal.ofReal_pos.mpr hη))).exists
    exact ⟨j+a,not_lt.mpr hj.le⟩

end NonparametricBayes.CoxRate
