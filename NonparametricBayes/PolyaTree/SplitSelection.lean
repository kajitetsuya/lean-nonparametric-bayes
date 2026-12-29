/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.PolyaTree.TreeGap

/-! # Selection of splits up to the optimal depth
Castillo and Mismer, arXiv:1911.12106v2, proof of Theorem 4, pp. 24–26 of the PDF. The cutoff of `tight_cuts` is within a constant factor of the optimal one. With posterior probability tending to one, uniformly over the class, the splits above the cutoff are accurate up to the root of `2^k log n/n`, and all splits below it are fair.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Topology unitInterval
namespace NonparametricBayes

variable {α c C κ : ℝ} {w : ℕ → ℕ → I} {m : ℕ → ℕ}

/-- Cutoffs within a constant factor of the optimal cutoff, with small posterior probability of deeper splits. -/
theorem tight_cuts (hα : 0 < α) (hC : 0 < C) (hκ : 2*log 2 < κ) (hw : DecayingWeights w κ) :
    ∃ G ≥ (1:ℝ), ∃ J : ℕ → ℕ, ∃ β < (1:ℝ), ∃ e : ℕ → ℝ≥0∞, Tendsto e atTop (𝓝 0) ∧
      Tendsto (fun n : ℕ => (2:ℝ)^J n*(log n/n)) atTop (𝓝 0) ∧ ∀ᶠ n : ℕ in atTop,
        (cutSize α G (log n/n) ≤ 2^J n ∧ (2:ℝ)^J n ≤ 2*cutSize α G (log n/n)) ∧ (2:ℝ)^J n ≤ (n:ℝ)^β ∧
          n*(((2:ℝ)^(-α))^J n)^2/2^J n ≤ log n ∧ deepTail (w n) α C n (J n) ≤ e n := by
  obtain ⟨W,hW,hw₁⟩ := hw.upper
  let γ := 1/(1+2*α)
  have hγ : 0 < γ := by positivity
  have hγ₁ : γ < 1 := (div_lt_one (by linarith)).mpr (by linarith)
  let q := √(2*exp (-(κ/2)))
  have hq₀ : 0 < q := by positivity
  have hq : q < 1 := by
    have h : exp (-(κ/2)) < exp (-log 2) := exp_lt_exp.mpr (by linarith)
    rw [exp_neg (log 2),exp_log two_pos] at h
    rw [← sqrt_one]
    exact sqrt_lt_sqrt (by positivity) (by linarith)
  have hq₁ : 0 < 1-q := by linarith
  have hl : 0 < log 2 := log_pos one_lt_two
  let s := -log q/log 2
  have hs : 0 < s := div_pos (neg_pos.mpr (log_neg hq₀ hq)) hl
  have hqs : q = (2:ℝ)^(-s) := by
    rw [rpow_def_of_pos two_pos]
    have h : log 2*-s = log q := by simp only [s]; field_simp
    rw [h,exp_log hq₀]
  let G := max 1 (4*C^3/(γ*s))
  have hG : 1 ≤ G := le_max_left _ _
  have hG₀ : 0 < G := one_pos.trans_le hG
  have hG₁ : 2*C^3/G ≤ γ*s/2 := by
    have h := (div_le_iff₀ (by positivity : 0 < γ*s)).mp (le_max_right 1 (4*C^3/(γ*s)))
    rw [div_le_iff₀ hG₀]
    change 4*C^3 ≤ G*(γ*s) at h
    linarith
  let z := fun n : ℕ => log n/(n:ℝ)
  let V := √(2*W)*(1-q)⁻¹
  let f := fun n : ℕ => V*(log n/(n:ℝ)^(1/2:ℝ))^(γ*s)
  have hn : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hr : Tendsto (fun n : ℕ => log n/(n:ℝ)^(1/2:ℝ)) atTop (𝓝 0) :=
    ((isLittleO_log_rpow_atTop (r := 1/2) (by norm_num)).tendsto_div_nhds_zero).comp hn
  have hf : Tendsto f atTop (𝓝 0) := by
    have h := (((continuous_rpow_const (by positivity : 0 ≤ γ*s)).tendsto 0).comp hr).const_mul V
    rw [zero_rpow (by positivity),mul_zero] at h
    exact h
  have hlog : Tendsto (fun n : ℕ => log n) atTop atTop := tendsto_log_atTop.comp hn
  let δ := γ/(2*log 2)
  have hδ : 0 < δ := by positivity
  have hκ₁ : 0 < κ := by linarith
  have e₆ : ∀ᶠ n : ℕ in atTop, W*exp (-(κ*(δ*log n))) < 1/2 := by
    have h := (tendsto_exp_neg_atTop_nhds_zero.comp ((hlog.const_mul_atTop hδ).const_mul_atTop hκ₁)).const_mul W
    rw [mul_zero] at h
    exact h.eventually (gt_mem_nhds (by norm_num))
  have key : ∀ᶠ n : ℕ in atTop, ∃ J : ℕ, (cutSize α G (log n/n) ≤ 2^J ∧ (2:ℝ)^J ≤ 2*cutSize α G (log n/n)) ∧ (2:ℝ)^J ≤ (n:ℝ)^γ ∧
      n*(((2:ℝ)^(-α))^J)^2/2^J ≤ log n ∧ deepTail (w n) α C n J ≤ ENNReal.ofReal (f n) := by
    filter_upwards [hlog.eventually_ge_atTop (2^(1+2*α)*G),hr.eventually (gt_mem_nhds one_pos),e₆,hw₁ δ hδ,
      eventually_ge_atTop 2,hlog.eventually_ge_atTop 1] with n h₄ h₅ h₆ h₇ hn₂ hl₁
    have hn₀ : (0:ℝ) < n := by positivity
    have hn₁ : (1:ℝ) ≤ n := by exact_mod_cast (by lia : 1 ≤ n)
    have hl₀ : 0 < log n := one_pos.trans_le hl₁
    have hz₀ : 0 < z n := div_pos hl₀ hn₀
    let y := cutSize α G (z n)
    have hr₀ : (0:ℝ) < (n:ℝ)^(1/2:ℝ) := by positivity
    have hrr : (n:ℝ)^(1/2:ℝ)*(n:ℝ)^(1/2:ℝ) = n := by
      rw [← rpow_add hn₀]
      norm_num
    have hy₁ : (n:ℝ)^(1/2:ℝ) ≤ G/z n := by
      have h : log n ≤ (n:ℝ)^(1/2:ℝ) := ((div_lt_one hr₀).mp h₅).le
      rw [le_div_iff₀ hz₀]
      simp only [z]
      rw [mul_div_assoc',div_le_iff₀ hn₀]
      nlinarith
    have hy : 1 ≤ y := one_le_rpow ((one_le_rpow hn₁ (by norm_num)).trans hy₁) hγ.le
    have hy₃ : 2*y ≤ (n:ℝ)^γ := by
      have h : 2 = ((2:ℝ)^(1+2*α))^γ := by
        rw [← rpow_mul two_pos.le,mul_one_div_cancel (by positivity),rpow_one]
      have h' : 2*y = (2^(1+2*α)*(G/z n))^γ := by
        rw [mul_rpow (by positivity) (by positivity),← h]
        rfl
      rw [h']
      refine rpow_le_rpow (by positivity) ?_ hγ.le
      simp only [z]
      rw [div_div_eq_mul_div,mul_div_assoc',div_le_iff₀ hl₀]
      nlinarith
    obtain ⟨J,hJ₁,hJ₂⟩ := exists_cut hy
    have hJ₅ : δ*log n ≤ J := by
      have h : ((n:ℝ)^(1/2:ℝ))^γ ≤ 2^J := (rpow_le_rpow hr₀.le hy₁ hγ.le).trans hJ₁
      have h' := log_le_log (by positivity) h
      rw [log_pow,log_rpow hr₀,log_rpow hn₀] at h'
      simp only [δ]
      rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
      linarith
    have b₁ (k : ℕ) (hk : J ≤ k) : (w n k:ℝ) ≤ W*exp (-(κ*k)) := h₇ k (hJ₅.trans (Nat.cast_le.mpr hk))
    have b₂ (k : ℕ) (hk : J ≤ k) : (w n k:ℝ) ≤ 1/2 := by
      refine (b₁ k hk).trans (le_trans ?_ h₆.le)
      have h := hJ₅.trans (Nat.cast_le.mpr hk)
      gcongr
    have b₃ : (n:ℝ)*(((2:ℝ)^(-α))^J)^2/2^J ≤ log n/G := by
      have h := mul_le_mul_of_nonneg_left (cut_signal_le hα hG₀ hz₀ hJ₁) hn₀.le
      rw [mul_div_assoc]
      refine h.trans_eq ?_
      simp only [z]
      field_simp
    refine ⟨J,⟨hJ₁,hJ₂⟩,hJ₂.trans hy₃,b₃.trans (div_le_self hl₀.le hG),
      (deep_tail_le hC.le hW.le hκ hα b₂ b₁ b₃).trans (ENNReal.ofReal_le_ofReal ?_)⟩
    have c₁ : exp (2*C^3*(log n/G)) ≤ ((n:ℝ)^(1/2:ℝ))^(γ*s) := by
      rw [← rpow_mul hn₀.le,rpow_def_of_pos hn₀]
      refine exp_le_exp.mpr ?_
      have h := mul_le_mul_of_nonneg_right hG₁ hl₀.le
      calc _ = 2*C^3/G*log n := by ring
        _ ≤ _ := h.trans_eq (by ring)
    have c₂ : q^J ≤ (z n)^(γ*s) := by
      rw [hqs]
      refine (cut_power_le hG₀ hz₀ hJ₁ hs.le).trans ?_
      rw [show s/(1+2*α) = γ*s by simp only [γ]; ring]
      exact rpow_le_rpow (by positivity) (div_le_self hz₀.le hG) (by positivity)
    have c₃ : (n:ℝ)^(1/2:ℝ)*z n = log n/(n:ℝ)^(1/2:ℝ) := by
      simp only [z]
      rw [eq_div_iff hr₀.ne',mul_right_comm,hrr]
      field_simp
    simp only [f]
    rw [← c₃,mul_rpow hr₀.le hz₀.le]
    calc _ ≤ √(2*W)*((n:ℝ)^(1/2:ℝ))^(γ*s)*(z n)^(γ*s)*(1-q)⁻¹ := by gcongr
      _ = _ := by simp only [V]; ring
  classical
  let J := fun n : ℕ => if h : ∃ J : ℕ, (cutSize α G (log n/n) ≤ 2^J ∧ (2:ℝ)^J ≤ 2*cutSize α G (log n/n)) ∧ (2:ℝ)^J ≤ (n:ℝ)^γ ∧
      n*(((2:ℝ)^(-α))^J)^2/2^J ≤ log n ∧ deepTail (w n) α C n J ≤ ENNReal.ofReal (f n) then h.choose else 0
  have hJ : ∀ᶠ n : ℕ in atTop, (cutSize α G (log n/n) ≤ 2^J n ∧ (2:ℝ)^J n ≤ 2*cutSize α G (log n/n)) ∧ (2:ℝ)^J n ≤ (n:ℝ)^γ ∧
      n*(((2:ℝ)^(-α))^J n)^2/2^J n ≤ log n ∧ deepTail (w n) α C n (J n) ≤ ENNReal.ofReal (f n) := by
    filter_upwards [key] with n h
    simp only [J]
    rw [dite_eq_left h]
    exact h.choose_spec
  refine ⟨G,hG,J,γ,hγ₁,fun n => ENNReal.ofReal (f n),?_,?_,hJ⟩
  · have h := ENNReal.tendsto_ofReal hf
    rwa [ENNReal.ofReal_zero] at h
  · have h₁ : Tendsto (fun n : ℕ => log n/(n:ℝ)^(1-γ)) atTop (𝓝 0) :=
      ((isLittleO_log_rpow_atTop (by linarith : 0 < 1-γ)).tendsto_div_nhds_zero).comp hn
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h₁ ?_ ?_
    · exact Eventually.of_forall fun n => mul_nonneg (by positivity) (div_nonneg (log_natCast_nonneg n) n.cast_nonneg)
    · filter_upwards [hJ,eventually_ge_atTop 1] with n h h'
      have hn₀ : (0:ℝ) < n := by exact_mod_cast h'
      refine (mul_le_mul_of_nonneg_right h.2.1 (div_nonneg (log_natCast_nonneg n) hn₀.le)).trans_eq ?_
      rw [rpow_sub hn₀,rpow_one]
      field_simp

/-- With high posterior probability the splits are accurate above the cutoff and fair below it. -/
theorem exists_split_selection (hα : 0 < α) (hc : 0 < c) (hC : 0 < C) {a : Bool → ℝ≥0}
    (ha : ∀ i, 0 < a i)
    {κ₀ : ℝ} (hκ₀ : 0 < κ₀) (ht : ThickSlab (dirichletLaw a) (c/(4*C)) κ₀) (hκ : 2*log 2 < κ) (hw : DecayingWeights w κ)
    (hm : ∀ᶠ n : ℕ in atTop, ∀ k ≤ m n, w n k = 1) :
    ∃ G ≥ (1:ℝ), ∃ K > (0:ℝ), ∃ J : ℕ → ℕ, Tendsto (fun n : ℕ => (2:ℝ)^J n*(log n/n)) atTop (𝓝 0) ∧
      (∀ᶠ n : ℕ in atTop, cutSize α G (log n/n) ≤ 2^J n ∧ (2:ℝ)^J n ≤ 2*cutSize α G (log n/n) ∧
        n*(((2:ℝ)^(-α))^J n)^2/2^J n ≤ log n) ∧
      ∀ ε > (0:ℝ), ∀ᶠ n : ℕ in atTop, ∀ (P : Measure (ℕ → Bool)) [IsProbabilityMeasure P], RegularPathTruth P α c C →
        (nodePosterior (spikeTree (w n) (dirichletLaw a)) n ∘ₘ sampleLaw P n)
          {u | ¬AccurateSplits P K (fun _ => log n) n (J n) u} ≤ ENNReal.ofReal ε := by
  obtain ⟨B,hB,hw₂⟩ := hw.lower
  obtain ⟨G,hG,J,β,hβ,e,he,hJ,hJ₁⟩ := tight_cuts hα hC hκ hw
  let H := 4/√C
  have hH : 0 < H := by positivity
  have hH₁ : C*H^2 = 16 := by
    simp only [H,div_pow,sq_sqrt hC.le]
    field_simp
    norm_num
  let D := √((B+512)/c)
  have hD : 0 < D := sqrt_pos.mpr (by positivity)
  have hD₁ : c*D^2 = B+512 := by
    simp only [D]
    rw [sq_sqrt (by positivity)]
    field_simp
  let K := 4*C*H/c+2*(a false+a true)/c+D
  have hK : 0 < K := by positivity
  let E := 2/(κ₀*(c/(4*C)))*exp 1
  let η := min 1 (min (1/H) (min (1/2) (c/(4*C))/(4*C*H/c)))
  have hη : 0 < η := by
    simp only [η,lt_min_iff]
    exact ⟨one_pos,by positivity,div_pos (lt_min (by norm_num) (by positivity)) (by positivity)⟩
  have hn : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hlog : Tendsto (fun n : ℕ => log n) atTop atTop := tendsto_log_atTop.comp hn
  refine ⟨G,hG,2*K,by positivity,J,hJ,hJ₁.mono fun n h => ⟨h.1.1,h.1.2,h.2.2.1⟩,fun ε hε => ?_⟩
  have hE₁ : ∀ᶠ n : ℕ in atTop, 2*E*(n:ℝ)⁻¹ < ε/3 := by
    have h := (tendsto_inv_atTop_zero.comp hn).const_mul (2*E)
    rw [mul_zero] at h
    exact h.eventually (gt_mem_nhds (by positivity))
  have hE₂ : ∀ᶠ n : ℕ in atTop, 16*exp (-(2*log n)) < ε/3 := by
    have h := (tendsto_exp_neg_atTop_nhds_zero.comp (hlog.const_mul_atTop two_pos)).const_mul 16
    rw [mul_zero] at h
    exact h.eventually (gt_mem_nhds (by positivity))
  have he₁ : ∀ᶠ n in atTop, e n < ENNReal.ofReal (ε/3) := he.eventually (gt_mem_nhds (ENNReal.ofReal_pos.mpr (by positivity)))
  have hJ₂ : ∀ᶠ n : ℕ in atTop, 4*((2:ℝ)^J n*(log n/n)) < η^2 := by
    have h := hJ.const_mul 4
    rw [mul_zero] at h
    exact h.eventually (gt_mem_nhds (by positivity))
  filter_upwards [hJ₁,hJ₂,eventually_ge_atTop 1,hlog.eventually_ge_atTop 1,hw₂ β hβ,hE₁,hE₂,he₁,hm]
    with n h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ hm P _ hP
  obtain ⟨-,h₉,-,h₁₁⟩ := h₁
  have hn₀ : (0:ℝ) < n := by exact_mod_cast h₃
  have hn₁ : (1:ℝ) ≤ n := by exact_mod_cast h₃
  let x := gapLevel (log n) n (m n)
  have hx (k : ℕ) : 1 ≤ x k := by
    have := add_le_gapLevel (log n) n (m n) k
    have : (0:ℝ) ≤ k := Nat.cast_nonneg k
    simp only [x]
    linarith
  have hJ₃ : (J n:ℝ) ≤ 2*log n := by
    have h := log_le_log (by positivity) (h₉.trans (rpow_le_rpow_of_exponent_le hn₁ hβ.le))
    rw [rpow_one,log_pow] at h
    nlinarith [log_two_gt_d9,(J n).cast_nonneg (α := ℝ)]
  have hx₁ (k : ℕ) (hk : k < J n) : x k ≤ 4*log n := by
    have hk₁ : (k:ℝ) ≤ J n := Nat.cast_le.mpr hk.le
    have h : (if k ≤ m n then 0 else log n) ≤ log n := by split <;> linarith
    simp only [x,gapLevel]
    linarith
  have hv (k : ℕ) (hk : k < J n) : 2^k*x k/n ≤ η^2 := by
    refine le_trans ?_ h₂.le
    have h := pow_le_pow_right₀ (one_le_two (α := ℝ)) hk.le
    have h' := hx₁ k hk
    calc _ ≤ (2:ℝ)^J n*(4*log n)/n := by
          have := one_pos.trans_le (hx k)
          gcongr
      _ = _ := by ring
  have hs (k : ℕ) (hk : k < J n) : √(2^k*x k/n) ≤ η := by
    have h := sqrt_le_sqrt (hv k hk)
    rwa [sqrt_sq hη.le] at h
  have η₁ : η ≤ 1 := min_le_left _ _
  have η₂ : η ≤ 1/H := (min_le_right _ _).trans (min_le_left _ _)
  have η₄ : η ≤ min (1/2) (c/(4*C))/(4*C*H/c) := (min_le_right _ _).trans (min_le_right _ _)
  have hω : (0:ℝ) < (n:ℝ)^(-B) := rpow_pos_of_pos hn₀ _
  have hω₁ (k : ℕ) (hk : k < J n) : (n:ℝ)^(-B) ≤ w n k :=
    h₅ k ((pow_le_pow_right₀ one_le_two hk.le).trans h₉)
  have key := hP.accurate_splits_le hc ha hκ₀ ht h₃ hm hω hω₁ hx hH hD
    (fun k hk => (hv k hk).trans (pow_le_one₀ hη.le η₁))
    (fun k hk => (mul_le_mul_of_nonneg_left ((hs k hk).trans η₂) hH.le).trans_eq (by field_simp))
    (fun k hk => by
      have h := (le_div_iff₀ (by positivity : 0 < 4*C*H/c)).mp ((hs k hk).trans η₄)
      rwa [mul_comm] at h)
  have hsum := split_sum_le hC hc hκ₀ hB h₄ hH₁ hD₁ h₃ (m n) (J n)
  refine (key.trans ((add_le_add hsum (h₁₁.trans h₈.le)).trans ?_)).trans' (measure_mono fun u hu h => hu fun l => ?_)
  · rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  · have h' := h l
    split
    · next hl =>
      rw [ite_eq_left hl] at h'
      refine h'.trans ?_
      have g : √(2^l.length*x l.length/n) ≤ 2*√(2^l.length*log n/n) := by
        rw [show (2:ℝ)*√(2^l.length*log n/n) = √(4*(2^l.length*log n/n)) by
          rw [sqrt_mul (by norm_num),show (4:ℝ) = 2^2 by norm_num,sqrt_sq two_pos.le]]
        refine sqrt_le_sqrt ?_
        calc _ ≤ 2^l.length*(4*log n)/n := by have := hx₁ _ hl; gcongr
          _ = _ := by ring
      calc _ ≤ K*(2*√(2^l.length*log n/n)) := mul_le_mul_of_nonneg_left g hK.le
        _ = _ := by ring
    · next hl =>
      rwa [ite_eq_right hl] at h'

end NonparametricBayes
