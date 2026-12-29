/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Semiparametric.NonlinearRates

/-! # The variance at general noise levels
Monard, Nickl, and Paternain, Annals of Statistics, DOI 10.1214/21-AOS2082, equation (4) and Theorem 3.7, journal pp. 3258 and 3268 (PDF pp. 4 and 14). The model (4) allows any noise level, but the limiting variance printed in Theorem 3.7 has no noise level in it. A clipped scalar regression with noise level two satisfies all conditions, and its limiting variance is four times the printed one, with the inner product of the response space held fixed.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter Metric
open scoped ENNReal NNReal Topology
namespace NonparametricBayes.NonlinearInverseProblem
open Chain FractionalPosterior InverseProblem

theorem interval_cover {b r : ℝ} (hr : 0 < r) (hb : r ≤ b) : coveringNumber r.toNNReal (Icc (-b) b) ≠ ⊤ ∧
    ((coveringNumber r.toNNReal (Icc (-b) b)).toNat:ℝ) ≤ 3*b/r := by
  classical
  have hb₀ : 0 < b := hr.trans_le hb
  let N := ⌊2*b/r⌋₊
  let F : Finset ℝ := (Finset.range (N+1)).image fun k : ℕ => -b+(k:ℝ)*r
  have hN : (N:ℝ) ≤ 2*b/r := Nat.floor_le (by positivity)
  have hF : (F:Set ℝ) ⊆ Icc (-b) b := by
    intro x hx
    obtain ⟨k,hk,rfl⟩ := Finset.mem_image.mp hx
    have h₁ : (k:ℝ) ≤ N := by exact_mod_cast Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have h₂ : (k:ℝ)*r ≤ 2*b := (le_div_iff₀ hr).mp (h₁.trans hN)
    exact ⟨by nlinarith [Nat.cast_nonneg (α := ℝ) k],by linarith⟩
  have hc : IsCover r.toNNReal (Icc (-b) b) (F:Set ℝ) := by
    intro x hx
    let k := ⌊(x+b)/r⌋₊
    have h₀ : 0 ≤ (x+b)/r := div_nonneg (by linarith [hx.1]) hr.le
    have h₁ : (k:ℝ) ≤ (x+b)/r := Nat.floor_le h₀
    have h₂ : (x+b)/r < k+1 := Nat.lt_floor_add_one _
    have h₃ : k ≤ N := Nat.floor_le_floor (div_le_div_of_nonneg_right (by linarith [hx.2]) hr.le)
    refine ⟨-b+k*r,Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨k,Finset.mem_range.mpr (by omega),rfl⟩),?_⟩
    have h₄ := (le_div_iff₀ hr).mp h₁
    have h₅ := (div_lt_iff₀ hr).mp h₂
    change edist x (-b+k*r) ≤ (r.toNNReal:ℝ≥0∞)
    rw [edist_dist,Real.dist_eq]
    exact ENNReal.ofReal_le_ofReal (abs_le.mpr ⟨by linarith,by linarith⟩)
  have h₁ := hc.coveringNumber_le_encard hF
  rw [Set.encard_coe_eq_coe_finsetCard] at h₁
  have h₂ : coveringNumber r.toNNReal (Icc (-b) b) ≠ ⊤ := ne_top_of_le_ne_top (ENat.natCast_ne_top _) h₁
  refine ⟨h₂,?_⟩
  have h₃ : (coveringNumber r.toNNReal (Icc (-b) b)).toNat ≤ N+1 := by
    have h₄ := ENat.toNat_le_toNat h₁ (ENat.natCast_ne_top _)
    rw [ENat.toNat_natCast] at h₄
    exact h₄.trans (Finset.card_image_le.trans_eq (Finset.card_range _))
  have h₄ : ((coveringNumber r.toNNReal (Icc (-b) b)).toNat:ℝ) ≤ N+1 := by exact_mod_cast h₃
  have h₅ : 1 ≤ b/r := (one_le_div hr).mpr hb
  calc _ ≤ (N:ℝ)+1 := h₄
    _ ≤ 2*b/r+b/r := add_le_add hN h₅
    _ = _ := by ring

/-- The entropy of an interval, with scales written as eighth powers. -/
theorem entropyRoot_le_ofReal_rpow {p e : ℝ} (hp : 0 < p) (he : 0 < e) (hb : e ≤ p^8) :
    entropyRoot (Icc (-p^8) (p^8)) e ≤ ENNReal.ofReal (4*p*e^(-(1/8):ℝ)) := by
  obtain ⟨h₁,h₂⟩ := interval_cover he hb
  rw [entropyRoot,ite_eq_right h₁]
  refine ENNReal.ofReal_le_ofReal ?_
  let w := e^(-(1/8):ℝ)
  have hw : 0 < w := rpow_pos_of_pos he _
  have hw₈ : w^8 = e⁻¹ := by
    rw [← rpow_natCast,← rpow_mul he.le,← rpow_neg_one]
    norm_num
  let u := p*w
  have hu : 0 < u := mul_pos hp hw
  have h₃ : 3*p^8/e = 3*u^8 := by
    simp only [u]
    rw [mul_pow,hw₈]
    ring
  rw [h₃] at h₂
  refine sqrt_le_iff.mpr ⟨by positivity,?_⟩
  rcases Nat.eq_zero_or_pos (coveringNumber e.toNNReal (Icc (-p^8) (p^8))).toNat with h₀ | h₀
  · rw [h₀]
    simp only [Nat.cast_zero,mul_zero,log_zero]
    positivity
  have h₄ : (0:ℝ) < (coveringNumber e.toNNReal (Icc (-p^8) (p^8))).toNat := by exact_mod_cast h₀
  have h₅ : log (2*(coveringNumber e.toNNReal (Icc (-p^8) (p^8))).toNat) ≤ log ((2*u^2)^4) :=
    log_le_log (by positivity) (by nlinarith [pow_pos hu 8])
  refine h₅.trans ?_
  rw [log_pow]
  have h₆ := log_le_sub_one_of_pos (show 0 < 2*u^2 by positivity)
  have h₇ : (4*p*w)^2 = 16*u^2 := by
    simp only [u]
    ring
  change _ ≤ (4*p*w)^2
  rw [h₇]
  push_cast
  nlinarith [sq_nonneg u]

theorem entropyIntegral_le_ofReal_pow {p q : ℝ} (hp : 0 < p) (hq : 0 < q) (h : q ≤ p) :
    entropyIntegral (Icc (-p^8) (p^8)) (q^8) ≤ ENNReal.ofReal (8*p*q^7) := by
  have hq₈ : 0 < q^8 := pow_pos hq 8
  have hle : q^8 ≤ p^8 := pow_le_pow_left₀ hq.le h 8
  have hi : IntegrableOn (fun e : ℝ => 4*p*e^(-(1/8):ℝ)) (Ioc 0 (q^8)) := by
    have := (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := q^8) (r := -(1/8)) (by norm_num)).const_mul (4*p)
    exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hq₈.le).mp this
  have h₁ : ∫ e in Ioc 0 (q^8), 4*p*e^(-(1/8):ℝ) = 32/7*p*q^7 := by
    rw [← intervalIntegral.integral_of_le hq₈.le,intervalIntegral.integral_const_mul,
      integral_rpow (Or.inl (by norm_num)),zero_rpow (by norm_num)]
    have h₂ : (q^8)^(-(1/8)+1:ℝ) = q^7 := by
      rw [← rpow_natCast,← rpow_mul hq.le,← rpow_natCast]
      norm_num
    rw [h₂]
    ring
  calc _ ≤ ∫⁻ e in Ioc 0 (q^8), ENNReal.ofReal (4*p*e^(-(1/8):ℝ)) :=
        setLIntegral_mono' measurableSet_Ioc fun e he => entropyRoot_le_ofReal_rpow hp he.1
            (he.2.trans hle)
    _ = ENNReal.ofReal (32/7*p*q^7) := by
        rw [← h₁]
        refine (ofReal_integral_eq_lintegral_ofReal hi ?_).symm
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with e he
        have := rpow_nonneg he.1.le (-(1/8):ℝ)
        positivity
    _ ≤ _ := by
        refine ENNReal.ofReal_le_ofReal ?_
        have : 0 < p*q^7 := by positivity
        nlinarith

/-- The clipped regression function on a single design point. -/
def clipped (θ : ℝ) (_ : Unit) : ℝ := max (-1) (min 1 θ)

/-- The derivative of the clipped regression function at zero. -/
def clippedLinear : ℝ →ₗ[ℝ] Unit → ℝ := LinearMap.pi fun _ => LinearMap.id

theorem clipped_eq {θ : ℝ} (h : |θ| ≤ 1) (x : Unit) : clipped θ x = θ := by
  rw [clipped,min_eq_right (abs_le.mp h).2,max_eq_right (abs_le.mp h).1]

theorem clipped_zero (x : Unit) : clipped 0 x = 0 := clipped_eq (by simp) x

theorem abs_clipped_le_one (θ : ℝ) (x : Unit) : |clipped θ x| ≤ 1 :=
  abs_le.mpr ⟨le_max_left _ _,max_le (by norm_num) (min_le_left _ _)⟩

theorem abs_clipped_le_abs_sub (θ η : ℝ) (x : Unit) : |clipped θ x-clipped η x| ≤ |θ-η| := by
  have h := ((LipschitzWith.id (α := ℝ)).const_min 1).const_max (-1)
  simpa [Real.dist_eq,clipped] using h.dist_le_mul θ η

theorem clipped_measurable : Measurable (Function.uncurry clipped) := by
  change Measurable fun p : ℝ × Unit => max (-1) (min 1 p.1)
  fun_prop

theorem le_abs_clipped {θ b : ℝ} (hb₁ : b ≤ 1) (h : b < |θ|) (x : Unit) : b ≤ |clipped θ x| := by
  unfold clipped
  rcases abs_cases θ with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩
  · exact le_abs.mpr (Or.inl (le_max_of_le_right (le_min hb₁ (h₁ ▸ h.le))))
  · refine le_abs.mpr (Or.inr (le_neg.mpr (max_le (by linarith) (min_le_of_right_le (by linarith)))))

/-- The root scale, a small power of the sample size. -/
def rootScale (i : ℕ) : ℝ := (i:ℝ)^((240:ℕ):ℝ)⁻¹

theorem root_pow (i : ℕ) : rootScale i^240 = i := rpow_inv_natCast_pow (Nat.cast_nonneg i) (by norm_num)

theorem tendsto_rootScale : Tendsto rootScale atTop atTop :=
  (tendsto_rpow_atTop (by positivity)).comp tendsto_natCast_atTop_atTop

theorem tendsto_inv_rootScale : Tendsto (fun i => (rootScale i)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_rootScale

theorem sqrt_eq_rootScale_pow (i : ℕ) : √(i:ℝ) = rootScale i^120 := by
  have h : 0 ≤ rootScale i := rpow_nonneg (Nat.cast_nonneg i) _
  have h₁ : (i:ℝ) = (rootScale i^120)^2 := by
    rw [← pow_mul]
    exact (root_pow i).symm
  rw [h₁,sqrt_sq (pow_nonneg h _)]

theorem tendsto_inv_rootScale_pow {k : ℕ} (hk : k ≠ 0) (a : ℝ) :
    Tendsto (fun i => a*(rootScale i)⁻¹^k) atTop (𝓝 0) := by
  have h := (tendsto_inv_rootScale.pow k).const_mul a
  rwa [zero_pow hk,mul_zero] at h

/-- The standard normal law gives small intervals mass of the order of their length. -/
theorem le_normal_interval {r : ℝ} (hr₁ : r ≤ 1) :
    ENNReal.ofReal (r/3) ≤ gaussianReal 0 1 (Icc (-r) r) := by
  rw [gaussianReal_apply _ one_ne_zero]
  have h₁ : ∀ x ∈ Icc (-r) r, ENNReal.ofReal (1/6) ≤ gaussianPDF 0 1 x := fun x hx => by
    refine ENNReal.ofReal_le_ofReal ?_
    rw [gaussianPDFReal]
    simp only [NNReal.coe_one,mul_one,sub_zero]
    have h₂ : x^2 ≤ 1 := (sq_le_one_iff_abs_le_one x).mpr (abs_le.mpr ⟨by linarith [hx.1],by linarith [hx.2]⟩)
    have h₃ : 1/2 ≤ exp (-x^2/2) := by linarith [add_one_le_exp (-x^2/2)]
    have h₄ : √(2*π) ≤ 3 := sqrt_le_iff.mpr ⟨by norm_num,by linarith [pi_le_four]⟩
    have h₅ : 0 < √(2*π) := sqrt_pos.mpr (by positivity)
    have h₆ : 1/3 ≤ (√(2*π))⁻¹ := by
      rw [one_div]
      exact inv_anti₀ h₅ h₄
    calc (1/6:ℝ) = 1/3*(1/2) := by norm_num
      _ ≤ _ := mul_le_mul h₆ h₃ (by norm_num) (by positivity)
  calc ENNReal.ofReal (r/3) = ∫⁻ _ in Icc (-r) r, ENNReal.ofReal (1/6) := by
        rw [setLIntegral_const,Real.volume_Icc,← ENNReal.ofReal_mul (by norm_num)]
        congr 1
        ring
    _ ≤ _ := setLIntegral_mono' measurableSet_Icc h₁

theorem normal_square_eq_one : ∫ x, x^2 ∂gaussianReal 0 1 = 1 := by
  have h := variance_id_gaussianReal (μ := 0) (v := 1)
  rw [variance_of_integral_eq_zero aemeasurable_id (by simp)] at h
  simpa using h

/-- The rates of the example hold for every large exponent. -/
theorem gaussianRates_clipped {L : ℝ} (hL : 5/4 < L) : GaussianRates atTop clipped clippedLinear
    (ContinuousLinearMap.id ℝ ℝ) 1 (Measure.dirac ()) 2 0 1 (fun i => i) (fun _ => gaussianReal 0 1)
    (fun i => Icc (-((rootScale i)⁻¹^10)^8) (((rootScale i)⁻¹^10)^8)) (fun i => (rootScale i)⁻¹^96)
    (fun i => ((rootScale i)⁻¹^10)^8) (fun i => ((rootScale i)⁻¹^30)^8) (fun i => 8*rootScale i^10)
    (fun i => 8*(rootScale i)⁻¹^220) (fun _ => 1) 1 1 L := by
  have hy := tendsto_rootScale.eventually_ge_atTop 1
  have hu : ∀ᶠ i in atTop, (rootScale i)⁻¹ ≤ 1 := hy.mono fun i hi => inv_le_one_of_one_le₀ hi
  have hexp : Tendsto (fun i => rootScale i^48) atTop atTop :=
      (tendsto_pow_atTop (by norm_num)).comp tendsto_rootScale
  refine
    { noise := two_pos
      map_measurable := clipped_measurable
      linear_measurable := fun u => measurable_from_top
      nonneg := zero_le_one
      bounded := fun θ x => abs_clipped_le_one θ x
      lipschitz := fun θ η x => by
        rw [one_mul]
        exact abs_clipped_le_abs_sub θ η x
      linear_bound := fun u x => by simp [clippedLinear]
      represented := fun u => by simp [pairing,clippedLinear]
      size := tendsto_natCast_atTop_atTop
      centered := fun _ => integral_id_gaussianReal
      moment := ?_
      rate := ?_
      mass_nonneg := zero_le_one
      mass := ?_
      direction_nonneg := fun _ => zero_le_one
      direction := fun _ M => ?_
      direction_small := by simpa using tendsto_inv_rootScale_pow (k := 96) (by norm_num) 1
      exponent := by linarith
      measurable := fun _ => measurableSet_Icc
      radius := by simpa [← pow_mul] using tendsto_inv_rootScale_pow (k := 80) (by norm_num) 1
      wide := ?_
      near := .of_forall fun i θ hθ => by
        rw [sub_zero]
        exact abs_le.mpr hθ
      error_pos := ?_
      error := fun t => ?_
      square_bound := ?_
      noise_bound := ?_
      noise_nonneg := fun i => ?_
      square_entropy := ?_
      bias := ?_
      noise_entropy := ?_
      noise_start := ?_ }
  · refine ⟨∫⁻ θ : ℝ, ‖θ‖ₑ^4 ∂gaussianReal 0 1,?_,.of_forall fun _ => le_rfl⟩
    have h₁ := (memLp_id_gaussianReal (μ := 0) (v := 1) 4).integrable_norm_pow (by norm_num)
    have h₂ := h₁.hasFiniteIntegral
    rw [hasFiniteIntegral_iff_eNorm] at h₂
    refine ne_of_lt (lt_of_eq_of_lt (lintegral_congr fun θ => ?_) h₂)
    simp [eNorm_pow]
  · have h₁ := (tendsto_pow_mul_exp_neg_atTop_nhds_zero 5).comp hexp
    refine h₁.congr' ?_
    filter_upwards [hy] with i hi
    have h₂ : (0:ℝ) < rootScale i := one_pos.trans_le hi
    have h₃ : (i:ℝ)*((rootScale i)⁻¹^96)^2 = rootScale i^48 := by
      rw [← root_pow i]
      field_simp
    simp only [Function.comp_apply]
    rw [h₃,← root_pow i]
    ring_nf
  · have h₁ := ((tendsto_pow_mul_exp_neg_atTop_nhds_zero 2).comp hexp).eventually (gt_mem_nhds (show (0:ℝ) < 1/3 by norm_num))
    filter_upwards [hy,h₁,hu] with i hi h₁ hu
    have h₂ : (0:ℝ) < rootScale i := one_pos.trans_le hi
    have h₃ : (i:ℝ)*((rootScale i)⁻¹^96)^2 = rootScale i^48 := by
      rw [← root_pow i]
      field_simp
    have h₄ : (rootScale i)⁻¹^96 ≤ 1 := pow_le_one₀ (inv_nonneg.mpr h₂.le) hu
    have h₅ : 0 < (rootScale i)⁻¹^96 := pow_pos (inv_pos.mpr h₂) _
    rw [one_mul,h₃]
    refine le_trans (ENNReal.ofReal_le_ofReal ?_)
        ((le_normal_interval h₄).trans (measure_mono fun θ hθ => ?_))
    · have h₆ : (rootScale i^48)^2*exp (-rootScale i^48) < 1/3 := h₁
      have h₇ : (rootScale i)⁻¹^96*(rootScale i^48)^2 = 1 := by field_simp
      have h₈ := mul_lt_mul_of_pos_left h₆ h₅
      rw [← mul_assoc,h₇,one_mul] at h₈
      linarith
    · have h₆ : |θ| ≤ (rootScale i)⁻¹^96 := abs_le.mpr hθ
      change ∫ x, ‖clipped θ x-clipped 0 x‖^2 ∂Measure.dirac () ≤ _
      rw [integral_dirac,clipped_zero,clipped_eq (h₆.trans h₄),sub_zero,norm_eq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) h₆ 2
  · have h₁ (θ : ℝ) : M θ = θ*M 1 := by
      have := M.map_smul θ 1
      simpa using this
    have h₂ : (fun θ => M θ^2) = fun θ => θ^2*M 1^2 := funext fun θ => by rw [h₁ θ,mul_pow]
    rw [h₂,integral_mul_const,normal_square_eq_one,one_mul,one_mul,sqrt_sq_eq_abs]
  · refine ((tendsto_pow_atTop (n := 40) (by norm_num)).comp tendsto_rootScale).congr' ?_
    filter_upwards [hy] with i hi
    have h₂ : (0:ℝ) < rootScale i := one_pos.trans_le hi
    simp only [Function.comp_apply]
    rw [sqrt_eq_rootScale_pow]
    field_simp
  · filter_upwards [hy] with i hi
    have h₂ : (0:ℝ) < rootScale i := one_pos.trans_le hi
    positivity
  · have h₁ : Tendsto (fun i => ((rootScale i)⁻¹^10)^8+|t| * (rootScale i)⁻¹^120) atTop (𝓝 0) := by
      have h :=
          (tendsto_inv_rootScale_pow (k := 80) (by norm_num) 1).add
            (tendsto_inv_rootScale_pow (k := 120) (by norm_num) |t|)
      rw [add_zero] at h
      refine h.congr fun i => ?_
      ring
    filter_upwards [h₁.eventually (ge_mem_nhds one_pos),hy] with i hi hy θ hθ
    have h₂ : (0:ℝ) < rootScale i := one_pos.trans_le hy
    have h₃ : |θ-(t/√(i:ℝ)) • (1:ℝ)| ≤ 1 := by
      refine (abs_sub _ _).trans (le_trans (add_le_add (abs_le.mpr hθ) (le_of_eq ?_)) hi)
      rw [smul_eq_mul,mul_one,abs_div,sqrt_eq_rootScale_pow,abs_of_pos (pow_pos h₂ _),inv_pow,
          div_eq_mul_inv]
    rw [integral_dirac,remainder,clipped_eq h₃,clipped_zero]
    simp only [clippedLinear,sub_zero,LinearMap.pi_apply,LinearMap.id_apply,sub_self,norm_zero]
    exact (zero_pow two_ne_zero).trans_le (sq_nonneg _)
  · filter_upwards [hy,hu] with i hi hu
    have h₂ : (0:ℝ) < rootScale i := one_pos.trans_le hi
    have h₃ : 0 < (rootScale i)⁻¹ := inv_pos.mpr h₂
    have h₄ :=
        entropyIntegral_le_ofReal_pow (p := (rootScale i)⁻¹^10) (q := (rootScale i)⁻¹^20)
          (by positivity) (by positivity)
      (pow_le_pow_of_le_one h₃.le hu (by norm_num))
    have h₅ : 0 < (((rootScale i)⁻¹^10)^8)^2 := by positivity
    have h₆ := entropyIntegral_eq (Icc (-((rootScale i)⁻¹^10)^8) (((rootScale i)⁻¹^10)^8)) h₅ 1
    have h₇ : (((rootScale i)⁻¹^10)^8)^2*1 = ((rootScale i)⁻¹^20)^8 := by ring
    rw [h₇] at h₆
    rw [h₆] at h₄
    have h₈ := mul_le_mul_right h₄ (ENNReal.ofReal (rootScale i^160))
    rw [← mul_assoc,← ENNReal.ofReal_mul (by positivity),← ENNReal.ofReal_mul (by positivity)] at h₈
    have h₉ : rootScale i^160*(((rootScale i)⁻¹^10)^8)^2 = 1 := by field_simp
    have h₁₀ : rootScale i^160*(8*(rootScale i)⁻¹^10*((rootScale i)⁻¹^20)^7) = 8*rootScale i^10 := by field_simp
    rwa [h₉,ENNReal.ofReal_one,one_mul,h₁₀] at h₈
  · filter_upwards [hy,hu] with i hi hu
    have h₂ : (0:ℝ) < rootScale i := one_pos.trans_le hi
    have h₃ : 0 < (rootScale i)⁻¹ := inv_pos.mpr h₂
    refine (entropyIntegral_le_ofReal_pow (p := (rootScale i)⁻¹^10) (q := (rootScale i)⁻¹^30)
        (by positivity) (by positivity)
      (pow_le_pow_of_le_one h₃.le hu (by norm_num))).trans_eq ?_
    congr 1
    ring
  · have : 0 ≤ rootScale i := rpow_nonneg (Nat.cast_nonneg i) _
    positivity
  · refine (tendsto_inv_rootScale_pow (k := 30) (by norm_num) 8).congr' ?_
    filter_upwards [hy] with i hi
    have h₂ : (0:ℝ) < rootScale i := one_pos.trans_le hi
    rw [sqrt_eq_rootScale_pow]
    field_simp
  · have h :=
      (tendsto_inv_rootScale_pow (k := 240) (by norm_num) 1).add
        (tendsto_inv_rootScale_pow (k := 80) (by norm_num) 1)
    rw [add_zero] at h
    refine h.congr' ?_
    filter_upwards [hy] with i hi
    have h₂ : (0:ℝ) < rootScale i := one_pos.trans_le hi
    rw [← root_pow i]
    field_simp
  · refine (tendsto_inv_rootScale_pow (k := 100) (by norm_num) 8).congr' ?_
    filter_upwards [hy] with i hi
    have h₂ : (0:ℝ) < rootScale i := one_pos.trans_le hi
    rw [sqrt_eq_rootScale_pow]
    field_simp
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (tendsto_inv_rootScale_pow (k := 39) (by norm_num) 1024) ?_ ?_
    · filter_upwards [hy] with i hi
      have h₂ : (0:ℝ) < rootScale i := one_pos.trans_le hi
      positivity
    · filter_upwards [hy] with i hi
      have h₂ : (0:ℝ) < rootScale i := one_pos.trans_le hi
      have h₃ : √(log (i:ℝ)) ≤ 16*rootScale i := by
        refine sqrt_le_iff.mpr ⟨by positivity,?_⟩
        rw [← root_pow i,log_pow]
        push_cast
        nlinarith [log_le_sub_one_of_pos h₂]
      have h₄ : ((rootScale i)⁻¹^10)^8*√(log (i:ℝ))*(8*(rootScale i)⁻¹^220)^2/(((rootScale i)⁻¹^30)^8)^2 =
          64*(rootScale i)⁻¹^40*√(log (i:ℝ)) := by
        field_simp
        ring
      rw [h₄]
      refine (mul_le_mul_of_nonneg_left h₃ (by positivity)).trans_eq ?_
      field_simp
      norm_num

/-- Exponential Markov inequality for a sum. -/
theorem moment_tail_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {Z : Ω → ℝ}
    (hZ : Measurable Z) (t a : ℝ) :
    P {ω | a ≤ t*Z ω} ≤ ENNReal.ofReal (exp (-a))*expMoment P Z t := by
  have h₁ := mul_meas_ge_le_lintegral (μ := P) (hZ.const_mul t).exp.ennreal_ofReal (ENNReal.ofReal (exp a))
  have h₂ : {ω | a ≤ t*Z ω} ⊆ {ω | ENNReal.ofReal (exp a) ≤ ENNReal.ofReal (exp (t*Z ω))} := fun ω hω =>
    ENNReal.ofReal_le_ofReal (exp_le_exp.mpr hω)
  calc P {ω | a ≤ t*Z ω} = ENNReal.ofReal (exp (-a))*(ENNReal.ofReal (exp a)*P {ω | a ≤ t*Z ω}) := by
        rw [← mul_assoc,← ENNReal.ofReal_mul (exp_pos _).le,← exp_add,neg_add_cancel,exp_zero,ENNReal.ofReal_one,
          one_mul]
    _ ≤ _ := mul_le_mul_right ((mul_le_mul_right (measure_mono h₂) _).trans h₁) _

/-- The noise sum of the example. -/
def scalarSum {k : ℕ} (ω : Fin k → Unit × ℝ) : ℝ := noiseSum (fun _ => (1:ℝ)) ω

theorem scalar_measurable {k : ℕ} : Measurable (scalarSum (k := k)) := noiseSum_measurable measurable_const

theorem scalar_tail_le {k : ℕ} {b : ℝ} (hb : 0 ≤ b) (hb₁ : b ≤ 1) :
    noiseLaw ℝ (Measure.dirac ()) k {ω | k*b/8 < |scalarSum ω|} ≤ 2*ENNReal.ofReal (exp (-(k*b^2/256))) := by
  rcases hb.eq_or_lt with rfl | hb₀
  · refine prob_le_one.trans ?_
    simp
  have key (t : ℝ) (ht : t^2 = (b/16)^2) : noiseLaw ℝ (Measure.dirac ()) k {ω | k*b^2/128 ≤ t*scalarSum ω} ≤
      ENNReal.ofReal (exp (-(k*b^2/256))) := by
    have h₁ :=
        noise_le (V := ℝ) (Λ := Measure.dirac ()) (n := k) (r := fun _ => (1:ℝ)) (B := 1) (m := 1)
          (t := t)
      measurable_const (by simp) (by rw [ht];nlinarith) (by simp)
    refine (moment_tail_le scalar_measurable t _).trans ((mul_le_mul_right h₁ _).trans_eq ?_)
    rw [← ENNReal.ofReal_mul (exp_pos _).le,← exp_add,ht]
    congr 2
    ring
  have h₂ : {ω : Fin k → Unit × ℝ | k*b/8 < |scalarSum ω|} ⊆
      {ω | k*b^2/128 ≤ b/16*scalarSum ω} ∪ {ω | k*b^2/128 ≤ -(b/16)*scalarSum ω} := fun ω hω => by
    have hω' : k*b/8 < |scalarSum ω| := hω
    rcases lt_abs.mp hω' with h | h
    · refine Or.inl ?_
      have := mul_le_mul_of_nonneg_left h.le (show 0 ≤ b/16 by positivity)
      change k*b^2/128 ≤ b/16*scalarSum ω
      linarith
    · refine Or.inr ?_
      have := mul_le_mul_of_nonneg_left h.le (show 0 ≤ b/16 by positivity)
      change k*b^2/128 ≤ -(b/16)*scalarSum ω
      linarith
  refine (measure_mono h₂).trans ((measure_union_le _ _).trans ?_)
  rw [two_mul]
  exact add_le_add (key _ rfl) (key _ (by ring))

/-- Away from the truth the likelihood ratio is uniformly small when the noise sum is moderate. -/
theorem regressionWeight_le {k : ℕ} {b θ : ℝ} (hb : 0 ≤ b) (hb₁ : b ≤ 1) (h : b < |θ|)
    {ω : Fin k → Unit × ℝ}
    (hω : |scalarSum ω| ≤ k*b/8) :
    regressionWeight (whiten 2 clipped) 0 ω θ ≤ ENNReal.ofReal (exp (-(k*b^2/16))) := by
  refine ENNReal.ofReal_le_ofReal (exp_le_exp.mpr ?_)
  let D := 2⁻¹*clipped θ ()
  have h₁ : logRatio (whiten 2 clipped) 0 θ ω = D*scalarSum ω-k*(D^2/2) := by
    simp only [logRatio,whiten,clipped_zero,smul_zero,sub_zero,scalarSum,noiseSum]
    rw [Finset.mul_sum,Finset.sum_sub_distrib]
    congr 1
    · refine Finset.sum_congr rfl fun i _ => ?_
      simp [D,smul_eq_mul]
    · have h (x : Unit) : clipped θ x = clipped θ () := rfl
      simp [D,h,mul_pow]
  have h₂ : b/2 ≤ |D| := by
    simp only [D]
    rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2⁻¹)]
    linarith [le_abs_clipped hb₁ h ()]
  have h₃ : D*scalarSum ω ≤ |D| * (k*b/8) :=
    (le_abs_self _).trans ((abs_mul _ _).trans_le (mul_le_mul_of_nonneg_left hω (abs_nonneg _)))
  rw [h₁,← sq_abs D]
  have hk : (0:ℝ) ≤ k := Nat.cast_nonneg k
  have h₄ : 0 ≤ (|D|-b/2)*(|D|+b/4) := mul_nonneg (by linarith) (by positivity)
  have h₅ : |D| * (b/8)-|D|^2/2 ≤ -(b^2/16) := by nlinarith
  have h₆ := mul_le_mul_of_nonneg_left h₅ hk
  linarith

theorem outer_nebot {ι : Type*} {l : Filter ι} [l.NeBot] {Y : ι → Type*} [∀ i, MeasurableSpace (Y i)]
    {P : ∀ i, Measure (Y i)} [∀ i, IsProbabilityMeasure (P i)] : (outerLimit l P).NeBot := by
  refine ⟨fun h => ?_⟩
  have h₁ : (∅ : Set (Σ i, Y i)) ∈ outerLimit l P := by simp [h]
  have h₂ : Tendsto (fun i => P i {x | (⟨i,x⟩ : Σ i, Y i) ∉ (∅ : Set (Σ i, Y i))}) l (𝓝 0) := h₁
  simp only [mem_empty_iff_false,not_false_eq_true,ofPred_true,measure_univ] at h₂
  exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds h₂)
attribute [instance] outer_nebot

variable {R : ∀ i : ℕ, Kernel (Fin i → Unit × ℝ) ℝ} [∀ i, IsMarkovKernel (R i)]

/-- The posterior mass outside the shrinking intervals is negligible at the printed exponential scale. -/
theorem tendsto_clipped_excluded
    (hR : ∀ i, IsPosterior (gaussianReal 0 1) (regressionModel clipped_measurable (Measure.dirac ()) 2 i) (R i)) :
    Tendsto (fun q : Σ i : ℕ, Fin i → Unit × ℝ =>
      R q.1 q.2 (Icc (-((rootScale q.1)⁻¹^10)^8) (((rootScale q.1)⁻¹^10)^8))ᶜ/
        ENNReal.ofReal (exp (-((7+1)*(q.1*((rootScale q.1)⁻¹^96)^2)))))
      (outerLimit atTop fun i => regressionModel clipped_measurable (Measure.dirac ()) 2 i 0) (𝓝 0) := by
  refine tendsto_outer_transfer (P := fun i => noiseLaw ℝ (Measure.dirac ()) i)
      (T := fun _ => regressionData clipped 2 0)
    (.of_forall fun i => (dataEquiv clipped_measurable two_ne_zero 0).measurableEmbedding) ?_
  let P := fun i : ℕ => noiseLaw ℝ (Measure.dirac ()) i
  let b := fun i => ((rootScale i)⁻¹^10)^8
  have hy := tendsto_rootScale.eventually_ge_atTop 1
  have hr := (gaussianRates_clipped (L := 2) (by norm_num)).prior_rates
  have hf := (gaussianRates_clipped (L := 2) (by norm_num)).norm_whiten_le
  have h₁ :=
      tendsto_measure_noiseLaw_setOf_le (V := ℝ) (whiten_measurable clipped_measurable 2) hf hr
  have hN {i : ℕ} (hi : 1 ≤ rootScale i) : (i:ℝ)*((rootScale i)⁻¹^96)^2 = rootScale i^48 := by
    have h₂ : (0:ℝ) < rootScale i := one_pos.trans_le hi
    rw [← root_pow i]
    field_simp
  have hB {i : ℕ} (hi : 1 ≤ rootScale i) : (i:ℝ)*b i^2 = rootScale i^80 := by
    have h₂ : (0:ℝ) < rootScale i := one_pos.trans_le hi
    simp only [b]
    rw [← root_pow i]
    field_simp
  have hb₁ {i : ℕ} (hi : 1 ≤ rootScale i) : 0 ≤ b i ∧ b i ≤ 1 := by
    have h₂ : (0:ℝ) < rootScale i := one_pos.trans_le hi
    have h₃ : 0 ≤ (rootScale i)⁻¹ := inv_nonneg.mpr h₂.le
    exact ⟨by positivity,pow_le_one₀ (by positivity) (pow_le_one₀ h₃ (inv_le_one_of_one_le₀ hi))⟩
  have h₂ : Tendsto (fun i => P i {ω | i*b i/8 < |scalarSum ω|}) atTop (𝓝 0) := by
    have h₃ : Tendsto (fun i => 2*ENNReal.ofReal (exp (-(rootScale i^80/256)))) atTop (𝓝 0) := by
      have h₄ : Tendsto (fun i => exp (-(rootScale i^80/256))) atTop (𝓝 0) :=
        tendsto_exp_neg_atTop_nhds_zero.comp
          (((tendsto_pow_atTop (by norm_num)).comp tendsto_rootScale).atTop_div_const (by norm_num))
      simpa using ENNReal.Tendsto.const_mul (ENNReal.tendsto_ofReal h₄) (Or.inr (ENNReal.ofNat_ne_top (n := 2)))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h₃ (.of_forall fun _ => zero_le) ?_
    filter_upwards [hy] with i hi
    refine (scalar_tail_le (hb₁ hi).1 (hb₁ hi).2).trans_eq ?_
    rw [hB hi]
  have e₁ : ∀ᶠ q : Σ i : ℕ, Fin i → Unit × ℝ in outerLimit atTop P, |scalarSum q.2| ≤ q.1*b q.1/8 :=
    h₂.congr fun i => congrArg (P i) (by ext ω;simp)
  have e₂ : ∀ᶠ q : Σ i : ℕ, Fin i → Unit × ℝ in outerLimit atTop P,
      ENNReal.ofReal (exp (-(2*(q.1*((rootScale q.1)⁻¹^96)^2)))) <
        ∫⁻ θ, regressionWeight (whiten 2 clipped) 0 q.2 θ ∂gaussianReal 0 1 :=
    h₁.congr fun i => congrArg (P i) (by ext ω;simp)
  have e₃ : ∀ᶠ q : Σ i : ℕ, Fin i → Unit × ℝ in outerLimit atTop P,
      (∀ F : Measure ℝ, R q.1 (regressionData clipped 2 0 q.2) =
        weightedUpdate (gaussianReal 0 1) (regressionWeight (whiten 2 clipped) 0 q.2) F) ∧
      ∫⁻ θ, regressionWeight (whiten 2 clipped) 0 q.2 θ ∂gaussianReal 0 1 ∈ Ioo 0 ∞ :=
    eventually_outerLimit (p := fun q : Σ i : ℕ, Fin i → Unit × ℝ =>
      (∀ F : Measure ℝ, R q.1 (regressionData clipped 2 0 q.2) =
        weightedUpdate (gaussianReal 0 1) (regressionWeight (whiten 2 clipped) 0 q.2) F) ∧
      ∫⁻ θ, regressionWeight (whiten 2 clipped) 0 q.2 θ ∂gaussianReal 0 1 ∈ Ioo 0 ∞)
      (.of_forall fun i =>
        (ae_regressionData_eq_weightedUpdate clipped_measurable two_ne_zero 0 (hR i)).and
        (ae_lintegral_regressionWeight_mem_Ioo_zero (whiten_measurable clipped_measurable 2) 0
          (gaussianReal 0 1)))
  let c := fun i => ENNReal.ofReal (exp (10*rootScale i^48-rootScale i^80/16))
  have hc : Tendsto c atTop (𝓝 0) := by
    have h₃ : Tendsto (fun i => rootScale i^48) atTop atTop :=
        (tendsto_pow_atTop (by norm_num)).comp tendsto_rootScale
    have h₄ : Tendsto (fun i => exp (10*rootScale i^48-rootScale i^80/16)) atTop (𝓝 0) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (tendsto_exp_neg_atTop_nhds_zero.comp h₃)
        (.of_forall fun _ => (exp_pos _).le) ?_
      filter_upwards [tendsto_rootScale.eventually_ge_atTop 176] with i hi
      refine exp_le_exp.mpr ?_
      have h₅ : (176:ℝ) ≤ rootScale i^32 := hi.trans (le_self_pow₀ (by linarith) (by norm_num))
      have h₆ : rootScale i^80 = rootScale i^48*rootScale i^32 := by ring
      have h₇ : 0 < rootScale i^48 := pow_pos (by linarith) _
      rw [h₆]
      nlinarith
    simpa [c] using ENNReal.tendsto_ofReal h₄
  have hc' : Tendsto (fun q : Σ i : ℕ, Fin i → Unit × ℝ => c q.1) (outerLimit atTop P) (𝓝 0) :=
    hc.comp fun s hs => index_limit (P := P) hs
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hc' (.of_forall fun _ => zero_le) ?_
  filter_upwards [e₁,e₂,e₃,index_limit (P := P) hy] with ⟨i,ω⟩ g₁ g₂ g₃ hi
  let Sᵢ := Icc (-b i) (b i)
  have hS : MeasurableSet Sᵢᶜ := measurableSet_Icc.compl
  change R i (regressionData clipped 2 0 ω) (Icc (-((rootScale i)⁻¹^10)^8) (((rootScale i)⁻¹^10)^8))ᶜ/
    ENNReal.ofReal (exp (-((7+1)*(i*((rootScale i)⁻¹^96)^2)))) ≤ c i
  rw [g₃.1 (gaussianReal 0 1)]
  have h₃ : (∫⁻ θ in Sᵢᶜ, regressionWeight (whiten 2 clipped) 0 ω θ ∂gaussianReal 0 1) ≤
      ENNReal.ofReal (exp (-(rootScale i^80/16))) := by
    calc _ ≤ ∫⁻ _ in Sᵢᶜ, ENNReal.ofReal (exp (-(rootScale i^80/16))) ∂gaussianReal 0 1 := by
          refine setLIntegral_mono' hS fun θ hθ => ?_
          rw [← hB hi]
          refine regressionWeight_le (hb₁ hi).1 (hb₁ hi).2 ?_ g₁
          by_contra hn
          exact hθ (abs_le.mp (not_lt.mp hn))
      _ ≤ _ := by
          rw [setLIntegral_const]
          exact mul_le_of_le_one_right' prob_le_one
  rw [weightedUpdate_apply g₃.2 hS]
  have h₄ : ENNReal.ofReal (exp (-(2*rootScale i^48))) ≤
      ∫⁻ θ, regressionWeight (whiten 2 clipped) 0 ω θ ∂gaussianReal 0 1 := by
    rw [← hN hi]
    exact le_of_lt g₂
  refine (ENNReal.div_le_div_right (ENNReal.div_le_div h₃ h₄) _).trans_eq ?_
  rw [hN hi,← ENNReal.ofReal_div_of_pos (exp_pos _),← exp_sub,← ENNReal.ofReal_div_of_pos (exp_pos _),← exp_sub]
  simp only [c]
  congr 2
  ring

/-- The example satisfies all conditions, with the printed exponent for unit constants. -/
theorem gaussianConditions_clipped
    (hR : ∀ i, IsPosterior (gaussianReal 0 1) (regressionModel clipped_measurable (Measure.dirac ()) 2 i) (R i)) :
    GaussianConditions atTop clipped clipped_measurable clippedLinear (ContinuousLinearMap.id ℝ ℝ) 1
      (Measure.dirac ()) 2 0 1 (fun i => i) (fun _ => gaussianReal 0 1) R
      (fun i => Icc (-((rootScale i)⁻¹^10)^8) (((rootScale i)⁻¹^10)^8)) (fun i => (rootScale i)⁻¹^96)
      (fun i => ((rootScale i)⁻¹^10)^8) (fun i => ((rootScale i)⁻¹^30)^8) (fun i => 8*rootScale i^10)
      (fun i => 8*(rootScale i)⁻¹^220) (fun _ => 1) 1 1 (2*(2*1^2+1)+1) := by
  have h : (2*(2*1^2+1)+1:ℝ) = 7 := by norm_num
  rw [h]
  exact ⟨gaussianRates_clipped (by norm_num),hR,tendsto_clipped_excluded hR⟩

/-- The printed variance is wrong at noise level two: the posterior law in the example does not converge to the
normal law with the printed variance, for any version of the posterior. -/
theorem not_tendsto_law_unscaled_variance
    (hR : ∀ i, IsPosterior (gaussianReal 0 1) (regressionModel clipped_measurable (Measure.dirac ()) 2 i) (R i)) :
    ¬Tendsto (fun q : Σ i : ℕ, Fin i → Unit × ℝ => law (R q.1 q.2)
      (f := fun θ => √(q.1:ℝ)*(inner ℝ (1:ℝ) (ContinuousLinearMap.id ℝ ℝ θ)-
        noiseStatistic clipped clippedLinear (ContinuousLinearMap.id ℝ ℝ) (1:ℝ) 0 1 q.2))
      ((((innerSL ℝ (1:ℝ) ∘L ContinuousLinearMap.id ℝ ℝ).continuous.measurable).sub_const _).const_mul _))
        (outerLimit atTop fun i => regressionModel clipped_measurable (Measure.dirac ()) 2 i 0)
        (𝓝 (centered (∫ x, ‖clippedLinear 1 x‖^2 ∂Measure.dirac ()).toNNReal)) := by
  intro h
  have h₁ := tendsto_gaussian_normal (gaussianConditions_clipped hR)
  have h₂ := tendsto_nhds_unique h h₁
  have h₃ : ∫ x, ‖clippedLinear 1 x‖^2 ∂Measure.dirac () = 1 := by simp [clippedLinear]
  rw [h₃] at h₂
  have h₄ := congrArg (fun Q : ProbabilityMeasure ℝ => Var[id; (Q : Measure ℝ)]) h₂
  simp only [centered,ProbabilityMeasure.coe_mk,variance_id_gaussianReal] at h₄
  norm_num at h₄

/-- The example meets the printed rate in Condition 3.4. -/
theorem tendsto_clipped_rate_square :
    Tendsto (fun i : ℕ => (i:ℝ)^2*exp (-(i*((rootScale i)⁻¹^96)^2))) atTop (𝓝 0) := by
  have hexp : Tendsto (fun i => rootScale i^48) atTop atTop :=
      (tendsto_pow_atTop (by norm_num)).comp tendsto_rootScale
  refine ((tendsto_pow_mul_exp_neg_atTop_nhds_zero 10).comp hexp).congr' ?_
  filter_upwards [tendsto_rootScale.eventually_ge_atTop 1] with i hi
  have h₂ : (0:ℝ) < rootScale i := one_pos.trans_le hi
  have h₃ : (i:ℝ)*((rootScale i)⁻¹^96)^2 = rootScale i^48 := by
    rw [← root_pow i]
    field_simp
  simp only [Function.comp_apply]
  rw [h₃,← root_pow i]
  ring_nf

/-- The printed variance fails for an actual posterior. -/
theorem exists_isPosterior_not_tendsto_variance :
    ∃ (R : ∀ i : ℕ, Kernel (Fin i → Unit × ℝ) ℝ) (_ : ∀ i, IsMarkovKernel (R i)),
    (∀ i, IsPosterior (gaussianReal 0 1) (regressionModel clipped_measurable (Measure.dirac ()) 2 i) (R i)) ∧
    ¬Tendsto (fun q : Σ i : ℕ, Fin i → Unit × ℝ => law (R q.1 q.2)
      (f := fun θ => √(q.1:ℝ)*(inner ℝ (1:ℝ) (ContinuousLinearMap.id ℝ ℝ θ)-
        noiseStatistic clipped clippedLinear (ContinuousLinearMap.id ℝ ℝ) (1:ℝ) 0 1 q.2))
      ((((innerSL ℝ (1:ℝ) ∘L ContinuousLinearMap.id ℝ ℝ).continuous.measurable).sub_const _).const_mul _))
        (outerLimit atTop fun i => regressionModel clipped_measurable (Measure.dirac ()) 2 i 0)
        (𝓝 (centered (∫ x, ‖clippedLinear 1 x‖^2 ∂Measure.dirac ()).toNNReal)) := by
  choose R h₁ h₂ using fun i : ℕ => posterior_exists (n := i) (Λ := Measure.dirac ()) clipped_measurable
    (two_ne_zero (α := ℝ)) (gaussianReal 0 1)
  exact ⟨R,h₁,h₂,not_tendsto_law_unscaled_variance h₂⟩


end NonparametricBayes.NonlinearInverseProblem
