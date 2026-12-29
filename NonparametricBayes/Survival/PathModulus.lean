/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import NonparametricBayes.Survival.PathLimit
import NonparametricBayes.Survival.ProcessLimit
import NonparametricBayes.Survival.TentTail

/-! # Equicontinuity of random tent expansions
The first levels of a tent expansion are Lipschitz, with a constant given by the largest coefficients of these levels. If the means of the largest coefficients of each level are bounded, and the mean of the supremum of the high levels is small, then the paths are asymptotically equicontinuous. This is used for Theorem 3 of Castillo and van der Pas, arXiv:2005.02889v3.
-/
open MeasureTheory ProbabilityTheory EmpiricalProcess Set Filter unitInterval
open scoped ENNReal Topology
noncomputable section
namespace NonparametricBayes.PathModulus
open TentTail

theorem abs_dyadicUnitRamp_le_abs_sub (u v : ℝ) : |dyadicUnitRamp u-dyadicUnitRamp v| ≤ |u-v| := by
  have h₁ : |min 1 u-min 1 v| ≤ |u-v| := (abs_min_sub_min_le_max 1 u 1 v).trans (by simp)
  have h₂ : |max 0 (min 1 u)-max 0 (min 1 v)| ≤ |min 1 u-min 1 v| := (abs_max_sub_max_le_max 0 (min 1 u) 0 (min 1 v)).trans (by simp)
  exact h₂.trans h₁

theorem abs_dyadicRamp_le (l : List Bool) (x y : I) : |dyadicRamp l x-dyadicRamp l y| ≤
    2^l.length*|(x : ℝ)-y| := by
  refine (abs_dyadicUnitRamp_le_abs_sub _ _).trans_eq ?_
  have e : (x : ℝ)*2^l.length-wordIndex l-((y : ℝ)*2^l.length-wordIndex l) = 2^l.length*((x : ℝ)-y) := by ring
  rw [e,abs_mul,abs_of_pos (by positivity)]

theorem abs_dyadicTent_le (l : List Bool) (x y : I) : |dyadicTent l x-dyadicTent l y| ≤
    4*2^l.length*|(x : ℝ)-y| := by
  have h₀ := abs_dyadicRamp_le (false::l) x y
  have h₁ := abs_dyadicRamp_le (true::l) x y
  simp only [List.length_cons,pow_succ] at h₀ h₁
  have e : dyadicTent l x-dyadicTent l y = (dyadicRamp (false::l) x-dyadicRamp (false::l) y)-(dyadicRamp (true::l) x-dyadicRamp (true::l) y) := by
    unfold dyadicTent
    ring
  rw [e]
  refine (abs_sub _ _).trans ?_
  linarith

/-- The Lipschitz constant of a level. -/
theorem abs_tentLevel_le (z : List Bool → ℝ) (k : ℕ) (x y : I) : |tentLevel z k x-tentLevel z k y| ≤
    4*(2 : ℝ)^k*2^k*levelMax z k*|(x : ℝ)-y| := by
  unfold tentLevel
  rw [← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have h₁ : (1 : ℝ) ≤ 2*(√2)^k := by
    have : (1 : ℝ) ≤ (√2)^k := one_le_pow₀ (Real.one_le_sqrt.mpr one_le_two)
    linarith
  have h : ∀ l ∈ binaryLevel k, |z l/(2*(√2)^k)*dyadicTent l x-z l/(2*(√2)^k)*dyadicTent l y| ≤ levelMax z k*(4*2^k*|(x : ℝ)-y|) := fun l hl => by
    have hk := mem_binaryLevel_iff_length_eq.mp hl
    rw [← mul_sub,abs_mul]
    refine mul_le_mul ?_ ((abs_dyadicTent_le l x y).trans_eq (by rw [hk])) (abs_nonneg _)
        (levelMax_nonneg z k)
    rw [abs_div,abs_of_pos (by linarith : (0 : ℝ) < 2*(√2)^k)]
    exact (div_le_self (abs_nonneg _) h₁).trans (le_levelMax z hk)
  refine (Finset.sum_le_sum h).trans_eq ?_
  rw [Finset.sum_const,card_binaryLevel,nsmul_eq_mul]
  push_cast
  ring

/-- A tent path with K levels and slope c. -/
def tentPath (c : ℝ) (z : List Bool → ℝ) (K : ℕ) (x : I) : ℝ := c*x+∑ k ∈ Finset.range K, tentLevel z k x

/-- The modulus of continuity of a tent path. -/
theorem abs_tentPath_le (c : ℝ) (z : List Bool → ℝ) (J K : ℕ) (x y : I) {r : ℝ}
    (hr : ∀ x, |tail z J K x| ≤ r) (hr₀ : 0 ≤ r) :
    |tentPath c z K x-tentPath c z K y| ≤ (|c|+∑ k ∈ Finset.range J, 4*(2 : ℝ)^k*2^k*levelMax z k)*|(x : ℝ)-y|+2*r := by
  have low (K' : ℕ) (hK : K' ≤ J) : |c*x+∑ k ∈ Finset.range K', tentLevel z k x-(c*y+∑ k ∈ Finset.range K', tentLevel z k y)| ≤ (|c|+∑ k ∈ Finset.range J, 4*(2 : ℝ)^k*2^k*levelMax z k)*|(x : ℝ)-y| := by
    have e : c*x+∑ k ∈ Finset.range K', tentLevel z k x-(c*y+∑ k ∈ Finset.range K', tentLevel z k y) = c*((x : ℝ)-y)+∑ k ∈ Finset.range K', (tentLevel z k x-tentLevel z k y) := by
      rw [Finset.sum_sub_distrib]
      ring
    rw [e,add_mul,Finset.sum_mul]
    refine (abs_add_le _ _).trans (add_le_add (abs_mul _ _).le ?_)
    refine (Finset.abs_sum_le_sum_abs _ _).trans
        ((Finset.sum_le_sum fun k _ => abs_tentLevel_le z k x y).trans ?_)
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.mpr hK) fun k _ _ => mul_nonneg (mul_nonneg (by positivity) (levelMax_nonneg z k)) (abs_nonneg _)
  rcases le_total K J with h | h
  · exact (low K h).trans (le_add_of_nonneg_right (by linarith))
  · have e (x : I) : tentPath c z K x = c*x+∑ k ∈ Finset.range J, tentLevel z k x+tail z J K x := by
      rw [tentPath,tail,← Finset.sum_range_add_sum_Ico _ h,add_assoc]
    rw [e,e]
    have h₁ : c*x+∑ k ∈ Finset.range J, tentLevel z k x+tail z J K x-(c*y+∑ k ∈ Finset.range J, tentLevel z k y+tail z J K y) = (c*x+∑ k ∈ Finset.range J, tentLevel z k x-(c*y+∑ k ∈ Finset.range J, tentLevel z k y))+(tail z J K x-tail z J K y) := by ring
    rw [h₁]
    refine (abs_add_le _ _).trans (add_le_add (low J le_rfl) ((abs_sub _ _).trans ?_))
    linarith [hr x,hr y]

variable {Ω : ℕ → Type*} [∀ j, MeasurableSpace (Ω j)] {μ : ∀ j, Measure (Ω j)} {X : ∀ j, Ω j → LInf I} {c : ∀ j, Ω j → ℝ} {z : ∀ j, Ω j → List Bool → ℝ} {K : ℕ → ℕ}

/-- Random tent paths are asymptotically equicontinuous. -/
theorem asymptoticallyEquicontinuous_equicontinuous
    (hX : ∀ j ω x, X j ω x = tentPath (c j ω) (z j ω) (K j) x) (hc : ∀ j, Measurable (c j))
      (hz : ∀ j k, Measurable fun ω => levelMax (z j ω) k)
    (h₀ : ∃ M : ℝ, ∀ᶠ j in atTop, ∫⁻ ω, ENNReal.ofReal |c j ω| ∂μ j ≤ ENNReal.ofReal M) (h₁ : ∀ k, ∃ M : ℝ, ∀ᶠ j in atTop, ∫⁻ ω, ENNReal.ofReal (levelMax (z j ω) k) ∂μ j ≤ ENNReal.ofReal M)
    (h₂ : ∀ ε : ℝ, 0 < ε → ∃ J, ∀ᶠ j in atTop, ∫⁻ ω, ENNReal.ofReal (tailBound (z j ω) J (K j)) ∂μ j ≤ ENNReal.ofReal ε) : AsymptoticallyEquicontinuous μ X atTop := by
  intro ε η hε hη
  obtain ⟨J,hJ⟩ := h₂ (ε/4*(η/8)) (by positivity)
  obtain ⟨M₀,hM₀⟩ := h₀
  choose M hM using h₁
  -- the mean of the Lipschitz constant of the first levels
  let A (j : ℕ) (ω : Ω j) : ℝ≥0∞ := ENNReal.ofReal |c j ω|+∑ k ∈ Finset.range J, ENNReal.ofReal (4*(2 : ℝ)^k*2^k)*ENNReal.ofReal (levelMax (z j ω) k)
  have mA (j : ℕ) : Measurable (A j) := ((continuous_abs.measurable.comp (hc j)).ennreal_ofReal).add (Finset.measurable_fun_sum _ fun k _ => ((hz j k).ennreal_ofReal).const_mul _)
  let R : ℝ := max M₀ 0+∑ k ∈ Finset.range J, 4*(2 : ℝ)^k*2^k*max (M k) 0
  have hR : 0 ≤ R := add_nonneg (le_max_right _ _) (Finset.sum_nonneg fun k _ => mul_nonneg (by positivity) (le_max_right _ _))
  have hA : ∀ᶠ j in atTop, ∫⁻ ω, A j ω ∂μ j ≤ ENNReal.ofReal R := by
    have h := (Finset.eventually_all (Finset.range J)).mpr fun k _ => hM k
    filter_upwards [hM₀,h] with j h₃ h₄
    have m (k : ℕ) : Measurable fun ω => ENNReal.ofReal (4*(2 : ℝ)^k*2^k)*ENNReal.ofReal (levelMax (z j ω) k) := ((hz j k).ennreal_ofReal).const_mul _
    have m₀ : Measurable fun ω => ENNReal.ofReal |c j ω| := (continuous_abs.measurable.comp (hc j)).ennreal_ofReal
    change ∫⁻ ω, (ENNReal.ofReal |c j ω|+∑ k ∈ Finset.range J, ENNReal.ofReal (4*(2 : ℝ)^k*2^k)*ENNReal.ofReal (levelMax (z j ω) k)) ∂μ j ≤ _
    rw [lintegral_add_left m₀,lintegral_finsetSum _ fun k _ => m k,ENNReal.ofReal_add (le_max_right _ _) (Finset.sum_nonneg fun k _ => mul_nonneg (by positivity) (le_max_right _ _)),ENNReal.ofReal_sum_of_nonneg fun k _ => mul_nonneg (by positivity) (le_max_right _ _)]
    refine add_le_add (h₃.trans (ENNReal.ofReal_le_ofReal (le_max_left _ _))) (Finset.sum_le_sum fun k hk => ?_)
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ 4*(2 : ℝ)^k*2^k)]
    exact mul_le_mul' le_rfl ((h₄ k hk).trans (ENNReal.ofReal_le_ofReal (le_max_left _ _)))
  let q : ℝ := 8*(R+1)/η
  have hq : 0 < q := by positivity
  let δ : ℝ := ε/(4*q)
  have hδ : 0 < δ := by positivity
  refine ⟨δ,hδ,?_⟩
  have hb : ∀ᶠ j in atTop, μ j {ω | ∃ s t, dist s t < δ ∧ ε < |X j ω s-X j ω t|} ≤ ENNReal.ofReal (η/2) := by
    filter_upwards [hA,hJ] with j h₃ h₄
    let S (ω : Ω j) : ℝ≥0∞ := ENNReal.ofReal (tailBound (z j ω) J (K j))
    have mS : Measurable S := (Finset.measurable_fun_sum _ fun k _ => (hz j k).div_const _).ennreal_ofReal
    have sub : {ω | ∃ s t, dist s t < δ ∧ ε < |X j ω s-X j ω t|} ⊆ {ω | ENNReal.ofReal q ≤ A j ω} ∪ {ω | ENNReal.ofReal (ε/4) ≤ S ω} := by
      rintro ω ⟨s,t,hst,hω⟩
      by_contra hn
      rw [mem_union,not_or] at hn
      have h₅ : A j ω < ENNReal.ofReal q := not_le.mp hn.1
      have h₆ : S ω < ENNReal.ofReal (ε/4) := not_le.mp hn.2
      have h₇ : |c j ω|+∑ k ∈ Finset.range J, 4*(2 : ℝ)^k*2^k*levelMax (z j ω) k < q := by
        refine (ENNReal.ofReal_lt_ofReal_iff hq).mp (lt_of_eq_of_lt ?_ h₅)
        rw [ENNReal.ofReal_add (abs_nonneg _) (Finset.sum_nonneg fun k _ => mul_nonneg (by positivity) (levelMax_nonneg _ k)),ENNReal.ofReal_sum_of_nonneg fun k _ => mul_nonneg (by positivity) (levelMax_nonneg _ k)]
        exact congrArg (ENNReal.ofReal |c j ω|+·) (Finset.sum_congr rfl fun k _ => ENNReal.ofReal_mul (by positivity))
      have h₈ : ∀ x, |tail (z j ω) J (K j) x| ≤ ε/4 := fun x => (tail_le _ _ _ x).trans ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).mp h₆).le
      have h₉ := abs_tentPath_le (c j ω) (z j ω) J (K j) s t h₈ (by positivity)
      rw [hX,hX] at hω
      have h₁₀ : |(s : ℝ)-t| < δ := hst
      have h₁₁ : (|c j ω|+∑ k ∈ Finset.range J, 4*(2 : ℝ)^k*2^k*levelMax (z j ω) k)*|(s : ℝ)-t| ≤ q*δ := mul_le_mul h₇.le h₁₀.le (abs_nonneg _) hq.le
      have h₁₂ : q*δ = ε/4 := by
        change q*(ε/(4*q)) = ε/4
        field_simp
      linarith
    refine (measure_mono sub).trans ((measure_union_le _ _).trans ?_)
    have b₁ : μ j {ω | ENNReal.ofReal q ≤ A j ω} ≤ ENNReal.ofReal (η/8) := by
      refine (meas_ge_le_lintegral_div (mA j).aemeasurable (ENNReal.ofReal_pos.mpr hq).ne' ENNReal.ofReal_ne_top).trans ((ENNReal.div_le_div_right h₃ _).trans ?_)
      rw [← ENNReal.ofReal_div_of_pos hq]
      refine ENNReal.ofReal_le_ofReal ?_
      change R/(8*(R+1)/η) ≤ η/8
      rw [div_div_eq_mul_div,div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    have b₂ : μ j {ω | ENNReal.ofReal (ε/4) ≤ S ω} ≤ ENNReal.ofReal (η/8) := by
      refine (meas_ge_le_lintegral_div mS.aemeasurable (ENNReal.ofReal_pos.mpr (by positivity : 0 < ε/4)).ne' ENNReal.ofReal_ne_top).trans ((ENNReal.div_le_div_right h₄ _).trans ?_)
      rw [← ENNReal.ofReal_div_of_pos (by positivity)]
      refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
      field_simp
    refine (add_le_add b₁ b₂).trans ?_
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  refine (limsup_le_of_le (by isBoundedDefault) hb).trans_lt ?_
  exact (ENNReal.ofReal_lt_ofReal_iff hη).mpr (by linarith)

end NonparametricBayes.PathModulus
