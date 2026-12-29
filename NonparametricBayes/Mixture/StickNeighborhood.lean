/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Mixture.StickMixture

/-! # The prior mass of a neighborhood of a finite mixing measure
Used for Ascolani (2026), arXiv:2606.29109v1, Theorem 1, PDF p. 6. Let the true mixing measure have `K` atoms. If the first `K-1` breaks, the first `K` locations, and one minus the break `K` are close to their true values, then the random mixing measure is close to the true one. The prior mass of this neighborhood is at least of the order `s^(K-1+m+KD)`. The theorems below write `K+1` for the number of atoms, and the exponent is then `K+m+(K+1)D`.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal
namespace NonparametricBayes.StickNeighborhood
open AtomicMixture StickMixture

/-- A lower bound for the mass of an interval under a beta law. -/
theorem beta_interval_le {m : ℝ≥0} (hm : 0 < m) {a b c : ℝ} (ha : 0 < a) (hb : b < 1) (hc : 0 ≤ c)
    (h : ∀ x ∈ Icc a b, c ≤ (1-x)^((m : ℝ)-1)) :
    ENNReal.ofReal (1/beta 1 m*c*(b-a)) ≤ betaMeasure 1 m (Icc a b) := by
  have h₀ : 0 < beta 1 (m : ℝ) := beta_pos zero_lt_one (NNReal.coe_pos.mpr hm)
  unfold betaMeasure
  rw [withDensity_apply _ measurableSet_Icc]
  calc _ = ∫⁻ _ in Icc a b, ENNReal.ofReal (1/beta 1 m*c) := by rw [setLIntegral_const,Real.volume_Icc,ENNReal.ofReal_mul (by positivity)]
    _ ≤ _ := by
      refine setLIntegral_mono' measurableSet_Icc fun x hx => ?_
      rw [betaPDF_of_pos_lt_one (ha.trans_le hx.1) (hx.2.trans_lt hb)]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [sub_self,Real.rpow_zero,mul_one]
      exact mul_le_mul_of_nonneg_left (h x hx) (by positivity)

/-- An interval around an interior point. -/
theorem exists_beta_inner {m : ℝ≥0} (hm : 0 < m) {v : ℝ} (hv : v ∈ Ioo (0 : ℝ) 1) : ∃ c > 0,
    ∃ s₀ > 0, ∀ s ∈ Ioc 0 s₀, ENNReal.ofReal (c*s) ≤ betaMeasure 1 m (Icc (v-s) (v+s)) := by
  have h₀ : 0 < beta 1 (m : ℝ) := beta_pos zero_lt_one (NNReal.coe_pos.mpr hm)
  set r := min v (1-v)/2 with hr
  have hr₀ : 0 < r := half_pos (lt_min hv.1 (sub_pos.mpr hv.2))
  have h₁ : r ≤ v/2 := div_le_div_of_nonneg_right (min_le_left _ _) zero_le_two
  have h₂ : r ≤ (1-v)/2 := div_le_div_of_nonneg_right (min_le_right _ _) zero_le_two
  have h₃ : ContinuousOn (fun x : ℝ => (1-x)^((m : ℝ)-1)) (Icc (v-r) (v+r)) := fun x hx => (ContinuousAt.rpow_const (by fun_prop) (Or.inl (sub_pos.mpr (show x < 1 by linarith [hx.2,hv.2])).ne')).continuousWithinAt
  obtain ⟨x₀,hx₀,hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr (by linarith)) h₃
  have h₄ : 0 < (1-x₀)^((m : ℝ)-1) := Real.rpow_pos_of_pos (by linarith [hx₀.2,hv.2]) _
  refine ⟨1/beta 1 m*(1-x₀)^((m : ℝ)-1)*2,by positivity,r,hr₀,fun s hs => ?_⟩
  have h₅ :=
      beta_interval_le hm (a := v-s) (b := v+s) (by linarith [hs.2,hv.1]) (by linarith [hs.2,hv.2])
        h₄.le fun x hx => hmin ⟨by linarith [hx.1,hs.2],by linarith [hx.2,hs.2]⟩
  refine le_trans (ENNReal.ofReal_le_ofReal (le_of_eq ?_)) h₅
  ring

/-- An interval at one. -/
theorem exists_beta {m : ℝ≥0} (hm : 0 < m) : ∃ c > 0, ∀ s ∈ Ioc (0 : ℝ) (1/2),
    ENNReal.ofReal (c*s^(m : ℝ)) ≤ betaMeasure 1 m (Icc (1-s) 1) := by
  have h₀ : 0 < beta 1 (m : ℝ) := beta_pos zero_lt_one (NNReal.coe_pos.mpr hm)
  set q := min 1 ((1/2 : ℝ)^((m : ℝ)-1)) with hq
  have hq₀ : 0 < q := lt_min one_pos (by positivity)
  refine ⟨1/beta 1 m*q/2,by positivity,fun s hs => ?_⟩
  have h₁ : ∀ x ∈ Icc (1-s) (1-s/2), q*s^((m : ℝ)-1) ≤ (1-x)^((m : ℝ)-1) := fun x hx => by
    have h₂ : (1-x)^((m : ℝ)-1) = ((1-x)/s)^((m : ℝ)-1)*s^((m : ℝ)-1) := by rw [← Real.mul_rpow (div_nonneg (by linarith [hx.2,hs.1]) hs.1.le) hs.1.le,div_mul_cancel₀ _ hs.1.ne']
    rw [h₂]
    refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hs.1.le _)
    have h₃ : 1/2 ≤ (1-x)/s := by rw [le_div_iff₀ hs.1]; linarith [hx.2]
    have h₄ : (1-x)/s ≤ 1 := by rw [div_le_one hs.1]; linarith [hx.1]
    rcases le_total 0 ((m : ℝ)-1) with h | h
    · exact (min_le_right _ _).trans (Real.rpow_le_rpow (by norm_num) h₃ h)
    · exact (min_le_left _ _).trans (Real.one_le_rpow_of_pos_of_le_one_of_nonpos (by linarith) h₄ h)
  have h₅ :=
      beta_interval_le hm (a := 1-s) (b := 1-s/2) (by linarith [hs.2]) (by linarith [hs.1])
        (by have := Real.rpow_nonneg hs.1.le ((m : ℝ)-1); positivity) h₁
  refine (le_trans (ENNReal.ofReal_le_ofReal (le_of_eq ?_)) h₅).trans (measure_mono (Icc_subset_Icc_right (by linarith [hs.1])))
  have h₆ := hs.1.ne'
  rw [Real.rpow_sub_one h₆]
  field_simp
  ring

/-- Close breaks give close remainders. -/
theorem abs_stickRemainder_le {v v' : ℕ → ℝ} (hv : ∀ i, v i ∈ Icc (0 : ℝ) 1) {s : ℝ} : ∀ n,
    (∀ i < n, v' i ∈ Icc (0 : ℝ) 1 ∧ abs (v i-v' i) ≤ s) →
      abs (stickRemainder v n-stickRemainder v' n) ≤ n*s := by
  intro n
  induction n with
  | zero => intro _; simp [stickRemainder]
  | succ n ih =>
    intro h
    have h₁ := ih fun i hi => h i (hi.trans n.lt_succ_self)
    have h₂ := stickRemainder_mem hv n
    obtain ⟨h₃,h₄⟩ := h n n.lt_succ_self
    rw [stickRemainder_succ,stickRemainder_succ,show stickRemainder v n*(1-v n)-stickRemainder v' n*(1-v' n) = (stickRemainder v n-stickRemainder v' n)*(1-v' n)-stickRemainder v n*(v n-v' n) by ring]
    refine (abs_sub _ _).trans ?_
    rw [abs_mul,abs_mul,abs_of_nonneg (by linarith [h₃.2] : 0 ≤ 1-v' n),abs_of_nonneg h₂.1]
    have h₅ := mul_le_mul h₁ (by linarith [h₃.1] : 1-v' n ≤ 1) (by linarith [h₃.2]) ((abs_nonneg _).trans h₁)
    have h₆ := mul_le_mul h₂.2 h₄ (abs_nonneg _) zero_le_one
    push_cast
    linarith

/-- Close breaks give close weights. -/
theorem abs_stickWeight_le {v v' : ℕ → ℝ} (hv : ∀ i, v i ∈ Icc (0 : ℝ) 1) {s : ℝ} (n : ℕ)
    (h : ∀ i ≤ n, v' i ∈ Icc (0 : ℝ) 1 ∧ abs (v i-v' i) ≤ s) :
      abs (stickWeight v n-stickWeight v' n) ≤ (n+1)*s := by
  have h₁ := abs_stickRemainder_le hv n fun i hi => h i hi.le
  have h₂ := stickRemainder_mem hv n
  obtain ⟨h₃,h₄⟩ := h n le_rfl
  rw [stickWeight,stickWeight,show stickRemainder v n*v n-stickRemainder v' n*v' n = (stickRemainder v n-stickRemainder v' n)*v' n+stickRemainder v n*(v n-v' n) by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul,abs_of_nonneg h₃.1,abs_of_nonneg h₂.1]
  have h₅ := mul_le_mul h₁ h₃.2 h₃.1 ((abs_nonneg _).trans h₁)
  have h₆ := mul_le_mul h₂.2 h₄ (abs_nonneg _) zero_le_one
  linarith

/-- The breaks of a finite sequence of positive weights with sum one. -/
theorem exists_breaks (K : ℕ) (w : ℕ → ℝ) (hw : ∀ k ≤ K, 0 < w k) (h₁ : ∑ k ∈ Finset.range (K+1), w k = 1) :
    ∃ v : ℕ → ℝ, (∀ k < K, v k ∈ Ioo (0 : ℝ) 1) ∧ v K = 1 ∧ ∀ k ≤ K, stickWeight v k = w k := by
  set r : ℕ → ℝ := fun k => 1-∑ j ∈ Finset.range k, w j with hr
  have h₂ : ∀ k ≤ K, r k = ∑ j ∈ Finset.Ico k (K+1), w j := fun k hk => by
    rw [hr]
    dsimp only
    rw [← h₁,Finset.range_eq_Ico,Finset.range_eq_Ico,← Finset.sum_Ico_consecutive w (Nat.zero_le k) (hk.trans K.le_succ),add_sub_cancel_left]
  have h₃ : ∀ k ≤ K, w k ≤ r k := fun k hk => by
    rw [h₂ k hk]
    exact Finset.single_le_sum (fun j hj => (hw j (Nat.lt_succ_iff.mp (Finset.mem_Ico.mp hj).2)).le) (Finset.mem_Ico.mpr ⟨le_rfl,Nat.lt_succ_of_le hk⟩)
  have h₄ : ∀ k < K, w k < r k := fun k hk => by
    have h₅ : r (k+1) = r k-w k := by rw [hr]; dsimp only; rw [Finset.sum_range_succ]; ring
    linarith [h₃ (k+1) hk,hw (k+1) hk]
  set v : ℕ → ℝ := fun k => w k/r k with hv
  have h₅ : ∀ k ≤ K, stickRemainder v k = r k := by
    intro k
    induction k with
    | zero => intro _; simp [stickRemainder,hr]
    | succ k ih =>
      intro hk
      have h₆ : 0 < r k := (hw k (by omega)).trans_le (h₃ k (by omega))
      rw [stickRemainder_succ,ih (by omega),hv]
      dsimp only
      rw [mul_sub,mul_one,mul_div_cancel₀ _ h₆.ne',hr]
      dsimp only
      rw [Finset.sum_range_succ]
      ring
  refine ⟨v,fun k hk => ?_,?_,fun k hk => ?_⟩
  · have h₆ := (hw k hk.le).trans (h₄ k hk)
    exact ⟨div_pos (hw k hk.le) h₆,(div_lt_one h₆).mpr (h₄ k hk)⟩
  · have h₆ : r K = w K := by rw [h₂ K le_rfl,Nat.Ico_succ_singleton,Finset.sum_singleton]
    change w K/r K = 1
    rw [h₆,div_self (hw K le_rfl).ne']
  · have h₆ : 0 < r k := (hw k hk).trans_le (h₃ k hk)
    rw [stickWeight,h₅ k hk]
    change r k*(w k/r k) = w k
    rw [mul_div_cancel₀ _ h₆.ne']

variable {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]

/-- The parameters with the first breaks and locations close to given values. The last of these breaks is close to one. -/
def near (v : ℕ → ℝ) (a : ℕ → E) (K : ℕ) (s : ℝ) : Set (ℕ → ℝ × E) :=
  Set.pi (Finset.range (K+1)) fun k => (if k < K then Icc (v k-s) (v k+s) else Icc (1-s) 1) ×ˢ Metric.closedBall (a k) s

theorem measurableSet_near (v : ℕ → ℝ) (a : ℕ → E) (K : ℕ) (s : ℝ) : MeasurableSet (near v a K s) := by
  refine MeasurableSet.pi (Finset.countable_toSet _) fun k _ => MeasurableSet.prod ?_ Metric.isClosed_closedBall.measurableSet
  split_ifs <;> exact measurableSet_Icc

/-- **The prior mass of the neighborhood.** -/
theorem exists_near_mass {m : ℝ≥0} (hm : 0 < m) {G : Measure E} [IsProbabilityMeasure G] {D : ℕ}
    {v : ℕ → ℝ} {a : ℕ → E} {K : ℕ} (hv : ∀ k < K, v k ∈ Ioo (0 : ℝ) 1)
    (hG : ∀ k ≤ K, ∃ c > 0, ∃ s₀ > 0, ∀ s ∈ Ioc 0 s₀, ENNReal.ofReal (c*s^D) ≤ G (Metric.closedBall (a k) s)) :
    ∃ c > 0, ∃ s₀ > 0, ∀ s ∈ Ioc 0 s₀, ENNReal.ofReal (c*s^((K : ℝ)+m+(K+1)*D)) ≤ sticks m G (near v a K s) := by
  have := isProbabilityMeasure_prod_betaMeasure_one G hm
  have h₁ : ∀ k, ∃ c > 0, ∃ s₀ > 0, k ≤ K → ∀ s ∈ Ioc 0 s₀, ENNReal.ofReal (c*s^((if k < K then 1 else (m : ℝ))+D)) ≤ (betaMeasure 1 (m : ℝ)).prod G ((if k < K then Icc (v k-s) (v k+s) else Icc (1-s) 1) ×ˢ Metric.closedBall (a k) s) := by
    intro k
    by_cases hk : k ≤ K
    · have := isProbabilityMeasureBeta zero_lt_one (NNReal.coe_pos.mpr hm)
      obtain ⟨c₁,hc₁,s₁,hs₁,h₁⟩ := hG k hk
      obtain ⟨c₂,hc₂,s₂,hs₂,h₂⟩ : ∃ c > 0, ∃ s₀ > 0, ∀ s ∈ Ioc 0 s₀, ENNReal.ofReal (c*s^(if k < K then 1 else (m : ℝ))) ≤ betaMeasure 1 (m : ℝ) (if k < K then Icc (v k-s) (v k+s) else Icc (1-s) 1) := by
        split_ifs with h
        · simpa only [Real.rpow_one] using exists_beta_inner hm (hv k h)
        · obtain ⟨c,hc,h⟩ := exists_beta hm
          exact ⟨c,hc,1/2,by norm_num,h⟩
      refine ⟨c₂*c₁,by positivity,min s₁ s₂,lt_min hs₁ hs₂,fun _ s hs => ?_⟩
      rw [Measure.prod_prod]
      have h₃ := hs.1
      refine le_trans (le_of_eq ?_) (mul_le_mul' (h₂ s ⟨hs.1,hs.2.trans (min_le_right _ _)⟩) (h₁ s ⟨hs.1,hs.2.trans (min_le_left _ _)⟩))
      rw [← ENNReal.ofReal_mul (by positivity),Real.rpow_add h₃,Real.rpow_natCast]
      congr 1
      ring
    · exact ⟨1,one_pos,1,one_pos,fun h => absurd h hk⟩
  choose c hc s₀ hs₀ h₁ using h₁
  refine ⟨∏ k ∈ Finset.range (K+1), c k,Finset.prod_pos fun k _ => hc k,(Finset.range (K+1)).inf' ⟨0,by simp⟩ s₀,(Finset.lt_inf'_iff _).mpr fun k _ => hs₀ k,fun s hs => ?_⟩
  unfold sticks near
  rw [Measure.infinitePi_pi]
  · have h₂ : (∏ k ∈ Finset.range (K+1), c k)*s^((K : ℝ)+m+(K+1)*D) = ∏ k ∈ Finset.range (K+1), c k*s^((if k < K then 1 else (m : ℝ))+D) := by
      rw [Finset.prod_mul_distrib,← Real.rpow_sum_of_pos hs.1,Finset.sum_add_distrib,Finset.sum_const,Finset.card_range,nsmul_eq_mul,Finset.sum_range_succ,ite_eq_right (lt_irrefl K),Finset.sum_congr rfl fun k hk => ite_eq_left (Finset.mem_range.mp hk)]
      simp
    rw [h₂,ENNReal.ofReal_prod_of_nonneg fun k _ => mul_nonneg (hc k).le (Real.rpow_nonneg hs.1.le _)]
    exact Finset.prod_le_prod fun k hk => h₁ k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)) s ⟨hs.1,hs.2.trans (Finset.inf'_le _ hk)⟩
  · intro k _
    refine MeasurableSet.prod ?_ Metric.isClosed_closedBall.measurableSet
    split_ifs <;> exact measurableSet_Icc

omit [BorelSpace E] in
/-- In the neighborhood, the first weights and locations are close to the true ones, and the other weights are small. -/
theorem near_close {v w : ℕ → ℝ} {a : ℕ → E} {K : ℕ} (hv : ∀ k < K, v k ∈ Ioo (0 : ℝ) 1) (h₁ : v K = 1) (hw : ∀ k ≤ K, stickWeight v k = w k) {s : ℝ} (hs : 0 ≤ s) {Θ : Set E} {z : ℕ → ℝ × E} (hz : Good Θ z) (h : z ∈ near v a K s) :
    (∀ k ≤ K, abs (weight z k-w k) ≤ (K+1)*s) ∧ (∀ k ≤ K, ‖(z k).2-a k‖ ≤ s) ∧ remainder z (K+1) ≤ s := by
  have hu : ∀ i, (z i).1 ∈ Icc (0 : ℝ) 1 := fun i => Ioo_subset_Icc_self (hz.break_mem i)
  have h₂ : ∀ k ≤ K, (z k).1 ∈ (if k < K then Icc (v k-s) (v k+s) else Icc (1-s) 1) ∧ (z k).2 ∈ Metric.closedBall (a k) s := fun k hk => h k (Finset.mem_coe.mpr (Finset.mem_range.mpr (Nat.lt_succ_of_le hk)))
  have h₃ : ∀ k ≤ K, v k ∈ Icc (0 : ℝ) 1 ∧ abs ((z k).1-v k) ≤ s := fun k hk => by
    have h₄ := (h₂ k hk).1
    split_ifs at h₄ with h₅
    · exact ⟨Ioo_subset_Icc_self (hv k h₅),abs_le.mpr ⟨by linarith [h₄.1],by linarith [h₄.2]⟩⟩
    · obtain rfl : k = K := by omega
      rw [h₁]
      exact ⟨⟨zero_le_one,le_rfl⟩,abs_le.mpr ⟨by linarith [h₄.1],by linarith [h₄.2]⟩⟩
  refine ⟨fun k hk => ?_,fun k hk => by simpa [dist_eq_norm] using (h₂ k hk).2,?_⟩
  · rw [← hw k hk]
    refine (abs_stickWeight_le hu k fun i hi => h₃ i (hi.trans hk)).trans
        (mul_le_mul_of_nonneg_right ?_ hs)
    exact_mod_cast Nat.succ_le_succ hk
  · have h₄ := hz.remainder_mem K
    have h₅ := (h₂ K le_rfl).1
    rw [ite_eq_right (lt_irrefl K)] at h₅
    calc remainder z (K+1) = remainder z K*(1-(z K).1) := stickRemainder_succ _ _
      _ ≤ 1*s := mul_le_mul h₄.2 (by linarith [h₅.1]) (by linarith [(hu K).2]) zero_le_one
      _ = s := one_mul s

end NonparametricBayes.StickNeighborhood
end
