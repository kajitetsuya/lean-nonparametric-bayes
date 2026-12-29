/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.PolyaTree.WeightedLaws
public import NonparametricBayes.Semiparametric.QuantileMap
public import NonparametricBayes.Semiparametric.LocalizedWeak

/-! # Laws of a weighted supremum norm
Castillo and Mismer, arXiv:1911.12106v2, (20), p. 10, (30), p. 13, and Theorem 4, p. 15 of the PDF. Bounded Lipschitz tests control the probabilities of balls. Weak limits without atoms give uniform convergence of distribution functions, and weak limits follow from approximations with small errors in probability.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Topology
namespace NonparametricBayes
open FractionalPosterior

section Norm

variable {J : Type*} {r x y : J → ℝ}

/-- The weighted supremum norm. Its value is zero when the weighted sequence is unbounded, so it is used only for bounded sequences. -/
def weightedNorm (r x : J → ℝ) : ℝ := ⨆ l, |x l|/r l

theorem WeightedNull.bddAbove_range_abs_div (hr : ∀ l, 0 < r l) (hx : WeightedNull r x) :
    BddAbove (range fun l => |x l|/r l) := by
  have h : Tendsto (fun l => |x l|/r l) cofinite (𝓝 0) := by
    have h₁ := (show Tendsto (fun l => x l/r l) cofinite (𝓝 0) from hx).abs
    rw [abs_zero] at h₁
    exact h₁.congr fun l => by rw [abs_div,abs_of_pos (hr l)]
  exact h.bddAbove_range_of_cofinite

theorem weightedNorm_nonneg (hr : ∀ l, 0 < r l) (x : J → ℝ) : 0 ≤ weightedNorm r x :=
  Real.iSup_nonneg fun l => div_nonneg (abs_nonneg _) (hr l).le

theorem weightedNorm_le_iff [Nonempty J] (hr : ∀ l, 0 < r l) (hx : BddAbove (range fun l => |x l|/r l)) {R : ℝ} :
    weightedNorm r x ≤ R ↔ ∀ l, |x l| ≤ R*r l :=
  (ciSup_le_iff hx).trans (forall_congr' fun l => div_le_iff₀ (hr l))

theorem weightedNorm_close_le [Nonempty J] (hr : ∀ l, 0 < r l)
    (hx : BddAbove (range fun l => |x l|/r l))
    (hy : BddAbove (range fun l => |y l|/r l)) {ε : ℝ} (h : ∀ l, |x l-y l| ≤ ε*r l) :
    |weightedNorm r x-weightedNorm r y| ≤ ε := by
  have key {x y : J → ℝ} (hx : BddAbove (range fun l => |x l|/r l)) (hy : BddAbove (range fun l => |y l|/r l))
      (h : ∀ l, |x l-y l| ≤ ε*r l) : weightedNorm r x ≤ weightedNorm r y+ε := by
    refine (weightedNorm_le_iff hr hx).mpr fun l => ?_
    have h₁ := (weightedNorm_le_iff hr hy).mp le_rfl l
    have h₂ := abs_sub_abs_le_abs_sub (x l) (y l)
    linarith [h l]
  have h₁ := key hx hy h
  have h₂ := key hy hx fun l => by rw [abs_sub_comm]; exact h l
  rw [abs_le]
  constructor <;> linarith

theorem measurable_weightedNorm [Countable J] {Ω : Type*} [MeasurableSpace Ω] {Y : Ω → J → ℝ} (hY : ∀ l, Measurable fun ω => Y ω l) :
    Measurable fun ω => weightedNorm r (Y ω) :=
  Measurable.iSup fun l => (continuous_abs.measurable.comp (hY l)).div_const _

/-- A bounded Lipschitz approximation of the indicator of a ball. -/
def ballTest (r : J → ℝ) (R δ : ℝ) (x : J → ℝ) : ℝ := max 0 (min δ (R+δ-weightedNorm r x))

theorem weightedTest_ballTest [Nonempty J] (hr : ∀ l, 0 < r l) (R : ℝ) {δ : ℝ} (hδ₁ : δ ≤ 1) :
    WeightedTest r (ballTest r R δ) := by
  refine ⟨fun x _ => ?_,fun x y hx hy ε hε h => ?_⟩
  · rw [ballTest,abs_of_nonneg (le_max_left _ _)]
    exact max_le zero_le_one ((min_le_left _ _).trans hδ₁)
  · refine (abs_max_sub_max_le_max _ _ _ _).trans (max_le (by simpa using hε.le) ?_)
    refine (abs_min_sub_min_le_max _ _ _ _).trans (max_le (by simpa using hε.le) ?_)
    have h₁ :=
        weightedNorm_close_le hr (hx.bddAbove_range_abs_div hr) (hy.bddAbove_range_abs_div hr) h
    rw [abs_sub_comm] at h₁
    refine le_of_eq_of_le (congrArg _ ?_) h₁
    ring

/-- The integral of the test is between two multiples of ball probabilities. -/
theorem ballTest_bounds [Countable J] {U : Type*} [MeasurableSpace U] {S : Measure U} [IsProbabilityMeasure S] {X : U → J → ℝ}
    (hX : ∀ l, Measurable fun u => X u l) {δ : ℝ} (hδ : 0 < δ) (ρ : ℝ) :
    δ*S.real {u | weightedNorm r (X u) ≤ ρ} ≤ ∫ u, ballTest r ρ δ (X u) ∂S ∧
      ∫ u, ballTest r ρ δ (X u) ∂S ≤ δ*S.real {u | weightedNorm r (X u) ≤ ρ+δ} := by
  have hm : Measurable fun u => weightedNorm r (X u) := measurable_weightedNorm hX
  have hm₁ (a : ℝ) : MeasurableSet {u | weightedNorm r (X u) ≤ a} := measurableSet_le hm measurable_const
  have hi : Integrable (fun u => ballTest r ρ δ (X u)) S := by
    refine Integrable.of_bound (measurable_const.max (measurable_const.min (measurable_const.sub hm))).aestronglyMeasurable δ
      (ae_of_all _ fun u => ?_)
    rw [norm_eq_abs,ballTest,abs_of_nonneg (le_max_left _ _)]
    exact max_le hδ.le (min_le_left _ _)
  have hj (a : ℝ) : Integrable ({u | weightedNorm r (X u) ≤ a}.indicator fun _ => δ) S := (integrable_const δ).indicator (hm₁ a)
  have he (a : ℝ) : ∫ u, {u | weightedNorm r (X u) ≤ a}.indicator (fun _ => δ) u ∂S = δ*S.real {u | weightedNorm r (X u) ≤ a} := by
    rw [integral_indicator_const _ (hm₁ a),smul_eq_mul,mul_comm]
  rw [← he,← he]
  refine ⟨integral_mono (hj _) hi fun u => ?_,integral_mono hi (hj _) fun u => ?_⟩
  · by_cases hu : u ∈ {u | weightedNorm r (X u) ≤ ρ}
    · simp only [indicator_of_mem hu]
      have h₂ : weightedNorm r (X u) ≤ ρ := hu
      exact le_max_of_le_right (le_min le_rfl (by linarith))
    · simp only [indicator_of_notMem hu]
      exact le_max_left _ _
  · by_cases hu : u ∈ {u | weightedNorm r (X u) ≤ ρ+δ}
    · simp only [indicator_of_mem hu]
      exact max_le hδ.le (min_le_left _ _)
    · simp only [indicator_of_notMem hu]
      have h₂ : ρ+δ < weightedNorm r (X u) := not_le.mp hu
      exact max_le le_rfl ((min_le_right _ _).trans (by linarith))

/-- Laws that no test separates give similar probabilities to balls. The sets are balls in the usual sense when the sequences are almost surely bounded. -/
theorem ball_compare [Countable J] [Nonempty J] (hr : ∀ l, 0 < r l) {V W : Type*} [MeasurableSpace V] [MeasurableSpace W]
    {Q : Measure V} [IsProbabilityMeasure Q] {R : Measure W} [IsProbabilityMeasure R] {Y : V → J → ℝ} {Z : W → J → ℝ}
    (hY : ∀ l, Measurable fun v => Y v l) (hZ : ∀ l, Measurable fun z => Z z l) {ε : ℝ} (h : ¬WeightedSeparated r ε Q Y R Z)
    {δ : ℝ} (hδ : 0 < δ) (hδ₁ : δ ≤ 1) (ρ : ℝ) :
    Q.real {v | weightedNorm r (Y v) ≤ ρ} ≤ R.real {z | weightedNorm r (Z z) ≤ ρ+δ}+ε/δ ∧
      R.real {z | weightedNorm r (Z z) ≤ ρ} ≤ Q.real {v | weightedNorm r (Y v) ≤ ρ+δ}+ε/δ := by
  have h₁ := not_lt.mp fun h' => h ⟨ballTest r ρ δ,weightedTest_ballTest hr ρ hδ₁,h'⟩
  have a := ballTest_bounds (r := r) (S := Q) hY hδ ρ
  have b := ballTest_bounds (r := r) (S := R) hZ hδ ρ
  have c := abs_le.mp h₁
  have e : δ*(ε/δ) = ε := mul_div_cancel₀ _ hδ.ne'
  constructor
  · refine le_of_mul_le_mul_left ?_ hδ
    rw [mul_add,e]
    linarith [a.1,b.2]
  · refine le_of_mul_le_mul_left ?_ hδ
    rw [mul_add,e]
    linarith [a.2,b.1]

end Norm

/-- A law without atoms has a continuous distribution function. -/
theorem cdf_continuous {P : Measure ℝ} [IsProbabilityMeasure P] (h : ∀ x, P {x} = 0) : Continuous (cdf P) := by
  refine continuous_iff_continuousAt.mpr fun x => ?_
  refine (monotone_cdf P).continuousAt_iff_leftLim_eq_rightLim.mpr ?_
  have h₁ : (cdf P).measure {x} = 0 := by rw [measure_cdf]; exact h x
  rw [StieltjesFunction.measure_singleton,ENNReal.ofReal_eq_zero] at h₁
  have h₂ := (monotone_cdf P).leftLim_le (le_refl x)
  rw [(cdf P).rightLim_eq]
  linarith

/-- Weak convergence to a law without atoms gives uniform convergence of distribution functions. -/
theorem eventually_abs_cdf_le {ι : Type*} {l : Filter ι} {P : ι → ProbabilityMeasure ℝ}
    {Q : ProbabilityMeasure ℝ} (h : Tendsto P l (𝓝 Q))
    (hQ : ∀ x, (Q : Measure ℝ) {x} = 0) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ i in l, ∀ x, |cdf (P i : Measure ℝ) x-cdf (Q : Measure ℝ) x| ≤ ε := by
  have hc := cdf_continuous hQ
  have hp (x : ℝ) : Tendsto (fun i => cdf (P i : Measure ℝ) x) l (𝓝 (cdf (Q : Measure ℝ) x)) := by
    have he : (Q : Measure ℝ) (frontier (Iic x)) = 0 := measure_mono_null (frontier_Iic_subset x) (hQ x)
    simp_rw [cdf_eq_real]
    exact (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp (ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto' h he)
  obtain ⟨k,hk⟩ := exists_nat_one_div_lt (half_pos hε)
  have hm : (0:ℝ) < k+1 := by positivity
  have hg (i : ℕ) : ∃ x, 0 < i → i < k+1 → cdf (Q : Measure ℝ) x = i/(k+1:ℝ) := by
    by_cases hi : 0 < i ∧ i < k+1
    · have h₁ : (0:ℝ) < i/(k+1:ℝ) := div_pos (by exact_mod_cast hi.1) hm
      have h₂ : (i:ℝ)/(k+1:ℝ) < 1 := (div_lt_one hm).mpr (by exact_mod_cast hi.2)
      obtain ⟨a,ha⟩ := ((tendsto_cdf_atBot (Q : Measure ℝ)).eventually (gt_mem_nhds h₁)).exists
      obtain ⟨b,hb⟩ := ((tendsto_cdf_atTop (Q : Measure ℝ)).eventually (lt_mem_nhds h₂)).exists
      obtain ⟨x,hx⟩ := mem_range_of_exists_le_of_exists_ge hc ⟨a,ha.le⟩ ⟨b,hb.le⟩
      exact ⟨x,fun _ _ => hx⟩
    · exact ⟨0,fun h₁ h₂ => (hi ⟨h₁,h₂⟩).elim⟩
  choose g hg using hg
  have hv : ∀ᶠ i in l, ∀ j ∈ Finset.range (k+1), |cdf (P i : Measure ℝ) (g j)-cdf (Q : Measure ℝ) (g j)| < ε/2 := by
    rw [eventually_all_finset]
    exact fun j _ => (Metric.tendsto_nhds.mp (hp (g j)) _ (half_pos hε))
  filter_upwards [hv] with i hi x
  let q := cdf (Q : Measure ℝ) x
  have hq₀ : 0 ≤ q := cdf_nonneg _ _
  have hq₁ : q ≤ 1 := cdf_le_one _ _
  have hk' : 1/(k+1:ℝ) < ε/2 := hk
  have up : cdf (P i : Measure ℝ) x ≤ q+ε := by
    let j := ⌊q*(k+1)⌋₊+1
    have h₁ : q < j/(k+1:ℝ) := (lt_div_iff₀ hm).mpr (by simpa [j] using Nat.lt_floor_add_one (q*(k+1)))
    have h₂ : (j:ℝ)/(k+1) ≤ q+1/(k+1) := by
      rw [div_le_iff₀ hm,add_mul,one_div_mul_cancel hm.ne']
      have := Nat.floor_le (mul_nonneg hq₀ hm.le)
      simp only [j]
      push_cast
      linarith
    by_cases hj : j < k+1
    · have h₃ := hg j (Nat.succ_pos _) hj
      have h₄ : x ≤ g j := by
        by_contra hx
        have h₅ := monotone_cdf (Q : Measure ℝ) (not_le.mp hx).le
        rw [h₃] at h₅
        exact absurd h₁ (not_lt.mpr h₅)
      have h₅ := monotone_cdf (P i : Measure ℝ) h₄
      have h₆ := (abs_lt.mp (hi j (Finset.mem_range.mpr hj))).2
      rw [h₃] at h₆
      linarith
    · have h₃ : (1:ℝ) ≤ j/(k+1) := (one_le_div hm).mpr (by exact_mod_cast not_lt.mp hj)
      linarith [cdf_le_one (P i : Measure ℝ) x]
  have lo : q ≤ cdf (P i : Measure ℝ) x+ε := by
    let j := ⌈q*(k+1)⌉₊-1
    by_cases hj : 0 < j
    · have hj₁ : (j:ℝ)+1 = ⌈q*(k+1)⌉₊ := by
        have : j+1 = ⌈q*(k+1)⌉₊ := by omega
        exact_mod_cast this
      have h₁ : (j:ℝ)/(k+1) < q := by
        rw [div_lt_iff₀ hm]
        have := Nat.ceil_lt_add_one (mul_nonneg hq₀ hm.le)
        linarith
      have h₂ : q ≤ j/(k+1)+1/(k+1) := by
        rw [← add_div,le_div_iff₀ hm,hj₁]
        exact Nat.le_ceil _
      have hj₂ : j < k+1 := by
        have : (j:ℝ) < k+1 := (div_lt_one hm).mp (h₁.trans_le hq₁)
        exact_mod_cast this
      have h₃ := hg j hj hj₂
      have h₄ : g j ≤ x := by
        by_contra hx
        have h₅ := monotone_cdf (Q : Measure ℝ) (not_le.mp hx).le
        rw [h₃] at h₅
        exact absurd h₁ (not_lt.mpr h₅)
      have h₅ := monotone_cdf (P i : Measure ℝ) h₄
      have h₆ := (abs_lt.mp (hi j (Finset.mem_range.mpr hj₂))).1
      rw [h₃] at h₆
      linarith
    · have h₁ : ⌈q*(k+1)⌉₊ ≤ 1 := by omega
      have h₂ : q*(k+1) ≤ 1 := (Nat.le_ceil _).trans (by exact_mod_cast h₁)
      have h₃ : q ≤ 1/(k+1) := (le_div_iff₀ hm).mpr h₂
      linarith [cdf_nonneg (P i : Measure ℝ) x]
  rw [abs_le]
  constructor <;> linarith

section Approximation

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- Integrals of a bounded Lipschitz function at two statistics that are close in probability. -/
theorem lipschitz_error_le {F : ℝ → ℝ} {M : ℝ} (hM : ∀ x y, dist (F x) (F y) ≤ M) {K : ℝ≥0}
    (hF : LipschitzWith K F) {f g : Ω → ℝ}
    (hf : Measurable f) (hg : Measurable g) {ε : ℝ} (hε : 0 ≤ ε) (h : P {ω | ε < |f ω-g ω|} ≤ ENNReal.ofReal ε) :
    |(∫ ω, F (f ω) ∂P)-∫ ω, F (g ω) ∂P| ≤ (K+M)*ε := by
  have hM₀ : 0 ≤ M := dist_nonneg.trans (hM 0 0)
  have hi {u : Ω → ℝ} (hu : Measurable u) : Integrable (fun ω => F (u ω)) P := by
    refine Integrable.of_bound (hF.continuous.measurable.comp hu).aestronglyMeasurable (‖F 0‖+M) (ae_of_all _ fun ω => ?_)
    have h₂ := hM (u ω) 0
    rw [dist_eq_norm] at h₂
    linarith [norm_le_norm_add_norm_sub' (F (u ω)) (F 0)]
  let A := {ω | ε < |f ω-g ω|}
  have hA : MeasurableSet A := measurableSet_lt measurable_const (continuous_abs.measurable.comp (hf.sub hg))
  have h₁ : ∀ ω, ‖F (f ω)-F (g ω)‖ ≤ K*ε+A.indicator (fun _ => M) ω := fun ω => by
    by_cases hω : ω ∈ A
    · rw [indicator_of_mem hω]
      have h₂ := hM (f ω) (g ω)
      rw [dist_eq_norm] at h₂
      have : (0:ℝ) ≤ K*ε := by positivity
      linarith
    · rw [indicator_of_notMem hω,add_zero]
      have h₂ := hF.dist_le_mul (f ω) (g ω)
      rw [dist_eq_norm,Real.dist_eq] at h₂
      exact h₂.trans (mul_le_mul_of_nonneg_left (not_lt.mp hω) K.2)
  have h₂ : Integrable (fun ω => K*ε+A.indicator (fun _ => M) ω) P := (integrable_const _).add ((integrable_const M).indicator hA)
  rw [← integral_sub (hi hf) (hi hg)]
  refine (norm_integral_le_of_norm_le h₂ (ae_of_all _ h₁)).trans ?_
  rw [integral_add (integrable_const _) ((integrable_const M).indicator hA),integral_indicator_const _ hA]
  have h₃ : P.real A ≤ ε := ENNReal.toReal_le_of_le_ofReal hε h
  simp only [integral_const,probReal_univ,smul_eq_mul,one_mul]
  nlinarith

theorem law_integral {F : ℝ → ℝ} (hF : Continuous F) {u : Ω → ℝ} (hu : Measurable u) :
    ∫ x, F x ∂(law P hu : Measure ℝ) = ∫ ω, F (u ω) ∂P := integral_map hu.aemeasurable hF.aestronglyMeasurable

/-- Statistics that converge everywhere have converging laws. -/
theorem tendsto_law {T : ℕ → Ω → ℝ} (hT : ∀ n, Measurable (T n)) {U : Ω → ℝ} (hU : Measurable U)
    (h : ∀ ω, Tendsto (fun n => T n ω) atTop (𝓝 (U ω))) : Tendsto (fun n => law P (hT n)) atTop (𝓝 (law P hU)) := by
  refine ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mpr fun F => ?_
  rw [law_integral F.continuous hU]
  refine Tendsto.congr (fun n => (law_integral F.continuous (hT n)).symm) ?_
  exact tendsto_integral_of_dominated_convergence (fun _ => ‖F‖) (fun n => (F.continuous.measurable.comp (hT n)).aestronglyMeasurable)
    (integrable_const _) (fun n => ae_of_all _ fun ω => F.norm_coe_le_norm _)
    (ae_of_all _ fun ω => (F.continuous.tendsto _).comp (h ω))

/-- Weak convergence from approximations whose errors are small in probability. -/
theorem tendsto_weak_approximation {Y : ℕ → Type*} [∀ n, MeasurableSpace (Y n)]
    {S : ∀ n, Measure (Y n)} [∀ n, IsProbabilityMeasure (S n)]
    {T : ∀ n, Y n → ℝ} (hT : ∀ n, Measurable (T n)) {U : Ω → ℝ} (hU : Measurable U)
    (h : ∀ ε > (0:ℝ), ∃ (f : ∀ n, Y n → ℝ) (hf : ∀ n, Measurable (f n)) (g : Ω → ℝ) (hg : Measurable g),
      Tendsto (fun n => law (S n) (hf n)) atTop (𝓝 (law P hg)) ∧
        (∀ᶠ n in atTop, S n {y | ε < |T n y-f n y|} ≤ ENNReal.ofReal ε) ∧ P {ω | ε < |U ω-g ω|} ≤ ENNReal.ofReal ε) :
    Tendsto (fun n => law (S n) (hT n)) atTop (𝓝 (law P hU)) := by
  refine tendsto_iff_forall_lipschitz_integral_tendsto.mpr fun F hb hL => ?_
  obtain ⟨M,hM⟩ := hb
  obtain ⟨K,hK⟩ := hL
  have hM₀ : 0 ≤ M := dist_nonneg.trans (hM 0 0)
  rw [law_integral hK.continuous hU]
  refine Tendsto.congr (fun n => (law_integral hK.continuous (hT n)).symm) (Metric.tendsto_nhds.mpr fun ε hε => ?_)
  let δ := ε/(4*(K+M+1))
  have hδ : 0 < δ := by positivity
  have hδ₁ : (K+M)*δ ≤ ε/4 := by
    simp only [δ]
    rw [mul_div_assoc',div_le_div_iff₀ (by positivity) (by norm_num)]
    have : (0:ℝ) ≤ K := K.2
    nlinarith
  obtain ⟨f,hf,g,hg,h₁,h₂,h₃⟩ := h δ hδ
  have h₄ := tendsto_iff_forall_lipschitz_integral_tendsto.mp h₁ F ⟨M,hM⟩ ⟨K,hK⟩
  rw [law_integral hK.continuous hg] at h₄
  replace h₄ := h₄.congr fun n => law_integral hK.continuous (hf n)
  filter_upwards [h₂,Metric.tendsto_nhds.mp h₄ _ (half_pos hε)] with n h₅ h₆
  have a := abs_le.mp ((lipschitz_error_le hM hK (hT n) (hf n) hδ.le h₅).trans hδ₁)
  have b := abs_le.mp ((lipschitz_error_le hM hK hU hg hδ.le h₃).trans hδ₁)
  rw [Real.dist_eq] at h₆ ⊢
  have c := abs_lt.mp h₆
  rw [abs_lt]
  constructor <;> linarith [a.1,a.2,b.1,b.2,c.1,c.2]

end Approximation

end NonparametricBayes
