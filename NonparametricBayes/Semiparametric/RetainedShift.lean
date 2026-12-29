/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Semiparametric.ShiftedEvidence
public import NonparametricBayes.Semiparametric.TransformMean

/-! # Posterior mass of a shifted retained set
Monard, Nickl, and Paternain, Annals of Statistics, DOI 10.1214/21-AOS2082, Theorem 3.7, journal pp. 3268 and 3275 (PDF pp. 14 and 21). The local expansion holds only on a retained set. The mass of a small translate of this set does not follow from its radii. The proof here uses the expansion in the two opposite directions and the Cauchy–Schwarz inequality, so it needs no smaller contracting set.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Topology
namespace NonparametricBayes.InverseProblem
open FractionalPosterior

variable {I : Type*} {l : Filter I} {X : I → Type*} [∀ i, MeasurableSpace (X i)]
    {ρ F : ∀ i, Measure (X i)} [∀ i, IsProbabilityMeasure (F i)]
    {w : ∀ i, X i → ℝ≥0∞} {S : ∀ i, Set (X i)} {f : ∀ i, X i → ℝ}
    {g : ℝ → ∀ i, X i → ℝ≥0∞} {τ : ℝ → ∀ i, X i → X i} {v : ℝ≥0} {d : ℝ → I → ℝ}

/-- The likelihood mass of a set after a shift follows the posterior mass of the translated set. -/
def ShiftTransfer (l : Filter I) (Q ρ : ∀ i, Measure (X i)) (w g : ∀ i, X i → ℝ≥0∞)
    (τ : ∀ i, X i → X i) : Prop :=
  ∀ B : ∀ i, Set (X i), (∀ i, MeasurableSet (B i)) →
    (Tendsto (fun i => Q i (τ i ⁻¹' B i)) l (𝓝 0) → Tendsto (fun i => ratioMass (ρ i) (B i) (g i) (w i)) l (𝓝 0)) ∧
    (Tendsto (fun i => Q i (τ i ⁻¹' B i)) l (𝓝 1) → Tendsto (fun i => ratioMass (ρ i) (B i) (g i) (w i)) l (𝓝 1))

theorem expo_mul_expo_eq_one (t x : ℝ) : expo t x*expo (-t) x = 1 := by
  rw [expo,expo,← ENNReal.ofReal_mul (exp_pos _).le,← exp_add,neg_mul,add_neg_cancel,exp_zero,
    ENNReal.ofReal_one]

/-- The square of a mass is at most the product of two opposite transforms. -/
theorem mass_transforms_le {Y : Type*} [MeasurableSpace Y] (Q : Measure Y) {h : Y → ℝ}
    (hh : Measurable h)
    (B : Set Y) (t : ℝ) : Q B^2 ≤ (∫⁻ x in B, expo t (h x) ∂Q)*∫⁻ x in B, expo (-t) (h x) ∂Q := by
  have hm (s : ℝ) : Measurable fun x => expo s (h x) := (expo_measurable s).comp hh
  have h₁ := ENNReal.lintegral_mul_le_Lp_mul_Lq (Q.restrict B) Real.HolderConjugate.two_two
    ((hm t).pow_const (1/2:ℝ)).aemeasurable ((hm (-t)).pow_const (1/2:ℝ)).aemeasurable
  have h₂ : ∫⁻ x in B, ((fun x => expo t (h x)^(1/2:ℝ))*fun x => expo (-t) (h x)^(1/2:ℝ)) x ∂Q = Q B := by
    simp_rw [Pi.mul_apply,← ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 1/2),
        expo_mul_expo_eq_one,
      ENNReal.one_rpow]
    simp
  rw [h₂] at h₁
  simp_rw [← ENNReal.rpow_mul] at h₁
  norm_num only [ENNReal.rpow_one] at h₁
  refine (pow_le_pow_left₀ zero_le h₁ 2).trans_eq ?_
  rw [mul_pow,← ENNReal.rpow_natCast,← ENNReal.rpow_natCast,← ENNReal.rpow_mul,← ENNReal.rpow_mul]
  norm_num

omit [∀ i, IsProbabilityMeasure (F i)] in
/-- On the retained set the transforms follow the shifted likelihood mass. -/
theorem eventually_lintegral_restrict_weightedUpdate_le_ofReal_exp {t c D : ℝ} {B : ∀ i, Set (X i)}
    (hw : ∀ i, Measurable (w i)) (hf : ∀ i, Measurable (f i)) (hB : ∀ i, MeasurableSet (B i))
    (hs : ∀ i, B i ⊆ S i)
    (hn : ∀ᶠ i in l, (∫⁻ x, w i x ∂ρ i) ∈ Ioo (0:ℝ≥0∞) ∞)
    {d : I → ℝ} (hd : ∀ᶠ i in l, d i ≤ D) {h : ∀ i, X i → ℝ≥0∞}
    (he : ∀ᶠ i in l, matched (ρ i) (S i) (w i) (h i) (f i) t c (d i)) :
    ∀ᶠ i in l, ∫⁻ x in B i, expo t (f i x) ∂weightedUpdate (ρ i) (w i) (F i) ≤
      ENNReal.ofReal (exp (c+D))*ratioMass (ρ i) (B i) (h i) (w i) := by
  filter_upwards [hn,hd,he] with i h₁ h₂ h₃
  have h₄ : matched (ρ i) (B i) (w i) (h i) (f i) t c (d i) :=
    ae_mono (Measure.restrict_mono_set _ (hs i)) h₃
  refine (moment_bounds (F := F i) (hw i) (hf i) (hB i) h₁ h₄).2.trans ?_
  exact mul_le_mul_left (ENNReal.ofReal_le_ofReal (exp_le_exp.mpr (by linarith))) _

/-- The shifted likelihood mass of the retained set tends to one. -/
theorem tendsto_retained_ratio
    (hw : ∀ i, Measurable (w i)) (hf : ∀ i, Measurable (f i)) (hS : ∀ i, MeasurableSet (S i))
    (hτ : ∀ t i, Measurable (τ t i)) (hinv : ∀ t i x, τ t i (τ (-t) i x) = x)
    (hn : ∀ᶠ i in l, (∫⁻ x, w i x ∂ρ i) ∈ Ioo (0:ℝ≥0∞) ∞)
    (hp : Tendsto (fun i => weightedUpdate (ρ i) (w i) (F i) (S i)) l (𝓝 1))
    (hd : ∀ t, Tendsto (d t) l (𝓝 0))
    (he : ∀ t, ∀ᶠ i in l, matched (ρ i) (S i) (w i) (g t i) (f i) t ((v:ℝ)*t^2/2) (d t i))
    (hc : ∀ t, ShiftTransfer l (fun i => weightedUpdate (ρ i) (w i) (F i)) ρ w (g t) (τ (-t))) (t : ℝ) :
    Tendsto (fun i => ratioMass (ρ i) (S i) (g t i) (w i)) l (𝓝 1) := by
  let Q := fun i => weightedUpdate (ρ i) (w i) (F i)
  have hD (t : ℝ) : ∀ᶠ i in l, d t i ≤ 1 :=
    ((hd t).eventually (gt_mem_nhds one_pos)).mono fun _ h => h.le
  have hco : Tendsto (fun i => Q i (S i)ᶜ) l (𝓝 0) := by
    simp_rw [fun i => prob_compl_eq_one_sub (μ := Q i) (hS i)]
    simpa using ENNReal.Tendsto.sub (tendsto_const_nhds (x := (1:ℝ≥0∞))) hp (Or.inl ENNReal.one_ne_top)
  -- The points of the retained set that leave it under the opposite shift have vanishing mass.
  let B := fun i => S i ∩ τ (-t) i ⁻¹' (S i)ᶜ
  have hB (i : I) : MeasurableSet (B i) := (hS i).inter (hτ (-t) i (hS i).compl)
  have h₁ : Tendsto (fun i => ratioMass (ρ i) (B i) (g (-t) i) (w i)) l (𝓝 0) := by
    refine (hc (-t) B hB).1 ?_
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hco (fun _ => bot_le) fun i => ?_
    refine measure_mono fun x hx => ?_
    have h₂ : τ (-t) i (τ (- -t) i x) ∈ (S i)ᶜ := hx.2
    rwa [hinv] at h₂
  have hu : Tendsto (fun i => ratioMass (ρ i) univ (g t i) (w i)) l (𝓝 1) :=
    (hc t (fun _ => univ) fun _ => MeasurableSet.univ).2 (tendsto_const_nhds.congr fun i => by
      rw [preimage_univ,measure_univ])
  have h₂ : Tendsto (fun i => Q i (B i)) l (𝓝 0) := by
    have h₃ :=
        eventually_lintegral_restrict_weightedUpdate_le_ofReal_exp (F := F) hw hf hB
          (fun i => inter_subset_left) hn (hD t) (he t)
    have h₄ :=
        eventually_lintegral_restrict_weightedUpdate_le_ofReal_exp (F := F) hw hf hB
          (fun i => inter_subset_left) hn (hD (-t)) (he (-t))
    let a := ENNReal.ofReal (exp ((v:ℝ)*t^2/2+1))
    let b := ENNReal.ofReal (exp ((v:ℝ)*(-t)^2/2+1))
    have h₅ : Tendsto (fun i => (a*ratioMass (ρ i) univ (g t i) (w i))*
        (b*ratioMass (ρ i) (B i) (g (-t) i) (w i))) l (𝓝 0) := by
      have h₆ := ENNReal.Tendsto.const_mul (a := a) hu (Or.inr ENNReal.ofReal_ne_top)
      have h₇ := ENNReal.Tendsto.const_mul (a := b) h₁ (Or.inr ENNReal.ofReal_ne_top)
      have h₈ := ENNReal.Tendsto.mul h₆ (Or.inr (by simp)) h₇
        (Or.inr (by rw [mul_one];exact ENNReal.ofReal_ne_top))
      simpa using h₈
    have h₆ : Tendsto (fun i => Q i (B i)^2) l (𝓝 0) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h₅
        (.of_forall fun _ => bot_le) ?_
      filter_upwards [h₃,h₄] with i h₇ h₈
      refine (mass_transforms_le (Q i) (hf i) (B i) t).trans (mul_le_mul' (h₇.trans ?_) h₈)
      refine mul_le_mul_right (ENNReal.div_le_div_right ?_ _) _
      exact lintegral_mono' (Measure.restrict_mono_set _ (subset_univ _)) le_rfl
    have h₇ := h₆.ennrpow_const (1/2:ℝ)
    rw [ENNReal.zero_rpow_of_pos (by norm_num)] at h₇
    refine h₇.congr fun i => ?_
    rw [← ENNReal.rpow_natCast,← ENNReal.rpow_mul]
    norm_num
  refine (hc t S hS).2 ?_
  have h₃ : Tendsto (fun i => Q i (S i)-Q i (B i)) l (𝓝 1) := by
    simpa using ENNReal.Tendsto.sub hp h₂ (Or.inl ENNReal.one_ne_top)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le h₃ tendsto_const_nhds (fun i => ?_) fun i => prob_le_one
  refine (le_measure_sdiff.trans (measure_mono fun x hx => ?_))
  by_contra hn'
  exact hx.2 ⟨hx.1,hn'⟩

/-- The normal limit when only one retained set is known to have posterior mass near one. -/
theorem tendsto_retained_shift
    (hw : ∀ i, Measurable (w i)) (hf : ∀ i, Measurable (f i)) (hS : ∀ i, MeasurableSet (S i))
    (hτ : ∀ t i, Measurable (τ t i)) (hinv : ∀ t i x, τ t i (τ (-t) i x) = x)
    (hn : ∀ᶠ i in l, (∫⁻ x, w i x ∂ρ i) ∈ Ioo (0:ℝ≥0∞) ∞)
    (hp : Tendsto (fun i => weightedUpdate (ρ i) (w i) (F i) (S i)) l (𝓝 1))
    (hd : ∀ t, Tendsto (d t) l (𝓝 0))
    (he : ∀ t, ∀ᶠ i in l, matched (ρ i) (S i) (w i) (g t i) (f i) t ((v:ℝ)*t^2/2) (d t i))
    (hc : ∀ t, ShiftTransfer l (fun i => weightedUpdate (ρ i) (w i) (F i)) ρ w (g t) (τ (-t))) :
    Tendsto (fun i => law (weightedUpdate (ρ i) (w i) (F i)) (hf i)) l (𝓝 (centered v)) :=
  tendsto_matched_update hw hf hS hn hp hd he
      (tendsto_retained_ratio hw hf hS hτ hinv hn hp hd he hc)

omit [∀ i, IsProbabilityMeasure (F i)] in
/-- The transforms on the retained set. -/
theorem tendsto_lintegral_restrict_weightedUpdate {t c : ℝ} {h : ∀ i, X i → ℝ≥0∞} {d : I → ℝ}
    (hw : ∀ i, Measurable (w i)) (hf : ∀ i, Measurable (f i)) (hS : ∀ i, MeasurableSet (S i))
    (hn : ∀ᶠ i in l, (∫⁻ x, w i x ∂ρ i) ∈ Ioo (0:ℝ≥0∞) ∞) (hd : Tendsto d l (𝓝 0))
    (he : ∀ᶠ i in l, matched (ρ i) (S i) (w i) (h i) (f i) t c (d i))
    (hr : Tendsto (fun i => ratioMass (ρ i) (S i) (h i) (w i)) l (𝓝 1)) :
    Tendsto (fun i => ∫⁻ x in S i, expo t (f i x) ∂weightedUpdate (ρ i) (w i) (F i)) l
      (𝓝 (ENNReal.ofReal (exp c))) := by
  have hu {a : I → ℝ} (ha : Tendsto a l (𝓝 c)) :
      Tendsto (fun i => ENNReal.ofReal (exp (a i))*ratioMass (ρ i) (S i) (h i) (w i)) l
        (𝓝 (ENNReal.ofReal (exp c))) := by
    simpa only [mul_one] using ENNReal.Tendsto.mul (ENNReal.tendsto_ofReal ha.rexp)
      (Or.inr ENNReal.one_ne_top) hr (Or.inr ENNReal.ofReal_ne_top)
  have h₁ := hd.const_sub c
  have h₂ := hd.const_add c
  rw [sub_zero] at h₁
  rw [add_zero] at h₂
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (hu h₁) (hu h₂) ?_ ?_
  · filter_upwards [hn,he] with i hi hh using (moment_bounds (F := F i) (hw i) (hf i) (hS i) hi hh).1
  filter_upwards [hn,he] with i hi hh using (moment_bounds (F := F i) (hw i) (hf i) (hS i) hi hh).2

/-- The posterior means vanish when the first moment off the retained set vanishes. -/
theorem eventually_integrable_and_tendsto_integral {Q : ∀ i, Measure (X i)}
    [∀ i, IsProbabilityMeasure (Q i)]
    (hf : ∀ i, Measurable (f i)) (hS : ∀ i, MeasurableSet (S i))
    (hs : Tendsto (fun i => Q i (S i)ᶜ) l (𝓝 0))
    (ht : ∀ t : ℝ, Tendsto (fun i => ∫⁻ x in S i, expo t (f i x) ∂Q i) l (𝓝 (ENNReal.ofReal (exp ((v:ℝ)*t^2/2)))))
    (hm : Tendsto (fun i => ∫⁻ x in (S i)ᶜ, ‖f i x‖ₑ ∂Q i) l (𝓝 0)) :
    (∀ᶠ i in l, Integrable (f i) (Q i)) ∧ Tendsto (fun i => ∫ x, f i x ∂Q i) l (𝓝 0) := by
  have hg (i : I) : Measurable ((S i).indicator (f i)) := (hf i).indicator (hS i)
  have h₁ :=
      FractionalPosterior.eventually_integrable_and_tendsto_integral
        (P := fun i => law (Q i) (hg i)) (l := l) (v := v) fun t => by
    have he := (ht t).add hs
    rw [add_zero] at he
    exact he.congr fun i => (truncated_transform_eq (P := Q i) (hf i) (hS i) t).symm
  have hi : ∀ᶠ i in l, Integrable ((S i).indicator (f i)) (Q i) := by
    filter_upwards [h₁.1] with i hi
    exact (integrable_map_measure measurable_id.aestronglyMeasurable (hg i).aemeasurable).mp hi
  have hc : ∀ᶠ i in l, Integrable ((S i)ᶜ.indicator (f i)) (Q i) := by
    filter_upwards [hm.eventually (gt_mem_nhds ENNReal.zero_lt_top)] with i hi
    exact (integrable_indicator_iff (hS i).compl).mpr ⟨(hf i).aestronglyMeasurable,hi⟩
  have he (i : I) : f i = (S i).indicator (f i)+(S i)ᶜ.indicator (f i) := (indicator_self_add_compl _ _).symm
  refine ⟨?_,?_⟩
  · filter_upwards [hi,hc] with i h₂ h₃
    rw [he i]
    exact h₂.add h₃
  have h₂ : Tendsto (fun i => ∫ x, (S i).indicator (f i) x ∂Q i) l (𝓝 0) :=
    h₁.2.congr fun i => integral_map (hg i).aemeasurable measurable_id.aestronglyMeasurable
  have h₃ : Tendsto (fun i => ∫ x, (S i)ᶜ.indicator (f i) x ∂Q i) l (𝓝 0) := by
    refine tendsto_zero_iff_eNorm_tendsto_zero.mpr (tendsto_of_tendsto_of_tendsto_of_le_of_le
      tendsto_const_nhds hm (fun _ => bot_le) fun i => ?_)
    refine (eNorm_integral_le_lintegral_eNorm _).trans (le_of_eq ?_)
    rw [← lintegral_indicator (hS i).compl]
    exact lintegral_congr fun x => (eNorm_indicator_eq_indicator_eNorm _ _)
  have h₄ := h₂.add h₃
  rw [add_zero] at h₄
  refine h₄.congr' ?_
  filter_upwards [hi,hc] with i h₅ h₆
  rw [← integral_add h₅ h₆]
  exact integral_congr_ae (ae_of_all _ fun x => (congrFun (he i) x).symm)

end NonparametricBayes.InverseProblem
