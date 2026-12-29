/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Survival.CenteringError
public import NonparametricBayes.Survival.LaplaceRational
public import NonparametricBayes.Survival.PosteriorMass
public import Mathlib.Probability.Kernel.MeasurableIntegral
public import Mathlib.MeasureTheory.Measure.LevyConvergence

/-! # The normal limit of a linear functional of the hazard rate
Theorem 2 of Castillo and van der Pas, arXiv:2005.02889v3, p. 8 of the PDF, for a step function and for data sequences that satisfy the conclusions of the laws of large numbers. The centering is the one of the paper, with the score of the function divided by the probability at risk. The posterior law is not restricted. The condition (Q) is needed only for rational arguments.
-/
@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology
namespace NonparametricBayes.HazardMarginal
open DyadicMean HaarBias HazardExpansion HazardCoefficient HazardGaussian HazardPath HazardFunctional CenteringError PosteriorMass FractionalPosterior

section measurability
variable {Θ : Type*} [MeasurableSpace Θ] {ν : Measure ℝ} [SFinite ν] {n : ℕ} {lam : Θ → ℝ → ℝ}

theorem measurable_integral (h : Measurable (Function.uncurry lam)) {f : ℝ → ℝ} (hf : Measurable f) (S : Set ℝ) : Measurable fun θ => ∫ x in S, lam θ x*f x ∂ν := by
  have m : StronglyMeasurable (Function.uncurry fun θ x => lam θ x*f x) := (h.mul (hf.comp measurable_snd)).stronglyMeasurable
  exact m.integral_prod_right.measurable

theorem measurable_logLik (h : Measurable (Function.uncurry lam)) (d : Fin n → ℝ × Bool) : Measurable fun θ => logLik ν d (lam θ) := by
  refine Finset.measurable_fun_sum _ fun i _ => Measurable.sub ?_ ?_
  · split_ifs
    · exact Real.measurable_log.comp (h.comp (measurable_id.prodMk measurable_const))
    · exact measurable_const
  · have := measurable_integral (ν := ν) h (f := fun _ => 1) measurable_const (Iic (d i).1)
    simpa using this

theorem measurable_coefficient (h : Measurable (Function.uncurry lam)) {l₀ ψ : ℝ → ℝ} (hl₀ : Measurable l₀) (hψ : Measurable ψ) (d : Fin n → ℝ × Bool) (g : ℝ → ℝ) : Measurable fun θ => coefficient ν d l₀ ψ g (lam θ) := by
  refine Measurable.sub (Measurable.const_mul ?_ _) measurable_const
  have h' : Measurable (Function.uncurry fun θ x => lam θ x-l₀ x) := h.sub (hl₀.comp measurable_snd)
  have := measurable_integral (ν := ν) h' hψ univ
  simpa using this
end measurability

variable {m l₀ ψ : ℝ → ℝ} {c C B M : ℝ}

/-- The score is additive. -/
theorem scoreAt_sub {ν : Measure ℝ} {n : ℕ} (d : Fin n → ℝ × Bool) {f g : ℝ → ℝ} (hf : Integrable (fun x => l₀ x*f x) ν) (hg : Integrable (fun x => l₀ x*g x) ν) : scoreAt ν l₀ d (fun x => f x-g x) = scoreAt ν l₀ d f-scoreAt ν l₀ d g := by
  unfold scoreAt
  rw [← sub_div,← Finset.sum_sub_distrib]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  have e : ∫ x in Iic (d i).1, l₀ x*(f x-g x) ∂ν = ∫ x in Iic (d i).1, l₀ x*f x ∂ν-∫ x in Iic (d i).1, l₀ x*g x ∂ν := by
    rw [← integral_sub hf.integrableOn hg.integrableOn]
    exact integral_congr_ae (Eventually.of_forall fun x => mul_sub _ _ _)
  rw [e]
  split_ifs <;> ring

theorem quotient_le (h : Regular m c C) (h₀ : ∀ x, x ∉ Ioc (0 : ℝ) 1 → ψ x = 0)
    (hB : ∀ x, |ψ x| ≤ B) (x : ℝ) : |ψ x/m x| ≤ B*c⁻¹ := by
  have hB₀ : 0 ≤ B := (abs_nonneg _).trans (hB 0)
  by_cases hx : x ∈ Ioc (0 : ℝ) 1
  · rw [div_eq_mul_inv,abs_mul,abs_of_pos (h.inv_pos_and_inv_le_inv hx).1]
    exact mul_le_mul (hB x) (h.inv_pos_and_inv_le_inv hx).2 (h.inv_pos_and_inv_le_inv hx).1.le hB₀
  · rw [h₀ x hx,zero_div,abs_zero]
    exact mul_nonneg hB₀ (inv_pos.mpr h.lower_pos).le

/-- The centered functional of the paper and the one with the projected direction. -/
theorem value_eq_coefficient {n K : ℕ} (d : Fin n → ℝ × Bool) (h : Regular m c C)
    (hl₀ : Integrable l₀ unit) (hs : IsStep K ψ) (h₀ : ∀ x, x ∉ Ioc (0 : ℝ) 1 → ψ x = 0)
      (hB : ∀ x, |ψ x| ≤ B) (l : ℝ → ℝ) :
    value l₀ m d ψ l = coefficient unit d l₀ ψ (direction K m ψ) l-scoreAt unit l₀ d (gap K m ψ) := by
  have i₁ : Integrable (fun x => l₀ x*(ψ x/m x)) unit :=
      integrable_mul hl₀ (hs.measurable.div h.measurable) (quotient_le h h₀ hB)
  have i₂ : Integrable (fun x => l₀ x*direction K m ψ x) unit :=
      integrable_mul (B := B*c⁻¹) hl₀ (measurable_direction K m ψ) fun x =>
        (h.abs_direction_le hs x).trans
          (mul_le_mul_of_nonneg_right (hB x) (inv_pos.mpr h.lower_pos).le)
  have e := scoreAt_sub d i₁ i₂
  change scoreAt unit l₀ d (gap K m ψ) = _ at e
  rw [value,coefficient,coefficient,e]
  ring

/-- The variance of the limit. -/
def variance (l₀ m ψ : ℝ → ℝ) : ℝ := ∫ x, l₀ x*(ψ x^2/m x) ∂unit

theorem tendsto_variance {K : ℕ → ℕ} (hK : Tendsto K atTop atTop) (h : Regular m c C)
    (hl₀ : Integrable l₀ unit) {J : ℕ} (hs : IsStep J ψ) (hB : ∀ x, |ψ x| ≤ B) :
    Tendsto (fun j => ∫ x, l₀ x*direction (K j) m ψ x^2*m x ∂unit) atTop (𝓝 (variance l₀ m ψ)) := by
  have hci := (inv_pos.mpr h.lower_pos).le
  have hB₀ : 0 ≤ B := (abs_nonneg _).trans (hB 0)
  have hd : ∀ᶠ j in atTop, ∀ x, |direction (K j) m ψ x| ≤ B*c⁻¹ :=
      (hK.eventually_ge_atTop J).mono fun j hj x => (h.abs_direction_le (hs.mono hj) x).trans
        (mul_le_mul_of_nonneg_right (hB x) hci)
  refine tendsto_integral_filter_of_dominated_convergence (fun x => abs (l₀ x)*(B*c⁻¹)^2) (Eventually.of_forall fun j => ?_) (hd.mono fun j hj => ae_of_all _ fun x => ?_) (hl₀.abs.mul_const _) ?_
  · exact (hl₀.aestronglyMeasurable.mul ((measurable_direction _ m ψ).pow_const 2).aestronglyMeasurable).mul h.measurable.aestronglyMeasurable
  · rw [Real.norm_eq_abs,abs_mul,abs_mul,abs_pow]
    refine (mul_le_of_le_one_right (by positivity) (h.upper x)).trans ?_
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) (hj x) 2) (abs_nonneg _)
  · refine (ae_restrict_iff' measurableSet_Ioc).mpr (ae_of_all _ fun x hx => ?_)
    have hp : m x ≠ 0 := (h.lower_pos.trans_le (h.lower x hx)).ne'
    have hr : Tendsto (fun j => abs (ψ x)*(C/c^2*((2 : ℝ)^(K j))⁻¹)) atTop (𝓝 0) := by
      have h₁ : Tendsto (fun j => ((2 : ℝ)^(K j))⁻¹) atTop (𝓝 0) := ((tendsto_pow_atTop_atTop_of_one_lt one_lt_two).comp hK).inv_tendsto_atTop
      simpa using (h₁.const_mul (C/c^2)).const_mul (abs (ψ x))
    have h₂ : Tendsto (fun j => direction (K j) m ψ x) atTop (𝓝 (ψ x*(m x)⁻¹)) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ((hK.eventually_ge_atTop J).mono fun j hj => ?_) hr
      rw [Real.norm_eq_abs,abs_sub_comm]
      exact h.quotient_error_le (hs.mono hj) hx
    have h₃ := ((h₂.pow 2).const_mul (l₀ x)).mul_const (m x)
    have e : l₀ x*(ψ x*(m x)⁻¹)^2*m x = l₀ x*(ψ x^2/m x) := by field_simp
    rwa [e] at h₃

theorem variance_nonneg (h : Regular m c C) (hp₀ : ∀ x, 0 ≤ l₀ x) : 0 ≤ variance l₀ m ψ :=
  setIntegral_nonneg measurableSet_Ioc fun x hx => mul_nonneg (hp₀ x) (div_nonneg (sq_nonneg _) (h.lower_pos.trans_le (h.lower x hx)).le)

/-- The law of a random variable under the restricted posterior law converges to the normal law. -/
theorem marginal_limit {N K : ℕ → ℕ} (hN : Tendsto N atTop atTop) (hK : Tendsto K atTop atTop) {Θ : ℕ → Type*} [∀ j, MeasurableSpace (Θ j)] {Pi : ∀ j, Measure (Θ j)} {A : ∀ j, Set (Θ j)} {d : ∀ j, Fin (N j) → ℝ × Bool} {lam : ∀ j, Θ j → ℝ → ℝ} {ε : ℕ → ℝ} {δ : ℝ}
    (h : Regular m c C) (hm₀ : Measurable l₀) (hl₀ : Integrable l₀ unit) (hp₀ : ∀ x, 0 ≤ l₀ x) {J : ℕ} (hs : IsStep J ψ) (h₀ : ∀ x, x ∉ Ioc (0 : ℝ) 1 → ψ x = 0) (hB : ∀ x, |ψ x| ≤ B)
    (hA : ∀ j, MeasurableSet (A j)) (hlm : ∀ j, Measurable (Function.uncurry (lam j))) (hl : ∀ j θ, Integrable (lam j θ) unit) (hp : ∀ j θ x, 0 < lam j θ x)
    (hd : ∀ j x, √(N j : ℝ)*|atRisk (d j) x-m x| ≤ δ) (h₁ : ∀ j, ∀ θ ∈ A j, ∫ x, |lam j θ x-l₀ x| ∂unit ≤ ε j) (hε : Tendsto ε atTop (𝓝 0)) (hb : Tendsto (fun j => √(N j : ℝ)*ε j/2^(K j)) atTop (𝓝 0))
    (ht₀ : ∀ j, total (Pi j) univ unit (d j) (lam j) ≠ 0) (ht₁ : ∀ j, total (Pi j) univ unit (d j) (lam j) ≠ ⊤) (hmass : Tendsto (fun j => posterior (Pi j) unit (d j) (lam j) (A j)ᶜ) atTop (𝓝 0))
    (hQ : ∀ q : ℚ, Tendsto (fun j => fullRatio (Pi j) (A j) unit (d j) (lam j) (direction (K j) m ψ) q) atTop (𝓝 1)) :
    (∀ q : ℚ, Tendsto (fun j => ∫⁻ θ, ENNReal.ofReal (Real.exp (q*coefficient unit (d j) l₀ ψ (direction (K j) m ψ) (lam j θ))) ∂localLaw (Pi j) (A j) unit (d j) (lam j)) atTop (𝓝 (ENNReal.ofReal (Real.exp ((q : ℝ)^2/2*variance l₀ m ψ))))) ∧
    Tendsto (fun j => ∫ θ, Complex.exp ((coefficient unit (d j) l₀ ψ (direction (K j) m ψ) (lam j θ) : ℂ)*Complex.I) ∂localLaw (Pi j) (A j) unit (d j) (lam j)) atTop (𝓝 ((Real.exp (-(variance l₀ m ψ/2)) : ℝ) : ℂ)) := by
  have hci := (inv_pos.mpr h.lower_pos).le
  have hpr (j : ℕ) := isProbabilityMeasure_posterior (ht₀ j) (ht₁ j)
  have hA₁ : Tendsto (fun j => posterior (Pi j) unit (d j) (lam j) (A j)) atTop (𝓝 1) := by
    have h₂ : Tendsto (fun j => 1-posterior (Pi j) unit (d j) (lam j) (A j)ᶜ) atTop (𝓝 (1-0)) := ENNReal.Tendsto.sub tendsto_const_nhds hmass (Or.inl ENNReal.one_ne_top)
    rw [tsub_zero] at h₂
    refine h₂.congr fun j => ?_
    rw [← prob_compl_eq_one_sub (hA j).compl,compl_compl]
  have hS (q : ℚ) : Tendsto (fun j => shiftRatio (Pi j) (A j) unit (d j) (lam j) (direction (K j) m ψ) q) atTop (𝓝 1) := by
    have h₂ := ENNReal.Tendsto.mul hA₁.inv (Or.inr ENNReal.one_ne_top) (hQ q) (Or.inl one_ne_zero)
    rw [inv_one,mul_one] at h₂
    exact h₂.congr fun j => (shiftRatio_eq (hA j) (ht₀ j) (ht₁ j)).symm
  have hm₂ (j : ℕ) : Measurable fun θ => coefficient unit (d j) l₀ ψ (direction (K j) m ψ) (lam j θ) := measurable_coefficient (hlm j) hm₀ hs.measurable (d j) _
  have hB₀ : 0 ≤ B := (abs_nonneg _).trans (hB 0)
  have L (q : ℚ) : Tendsto (fun j => ∫⁻ θ, ENNReal.ofReal (Real.exp (q*coefficient unit (d j) l₀ ψ (direction (K j) m ψ) (lam j θ))) ∂localLaw (Pi j) (A j) unit (d j) (lam j)) atTop (𝓝 (ENNReal.ofReal (Real.exp ((q : ℝ)^2/2*variance l₀ m ψ)))) := by
    obtain ⟨j₁,hj₁⟩ := eventually_atTop.mp (hK.eventually_ge_atTop J)
    obtain ⟨j₂,hj₂⟩ := eventually_atTop.mp (hε.eventually (gt_mem_nhds one_pos))
    let j₀ := max j₁ j₂
    have g₁ (j : ℕ) : J ≤ K (j+j₀) := hj₁ _ ((le_max_left _ _).trans (Nat.le_add_left _ _))
    have g₂ (j : ℕ) : ε (j+j₀) < 1 := hj₂ _ ((le_max_right _ _).trans (Nat.le_add_left _ _))
    have sh {α : Type} {f : ℕ → α} {l : Filter α} (hf : Tendsto f atTop l) : Tendsto (fun j => f (j+j₀)) atTop l := hf.comp (tendsto_add_atTop_nat j₀)
    refine (tendsto_add_atTop_iff_nat j₀).mp ?_
    refine tendsto_lintegral_localLaw (N := fun j => N (j+j₀)) (sh hN) (Pi := fun j => Pi (j+j₀))
        (A := fun j => A (j+j₀)) (d := fun j => d (j+j₀)) (lam := fun j => lam (j+j₀))
          (h := fun j => direction (K (j+j₀)) m ψ) (B := B*c⁻¹) (δ := δ) (S := ∫ x, l₀ x ∂unit+1)
            (η := fun j => B*(C/c^2*((2 : ℝ)^(K (j+j₀)))⁻¹)) (ε := fun j => ε (j+j₀))
              (V := variance l₀ m ψ)
      (fun j => hA _) (fun j θ _ => hl _ θ) (fun j θ _ => hp _ θ) hl₀ hp₀ hs.measurable
        (fun j => measurable_direction _ m ψ)
          (fun j x => (h.abs_direction_le (hs.mono (g₁ j)) x).trans
            (mul_le_mul_of_nonneg_right (hB x) hci)) h.measurable h.upper (fun j => hd _)
              (fun j => h.abs_sub_direction_le (hs.mono (g₁ j)) h₀ hB) (fun j => h₁ _)
                (fun j θ hθ => ?_)
      (fun j => measurable_logLik (hlm _) _) (fun j => hm₂ _) (sh hε) ?_
        (sh (tendsto_variance hK h hl₀ hs hB)) q (sh (hS q))
    · have a₁ : ∫ x, lam (j+j₀) θ x ∂unit-∫ x, l₀ x ∂unit ≤ ∫ x, |lam (j+j₀) θ x-l₀ x| ∂unit := by
        rw [← integral_sub (hl _ θ) hl₀]
        exact integral_mono ((hl _ θ).sub hl₀) ((hl _ θ).sub hl₀).abs fun x => le_abs_self _
      linarith [h₁ _ θ hθ,g₂ j]
    · have a₂ := (sh hb).const_mul (B*(C/c^2))
      rw [mul_zero] at a₂
      refine a₂.congr fun j => ?_
      ring
  refine ⟨L,?_⟩
  -- weak convergence to the normal law
  have hv := variance_nonneg (ψ := ψ) h hp₀
  let v : NNReal := ⟨variance l₀ m ψ,hv⟩
  obtain ⟨j₀,hj₀⟩ := eventually_atTop.mp (hA₁.eventually (lt_mem_nhds zero_lt_one))
  have hq (j : ℕ) :
      IsProbabilityMeasure (localLaw (Pi (j+j₀)) (A (j+j₀)) unit (d (j+j₀)) (lam (j+j₀))) :=
        isProbabilityMeasure_localLaw (hA _) (ht₁ _) (hj₀ _ (Nat.le_add_left _ _)).ne'
  let P (j : ℕ) : ProbabilityMeasure ℝ := ⟨(localLaw (Pi (j+j₀)) (A (j+j₀)) unit (d (j+j₀)) (lam (j+j₀))).map fun θ => coefficient unit (d (j+j₀)) l₀ ψ (direction (K (j+j₀)) m ψ) (lam (j+j₀) θ),(Measure.isProbabilityMeasure_map_iff (hm₂ _).aemeasurable).mpr (hq j)⟩
  have W : Tendsto P atTop (𝓝 (centered v)) := by
    refine LaplaceRational.tendsto_weak_of_rational
        (fun t => by rw [gaussian_transform_eq]; exact ENNReal.ofReal_ne_top) fun q => ?_
    rw [gaussian_transform_eq]
    have e : (v : ℝ)*(q : ℝ)^2/2 = (q : ℝ)^2/2*variance l₀ m ψ := by
      change variance l₀ m ψ*(q : ℝ)^2/2 = _
      ring
    rw [e]
    refine ((tendsto_add_atTop_iff_nat j₀).mpr (L q)).congr fun j => ?_
    exact (lintegral_map (expo_measurable (q : ℝ)) (hm₂ (j+j₀))).symm
  have F := (ProbabilityMeasure.tendsto_iff_tendsto_charFun.mp W) 1
  refine (tendsto_add_atTop_iff_nat j₀).mp ?_
  have e₁ : charFun ((centered v : ProbabilityMeasure ℝ) : Measure ℝ) 1 = ((Real.exp (-(variance l₀ m ψ/2)) : ℝ) : ℂ) := by
    change charFun (ProbabilityTheory.gaussianReal 0 v) 1 = _
    rw [ProbabilityTheory.charFun_gaussianReal]
    push_cast
    congr 1
    change (1 : ℂ)*0*Complex.I-((variance l₀ m ψ : ℝ) : ℂ)*1^2/2 = _
    ring
  rw [e₁] at F
  refine F.congr fun j => ?_
  rw [charFun_apply_real]
  change ∫ x, _ ∂((localLaw (Pi (j+j₀)) (A (j+j₀)) unit (d (j+j₀)) (lam (j+j₀))).map _) = _
  rw [integral_map (hm₂ _).aemeasurable (by fun_prop)]
  refine integral_congr_ae (ae_of_all _ fun θ => ?_)
  simp

end NonparametricBayes.HazardMarginal
end
