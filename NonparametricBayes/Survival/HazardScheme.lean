/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Survival.HazardLevels
public import NonparametricBayes.Survival.DyadicTime

/-! # Conditions for the Donsker theorem for the cumulative hazard
The conditions of Theorem 3 of Castillo and van der Pas, arXiv:2005.02889v3, p. 10 of the PDF. The first structure has the conditions on the prior laws and the rates. The second one has the properties of a sequence of data that hold in the limit in probability: (P1), (P2), (Q), (T), the bound for the numbers at risk, and the small projection error of the centering. The condition on the cutoff is weaker than the one in the paper.
-/
@[expose] public section
noncomputable section
open MeasureTheory Set Filter unitInterval
open scoped ENNReal Topology
namespace NonparametricBayes.HazardScheme
open DyadicMean HaarDensity HaarBias HazardExpansion HazardCoefficient HazardGaussian HazardPath HazardFunctional CenteringError PosteriorMass HazardBounds HazardMarginal HazardLevels DyadicTime TentTail

/-- The conditions on the prior laws, the sets of hazard rates close to the true one, and the rates. The sample size is n and the hazard rates are step functions of depth K n. -/
structure Scheme {Θ : ℕ → Type*} [∀ n, MeasurableSpace (Θ n)] (Pi : ∀ n, Measure (Θ n)) (lam : ∀ n, Θ n → ℝ → ℝ) (A B : ∀ n, Set (Θ n)) (K : ℕ → ℕ) (l₀ m : ℝ → ℝ) (c C M S : ℝ) (ε ζ : ℕ → ℝ) : Prop where
  regular : Regular m c C
  measurable_true : Measurable l₀
  integrable_true : Integrable l₀ unit
  nonneg_true : ∀ x, 0 ≤ l₀ x
  bound_nonneg : 0 ≤ M
  bound : ∀ x ∈ Ioc (0 : ℝ) 1, l₀ x ≤ M
  prior_ne_zero : ∀ n, Pi n ≠ 0
  measurable : ∀ n, Measurable (Function.uncurry (lam n))
  integrable : ∀ n θ, Integrable (lam n θ) unit
  pos : ∀ n θ x, 0 < lam n θ x
  step : ∀ n θ, IsStep (K n) (lam n θ)
  measurable_close : ∀ n, MeasurableSet (A n)
  measurable_uniform : ∀ n, MeasurableSet (B n)
  close : ∀ n, ∀ θ ∈ A n, ∫ x, |lam n θ x-l₀ x| ∂unit ≤ ε n
  uniform : ∀ n, ∀ θ ∈ B n, ∀ x ∈ Ioc (0 : ℝ) 1, |lam n θ x-l₀ x| ≤ ζ n
  rate_nonneg : ∀ n, 0 ≤ ε n
  rate : Tendsto ε atTop (𝓝 0)
  uniform_nonneg : ∀ n, 0 ≤ ζ n
  uniform_rate : Tendsto ζ atTop (𝓝 0)
  depth : Tendsto K atTop atTop
  scale_nonneg : 0 ≤ S
  scale : ∀ᶠ n in atTop, (K n : ℝ)*2^(K n) ≤ S^2*n
  cutoff : Tendsto (fun n : ℕ => √(n : ℝ)*ε n*K n/2^(K n)) atTop (𝓝 0)

/-- The properties of a sequence of data with the sample sizes N j. -/
structure Typical {Θ : ℕ → Type*} [∀ n, MeasurableSpace (Θ n)] (Pi : ∀ n, Measure (Θ n)) (lam : ∀ n, Θ n → ℝ → ℝ) (A B : ∀ n, Set (Θ n)) (K : ℕ → ℕ) (l₀ m : ℝ → ℝ) (δ R : ℝ) (N : ℕ → ℕ) (d : ∀ j, Fin (N j) → ℝ × Bool) : Prop where
  size_pos : ∀ j, 0 < N j
  size : Tendsto N atTop atTop
  risk : ∀ j x, √(N j : ℝ)*|atRisk (d j) x-m x| ≤ δ
  finite : ∀ j, total (Pi (N j)) univ unit (d j) (lam (N j)) ≠ ⊤
  close_mass : Tendsto (fun j => posterior (Pi (N j)) unit (d j) (lam (N j)) (A (N j))ᶜ) atTop (𝓝 0)
  uniform_mass : Tendsto (fun j => posterior (Pi (N j)) unit (d j) (lam (N j)) (B (N j))ᶜ) atTop (𝓝 0)
  ratio : ∀ (i : Index) (q : ℚ), Tendsto (fun j => fullRatio (Pi (N j)) (A (N j)) unit (d j) (lam (N j)) (direction (K (N j)) m (combine i.2.1 fun a => i.2.2 a)) q) atTop (𝓝 1)
  shift_nonneg : 0 ≤ R
  shift : ∀ᶠ j in atTop, ∀ w : List Bool, w.length < K (N j) → ∀ t : ℝ, |t| = √(w.length+1 : ℝ) → fullRatio (Pi (N j)) (A (N j)) unit (d j) (lam (N j)) (direction (K (N j)) m (haar w)) t ≤ ENNReal.ofReal (Real.exp (R*(1+t^2)))
  gap : ∀ i : Index, Tendsto (fun j => scoreAt unit l₀ (d j) (gap (K (N j)) m (combine i.2.1 fun a => i.2.2 a))) atTop (𝓝 0)
  error : Tendsto (fun j => error (K (N j)) l₀ m (d j)) atTop (𝓝 0)

theorem total_ne_zero {Θ : Type*} [MeasurableSpace Θ] {n : ℕ} {Pi : Measure Θ} {lam : Θ → ℝ → ℝ} (hPi : Pi ≠ 0) (hlm : Measurable (Function.uncurry lam)) (d : Fin n → ℝ × Bool) : total Pi univ unit d lam ≠ 0 := by
  intro h
  have hm : Measurable (like unit d lam) := (Real.measurable_exp.comp (measurable_logLik hlm d)).ennreal_ofReal
  rw [total,setLIntegral_univ,lintegral_eq_zero_iff hm] at h
  refine hPi (ae_eq_bot.mp (Filter.eventually_false_iff_eq_bot.mp ?_))
  filter_upwards [h] with θ hθ
  exact (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne' hθ

variable {Θ : ℕ → Type*} [∀ n, MeasurableSpace (Θ n)] {Pi : ∀ n, Measure (Θ n)} {lam : ∀ n, Θ n → ℝ → ℝ} {A B : ∀ n, Set (Θ n)} {K : ℕ → ℕ} {l₀ m : ℝ → ℝ} {c C M S : ℝ} {ε ζ : ℕ → ℝ} {δ R : ℝ} {N : ℕ → ℕ} {d : ∀ j, Fin (N j) → ℝ × Bool}

section
variable (h : Scheme Pi lam A B K l₀ m c C M S ε ζ) (hd : Typical Pi lam A B K l₀ m δ R N d)
include h hd

omit hd in
theorem evidence_ne_zero (j : ℕ) : total (Pi (N j)) univ unit (d j) (lam (N j)) ≠ 0 := total_ne_zero (h.prior_ne_zero _) (h.measurable _) _

theorem isProbabilityMeasure_posterior (j : ℕ) :
    IsProbabilityMeasure (posterior (Pi (N j)) unit (d j) (lam (N j))) :=
      PosteriorMass.isProbabilityMeasure_posterior (evidence_ne_zero h j) (hd.finite j)

omit h in
/-- The two sets together have a large posterior mass. -/
theorem tendsto_both_mass :
    Tendsto (fun j => posterior (Pi (N j)) unit (d j) (lam (N j)) (A (N j) ∩ B (N j))ᶜ) atTop
      (𝓝 0) := by
  have h₁ := hd.close_mass.add hd.uniform_mass
  rw [add_zero] at h₁
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h₁ (fun _ => zero_le) fun j => ?_
  change posterior _ _ _ _ (A (N j) ∩ B (N j))ᶜ ≤ _
  rw [compl_inter]
  exact measure_union_le _ _

/-- The reciprocal of the posterior mass of the two sets is at most two. -/
theorem inv_mass_le : ∀ᶠ j in atTop, (posterior (Pi (N j)) unit (d j) (lam (N j)) (A (N j) ∩ B (N j)))⁻¹ ≤ 2 := by
  filter_upwards
      [(tendsto_both_mass hd).eventually
        (ge_mem_nhds (ENNReal.inv_pos.mpr ENNReal.ofNat_ne_top : (0 : ℝ≥0∞) < 2⁻¹))] with j hj
  have hp := isProbabilityMeasure_posterior h hd j
  have hs : MeasurableSet (A (N j) ∩ B (N j)) := (h.measurable_close _).inter (h.measurable_uniform _)
  rw [ENNReal.inv_le_iff_inv_le]
  have h₁ : posterior (Pi (N j)) unit (d j) (lam (N j)) (A (N j) ∩ B (N j)) = 1-posterior (Pi (N j)) unit (d j) (lam (N j)) (A (N j) ∩ B (N j))ᶜ := by
    rw [← prob_compl_eq_one_sub hs.compl,compl_compl]
  rw [h₁]
  refine le_trans (le_of_eq ?_) (tsub_le_tsub_left hj 1)
  exact ENNReal.one_sub_inv_two.symm

/-- The conditions for a fixed sample size hold in the limit. -/
theorem eventually_near : ∀ᶠ j in atTop, Near (K (N j)) (Pi (N j)) (A (N j) ∩ B (N j)) (d j) (lam (N j)) l₀ m c C M (ε (N j)) (ζ (N j)) δ S (R+1) := by
  filter_upwards [inv_mass_le h hd,hd.shift,hd.size.eventually h.scale] with j h₁ h₂ h₃
  have hs : MeasurableSet (A (N j) ∩ B (N j)) := (h.measurable_close _).inter (h.measurable_uniform _)
  refine ⟨hd.size_pos j,h.regular,h.measurable_true,h.integrable_true,h.bound_nonneg,h.bound,hs,h.measurable _,h.integrable _,h.pos _,fun θ hθ => h.close _ θ hθ.1,fun θ hθ => h.uniform _ θ hθ.2,h.rate_nonneg _,h.uniform_nonneg _,hd.risk j,h.scale_nonneg,h₃,by linarith [hd.shift_nonneg],fun w hw t ht => ?_⟩
  rw [shiftRatio_eq hs (evidence_ne_zero h j) (hd.finite j)]
  refine (mul_le_mul' h₁ ((fullRatio_mono inter_subset_left).trans (h₂ w hw t ht))).trans ?_
  rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by simp,← ENNReal.ofReal_mul zero_le_two]
  refine ENNReal.ofReal_le_ofReal ?_
  have h₄ : (2 : ℝ) ≤ Real.exp (1+t^2) := by nlinarith [Real.add_one_le_exp (1+t^2),sq_nonneg t]
  calc 2*Real.exp (R*(1+t^2)) ≤ Real.exp (1+t^2)*Real.exp (R*(1+t^2)) := mul_le_mul_of_nonneg_right h₄ (Real.exp_nonneg _)
    _ = _ := by rw [← Real.exp_add]; congr 1; ring

theorem tendsto_biasRate_mul :
    Tendsto (fun j => biasRate (N j) (K (N j)) c C (ε (N j))*K (N j)) atTop (𝓝 0) := by
  have h₁ := (h.cutoff.comp hd.size).const_mul (C/c^2)
  rw [mul_zero] at h₁
  refine h₁.congr fun j => ?_
  change C/c^2*(√(N j : ℝ)*ε (N j)*K (N j)/2^(K (N j))) = _
  rw [biasRate]
  ring

theorem tendsto_bias : Tendsto (fun j => √(N j : ℝ)*ε (N j)/2^(K (N j))) atTop (𝓝 0) := by
  refine squeeze_zero' (Eventually.of_forall fun j => div_nonneg (mul_nonneg (Real.sqrt_nonneg _) (h.rate_nonneg _)) (by positivity)) ?_ (h.cutoff.comp hd.size)
  filter_upwards [(h.depth.comp hd.size).eventually_ge_atTop 1] with j hj
  change _ ≤ √(N j : ℝ)*ε (N j)*K (N j)/2^(K (N j))
  have h₁ : (1 : ℝ) ≤ K (N j) := by exact_mod_cast hj
  exact div_le_div_of_nonneg_right (le_mul_of_one_le_right (mul_nonneg (Real.sqrt_nonneg _) (h.rate_nonneg _)) h₁) (by positivity)

/-- The limits for a linear combination of indicators. -/
theorem combination_limit (i : Index) :
    (∀ q : ℚ, Tendsto (fun j => ∫⁻ θ, ENNReal.ofReal (Real.exp (q*coefficient unit (d j) l₀ (combine i.2.1 fun a => i.2.2 a) (direction (K (N j)) m (combine i.2.1 fun a => i.2.2 a)) (lam (N j) θ))) ∂localLaw (Pi (N j)) (A (N j)) unit (d j) (lam (N j))) atTop (𝓝 (ENNReal.ofReal (Real.exp ((q : ℝ)^2/2*variance l₀ m (combine i.2.1 fun a => i.2.2 a)))))) ∧
    Tendsto (fun j => ∫ θ, Complex.exp ((coefficient unit (d j) l₀ (combine i.2.1 fun a => i.2.2 a) (direction (K (N j)) m (combine i.2.1 fun a => i.2.2 a)) (lam (N j) θ) : ℂ)*Complex.I) ∂localLaw (Pi (N j)) (A (N j)) unit (d j) (lam (N j))) atTop (𝓝 ((Real.exp (-(variance l₀ m (combine i.2.1 fun a => i.2.2 a)/2)) : ℝ) : ℂ)) :=
  marginal_limit hd.size (h.depth.comp hd.size) h.regular h.measurable_true h.integrable_true
      h.nonneg_true (combine_isStep _ _) (fun _ hx => combine_zero _ _ hx) (abs_combine_le_sum _ _)
        (fun _ => h.measurable_close _) (fun _ => h.measurable _) (fun _ => h.integrable _)
          (fun _ => h.pos _) hd.risk (fun _ => h.close _) (h.rate.comp hd.size) (tendsto_bias h hd)
            (evidence_ne_zero h) hd.finite hd.close_mass (hd.ratio i)

/-- The centered functional of the paper for a combination. -/
theorem eventually_value_eq_coefficient (i : Index) : ∀ᶠ j in atTop, ∀ θ,
    value l₀ m (d j) (combine i.2.1 fun a => i.2.2 a) (lam (N j) θ) =
      coefficient unit (d j) l₀ (combine i.2.1 fun a => i.2.2 a)
        (direction (K (N j)) m (combine i.2.1 fun a => i.2.2 a)) (lam (N j) θ)-scoreAt unit l₀ (d j)
          (CenteringError.gap (K (N j)) m (combine i.2.1 fun a => i.2.2 a)) :=
  ((h.depth.comp hd.size).eventually_ge_atTop (∑ a, (i.2.1 a).1)).mono fun j hj _ =>
      value_eq_coefficient (d j) h.regular h.integrable_true ((combine_isStep _ _).mono hj)
        (fun _ hx => combine_zero _ _ hx) (abs_combine_le_sum _ _) _

/-- The mean of the total mass coefficient is bounded. -/
theorem exists_eventually_lintegral_localLaw_le : ∃ M₀ : ℝ, ∀ᶠ j in atTop, ∫⁻ θ,
    ENNReal.ofReal |value l₀ m (d j) base (lam (N j) θ)| ∂localLaw (Pi (N j)) (A (N j) ∩ B (N j))
      unit (d j) (lam (N j)) ≤ ENNReal.ofReal M₀ := by
  let i : Index := ⟨1,fun _ => (0,1),fun _ => 1⟩
  have e : (combine i.2.1 fun a => (i.2.2 a : ℝ)) = base := by
    have := combine_eq_base ((1 : ℚ) : ℝ)
    refine this.trans ?_
    funext x
    rw [Rat.cast_one,one_mul]
  obtain ⟨g,-⟩ := combination_limit h hd i
  have g₁ := g 1
  have g₂ := g (-1)
  have g₃ := eventually_value_eq_coefficient h hd i
  have g₄ := hd.gap i
  simp only [e] at g₁ g₂ g₃ g₄
  let V := ENNReal.ofReal (Real.exp ((1 : ℝ)/2*variance l₀ m base))
  have t₁ := g₁.add g₂
  have lim : ENNReal.ofReal (Real.exp (((1 : ℚ) : ℝ)^2/2*variance l₀ m base))+ENNReal.ofReal (Real.exp (((-1 : ℚ) : ℝ)^2/2*variance l₀ m base)) < V+V+1 := by
    have e₁ : (((1 : ℚ) : ℝ))^2/2 = 1/2 := by norm_num
    have e₂ : (((-1 : ℚ) : ℝ))^2/2 = 1/2 := by norm_num
    rw [e₁,e₂]
    exact ENNReal.lt_add_right (ENNReal.add_ne_top.mpr ⟨ENNReal.ofReal_ne_top,ENNReal.ofReal_ne_top⟩) one_ne_zero
  have hT : 2*(V+V+1)+1 ≠ ⊤ := ENNReal.add_ne_top.mpr ⟨ENNReal.mul_ne_top ENNReal.ofNat_ne_top (ENNReal.add_ne_top.mpr ⟨ENNReal.add_ne_top.mpr ⟨ENNReal.ofReal_ne_top,ENNReal.ofReal_ne_top⟩,ENNReal.one_ne_top⟩),ENNReal.one_ne_top⟩
  refine ⟨(2*(V+V+1)+1).toReal,?_⟩
  rw [ENNReal.ofReal_toReal hT]
  have g₅ : ∀ᶠ j in atTop, |scoreAt unit l₀ (d j) (CenteringError.gap (K (N j)) m base)| ≤ 1 := by
    have := g₄.abs
    rw [abs_zero] at this
    exact this.eventually (ge_mem_nhds one_pos)
  filter_upwards [t₁.eventually (gt_mem_nhds lim),g₃,g₅,inv_mass_le h hd] with j h₁ h₂ h₃ h₄
  let Y : Θ (N j) → ℝ := fun θ => coefficient unit (d j) l₀ base (direction (K (N j)) m base) (lam (N j) θ)
  have hbase : Measurable base := measurable_one.indicator measurableSet_Ioc
  have mY : Measurable Y := measurable_coefficient (h.measurable _) h.measurable_true hbase (d j) _
  have m₁ (q : ℝ) : Measurable fun θ => ENNReal.ofReal (Real.exp (q*Y θ)) := (Real.measurable_exp.comp (mY.const_mul q)).ennreal_ofReal
  let F : Θ (N j) → ℝ≥0∞ := fun θ => ENNReal.ofReal (Real.exp (((1 : ℚ) : ℝ)*Y θ))+ENNReal.ofReal (Real.exp (((-1 : ℚ) : ℝ)*Y θ))
  have mF : Measurable F := (m₁ _).add (m₁ _)
  have p (θ : Θ (N j)) : ENNReal.ofReal |value l₀ m (d j) base (lam (N j) θ)| ≤ F θ+1 := by
    rw [h₂ θ]
    have a₁ : |Y θ| ≤ Real.exp (((1 : ℚ) : ℝ)*Y θ)+Real.exp (((-1 : ℚ) : ℝ)*Y θ) := by
      rw [Rat.cast_one,Rat.cast_neg,Rat.cast_one,one_mul,neg_one_mul]
      refine abs_le.mpr ⟨?_,?_⟩
      · linarith [Real.add_one_le_exp (-Y θ),Real.exp_pos (Y θ)]
      · linarith [Real.add_one_le_exp (Y θ),Real.exp_pos (-Y θ)]
    have a₂ : F θ+1 = ENNReal.ofReal (Real.exp (((1 : ℚ) : ℝ)*Y θ)+Real.exp (((-1 : ℚ) : ℝ)*Y θ)+1) := by
      rw [ENNReal.ofReal_add (by positivity) zero_le_one,ENNReal.ofReal_add (Real.exp_nonneg _) (Real.exp_nonneg _),ENNReal.ofReal_one]
    rw [a₂]
    exact ENNReal.ofReal_le_ofReal ((abs_sub _ _).trans (add_le_add a₁ h₃))
  refine (lintegral_mono p).trans ?_
  rw [lintegral_add_right _ measurable_const,lintegral_const,one_mul]
  refine add_le_add ?_ localLaw_le
  refine (lintegral_local_le ((h.measurable_close _).inter (h.measurable_uniform _)) inter_subset_left (evidence_ne_zero h j) (hd.finite j) (measurable_logLik (h.measurable _) _) mF).trans (mul_le_mul' h₄ ?_)
  rw [lintegral_add_left (m₁ _)]
  exact h₁.le
end

end NonparametricBayes.HazardScheme
end
