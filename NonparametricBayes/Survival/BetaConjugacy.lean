/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Survival.BetaProcess

/-! # Conjugacy of the beta process
GV (2017), Theorem 13.5, p. 400. If the cumulative hazard function has the beta process prior with parameters (c,Λ), then the posterior given right censored data is the beta process with the parameters c+Y and Λ* = (c+Y)⁻¹(c dΛ+dN). The function c needs to be measurable and positive only.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal
namespace NonparametricBayes.BetaConjugacy
open FinitePoisson HazardSums CensoredData SurvivalWeights SurvivalDraw KnownJumps ProcessLaw SurvivalConjugacy HazardMarks HazardKernel CoxFormulas HazardProcess BetaMarks BetaProcess RandomCensoring PosteriorTransfer

variable {n : ℕ} {c : ℝ → ℝ} {L : Measure ℝ}

/-- No observation survives a time at which the hazard measure has an atom of mass one. -/
def Regular (L : Measure ℝ) (d : Fin n → ℝ × Bool) : Prop := ∀ x ∈ atoms L, L.real {x} = 1 → atRisk d x = deaths d x

theorem real_le {L : Measure ℝ} (h : IsHazard L) (x : ℝ) : L.real {x} ≤ 1 := ENNReal.toReal_le_of_le_ofReal zero_le_one (by rw [ENNReal.ofReal_one]; exact h.atom_le x)

/-- The posterior laws of the jumps are the jump laws of the new beta process. -/
theorem jumps_eq (hc : Measurable c) (hc₀ : ∀ x, 0 < c x) (h : IsHazard L) (y₀ : ℝ) {d : Fin n → ℝ × Bool} (hd : Regular L d) :
    posteriorJumps (fun x : atoms L => (x : ℝ)) (fun x => atomMark c L x) (betaKernel c) y₀ d = fun k => atomMark (newScale c d) (newHazard c L d) (newTimes (fun x : atoms L => (x : ℝ)) d k) := by
  have h₁ (x : ℝ) : newScale c d x*(1-(newHazard c L d).real {x}) = c x*(1-L.real {x})+((atRisk d x-deaths d x : ℕ) : ℝ) := by
    rw [mul_sub,mul_one,newScale_eq hc₀ h d x,Nat.cast_sub (deaths_le d x),newScale]
    ring
  funext k
  cases k with
  | inl x =>
    have ha : 0 < c x*L.real {(x : ℝ)} := mul_pos (hc₀ x) (ENNReal.toReal_pos x.2 (ne_top_of_le_ne_top ENNReal.one_ne_top (h.atom_le x)))
    have hb : 0 < c x*(1-L.real {(x : ℝ)}) ∨ atRisk d x-deaths d x = 0 := by
      rcases (real_le h x).lt_or_eq with h₂ | h₂
      · exact Or.inl (mul_pos (hc₀ x) (sub_pos.mpr h₂))
      · exact Or.inr (by rw [hd x x.2 h₂,Nat.sub_self])
    refine (proportional_beta_eq ha hb y₀).trans ?_
    change _ = atomMark (newScale c d) (newHazard c L d) (x : ℝ)
    rw [atomMark,newScale_eq hc₀ h d x,h₁]
  | inr i =>
    have hk : 0 < deaths d (d i).1 := deaths_pos_iff.mpr ⟨i,i.2.1,rfl⟩
    have h₂ : L.real {(d i).1} = 0 := by
      by_contra h₃
      have h₄ : (d i).1 ∈ atoms L := fun h₅ => h₃ (by rw [Measure.real,h₅,ENNReal.toReal_zero])
      exact i.2.2.1 ⟨_,h₄⟩ rfl
    refine (proportional_new_eq hc (hc₀ (d i).1) hk y₀).trans ?_
    change _ = atomMark (newScale c d) (newHazard c L d) (d i).1
    rw [atomMark,newScale_eq hc₀ h d,h₁,h₂,mul_zero,zero_add,sub_zero,mul_one]

/-- The part of the new hazard measure without atoms. -/
theorem smooth_eq_withDensity_smooth (hc : Measurable c) (hc₀ : ∀ x, 0 < c x) (h : IsHazard L)
    (d : Fin n → ℝ × Bool) :
    smooth (newHazard c L d) = (smooth L).withDensity fun x => ENNReal.ofReal (c x)*(ENNReal.ofReal (newScale c d x))⁻¹ := by
  have hD : {x | 0 < deaths d x}.Finite := by
    refine (Set.finite_range fun i => (d i).1).subset fun x hx => ?_
    obtain ⟨i,hi⟩ := deaths_pos_iff.mp hx
    exact ⟨i,hi.2⟩
  have m₁ : MeasurableSet (atoms L) := h.countable.measurableSet
  have m₂ : MeasurableSet (atoms (newHazard c L d)) := by
    rw [atoms_new_eq hc₀]
    exact m₁.union hD.measurableSet
  have m₃ : Measurable fun x => (ENNReal.ofReal (newScale c d x))⁻¹ := (measurable_newScale hc d).ennreal_ofReal.inv
  have h₁ : (failureCount d).restrict (atoms (newHazard c L d))ᶜ = 0 := by
    classical
    refine Measure.restrict_eq_zero.mpr ?_
    rw [failureCount_apply d m₂.compl]
    refine Finset.sum_eq_zero fun i _ => ite_eq_right fun h₂ => h₂.2 ?_
    rw [atoms_new_eq hc₀]
    exact Or.inr (deaths_pos_iff.mpr ⟨i,h₂.1,rfl⟩)
  have h₂ : L.restrict (atoms (newHazard c L d))ᶜ = smooth L := by
    rw [atoms_new_eq hc₀,compl_union,inter_comm,← Measure.restrict_restrict hD.measurableSet.compl]
    exact Measure.restrict_eq_self_of_ae_mem (measure_eq_zero_iff_ae_notMem.mp (hD.countable.measure_zero (smooth L)))
  have h₃ {A : Set ℝ} (hA : MeasurableSet A) : (newHazard c L d).restrict A = ((L.restrict A).withDensity (fun x => ENNReal.ofReal (c x))+(failureCount d).restrict A).withDensity fun x => (ENNReal.ofReal (newScale c d x))⁻¹ := by
    rw [newHazard,restrict_withDensity hA,Measure.restrict_add,restrict_withDensity hA]
  rw [smooth,h₃ m₂.compl,h₁,h₂,add_zero,← withDensity_mul _ hc.ennreal_ofReal m₃]
  rfl

/-- The intensity of the posterior is the intensity of the new beta process. -/
theorem withDensity_compProd_smooth_eq_compProd_smooth [SFinite L] (hc : Measurable c)
    (hc₀ : ∀ x, 0 < c x) (h : IsHazard L) (d : Fin n → ℝ × Bool) :
    (smooth L ⊗ₘ betaKernel c).withDensity (fun z => ENNReal.ofReal ((1-z.2)^atRisk d z.1)) = smooth (newHazard c L d) ⊗ₘ betaKernel (newScale c d) := by
  have m₁ : Measurable fun z : ℝ × ℝ => ENNReal.ofReal ((1-z.2)^atRisk d z.1) := by
    have h₁ : Measurable fun z : ℝ × ℝ => (1-z.2)^(atRisk d z.1 : ℝ) := (measurable_const.sub measurable_snd).pow ((measurable_atRisk d).comp measurable_fst)
    simpa only [Real.rpow_natCast] using h₁.ennreal_ofReal
  have hc' := measurable_newScale hc d
  have m₂ : Measurable fun x => ENNReal.ofReal (c x)*(ENNReal.ofReal (newScale c d x))⁻¹ := hc.ennreal_ofReal.mul hc'.ennreal_ofReal.inv
  refine Measure.ext_of_lintegral _ fun f hf => ?_
  have m₃ : Measurable fun z : ℝ × ℝ => ENNReal.ofReal ((1-z.2)^atRisk d z.1)*f z := m₁.mul hf
  have m₄ : Measurable fun x => ∫⁻ s, f (x,s) ∂betaKernel (newScale c d) x := hf.lintegral_kernel_prod_right'
  rw [lintegral_withDensity_eq_lintegral_mul _ m₁ hf,Measure.lintegral_compProd hf,
      smooth_eq_withDensity_smooth hc hc₀ h d,lintegral_withDensity_eq_lintegral_mul _ m₂ m₄]
  refine (Measure.lintegral_compProd m₃).trans (lintegral_congr fun x => ?_)
  have h₁ : ENNReal.ofReal (newScale c d x) ≠ 0 := (ENNReal.ofReal_pos.mpr (newScale_pos hc₀ d x)).ne'
  have m₅ : Measurable fun s => betaDensity (newScale c d) (x,s)*f (x,s) := ((measurable_betaDensity hc').comp measurable_prodMk_left).mul (hf.comp measurable_prodMk_left)
  refine (lintegral_betaKernel hc x (m₃.comp measurable_prodMk_left)).trans ?_
  have h₃ : ∫⁻ s, f (x,s) ∂betaKernel (newScale c d) x = ∫⁻ s, betaDensity (newScale c d) (x,s)*f (x,s) := lintegral_betaKernel hc' x (hf.comp measurable_prodMk_left)
  rw [Pi.mul_apply,h₃,← lintegral_const_mul _ m₅]
  refine lintegral_congr fun s => ?_
  have h₂ := kernelDensity_mul 0 (c x) 0 (atRisk d x) s
  rw [pow_zero,one_mul,Nat.cast_zero,add_zero] at h₂
  change ENNReal.ofReal (c x)*kernelDensity 0 (c x) s*(ENNReal.ofReal ((1-s)^atRisk d x)*f (x,s)) = ENNReal.ofReal (c x)*(ENNReal.ofReal (newScale c d x))⁻¹*(ENNReal.ofReal (newScale c d x)*kernelDensity 0 (newScale c d x) s*f (x,s))
  rw [show newScale c d x = c x+atRisk d x from rfl,← h₂,show c x+atRisk d x = newScale c d x from rfl]
  calc _ = ENNReal.ofReal (c x)*(kernelDensity 0 (c x) s*ENNReal.ofReal ((1-s)^atRisk d x))*f (x,s) := by ring
    _ = ENNReal.ofReal (c x)*((ENNReal.ofReal (newScale c d x))⁻¹*ENNReal.ofReal (newScale c d x))*(kernelDensity 0 (c x) s*ENNReal.ofReal ((1-s)^atRisk d x))*f (x,s) := by rw [ENNReal.inv_mul_cancel h₁ ENNReal.ofReal_ne_top,mul_one]
    _ = _ := by ring

theorem hazardPosterior_eq_betaProcess [SFinite L] [Countable (atoms L)] (hc : Measurable c)
    (hc₀ : ∀ x, 0 < c x) (h : IsHazard L) (y₀ : ℝ) {d : Fin n → ℝ × Bool} (hd : Regular L d) :
    hazardPosterior y₀ (fun x : atoms L => (x : ℝ)) (fun x => atomMark c L x) (smooth L ⊗ₘ betaKernel c) (betaKernel c) d = betaProcess (newScale c d) (newHazard c L d) := by
  have hν : ∀ᵐ z ∂(smooth L ⊗ₘ betaKernel c), z.2 ∈ Icc (0 : ℝ) 1 :=
      (Measure.ae_compProd_iff (measurable_snd measurableSet_Icc)).mpr
        (ae_of_all _ fun x => ae_betaKernel_unit_mem_Icc hc x)
  have hσ : Function.Injective (newTimes (fun x : atoms L => (x : ℝ)) d) := newTimes_injective _ Subtype.val_injective d
  refine (hazardPosterior_apply y₀ (fun x : atoms L => (x : ℝ)) (fun x => atomMark c L x)
      (smooth L ⊗ₘ betaKernel c) (betaKernel c) (fun x => ae_betaMark_unit_mem_Icc _ _)
        (ae_betaKernel_unit_mem_Icc hc) hν SurvivalPosterior.measure_compProd_eq_zero
          (lintegral_compProd_smooth_ne_top hc hc₀ h) d).trans ?_
  rw [betaProcess,
      ← process_reindex_eq hσ (range_newTimes hc₀ L d) (atomMark (newScale c d) (newHazard c L d))]
  exact process_congr _ (jumps_eq hc hc₀ h y₀ hd)
      (withDensity_compProd_smooth_eq_compProd_smooth hc hc₀ h d)

/-- The new parameter is a hazard measure. -/
theorem newHazard_isHazard (hc₀ : ∀ x, 0 < c x) (hc : Measurable c) (h : IsHazard L) (d : Fin n → ℝ × Bool) : IsHazard (newHazard c L d) := by
  have m₁ : Measurable fun x => (ENNReal.ofReal (newScale c d x))⁻¹ := (measurable_newScale hc d).ennreal_ofReal.inv
  refine ⟨fun t => ?_,fun x => ?_,fun t => ?_⟩
  · rw [newHazard,withDensity_apply _ measurableSet_Iic,Measure.restrict_add,lintegral_add_measure]
    refine ENNReal.add_ne_top.mpr ⟨?_,?_⟩
    · rw [restrict_withDensity measurableSet_Iic,lintegral_withDensity_eq_lintegral_mul _ hc.ennreal_ofReal m₁]
      refine ne_top_of_le_ne_top (h.finite t) ((lintegral_mono (g := fun _ => 1) fun x => ?_).trans (by rw [lintegral_one,Measure.restrict_apply_univ]))
      have h₁ : ENNReal.ofReal (c x) ≤ ENNReal.ofReal (newScale c d x) := ENNReal.ofReal_le_ofReal (le_add_of_nonneg_right (Nat.cast_nonneg _))
      exact (mul_le_mul_left h₁ _).trans (ENNReal.mul_inv_le_one _)
    · classical
      refine ne_top_of_le_ne_top ?_ (lintegral_mono' Measure.restrict_le_self le_rfl)
      rw [failureCount,lintegral_finsetSum_measure]
      refine ENNReal.sum_ne_top.mpr fun i _ => ?_
      split_ifs
      · rw [lintegral_dirac' _ m₁]
        exact ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr (newScale_pos hc₀ d _)).ne'
      · rw [lintegral_zero_measure]
        exact ENNReal.zero_ne_top
  · have h₁ : ENNReal.ofReal (c x)*L {x}+deaths d x ≤ ENNReal.ofReal (newScale c d x) := by
      rw [newScale,ENNReal.ofReal_add (hc₀ x).le (Nat.cast_nonneg _),ENNReal.ofReal_natCast]
      refine add_le_add ((mul_le_mul_right (h.atom_le x) _).trans (mul_one _).le) (by exact_mod_cast deaths_le d x)
    rw [newHazard_singleton]
    exact (mul_le_mul_right h₁ _).trans (ENNReal.inv_mul_le_one _)
  · rw [atoms_new_eq hc₀,union_inter_distrib_right]
    refine (h.locallyFinite t).union (((Set.finite_range fun i => (d i).1).subset fun x hx => ?_).subset inter_subset_left)
    obtain ⟨i,hi⟩ := deaths_pos_iff.mp hx
    exact ⟨i,hi.2⟩

theorem lifetime_bot (N : Measure (ℝ × ℝ)) : lifetime N {(⊥ : EReal)} = 0 := by
  have h₀ : Measure.dirac (⊤ : EReal) {(⊥ : EReal)} = 0 := by
    rw [Measure.dirac_apply' _ (measurableSet_singleton _)]
    exact indicator_of_notMem (by simp) _
  change hazardLaw measurable_logJump ((1 : ℝ≥0),N) {(⊥ : EReal)} = 0
  by_cases h : failureTimes measurable_logJump ((1 : ℝ≥0),N) univ ≤ 1
  · have h₁ : Real.toEReal ⁻¹' {(⊥ : EReal)} = ∅ := by
      ext x
      simp
    rw [hazardLaw_eq_map_failureTimes _ h,add_apply,
        Measure.map_apply measurable_coe_real_ereal
          (measurableSet_singleton _),h₁,measure_empty,smul_apply,h₀,smul_zero,add_zero]
  · rw [hazardLaw_of_not _ h,h₀]

/-- An observation that is at risk after time x comes from a survival time after x. -/
theorem atRisk_record_lt {C X : EReal} {x : ℝ} (hC : C ≠ ⊥) (hX : X ≠ ⊥)
    (h : AtRisk (record (C,X)) x) : (x : EReal) < X := by
  by_cases h₁ : X ≤ C
  · have h₂ : record (C,X) = (X.toReal,true) := ite_eq_left (c := X ≤ C) h₁
    rw [h₂] at h
    rcases h with h | h
    · induction X with
      | bot => exact (hX rfl).elim
      | top => exact EReal.coe_lt_top x
      | coe X => exact EReal.coe_lt_coe_iff.mpr h
    · exact (Bool.false_ne_true h.2.symm).elim
  · have h₂ : record (C,X) = (C.toReal,false) := ite_eq_right (c := X ≤ C) h₁
    rw [h₂] at h
    have h₃ : x ≤ C.toReal := h.elim le_of_lt fun h => h.1.le
    refine lt_of_le_of_lt ?_ (not_le.mp h₁)
    induction C with
    | bot => exact (hC rfl).elim
    | top => exact le_top
    | coe C => exact EReal.coe_le_coe_iff.mpr h₃

theorem measurableSet_noRisk (x : ℝ) : MeasurableSet {d : Fin n → ℝ × Bool | ∀ i, ¬AtRisk (d i) x} := by
  have h₁ (i : Fin n) : MeasurableSet {d : Fin n → ℝ × Bool | ¬AtRisk (d i) x} := by
    have h₀ : Measurable fun d : Fin n → ℝ × Bool => (d i,x) := (measurable_pi_apply i).prodMk measurable_const
    exact (h₀ measurableSet_atRisk).compl
  have h₂ : {d : Fin n → ℝ × Bool | ∀ i, ¬AtRisk (d i) x} = ⋂ i, {d : Fin n → ℝ × Bool | ¬AtRisk (d i) x} := by
    ext d
    simp only [mem_iInter]
    rfl
  rw [h₂]
  exact MeasurableSet.iInter h₁

/-- If no survival time exceeds x, then almost surely no observation is at risk after x. -/
theorem censored_atRisk (G : Measure (Fin n → EReal)) [IsProbabilityMeasure G] (hG : ∀ᵐ C ∂G, ∀ i, C i ≠ ⊥) {N : Measure (ℝ × ℝ)} {x : ℝ} (h : lifetime N (Ioi (x : EReal)) = 0) : ∀ᵐ d ∂censored G N, ∀ i, ¬AtRisk (d i) x := by
  have hm := measurableSet_noRisk (n := n) x
  rw [ae_iff]
  have h₁ : censored G N {d | ∀ i, ¬AtRisk (d i) x}ᶜ = ∫⁻ C, recorded (fun _ : Fin n => lifetime) (C,N) {d | ∀ i, ¬AtRisk (d i) x}ᶜ ∂G := by
    have h₂ := lintegral_averaged G (recorded fun _ : Fin n => lifetime) N (measurable_one.indicator hm.compl)
    simp only [lintegral_indicator_one hm.compl] at h₂
    exact h₂
  refine h₁.trans ((lintegral_congr_ae (hG.mono fun C hC => ?_)).trans lintegral_zero)
  have m₁ (i : Fin n) : Measurable fun X => record (C i,X) := measurable_record.comp measurable_prodMk_left
  have (i : Fin n) : IsProbabilityMeasure ((lifetime N).map fun X => record (C i,X)) := (Measure.isProbabilityMeasure_map_iff (m₁ i).aemeasurable).mpr inferInstance
  change recorded (fun _ : Fin n => lifetime) (C,N) {d | ∀ i, ¬AtRisk (d i) x}ᶜ = 0
  rw [recorded_apply]
  refine (ae_iff (p := fun d : Fin n → ℝ × Bool => ∀ i, ¬AtRisk (d i) x)).mp (ae_all_iff.mpr fun i => ?_)
  refine (Measure.quasiMeasurePreserving_eval (fun i => (lifetime N).map fun X => record (C i,X)) i).ae (p := fun q => ¬AtRisk q x) ?_
  have m₂ : MeasurableSet {q : ℝ × Bool | ¬AtRisk q x} := (measurable_prodMk_right measurableSet_atRisk).compl
  refine (ae_map_iff (m₁ i).aemeasurable m₂).mpr ?_
  filter_upwards [measure_eq_zero_iff_ae_notMem.mp h,measure_eq_zero_iff_ae_notMem.mp (lifetime_bot N)] with X h₂ h₃ h₄
  exact h₂ (atRisk_record_lt (hC i) h₃ h₄)

/-- At an atom of mass one, the survival function jumps to zero. -/
theorem ae_measure_lifetime_Ioi_eq_zero (hc : Measurable c) (hc₀ : ∀ x, 0 < c x) (h : IsHazard L)
    [SFinite L] (x : atoms L) (hx : L.real {(x : ℝ)} = 1) : ∀ᵐ N ∂betaProcess c L,
      lifetime N (Ioi ((x : ℝ) : EReal)) = 0 := by
  have : Countable (atoms L) := h.countable
  have : SigmaFinite L := h.sigmaFinite
  have h₁ :=
      ae_measure_lifetime_Ioi_eq_expNeg (α := smooth L) (ρ := betaKernel c)
        (fun x : atoms L => atomMark c L x) Subtype.val_injective (atoms_locallyFinite h)
          (lintegral_compProd_smooth_ne_top hc hc₀ h) x
  have m₁ : Measurable fun N : Measure (ℝ × ℝ) => through logJump N x := Measure.measurable_lintegral (measurable_logJump.indicator (measurableSet_upto _))
  have h₂ : ∀ᵐ N ∂betaProcess c L, through logJump N x = ⊤ := by
    have m₂ : MeasurableSet {N : Measure (ℝ × ℝ) | through logJump N x = ⊤} := m₁ (measurableSet_singleton ⊤)
    refine (ae_map_iff (measurable_process _).aemeasurable m₂).mpr ((Measure.ae_prod_iff_ae_ae (measurable_process _ m₂)).mpr ?_)
    have h₃ : ∀ᵐ s ∂atomMark c L x, s = 1 := by
      rw [atomMark,hx,mul_one,sub_self,mul_zero,betaMark_one (hc₀ x) (lt_irrefl _)]
      exact (ae_dirac_iff (p := fun s : ℝ => s = 1) (measurableSet_singleton 1)).mpr rfl
    have h₄ : ∀ᵐ s ∂Measure.infinitePi fun x : atoms L => atomMark c L x, s x = 1 := (measurePreserving_eval_infinitePi (fun x : atoms L => atomMark c L x) x).quasiMeasurePreserving.ae (p := fun s : ℝ => s = 1) h₃
    refine h₄.mono fun s hs => ae_of_all _ fun N => top_le_iff.mp ?_
    have h₅ : ⊤ ≤ ∫⁻ z, {z : ℝ × ℝ | z.1 ≤ (x : ℝ)}.indicator logJump z ∂jumps (fun x : atoms L => (x : ℝ)) s := by
      rw [lintegral_jumps _ _ (measurable_logJump.indicator (measurableSet_upto _))]
      refine le_trans (le_of_eq ?_) (le_tsum _ x)
      rw [indicator_of_mem (s := {z : ℝ × ℝ | z.1 ≤ (x : ℝ)}) (a := ((x : ℝ),s x)) (le_refl (x : ℝ)),hs]
      exact (ite_eq_right (lt_irrefl (1 : ℝ))).symm
    exact h₅.trans (lintegral_mono' (Measure.le_add_right le_rfl) le_rfl)
  filter_upwards [h₁,h₂] with N h₃ h₄
  rw [h₃,h₄,expNeg_top]

/-- GV (2017), Theorem 13.5, p. 400. The posterior is the beta process with the parameters c+Y and (c+Y)⁻¹(c dΛ+dN), for almost all data under their marginal law. The censoring times have any fixed joint law, and an infinite censoring time is allowed if the survival time is finite almost surely. The exceptional data survive an atom of Λ with mass one. -/
theorem beta_conjugacy (hc : Measurable c) (hc₀ : ∀ x, 0 < c x) (h : IsHazard L) [SFinite L] (G : Measure (Fin n → EReal)) [IsProbabilityMeasure G]
    (hG : ∀ᵐ C ∂G, ∀ i, C i ≠ ⊥ ∧ (C i = ⊤ → ∀ᵐ N ∂betaProcess c L, lifetime N {⊤} = 0)) :
    ∃ (Q : Kernel (Fin n → ℝ × Bool) (Measure (ℝ × ℝ))) (_ : IsMarkovKernel Q), IsPosterior (betaProcess c L) (censored G) Q ∧ ∀ᵐ d ∂(censored G ∘ₘ betaProcess c L), Q d = betaProcess (newScale c d) (newHazard c L d) := by
  have : Countable (atoms L) := h.countable
  have : SigmaFinite L := h.sigmaFinite
  have := sigmaFinite_intensity hc (smooth L)
  have (x : ℝ) : SigmaFinite (betaKernel c x) := sigmaFinite_betaKernel hc x
  refine ⟨hazardPosterior 0 (fun x : atoms L => (x : ℝ)) (fun x => atomMark c L x)
      (smooth L ⊗ₘ betaKernel c) (betaKernel c),inferInstance,hazard_posterior _
        Subtype.val_injective (atoms_locallyFinite h) (lintegral_compProd_smooth_ne_top hc hc₀ h) 0
          G hG,?_⟩
  have h₁ : ∀ᵐ d ∂(censored G ∘ₘ betaProcess c L), ∀ x : atoms L, L.real {(x : ℝ)} = 1 → ∀ i, ¬AtRisk (d i) x := by
    refine ae_all_iff.mpr fun x => ?_
    by_cases hx : L.real {(x : ℝ)} = 1
    · have hm := measurableSet_noRisk (n := n) (x : ℝ)
      have h₂ : ∀ᵐ d ∂(censored G ∘ₘ betaProcess c L), ∀ i, ¬AtRisk (d i) x := by
        refine (Measure.ae_comp_iff hm).mpr
            ((ae_measure_lifetime_Ioi_eq_zero hc hc₀ h x hx).mono fun N hN => ?_)
        exact censored_atRisk G (hG.mono fun C hC i => (hC i).1) hN
      exact h₂.mono fun d hd _ => hd
    · exact ae_of_all _ fun d h' => (hx h').elim
  refine h₁.mono fun d hd => hazardPosterior_eq_betaProcess hc hc₀ h 0 fun x hx hx' => ?_
  classical
  rw [atRisk_eq_deaths,
      Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun i _ => hd ⟨x,hx⟩ hx' i),add_zero]

end NonparametricBayes.BetaConjugacy
