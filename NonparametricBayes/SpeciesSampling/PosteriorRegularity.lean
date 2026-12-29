/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.SpeciesSampling.NormalizedPosterior

/-! # The posterior of a normalized completely random measure is well defined
GV (2017), Theorem 14.56, p. 483. For almost every sample, the mixing density has a positive and finite integral. For almost every value of the mixing variable, the densities of the jumps at the observations also have positive and finite integrals. The total mass of the posterior draw is also positive and finite almost surely. Thus the normalized kernels in the posterior are the stated densities, and almost surely no default value is used. The intensity is σ-finite if the total mass is finite and there are no jumps of size zero.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology Classical
namespace NonparametricBayes.PosteriorRegularity
open FinitePoisson PoissonPicks NormalizedMeasures PoissonTilt WeightedKernels JumpLaws SpeciesSampling NormalizedPosterior

variable {S : Type*} [MeasurableSpace S]

/-- The intensity is σ-finite if the total mass is finite almost surely and jumps of size zero have no intensity. -/
theorem sigma_finite {ν : Measure (S × ℝ≥0)} [SFinite ν] (h₀ : ν {z | z.2 = 0} = 0) (h₁ : ∀ᵐ N ∂PoissonProcess.law ν, total N ≠ ⊤) : SigmaFinite ν := by
  let g (z : S × ℝ≥0) : ℝ≥0∞ := 1-expNeg (scale 1 z)
  have hg : Measurable g := measurable_const.sub (measurable_expNeg.comp (measurable_scale 1))
  have hi : ∫⁻ z, g z ∂ν ≠ ⊤ := cumulant_ne_top h₁ 1
  let B (n : ℕ) : Set (S × ℝ≥0) := {z | ((n : ℝ≥0∞)+1)⁻¹ ≤ g z}
  have hB (n : ℕ) : ν (B n) < ⊤ := by
    refine lt_of_le_of_lt (meas_ge_le_lintegral_div hg.aemeasurable (ENNReal.inv_ne_zero.mpr (by finiteness)) (ENNReal.inv_ne_top.mpr (by simp))) ?_
    exact ENNReal.div_lt_top hi (ENNReal.inv_ne_zero.mpr (by finiteness))
  refine Measure.sigmaFinite_of_countable (S := insert {z | z.2 = 0} (range B)) ((countable_range B).insert _) ?_ ?_
  · rintro s (rfl | ⟨n,rfl⟩)
    · rw [h₀]
      exact ENNReal.zero_lt_top
    · exact hB n
  · refine eq_univ_of_forall fun z => ?_
    by_cases hz : z.2 = 0
    · exact mem_sUnion.mpr ⟨_,mem_insert _ _,hz⟩
    have h₂ : g z ≠ 0 := by
      have hz' : 0 < (z.2 : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hz)
      have h₃ : scale 1 z = ENNReal.ofReal z.2 := by rw [scale,ENNReal.ofReal_one,one_mul,ENNReal.ofReal_coe_nnreal]
      change 1-expNeg (scale 1 z) ≠ 0
      rw [h₃,expNeg_ofReal hz'.le]
      refine (tsub_pos_iff_lt.mpr ?_).ne'
      rw [← ENNReal.ofReal_one]
      exact (ENNReal.ofReal_lt_ofReal_iff one_pos).mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hz'))
    obtain ⟨n,hn⟩ := ENNReal.exists_inv_nat_lt h₂
    refine mem_sUnion.mpr ⟨B n,mem_insert_of_mem _ ⟨n,rfl⟩,?_⟩
    exact (ENNReal.inv_le_inv.mpr le_self_add).trans hn.le

variable [Nonempty S] {α : Measure S} [SigmaFinite α] {ρ : Kernel S ℝ≥0} [IsSFiniteKernel ρ]

/-- The integral of the unnormalized density of λ at the labels of the sample. -/
def mixMass (α : Measure S) (ρ : Kernel S ℝ≥0) {n : ℕ} (c : Fin n → ℕ) (x : Fin n → S) : ℝ≥0∞ := mass (Kernel.const _ (volume.restrict (Ioi (0 : ℝ)))) (mixWeight α ρ c) x

theorem measurable_select {A C : Type*} [MeasurableSpace A] [Countable C] [MeasurableSpace C] [DiscreteMeasurableSpace C] {f : C → A → ℝ≥0∞} (hf : ∀ c, Measurable (f c)) {g : A → C} (hg : Measurable g) : Measurable fun x => f (g x) x := by
  have h₁ : Measurable fun p : C × A => f p.1 p.2 := measurable_from_prod_countable_right hf
  exact h₁.comp (hg.prodMk measurable_id)

omit [SigmaFinite α] in
theorem measurable_mixMass [SFinite α] [MeasurableEq S] {n : ℕ} : Measurable fun x : Fin n → S => mixMass α ρ (labels x) x :=
  measurable_select (f := fun c x => mixMass α ρ c x) (fun c => measurable_mass (Kernel.const _ (volume.restrict (Ioi (0 : ℝ)))) (measurable_mixWeight α ρ c)) measurable_labels

/-- The unnormalized density has a degenerate integral with probability zero under the terms of the joint law. -/
theorem part_eq_zero [NullSingletonClass α] [MeasurableEq S] [SigmaFinite (α ⊗ₘ ρ)]
    (h₀ : ∀ᵐ N ∂PoissonProcess.law (α ⊗ₘ ρ), total N ≠ 0)
      (h₁ : ∀ᵐ N ∂PoissonProcess.law (α ⊗ₘ ρ), total N ≠ ⊤) {n : ℕ} (hn : 0 < n) {c : Fin n → ℕ}
        (hc : IsPath c) {B : Set (Fin n → S)} (hB : MeasurableSet B)
    (hB' : ∀ x ∈ B, mixMass α ρ (labels x) x = 0 ∨ mixMass α ρ (labels x) x = ⊤) :
    part jump (α ⊗ₘ ρ) (fun p => (total p.2)⁻¹^n*B.indicator (1 : (Fin n → S) → ℝ≥0∞) (fun i => (p.1 i).1)) (height c) c = 0 := by
  have hF : Measurable fun p : (Fin n → S) × ProbabilityMeasure S => B.indicator (1 : (Fin n → S) → ℝ≥0∞) p.1 := (measurable_one.indicator hB).comp measurable_fst
  have hf₀ : ((n-1).factorial : ℝ≥0∞) ≠ 0 := by exact_mod_cast (n-1).factorial_ne_zero
  refine (mul_eq_zero.mp ((part_posterior_eq h₀ h₁ hn hc hF).trans ?_)).resolve_left hf₀
  refine (lintegral_congr_ae ?_).trans lintegral_zero
  filter_upwards [ae_injective (α := α) (height c),mass_ne_top h₀ h₁ hn hc] with x hx hx'
  rw [lintegral_const,measure_univ,mul_one]
  by_cases hxB : spread c x ∈ B
  · have h := hB' _ hxB
    rw [labels_eq hc hx] at h
    rcases h with h | h
    · exact mul_eq_zero_of_left h _
    · exact (hx' h).elim
  · rw [indicator_of_notMem (s := B) hxB,mul_zero]

omit [SigmaFinite α] [IsSFiniteKernel ρ] in
/-- A set of samples has probability zero if all terms of the joint law vanish. -/
theorem measure_bind_ncrmLaw_eq_zero [StandardBorelSpace S] [SigmaFinite (α ⊗ₘ ρ)]
    (h₀ : ∀ᵐ N ∂PoissonProcess.law (α ⊗ₘ ρ), total N ≠ 0)
      (h₁ : ∀ᵐ N ∂PoissonProcess.law (α ⊗ₘ ρ), total N ≠ ⊤) {n : ℕ} {B : Set (Fin n → S)}
        (hB : MeasurableSet B)
    (h : ∀ c : Fin n → ℕ, IsPath c → part jump (α ⊗ₘ ρ) (fun p => (total p.2)⁻¹^n*B.indicator (1 : (Fin n → S) → ℝ≥0∞) (fun i => (p.1 i).1)) (height c) c = 0) :
    ((finiteExperiment fun _ : Fin n => sampleOnce S) ∘ₘ ncrmLaw (α ⊗ₘ ρ)) B = 0 := by
  have hi : Measurable (B.indicator (1 : (Fin n → S) → ℝ≥0∞)) := measurable_one.indicator hB
  have hF : Measurable fun p : (Fin n → S) × ProbabilityMeasure S => B.indicator (1 : (Fin n → S) → ℝ≥0∞) p.1 := hi.comp measurable_fst
  have hF' : Measurable fun p : ProbabilityMeasure S × (Fin n → S) => B.indicator (1 : (Fin n → S) → ℝ≥0∞) p.2 := hi.comp measurable_snd
  have h₂ :=
      lintegral_ncrmLaw_eq h₀ h₁ hF
        (hF'.lintegral_kernel_prod_right' (κ := finiteExperiment fun _ : Fin n => sampleOnce S))
  rw [← lintegral_indicator_one hB,Measure.lintegral_bind (Kernel.aemeasurable _) hi.aemeasurable]
  refine h₂.trans (tsum_eq_zero_iff.mpr fun c => ?_)
  by_cases hc : IsPath c
  · rw [indicator_of_mem (s := {c | IsPath c}) hc]
    exact h c hc
  · exact indicator_of_notMem (s := {c | IsPath c}) hc _

/-- For almost every sample, the unnormalized density of λ has a positive and finite integral. -/
theorem ae_mixMass_ne_zero_and_mixMass_ne_top [StandardBorelSpace S] [NullSingletonClass α]
    [SigmaFinite (α ⊗ₘ ρ)] (h₀ : ∀ᵐ N ∂PoissonProcess.law (α ⊗ₘ ρ), total N ≠ 0)
      (h₁ : ∀ᵐ N ∂PoissonProcess.law (α ⊗ₘ ρ), total N ≠ ⊤) {n : ℕ} (hn : 0 < n) :
    ∀ᵐ x ∂((finiteExperiment fun _ : Fin n => sampleOnce S) ∘ₘ ncrmLaw (α ⊗ₘ ρ)), mixMass α ρ (labels x) x ≠ 0 ∧ mixMass α ρ (labels x) x ≠ ⊤ := by
  have hm : Measurable fun x : Fin n → S => mixMass α ρ (labels x) x := measurable_mixMass
  have hB : MeasurableSet ({x : Fin n → S | mixMass α ρ (labels x) x = 0} ∪ {x | mixMass α ρ (labels x) x = ⊤}) := (hm (measurableSet_singleton 0)).union (hm (measurableSet_singleton ⊤))
  have h₂ :=
      measure_bind_ncrmLaw_eq_zero h₀ h₁ hB fun c hc => part_eq_zero h₀ h₁ hn hc hB fun x hx => hx
  exact (measure_eq_zero_iff_ae_notMem.mp h₂).mono fun x hx => ⟨fun h => hx (Or.inl h),fun h => hx (Or.inr h)⟩

omit [SigmaFinite α] in
/-- At a sample with a positive and finite mixing integral, the law of λ has the stated density. -/
theorem mixingLaw_eq [SFinite α] {n : ℕ} {c : Fin n → ℕ} {x : Fin n → S} (h₀ : mixMass α ρ c x ≠ 0)
    (h₁ : mixMass α ρ c x ≠ ⊤) :
    mixingLaw α ρ c x = (mixMass α ρ c x)⁻¹ • (volume.restrict (Ioi (0 : ℝ))).withDensity fun l => mixWeight α ρ c (x,l) :=
  normalized_of_eq (κ := Kernel.const _ (volume.restrict (Ioi (0 : ℝ))))
      (measurable_mixWeight α ρ c) 1 h₀ h₁

/-- For almost every λ, the densities of the jumps at the observations have positive and finite integrals. -/
theorem jumpMass_regular {n : ℕ} {c : Fin n → ℕ} {x : Fin n → S} (h₀ : mixMass α ρ c x ≠ 0) (h₁ : mixMass α ρ c x ≠ ⊤) :
    ∀ᵐ l ∂mixingLaw α ρ c x, 0 < l ∧ ∀ j : Fin (height c), jumpMass ρ (labelCount c j) (l,value c x j) ≠ 0 ∧ jumpMass ρ (labelCount c j) (l,value c x j) ≠ ⊤ := by
  have hw : Measurable fun l : ℝ => mixWeight α ρ c (x,l) := (measurable_mixWeight α ρ c).comp measurable_prodMk_left
  rw [mixingLaw_eq h₀ h₁]
  refine Measure.ae_smul_measure ?_ _
  rw [ae_withDensity_iff hw]
  filter_upwards [ae_restrict_mem measurableSet_Ioi,ae_lt_top hw h₁] with l hl hl' hl₀
  refine ⟨hl,fun j => ?_⟩
  have h₂ : ∏ j : Fin (height c), jumpMass ρ (labelCount c j) (l,value c x j) ≠ 0 := fun h => hl₀ (mul_eq_zero_of_right _ h)
  have h₃ : ∏ j : Fin (height c), jumpMass ρ (labelCount c j) (l,value c x j) ≠ ⊤ := by
    intro h
    refine hl'.ne ?_
    change _*∏ j : Fin (height c), jumpMass ρ (labelCount c j) (l,value c x j) = ⊤
    rw [h]
    exact ENNReal.mul_top fun h₄ => hl₀ (mul_eq_zero_of_left h₄ _)
  have h₄ := Finset.prod_ne_zero_iff.mp h₂
  refine ⟨h₄ j (Finset.mem_univ j),fun h => h₃ ?_⟩
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j),h]
  exact ENNReal.top_mul (Finset.prod_ne_zero_iff.mpr fun i hi => h₄ i (Finset.mem_of_mem_erase hi))

omit [Nonempty S] in
/-- The jump at an observation has the stated density. -/
theorem jumpKernel_eq {m : ℕ} {l : ℝ} {x : S} (h₀ : jumpMass ρ m (l,x) ≠ 0)
    (h₁ : jumpMass ρ m (l,x) ≠ ⊤) :
    jumpKernel ρ m (l,x) = (jumpMass ρ m (l,x))⁻¹ • (ρ x).withDensity fun s => (s : ℝ≥0∞)^m*expNeg (ENNReal.ofReal l*s) :=
  normalized_of_eq (κ := ρ.comap Prod.snd measurable_snd) (measurable_jumpWeight m) 0 h₀ h₁

omit [Nonempty S] in
/-- The total mass of the tilted Poisson part is finite. -/
theorem ae_total_ne_top {ν : Measure (S × ℝ≥0)} [SFinite ν]
    (h : ∀ᵐ N ∂PoissonProcess.law ν, total N ≠ ⊤) (l : ℝ) :
    ∀ᵐ N ∂PoissonProcess.law (tilted ν (scale l)), total N ≠ ⊤ := by
  have hB : MeasurableSet {N : Measure (S × ℝ≥0) | total N = ⊤} := measurable_size measurable_jump (measurableSet_singleton ⊤)
  have ht :=
      lintegral_law_eq_expNeg (ν := ν) (measurable_scale l) (H := {N | total N = ⊤}.indicator 1)
        (measurable_one.indicator hB)
  have h0 : ∫⁻ N, expNeg (∫⁻ x, scale l x ∂N) * {N | total N = ⊤}.indicator 1 N ∂PoissonProcess.law ν = 0 := by
    refine (lintegral_congr_ae (h.mono fun N hN => ?_)).trans lintegral_zero
    simp [hN]
  rw [h0, lintegral_indicator_one hB] at ht
  have := (mul_eq_zero.mp ht.symm).resolve_left (expNeg_ne_zero (cumulant_ne_top h l))
  rw [ae_iff]
  simpa using this

omit [Nonempty S] in
/-- A jump at an observation is positive almost surely. -/
theorem ae_jump_pos_ne_zero {m : ℕ} (hm : 0 < m) {l : ℝ} {x : S}
    (h₀ : jumpMass ρ m (l,x) ≠ 0) (h₁ : jumpMass ρ m (l,x) ≠ ⊤) : ∀ᵐ s ∂jumpKernel ρ m (l,x), s ≠ 0 := by
  rw [jumpKernel_eq h₀ h₁]
  refine Measure.ae_smul_measure ?_ _
  have hw : Measurable fun s : ℝ≥0 => (s : ℝ≥0∞)^m*expNeg (ENNReal.ofReal l*s) :=
    (measurable_coe_nnreal_ennreal.pow_const _).mul (measurable_expNeg.comp (measurable_coe_nnreal_ennreal.const_mul _))
  rw [ae_withDensity_iff hw]
  refine ae_of_all _ fun s hs h => hs ?_
  simp [h, hm.ne']

/-- The jumps at the observations are positive almost surely, if their normalizing constants are positive and finite. -/
theorem ae_fixedJumps_pos_ne_zero {n : ℕ} {c : Fin n → ℕ} (hc : IsPath c) {x : Fin n → S} {l : ℝ}
    (h : ∀ j : Fin (height c), jumpMass ρ (labelCount c j) (l,value c x j) ≠ 0 ∧ jumpMass ρ (labelCount c j) (l,value c x j) ≠ ⊤) (j : Fin (height c)) :
    ∀ᵐ s ∂fixedJumps ρ c (x,l), s j ≠ 0 := by
  have := (measurePreserving_eval
      (fun j : Fin (height c) => jumpKernel ρ (labelCount c j) (l,value c x j))
        j).quasiMeasurePreserving.ae (ae_jump_pos_ne_zero (labelCount_pos hc j.2) (h j).1 (h j).2)
  exact this

/-- For a sample with a positive and finite mixing integral, the total mass of the posterior draw is positive and finite almost surely. Thus the default value of the normalization is almost surely not used. -/
theorem ae_draw_total_ne_zero (h₁ : ∀ᵐ N ∂PoissonProcess.law (α ⊗ₘ ρ), total N ≠ ⊤)
    {n : ℕ} (hn : 0 < n) {c : Fin n → ℕ} (hc : IsPath c) {x : Fin n → S} (hx₀ : mixMass α ρ c x ≠ 0) (hx₁ : mixMass α ρ c x ≠ ⊤) :
    ∀ᵐ l ∂mixingLaw α ρ c x, ∀ᵐ s ∂fixedJumps ρ c (x,l), ∀ᵐ N ∂PoissonProcess.law (tilted (α ⊗ₘ ρ) (scale l)),
      total (points (fun j => (value c x j, s j)) + N) ≠ 0 ∧ total (points (fun j => (value c x j, s j)) + N) ≠ ⊤ := by
  filter_upwards [jumpMass_regular hx₀ hx₁] with l hl
  let j : Fin (height c) := ⟨c ⟨0,hn⟩, lt_height c _⟩
  filter_upwards [ae_fixedJumps_pos_ne_zero hc hl.2 j] with s hs
  filter_upwards [ae_total_ne_top h₁ l] with N hN
  rw [total_add]
  refine ⟨fun h => ?_, ENNReal.add_ne_top.mpr ⟨(ENNReal.sum_lt_top.mpr fun j _ => ENNReal.coe_lt_top).ne, hN⟩⟩
  have h2 := (Finset.sum_eq_zero_iff.mp (add_eq_zero.mp h).1) j (Finset.mem_univ j)
  exact hs (by simpa using h2)

/-- Theorem 14.56 without a hypothesis on σ-finiteness of the joint intensity. The sample space is a standard Borel space, α is σ-finite and has no atoms, ρ is an s-finite kernel, jumps of size zero have no intensity, and the total mass is positive and finite almost surely. -/
theorem ncrm_posterior_of_pos [StandardBorelSpace S] [NullSingletonClass α] (hρ : ∀ᵐ x ∂α, ρ x {0} = 0) (h₀ : ∀ᵐ N ∂PoissonProcess.law (α ⊗ₘ ρ), total N ≠ 0) (h₁ : ∀ᵐ N ∂PoissonProcess.law (α ⊗ₘ ρ), total N ≠ ⊤) {n : ℕ} (hn : 0 < n) :
    IsPosterior (ncrmLaw (α ⊗ₘ ρ)) (finiteExperiment fun _ : Fin n => sampleOnce S) (ncrmPosterior h₁ n) := by
  have h₂ : (α ⊗ₘ ρ) {z | z.2 = 0} = 0 := by
    have h₃ : MeasurableSet {z : S × ℝ≥0 | z.2 = 0} := measurable_snd (measurableSet_singleton 0)
    rw [Measure.compProd_apply h₃]
    exact (lintegral_congr_ae hρ).trans lintegral_zero
  have := sigma_finite h₂ h₁
  exact ncrm_posterior h₀ h₁ hn

end NonparametricBayes.PosteriorRegularity
