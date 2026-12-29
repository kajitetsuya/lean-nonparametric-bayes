/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.SpeciesSampling.JumpLaws
public import NonparametricBayes.SpeciesSampling.PitmanYorPosterior

/-! # The posterior distribution of a normalized completely random measure
GV (2017), Theorem 14.56, p. 483. The intensity is ρ(ds|x)α(dx), where α has no atoms. Given the observations, a variable λ has a density proportional to λ^(n-1) exp(-ψ(λ)) ∏ κ(λ,j), where κ(λ,j) is the integral of s^N(j) exp(-λs) with respect to ρ(ds|X̃ j). Given λ, the random measure is the sum of a Poisson part with the intensity exp(-λs)ρ(ds|x)α(dx), and independent jumps at the different observations X̃ j with densities proportional to s^N(j) exp(-λs). The posterior is the law of the normalized sum. No continuity of ρ is needed.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology Classical
namespace NonparametricBayes.NormalizedPosterior
open scoped RandomPartition
open FinitePoisson PoissonPicks NormalizedMeasures PoissonTilt WeightedKernels JumpLaws SpeciesSampling

variable {S : Type*} [MeasurableSpace S] [Nonempty S]

/-- The observation with a given label. -/
def value {n : ℕ} (c : Fin n → ℕ) (x : Fin n → S) (k : ℕ) : S := if h : ∃ i, c i = k then x h.choose else Classical.arbitrary S

theorem measurable_value {n : ℕ} (c : Fin n → ℕ) (k : ℕ) : Measurable fun x : Fin n → S => value c x k := by
  by_cases h : ∃ i, c i = k
  · simp only [value,dite_eq_left h]
    exact measurable_pi_apply _
  · simp only [value,dite_eq_right h]
    exact measurable_const

/-- The sample with the labels c and the given different values. -/
def spread {n : ℕ} (c : Fin n → ℕ) (x : Fin (height c) → S) (i : Fin n) : S := place (height c) x (c i)

theorem measurable_spread {n : ℕ} (c : Fin n → ℕ) : Measurable (spread (S := S) c) := Measurable.of_eval fun i => measurable_place _ (c i)

omit [MeasurableSpace S] in
theorem spread_eq {n : ℕ} {c : Fin n → ℕ} (hc : IsPath c) (x : Fin (height c) → S)
    (j : Fin (height c)) : value c (spread c x) j = x j := by
  have h := hc.exists_label_eq j.2
  rw [value,dite_eq_left h,spread,h.choose_spec]
  exact place_of_lt j.2 x

variable {α : Measure S} [SFinite α] {ρ : Kernel S ℝ≥0} [IsSFiniteKernel ρ]

/-- The unnormalized density of the mixing variable. -/
def mixWeight (α : Measure S) (ρ : Kernel S ℝ≥0) {n : ℕ} (c : Fin n → ℕ) (p : (Fin n → S) × ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (p.2^(n-1))*expNeg (cumulant (α ⊗ₘ ρ) p.2)*∏ j : Fin (height c), jumpMass ρ (labelCount c j) (p.2,value c p.1 j)

variable (α ρ) in
omit [SFinite α] in
theorem measurable_mixWeight {n : ℕ} (c : Fin n → ℕ) : Measurable (mixWeight α ρ c) := by
  refine Measurable.mul (Measurable.mul (ENNReal.measurable_ofReal.comp (measurable_snd.pow_const _)) (measurable_expNeg.comp ((measurable_cumulant _).comp measurable_snd))) ?_
  exact Finset.measurable_fun_prod _ fun j _ => (measurable_jumpMass ρ _).comp (measurable_snd.prodMk ((measurable_value c j).comp measurable_fst))

variable (α ρ) in
/-- The law of the mixing variable λ given the observations. -/
def mixingLaw {n : ℕ} (c : Fin n → ℕ) : Kernel (Fin n → S) ℝ := normalized (Kernel.const _ (volume.restrict (Ioi (0 : ℝ)))) (measurable_mixWeight α ρ c) 1

instance {n : ℕ} (c : Fin n → ℕ) : IsMarkovKernel (mixingLaw α ρ c) := by unfold mixingLaw; infer_instance

variable (ρ) in
/-- The independent jumps at the different observations given λ. -/
def fixedJumps {n : ℕ} (c : Fin n → ℕ) : Kernel ((Fin n → S) × ℝ) (Fin (height c) → ℝ≥0) :=
  finiteExperiment fun j => (jumpKernel ρ (labelCount c j)).comap (fun p : (Fin n → S) × ℝ => (p.2,value c p.1 j)) (measurable_snd.prodMk ((measurable_value c j).comp measurable_fst))

instance {n : ℕ} (c : Fin n → ℕ) : IsMarkovKernel (fixedJumps ρ c) := by unfold fixedJumps; infer_instance

/-- The normalized sum of the Poisson part and the jumps at the observations. -/
def posteriorDraw {n : ℕ} (c : Fin n → ℕ) (p : (Fin n → S) × ℝ × (Fin (height c) → ℝ≥0) × Measure (S × ℝ≥0)) : ProbabilityMeasure S := normalize (points (fun j => (value c p.1 j,p.2.2.1 j))+p.2.2.2)

theorem measurable_posteriorDraw {n : ℕ} (c : Fin n → ℕ) : Measurable (posteriorDraw (S := S) c) := by
  refine measurable_normalize.comp (Measurable.add ((measurable_points _).comp (Measurable.of_eval fun j => ?_)) measurable_snd.snd.snd)
  exact ((measurable_value c j).comp measurable_fst).prodMk ((measurable_pi_apply j).comp measurable_snd.snd.fst)

/-- The posterior for observations with the labels c. -/
def labelPosterior (h : ∀ᵐ N ∂PoissonProcess.law (α ⊗ₘ ρ), total N ≠ ⊤) {n : ℕ} (c : Fin n → ℕ) : Kernel (Fin n → S) (ProbabilityMeasure S) :=
  (Kernel.id ×ₖ (mixingLaw α ρ c ⊗ₖ (fixedJumps ρ c ×ₖ (tiltedKernel (α ⊗ₘ ρ) h).comap Prod.snd measurable_snd))).map (posteriorDraw c)

instance (h : ∀ᵐ N ∂PoissonProcess.law (α ⊗ₘ ρ), total N ≠ ⊤) {n : ℕ} (c : Fin n → ℕ) : IsMarkovKernel (labelPosterior h c) := by
  unfold labelPosterior
  exact Kernel.IsMarkovKernel.map _ (measurable_posteriorDraw c)

omit [SFinite α] in
/-- The posterior as an iterated mean: over λ, over the jumps at the observations, and over the Poisson part. -/
theorem lintegral_labelPosterior (h : ∀ᵐ N ∂PoissonProcess.law (α ⊗ₘ ρ), total N ≠ ⊤) {n : ℕ} (c : Fin n → ℕ) (x : Fin n → S) {f : ProbabilityMeasure S → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ P, f P ∂labelPosterior h c x = ∫⁻ l, ∫⁻ s, ∫⁻ N, f (normalize (points (fun j => (value c x j,s j))+N)) ∂PoissonProcess.law (tilted (α ⊗ₘ ρ) (scale l)) ∂fixedJumps ρ c (x,l) ∂mixingLaw α ρ c x := by
  have h₁ : Measurable fun p : (Fin n → S) × ℝ × (Fin (height c) → ℝ≥0) × Measure (S × ℝ≥0) => f (posteriorDraw c p) := hf.comp (measurable_posteriorDraw c)
  unfold labelPosterior
  rw [Kernel.lintegral_map _ (measurable_posteriorDraw c) _ hf,Kernel.lintegral_prod _ _ _ h₁,Kernel.lintegral_id' h₁.lintegral_prod_right']
  have h₂ : Measurable fun p : ℝ × (Fin (height c) → ℝ≥0) × Measure (S × ℝ≥0) => f (posteriorDraw c (x,p)) := h₁.comp measurable_prodMk_left
  rw [Kernel.lintegral_compProd _ _ _ h₂]
  refine lintegral_congr fun l => ?_
  have h₃ : Measurable fun p : (Fin (height c) → ℝ≥0) × Measure (S × ℝ≥0) => f (posteriorDraw c (x,l,p)) := h₂.comp measurable_prodMk_left
  rw [Kernel.lintegral_prod _ _ _ h₃]
  rfl

omit [Nonempty S] in
/-- A product over the observations is a product of powers over the labels. -/
theorem prod_labels {n : ℕ} (c : Fin n → ℕ) (f : ℕ → ℝ≥0∞) : ∏ i, f (c i) = ∏ j : Fin (height c), f j^labelCount c j := by
  rw [Finset.prod_comp f c,← Finset.prod_range fun j => f j^labelCount c j]
  refine Finset.prod_subset (fun j hj => ?_) fun j _ hj => ?_
  · obtain ⟨i,-,rfl⟩ := Finset.mem_image.mp hj
    exact Finset.mem_range.mpr (lt_height c i)
  · have h : (Finset.univ.filter fun i => c i = j).card = 0 := Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun i _ hi => hj (Finset.mem_image.mpr ⟨i,Finset.mem_univ i,hi⟩))
    rw [h,pow_zero]

omit [Nonempty S] in
theorem total_add {K : ℕ} (y : Fin K → S × ℝ≥0) (N : Measure (S × ℝ≥0)) : total (points y+N) = ∑ j, ((y j).2 : ℝ≥0∞)+total N := by
  rw [total,size,lintegral_add_measure,lintegral_points y measurable_jump.coe_nnreal_ennreal]
  rfl

section Swap
variable {A B : Type*} [MeasurableSpace A] [MeasurableSpace B] {μ : Measure A} [SFinite μ] {ν : Measure B} [SFinite ν]

theorem swap_constant_eq {k : ℝ≥0∞} (hk : k ≠ ⊤) {P : B → ℝ≥0∞} {u : A → ℝ≥0∞} (hu : Measurable u)
    {W : A → B → ℝ≥0∞} (hW : Measurable fun p : A × B => W p.1 p.2)
      (h : ∀ y, k*P y = ∫⁻ l, u l*W l y ∂μ) :
    k*∫⁻ y, P y ∂ν = ∫⁻ l, u l*∫⁻ y, W l y ∂ν ∂μ := by
  have m : Measurable fun p : B × A => u p.2*W p.2 p.1 := (hu.comp measurable_snd).mul (hW.comp measurable_swap)
  rw [← lintegral_const_mul' _ _ hk,lintegral_congr h,lintegral_lintegral_swap m.aemeasurable]
  exact lintegral_congr fun l => lintegral_const_mul _ (hW.comp measurable_prodMk_left)

theorem swap_mixture_eq {s : Set A} (hs : MeasurableSet s) {u V : A → ℝ≥0∞} {W : A → B → ℝ≥0∞}
    (hu : Measurable u) (hW : Measurable fun p : A × B => W p.1 p.2)
      (h : ∀ l ∈ s, V l = ∫⁻ x, W l x ∂ν) :
    ∫⁻ l in s, u l*V l ∂μ = ∫⁻ x, (∫⁻ l in s, u l*W l x ∂μ) ∂ν := by
  have m : Measurable fun p : A × B => u p.1*W p.1 p.2 := (hu.comp measurable_fst).mul hW
  refine Eq.trans ?_ (lintegral_lintegral_swap m.aemeasurable)
  refine setLIntegral_congr_fun hs fun l hl => ?_
  rw [h l hl]
  exact (lintegral_const_mul _ (hW.comp measurable_prodMk_left)).symm

omit [MeasurableSpace B] in
theorem measurable_two {T : Type*} [MeasurableSpace T] {C : Type*} [MeasurableSpace C] {W : A → C → ℝ≥0∞} (hW : Measurable fun p : A × C => W p.1 p.2) {a : T → A} {b : T → C} (ha : Measurable a) (hb : Measurable b) : Measurable fun q => W (a q) (b q) := hW.comp (ha.prodMk hb)

/-- A kernel that is selected by a countable label is measurable. -/
theorem measurable_select {C : Type*} [Countable C] [MeasurableSpace C] [DiscreteMeasurableSpace C] (Q : C → Kernel A B) {g : A → C} (hg : Measurable g) : Measurable fun x => Q (g x) x := by
  have h₁ : Measurable fun p : C × A => Q p.1 p.2 := measurable_from_prod_countable_right fun c => (Q c).measurable
  exact h₁.comp (hg.prodMk measurable_id)

end Swap

section Main
variable {α : Measure S} [SigmaFinite α] [SigmaFinite (α ⊗ₘ ρ)] (h₀ : ∀ᵐ N ∂PoissonProcess.law (α ⊗ₘ ρ), total N ≠ 0) (h₁ : ∀ᵐ N ∂PoissonProcess.law (α ⊗ₘ ρ), total N ≠ ⊤) {n : ℕ} (hn : 0 < n) {c : Fin n → ℕ}

/-- The mean over the Poisson part given λ. -/
def innerMean (α : Measure S) [SFinite α] (ρ : Kernel S ℝ≥0) [IsSFiniteKernel ρ] {n : ℕ} (c : Fin n → ℕ) (F : (Fin n → S) × ProbabilityMeasure S → ℝ≥0∞) (l : ℝ) (y : Fin (height c) → S × ℝ≥0) : ℝ≥0∞ :=
  ∫⁻ N, F (fun i => (place (height c) y (c i)).1,normalize (points y+N)) ∂PoissonProcess.law (tilted (α ⊗ₘ ρ) (scale l))

omit [SigmaFinite α] [SigmaFinite (α ⊗ₘ ρ)] in
include h₁ in
theorem measurable_innerMean [SFinite α] (c : Fin n → ℕ) {F : (Fin n → S) × ProbabilityMeasure S → ℝ≥0∞} (hF : Measurable F) : Measurable fun p : ℝ × (Fin (height c) → S × ℝ≥0) => innerMean α ρ c F p.1 p.2 := by
  have h : Measurable fun q : (ℝ × (Fin (height c) → S × ℝ≥0)) × Measure (S × ℝ≥0) => F (fun i => (place (height c) q.1.2 (c i)).1,normalize (points q.1.2+q.2)) := by
    refine hF.comp (Measurable.prodMk (Measurable.of_eval fun i => measurable_fst.comp ((measurable_place _ (c i)).comp measurable_fst.snd)) (measurable_normalize.comp ?_))
    exact ((measurable_points _).comp measurable_fst.snd).add measurable_snd
  exact h.lintegral_kernel_prod_right' (κ := (tiltedKernel (α ⊗ₘ ρ) h₁).comap Prod.fst measurable_fst)

omit [Nonempty S] [IsSFiniteKernel ρ] [SigmaFinite α] [SigmaFinite (α ⊗ₘ ρ)] in
include h₀ h₁ hn in
/-- The gamma integral at the total mass, for fixed jumps y. -/
theorem gamma_point_eq [SFinite α] {K : ℕ} (y : Fin K → S × ℝ≥0) {B : Measure (S × ℝ≥0) → ℝ≥0∞}
    (hB : Measurable B) :
    ((n-1).factorial : ℝ≥0∞)*∫⁻ N, (total (points y+N))⁻¹^n*B N ∂PoissonProcess.law (α ⊗ₘ ρ) =
      ∫⁻ l in Ioi (0 : ℝ), ∫⁻ N, ENNReal.ofReal (l^(n-1))*expNeg (ENNReal.ofReal l*total (points y+N))*B N ∂PoissonProcess.law (α ⊗ₘ ρ) := by
  have m₀ : Measurable fun p : ℝ × Measure (S × ℝ≥0) => ENNReal.ofReal (p.1^(n-1))*expNeg (ENNReal.ofReal p.1*total (points y+p.2)) :=
    (ENNReal.measurable_ofReal.comp (measurable_fst.pow_const _)).mul (measurable_expNeg.comp ((ENNReal.measurable_ofReal.comp measurable_fst).mul ((measurable_size measurable_jump).comp (measurable_const.add measurable_snd))))
  have m₁ : Measurable fun p : ℝ × Measure (S × ℝ≥0) => ENNReal.ofReal (p.1^(n-1))*expNeg (ENNReal.ofReal p.1*total (points y+p.2))*B p.2 := m₀.mul (hB.comp measurable_snd)
  rw [lintegral_lintegral_swap m₁.aemeasurable,← lintegral_const_mul' _ _ (ENNReal.natCast_ne_top _)]
  refine lintegral_congr_ae ?_
  filter_upwards [h₀,h₁] with N hN hN'
  have t₀ : total (points y+N) ≠ 0 := by
    rw [total_add]
    exact fun h => hN (add_eq_zero.mp h).2
  have t₁ : total (points y+N) ≠ ⊤ := by
    rw [total_add]
    exact ENNReal.add_ne_top.mpr ⟨(ENNReal.sum_lt_top.mpr fun j _ => ENNReal.coe_lt_top).ne,hN'⟩
  have m₂ : Measurable fun l : ℝ => ENNReal.ofReal (l^(n-1))*expNeg (ENNReal.ofReal l*total (points y+N)) := m₀.comp (measurable_id.prodMk measurable_const)
  rw [lintegral_mul_const _ m₂,lintegral_restrict_volume_eq_factorial hn t₀ t₁,mul_assoc]

omit [Nonempty S] [IsSFiniteKernel ρ] [SigmaFinite α] [SigmaFinite (α ⊗ₘ ρ)] in
/-- The exponential tilt for fixed jumps y. -/
theorem tilt_point_eq [SFinite α] {K : ℕ} (y : Fin K → S × ℝ≥0) {B : Measure (S × ℝ≥0) → ℝ≥0∞}
    (hB : Measurable B) (a : ℝ≥0∞) (l : ℝ) :
    ∫⁻ N, a*expNeg (ENNReal.ofReal l*total (points y+N))*B N ∂PoissonProcess.law (α ⊗ₘ ρ) =
      a*(∏ j, expNeg (ENNReal.ofReal l*(y j).2))*(expNeg (cumulant (α ⊗ₘ ρ) l)*∫⁻ N, B N ∂PoissonProcess.law (tilted (α ⊗ₘ ρ) (scale l))) := by
  have h₂ := lintegral_law_eq_expNeg (ν := α ⊗ₘ ρ) (measurable_scale l) hB
  simp_rw [lintegral_scale] at h₂
  have m₇ : Measurable fun N : Measure (S × ℝ≥0) => expNeg (ENNReal.ofReal l*total N)*B N := (measurable_expNeg.comp ((measurable_size measurable_jump).const_mul _)).mul hB
  change _ = _*(expNeg (exponent (α ⊗ₘ ρ) (scale l))*_)
  rw [← h₂,← lintegral_const_mul _ m₇]
  refine lintegral_congr fun N => ?_
  rw [total_add,mul_add,expNeg_add,Finset.mul_sum,expNeg_sum]
  ring

/-- The product of the weights of the jumps and the inner mean. -/
def weightedMean (α : Measure S) [SFinite α] (ρ : Kernel S ℝ≥0) [IsSFiniteKernel ρ] {n : ℕ} (c : Fin n → ℕ) (F : (Fin n → S) × ProbabilityMeasure S → ℝ≥0∞) (l : ℝ) (y : Fin (height c) → S × ℝ≥0) : ℝ≥0∞ :=
  (∏ j : Fin (height c), jumpWeight (labelCount c j) ((l,(y j).1),(y j).2))*innerMean α ρ c F l y

omit [SigmaFinite α] [SigmaFinite (α ⊗ₘ ρ)] in
include h₁ in
theorem measurable_weightedMean [SFinite α] (c : Fin n → ℕ) {F : (Fin n → S) × ProbabilityMeasure S → ℝ≥0∞} (hF : Measurable F) : Measurable fun p : ℝ × (Fin (height c) → S × ℝ≥0) => weightedMean α ρ c F p.1 p.2 := by
  refine Measurable.mul (Finset.measurable_fun_prod _ fun j _ => (measurable_jumpWeight _).comp ?_) (measurable_innerMean h₁ c hF)
  exact (measurable_fst.prodMk (measurable_fst.comp ((measurable_pi_apply j).comp measurable_snd))).prodMk (measurable_snd.comp ((measurable_pi_apply j).comp measurable_snd))

omit [SigmaFinite α] [SigmaFinite (α ⊗ₘ ρ)] in
include h₀ h₁ hn in
/-- The integrand for the labels c, as an integral over λ. -/
theorem factorial_sub_one_eq [SFinite α] {F : (Fin n → S) × ProbabilityMeasure S → ℝ≥0∞}
    (hF : Measurable F) (y : Fin (height c) → S × ℝ≥0) :
    ((n-1).factorial : ℝ≥0∞)*((∏ i, (jump (place (height c) y (c i)) : ℝ≥0∞))*∫⁻ N, (total (points y+N))⁻¹^n*F (fun i => (place (height c) y (c i)).1,normalize (points y+N)) ∂PoissonProcess.law (α ⊗ₘ ρ)) =
      ∫⁻ l in Ioi (0 : ℝ), ENNReal.ofReal (l^(n-1))*expNeg (cumulant (α ⊗ₘ ρ) l)*weightedMean α ρ c F l y := by
  have hB : Measurable fun N : Measure (S × ℝ≥0) => F (fun i => (place (height c) y (c i)).1,normalize (points y+N)) :=
    hF.comp (measurable_const.prodMk (measurable_normalize.comp (measurable_const.add measurable_id)))
  have hA : ∏ i, (jump (place (height c) y (c i)) : ℝ≥0∞) ≠ ⊤ := (ENNReal.prod_lt_top fun i _ => ENNReal.coe_lt_top).ne
  rw [mul_left_comm,gamma_point_eq h₀ h₁ hn y hB,← lintegral_const_mul' _ _ hA]
  refine lintegral_congr fun l => ?_
  rw [tilt_point_eq y hB]
  have e₄ : ∏ i, (jump (place (height c) y (c i)) : ℝ≥0∞) = ∏ j : Fin (height c), ((y j).2 : ℝ≥0∞)^labelCount c j := by
    refine (prod_labels c fun k => (jump (place (height c) y k) : ℝ≥0∞)).trans (Finset.prod_congr rfl fun j _ => ?_)
    rw [place_of_lt j.2 y]
  have e₅ : ∏ j : Fin (height c), jumpWeight (labelCount c j) ((l,(y j).1),(y j).2) = (∏ j : Fin (height c), ((y j).2 : ℝ≥0∞)^labelCount c j)*∏ j, expNeg (ENNReal.ofReal l*(y j).2) := Finset.prod_mul_distrib
  rw [weightedMean,e₄,e₅,innerMean]
  ring

include h₀ h₁ hn in
/-- The gamma integral replaces the power of the total mass by an exponential tilt. -/
theorem part_gamma_eq {F : (Fin n → S) × ProbabilityMeasure S → ℝ≥0∞} (hF : Measurable F) :
    ((n-1).factorial : ℝ≥0∞)*part jump (α ⊗ₘ ρ) (fun p => (total p.2)⁻¹^n*F (fun i => (p.1 i).1,normalize p.2)) (height c) c =
      ∫⁻ l in Ioi (0 : ℝ), ENNReal.ofReal (l^(n-1))*expNeg (cumulant (α ⊗ₘ ρ) l)*
        ∫⁻ y, weightedMean α ρ c F l y ∂(Measure.pi fun _ : Fin (height c) => α ⊗ₘ ρ) := by
  have hu : Measurable fun l : ℝ => ENNReal.ofReal (l^(n-1))*expNeg (cumulant (α ⊗ₘ ρ) l) := (ENNReal.measurable_ofReal.comp (measurable_id.pow_const _)).mul (measurable_expNeg.comp (measurable_cumulant _))
  exact swap_constant_eq (ENNReal.natCast_ne_top _) hu (measurable_weightedMean h₁ c hF)
      (factorial_sub_one_eq h₀ h₁ hn hF)

include h₁ in
/-- The split into the different observations and their jumps, for a fixed λ. -/
theorem lintegral_pi_compProd_eq_lintegral_pi (hc : IsPath c)
    {F : (Fin n → S) × ProbabilityMeasure S → ℝ≥0∞} (hF : Measurable F) {l : ℝ} (hl : 0 < l) :
    ∫⁻ y, weightedMean α ρ c F l y ∂(Measure.pi fun _ : Fin (height c) => α ⊗ₘ ρ) =
      ∫⁻ x, (∏ j : Fin (height c), jumpMass ρ (labelCount c j) (l,x j))*∫⁻ s, innerMean α ρ c F l (fun j => (x j,s j)) ∂fixedJumps ρ c (spread c x,l) ∂(Measure.pi fun _ : Fin (height c) => α) := by
  let J (j : Fin (height c)) : Kernel S ℝ≥0 := (jumpKernel ρ (labelCount c j)).comap (fun x => (l,x)) measurable_prodMk_left
  have h₂ :=
      WeightedKernels.lintegral_pi_compProd_eq_lintegral_pi (α := α) (ρ := ρ) (K := height c)
        (w := fun j s => (s : ℝ≥0∞)^labelCount c j*expNeg (ENNReal.ofReal l*s))
          (κ := fun j x => jumpMass ρ (labelCount c j) (l,x))
    (fun j => (measurable_coe_nnreal_ennreal.pow_const _).mul (measurable_expNeg.comp (measurable_coe_nnreal_ennreal.const_mul _))) (fun j => (measurable_jumpMass ρ _).comp measurable_prodMk_left) J
    (fun j => (jumpMass_ne_top h₁ hl (labelCount_pos hc j.2)).mono fun x hx f hf => lintegral_weight (κ := ρ.comap Prod.snd measurable_snd) (measurable_jumpWeight (labelCount c j)) 0 (θ := (l,x)) hx hf)
    ((measurable_innerMean h₁ c hF).comp (measurable_prodMk_left (x := l)))
  refine h₂.trans (lintegral_congr fun x => ?_)
  have h₃ : fixedJumps ρ c (spread c x,l) = marks J x := by
    change Measure.pi (fun j : Fin (height c) => jumpKernel ρ (labelCount c j) (l,value c (spread c x) j)) = Measure.pi fun j : Fin (height c) => jumpKernel ρ (labelCount c j) (l,x j)
    simp_rw [spread_eq hc]
  rw [h₃]
  rfl

omit [SigmaFinite α] [SigmaFinite (α ⊗ₘ ρ)] in
/-- The mean of a function of the sample and the posterior draw, given λ. -/
theorem inner_eq [SFinite α] (hc : IsPath c) (F : (Fin n → S) × ProbabilityMeasure S → ℝ≥0∞) (l : ℝ) (x : Fin (height c) → S) (s : Fin (height c) → ℝ≥0) :
    innerMean α ρ c F l (fun j => (x j,s j)) = ∫⁻ N, F (spread c x,normalize (points (fun j => (value c (spread c x) j,s j))+N)) ∂PoissonProcess.law (tilted (α ⊗ₘ ρ) (scale l)) := by
  have h₂ : (fun i => (place (height c) (fun j => (x j,s j)) (c i)).1) = spread c x := by
    funext i
    rw [spread,place_of_lt (lt_height c i),place_of_lt (lt_height c i)]
  simp_rw [spread_eq hc]
  rw [innerMean,h₂]

include h₀ h₁ hn in
/-- The mean for the labels c as an integral over the different observations and λ. -/
theorem part_mixture_eq (hc : IsPath c) {F : (Fin n → S) × ProbabilityMeasure S → ℝ≥0∞}
    (hF : Measurable F) :
    ((n-1).factorial : ℝ≥0∞)*part jump (α ⊗ₘ ρ) (fun p => (total p.2)⁻¹^n*F (fun i => (p.1 i).1,normalize p.2)) (height c) c =
      ∫⁻ x, (∫⁻ l in Ioi (0 : ℝ), mixWeight α ρ c (spread c x,l)*∫⁻ s, innerMean α ρ c F l (fun j => (x j,s j)) ∂fixedJumps ρ c (spread c x,l)) ∂(Measure.pi fun _ : Fin (height c) => α) := by
  have m₁ : Measurable fun p : ℝ × (Fin (height c) → S) => ∫⁻ s, innerMean α ρ c F p.1 (fun j => (p.2 j,s j)) ∂fixedJumps ρ c (spread c p.2,p.1) := by
    have h : Measurable fun q : (ℝ × (Fin (height c) → S)) × (Fin (height c) → ℝ≥0) => innerMean α ρ c F q.1.1 (fun j => (q.1.2 j,q.2 j)) :=
      measurable_two (measurable_innerMean h₁ c hF) measurable_fst.fst (Measurable.of_eval fun j => ((measurable_pi_apply j).comp measurable_fst.snd).prodMk ((measurable_pi_apply j).comp measurable_snd))
    exact h.lintegral_kernel_prod_right' (κ := (fixedJumps ρ c).comap (fun p : ℝ × (Fin (height c) → S) => (spread c p.2,p.1)) (((measurable_spread c).comp measurable_snd).prodMk measurable_fst))
  have m₂ : Measurable fun p : ℝ × (Fin (height c) → S) => (∏ j : Fin (height c), jumpMass ρ (labelCount c j) (p.1,p.2 j))*∫⁻ s, innerMean α ρ c F p.1 (fun j => (p.2 j,s j)) ∂fixedJumps ρ c (spread c p.2,p.1) :=
    (Finset.measurable_fun_prod _ fun j _ => (measurable_jumpMass ρ _).comp (measurable_fst.prodMk ((measurable_pi_apply j).comp measurable_snd))).mul m₁
  have hu : Measurable fun l : ℝ => ENNReal.ofReal (l^(n-1))*expNeg (cumulant (α ⊗ₘ ρ) l) := (ENNReal.measurable_ofReal.comp (measurable_id.pow_const _)).mul (measurable_expNeg.comp (measurable_cumulant _))
  refine (part_gamma_eq h₀ h₁ hn hF).trans
      ((swap_mixture_eq measurableSet_Ioi hu m₂ fun l hl => lintegral_pi_compProd_eq_lintegral_pi h₁
        hc hF hl).trans ?_)
  refine lintegral_congr fun x => lintegral_congr fun l => ?_
  simp only [mixWeight]
  simp_rw [spread_eq hc]
  simp only [mul_assoc]

include h₀ h₁ hn in
theorem mass_ne_top (hc : IsPath c) : ∀ᵐ x ∂(Measure.pi fun _ : Fin (height c) => α), mass (Kernel.const _ (volume.restrict (Ioi (0 : ℝ)))) (mixWeight α ρ c) (spread c x) ≠ ⊤ := by
  have h₂ := part_mixture_eq h₀ h₁ hn hc (F := fun _ => 1) measurable_const
  have h₃ (l : ℝ) (y : Fin (height c) → S × ℝ≥0) : innerMean α ρ c (fun _ => 1) l y = 1 := by simp [innerMean]
  simp_rw [h₃] at h₂
  simp only [lintegral_const,measure_univ,mul_one] at h₂
  have h₄ : part jump (α ⊗ₘ ρ) (fun p : (Fin n → S × ℝ≥0) × Measure (S × ℝ≥0) => (total p.2)⁻¹^n) (height c) c ≤ 1 := by
    have h₅ := lintegral_ncrmLaw_eq (n := n) h₀ h₁ (F := fun _ => 1) measurable_const (by simp)
    simp only [lintegral_const,measure_univ,mul_one] at h₅
    rw [h₅]
    refine le_trans (le_of_eq ?_) (le_tsum _ c)
    exact (indicator_of_mem (s := {c | IsPath c}) hc _).symm
  have h₆ : ∫⁻ x, mass (Kernel.const _ (volume.restrict (Ioi (0 : ℝ)))) (mixWeight α ρ c) (spread c x) ∂(Measure.pi fun _ : Fin (height c) => α) ≠ ⊤ := by
    refine ne_of_eq_of_ne h₂.symm ?_
    exact ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) (ne_top_of_le_ne_top ENNReal.one_ne_top h₄)
  have h₇ : Measurable fun x : Fin (height c) → S => mass (Kernel.const _ (volume.restrict (Ioi (0 : ℝ)))) (mixWeight α ρ c) (spread c x) := (measurable_mass _ (measurable_mixWeight α ρ c)).comp (measurable_spread c)
  exact (ae_lt_top h₇ h₆).mono fun x hx => hx.ne

include h₀ hn in
/-- The mean for the labels c, written with the posterior. -/
theorem part_posterior_eq (hc : IsPath c) {F : (Fin n → S) × ProbabilityMeasure S → ℝ≥0∞}
    (hF : Measurable F) :
    ((n-1).factorial : ℝ≥0∞)*part jump (α ⊗ₘ ρ) (fun p => (total p.2)⁻¹^n*F (fun i => (p.1 i).1,normalize p.2)) (height c) c =
      ∫⁻ x, mass (Kernel.const _ (volume.restrict (Ioi (0 : ℝ)))) (mixWeight α ρ c) (spread c x)*∫⁻ P, F (spread c x,P) ∂labelPosterior h₁ c (spread c x) ∂(Measure.pi fun _ : Fin (height c) => α) := by
  rw [part_mixture_eq h₀ h₁ hn hc hF]
  refine lintegral_congr_ae ((mass_ne_top h₀ h₁ hn hc).mono fun x hx => ?_)
  beta_reduce
  have h₂ : Measurable fun P : ProbabilityMeasure S => F (spread c x,P) := hF.comp measurable_prodMk_left
  rw [lintegral_labelPosterior h₁ c _ h₂]
  simp_rw [inner_eq hc F]
  have m₁ : Measurable fun l : ℝ => ∫⁻ s, ∫⁻ N, F (spread c x,normalize (points (fun j => (value c (spread c x) j,s j))+N)) ∂PoissonProcess.law (tilted (α ⊗ₘ ρ) (scale l)) ∂fixedJumps ρ c (spread c x,l) := by
    have m₂ : Measurable fun q : (ℝ × (Fin (height c) → ℝ≥0)) × Measure (S × ℝ≥0) => F (spread c x,normalize (points (fun j => (value c (spread c x) j,q.1.2 j))+q.2)) := by
      refine h₂.comp (measurable_normalize.comp (Measurable.add ((measurable_points _).comp (Measurable.of_eval fun j => ?_)) measurable_snd))
      exact measurable_const.prodMk ((measurable_pi_apply j).comp measurable_fst.snd)
    have m₃ : Measurable fun p : ℝ × (Fin (height c) → ℝ≥0) => ∫⁻ N, F (spread c x,normalize (points (fun j => (value c (spread c x) j,p.2 j))+N)) ∂PoissonProcess.law (tilted (α ⊗ₘ ρ) (scale p.1)) :=
      m₂.lintegral_kernel_prod_right' (κ := (tiltedKernel (α ⊗ₘ ρ) h₁).comap Prod.fst measurable_fst)
    exact m₃.lintegral_kernel_prod_right' (κ := (fixedJumps ρ c).comap (fun l : ℝ => (spread c x,l)) measurable_prodMk_left)
  exact lintegral_weight (κ := Kernel.const _ (volume.restrict (Ioi (0 : ℝ)))) (measurable_mixWeight α ρ c) 1 hx m₁

end Main

section Final
variable {S : Type*} [MeasurableSpace S] [Nonempty S] {α : Measure S} [SigmaFinite α] {ρ : Kernel S ℝ≥0} [IsSFiniteKernel ρ]

omit [Nonempty S] in
/-- Independent locations from a law without atoms are different. -/
theorem ae_injective [MeasurableEq S] [NullSingletonClass α] (K : ℕ) : ∀ᵐ x ∂(Measure.pi fun _ : Fin K => α), Function.Injective x := by
  induction K with
  | zero => exact ae_of_all _ fun x i => i.elim0
  | succ K ih =>
    have h₁ := (measurePreserving_piFinSuccAbove (fun _ : Fin (K+1) => α) 0).symm
    have h₂ : MeasurableSet {x : Fin (K+1) → S | Function.Injective x} := by
      have h₃ : {x : Fin (K+1) → S | Function.Injective x} = ⋂ i, ⋂ j, {x | x i = x j → i = j} := by ext x; simp [Function.Injective]
      rw [h₃]
      refine MeasurableSet.iInter fun i => MeasurableSet.iInter fun j => ?_
      by_cases hij : i = j
      · simp [hij]
      · simp only [hij,imp_false]
        exact (measurableSet_eq_fun (measurable_pi_apply i) (measurable_pi_apply j)).compl
    rw [← h₁.map_eq,ae_map_iff h₁.measurable.aemeasurable h₂]
    refine (Measure.ae_prod_iff_ae_ae (h₁.measurable h₂)).mpr ?_
    have h₄ : ∀ᵐ x ∂α, ∀ᵐ y ∂(Measure.pi fun _ : Fin K => α), ∀ j, y j ≠ x := by
      have h₅ : MeasurableSet {p : S × (Fin K → S) | ∀ j, p.2 j ≠ p.1} := by
        have h₆ : {p : S × (Fin K → S) | ∀ j, p.2 j ≠ p.1} = ⋂ j, {p | p.2 j = p.1}ᶜ := by ext p; simp
        rw [h₆]
        refine MeasurableSet.iInter fun j => ?_
        have h₇ : Measurable fun p : S × (Fin K → S) => p.2 j := (measurable_pi_apply j).comp measurable_snd
        exact (measurableSet_eq_fun h₇ measurable_fst).compl
      refine (Measure.ae_ae_comm h₅).mpr (ae_of_all _ fun y => ae_all_iff.mpr fun j => ?_)
      have h₇ : α {y j} = 0 := measure_singleton _
      refine measure_mono_null (fun x hx => ?_) h₇
      by_contra h₈
      exact hx fun h₉ => h₈ h₉.symm
    filter_upwards [h₄] with x hx
    filter_upwards [hx,ih] with y hy hy'
    change Function.Injective ((0 : Fin (K+1)).insertNth (α := fun _ => S) x y)
    rw [Fin.insertNth_zero']
    exact Fin.cons_injective_iff.mpr ⟨fun ⟨j,hj⟩ => hy j hj,hy'⟩

omit [MeasurableSpace S] in
theorem labels_eq {n : ℕ} {c : Fin n → ℕ} (hc : IsPath c) {x : Fin (height c) → S}
    (hx : Function.Injective x) : labels (spread c x) = c := by
  have h : Setoid.ker (spread c x) = Setoid.ker c := Setoid.ext fun i j => by
    change spread c x i = spread c x j ↔ c i = c j
    rw [spread,spread,place_of_lt (lt_height c i),place_of_lt (lt_height c j),hx.eq_iff,Fin.mk.injEq]
  rw [labels,h,blockLabels_eq hc]

/-- The posterior of a normalized completely random measure. The labels are the labels of the observations. -/
def ncrmPosterior [MeasurableEq S] (h : ∀ᵐ N ∂PoissonProcess.law (α ⊗ₘ ρ), total N ≠ ⊤) (n : ℕ) : Kernel (Fin n → S) (ProbabilityMeasure S) where
  toFun x := labelPosterior h (labels x) x
  measurable' := measurable_select (fun c => labelPosterior h c) measurable_labels

instance [MeasurableEq S] (h : ∀ᵐ N ∂PoissonProcess.law (α ⊗ₘ ρ), total N ≠ ⊤) (n : ℕ) : IsMarkovKernel (ncrmPosterior h n) := ⟨fun x => inferInstanceAs (IsProbabilityMeasure (labelPosterior h (labels x) x))⟩

/-- Theorem 14.56. The posterior distribution of a normalized completely random measure, for a sample of any positive size. The sample space is a standard Borel space, α is σ-finite and has no atoms, ρ is an s-finite kernel, the joint intensity is σ-finite, and the total mass is positive and finite almost surely. -/
theorem ncrm_posterior [StandardBorelSpace S] [NullSingletonClass α] [SigmaFinite (α ⊗ₘ ρ)] (h₀ : ∀ᵐ N ∂PoissonProcess.law (α ⊗ₘ ρ), total N ≠ 0) (h₁ : ∀ᵐ N ∂PoissonProcess.law (α ⊗ₘ ρ), total N ≠ ⊤) {n : ℕ} (hn : 0 < n) :
    IsPosterior (ncrmLaw (α ⊗ₘ ρ)) (finiteExperiment fun _ : Fin n => sampleOnce S) (ncrmPosterior h₁ n) := by
  let K : Kernel (ProbabilityMeasure S) (Fin n → S) := finiteExperiment fun _ : Fin n => sampleOnce S
  have hj {F : (Fin n → S) × ProbabilityMeasure S → ℝ≥0∞} (hF : Measurable F) :
      ∫⁻ P, ∫⁻ x, F (x,P) ∂K P ∂ncrmLaw (α ⊗ₘ ρ) = ∑' c : Fin n → ℕ, {c | IsPath c}.indicator (fun c => part jump (α ⊗ₘ ρ) (fun p => (total p.2)⁻¹^n*F (fun i => (p.1 i).1,normalize p.2)) (height c) c) c := by
    have hF' : Measurable fun p : ProbabilityMeasure S × (Fin n → S) => F (p.2,p.1) := hF.comp measurable_swap
    exact lintegral_ncrmLaw_eq h₀ h₁ hF (hF'.lintegral_kernel_prod_right' (κ := K))
  refine Measure.ext_of_lintegral _ fun F hF => ?_
  have hF' : Measurable fun p : ProbabilityMeasure S × (Fin n → S) => F (p.2,p.1) := hF.comp measurable_swap
  have hH : Measurable fun x : Fin n → S => ∫⁻ P, F (x,P) ∂ncrmPosterior h₁ n x := hF.lintegral_kernel_prod_right'
  rw [Measure.lintegral_compProd hF,Measure.lintegral_bind K.aemeasurable hH.aemeasurable,lintegral_map hF measurable_swap]
  have hr : ∫⁻ p, F p.swap ∂(ncrmLaw (α ⊗ₘ ρ) ⊗ₘ K) = ∫⁻ P, ∫⁻ x, F (x,P) ∂K P ∂ncrmLaw (α ⊗ₘ ρ) := Measure.lintegral_compProd hF'
  refine (hj (hH.comp measurable_fst)).trans (Eq.trans (tsum_congr fun c => ?_) ((hj hF).symm.trans hr.symm))
  by_cases hc : IsPath c
  swap
  · rw [indicator_of_notMem (s := {c | IsPath c}) hc,indicator_of_notMem (s := {c | IsPath c}) hc]
  rw [indicator_of_mem (s := {c | IsPath c}) hc,indicator_of_mem (s := {c | IsPath c}) hc]
  have hf₀ : ((n-1).factorial : ℝ≥0∞) ≠ 0 := by exact_mod_cast (n-1).factorial_ne_zero
  refine (ENNReal.mul_right_inj hf₀ (ENNReal.natCast_ne_top _)).mp ?_
  rw [part_posterior_eq h₀ h₁ hn hc hF]
  refine (part_posterior_eq h₀ h₁ hn hc (hH.comp measurable_fst)).trans ?_
  refine lintegral_congr_ae ((ae_injective (α := α) (height c)).mono fun x hx => ?_)
  have h₂ : ncrmPosterior h₁ n (spread c x) = labelPosterior h₁ c (spread c x) := by
    change labelPosterior h₁ (labels (spread c x)) (spread c x) = _
    rw [labels_eq hc hx]
  simp only [Function.comp_apply,lintegral_const,measure_univ,mul_one]
  rw [h₂]

end Final

end NonparametricBayes.NormalizedPosterior
