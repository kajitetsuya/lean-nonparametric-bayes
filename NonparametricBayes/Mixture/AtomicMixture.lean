/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Dirichlet.AtomicSeries
public import NonparametricBayes.Mixture.DensityRatio
public import Mathlib.MeasureTheory.Group.Convolution
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

/-! # Location mixtures with countably many atoms
Used for Ascolani (2026), arXiv:2606.29109v1, Theorem 1, PDF p. 6. A location mixture is the convolution of the mixing measure and the noise. If the first atoms and weights of a countable mixing measure are close to those of a finite one, then the mean of the likelihood ratio is close to one. The kernel needs an envelope only: bounds from both sides and a Lipschitz bound over a set of locations.
-/
@[expose] public section
noncomputable section
open MeasureTheory Set
open scoped ENNReal
namespace NonparametricBayes.AtomicMixture

section Series
variable {E : Type*} [MeasurableSpace E] {I : Type*} [Countable I]

/-- A probability measure with the masses `w i` at the points `θ i`. -/
structure Series (P : Measure E) (w : I → ℝ) (θ : I → E) : Prop where
  nonneg : ∀ i, 0 ≤ w i
  total : HasSum w 1
  eq : P = atomicSeries θ fun i => ENNReal.ofReal (w i)

variable {P : Measure E} {w : I → ℝ} {θ : I → E}

omit [Countable I] in
theorem Series.isProbabilityMeasure_probability (h : Series P w θ) : IsProbabilityMeasure P :=
    ⟨by rw [h.eq,atomicSeries_univ,← ENNReal.ofReal_tsum_of_nonneg h.nonneg h.total.summable,
      h.total.tsum_eq,ENNReal.ofReal_one]⟩

theorem Series.ae [MeasurableSingletonClass E] (h : Series P w θ) {p : E → Prop} (hp : ∀ i, p (θ i)) : ∀ᵐ x ∂P, p x := by
  rw [h.eq,atomicSeries,Measure.ae_sum_iff]
  exact fun i => Measure.ae_smul_measure (by rw [ae_dirac_eq]; exact hp i) _

/-- The integral of a function that is bounded on the atoms. -/
theorem Series.hasSum [MeasurableSingletonClass E] (h : Series P w θ) {g : E → ℝ} (hg : Measurable g) {B : ℝ} (hB : ∀ i, abs (g (θ i)) ≤ B) : HasSum (fun i => w i*g (θ i)) (∫ x, g x ∂P) := by
  have := h.isProbabilityMeasure_probability
  have h₁ : Integrable g P := Integrable.of_bound hg.aestronglyMeasurable B (h.ae hB)
  have h₂ : Integrable g (Measure.sum fun i => ENNReal.ofReal (w i) • Measure.dirac (θ i)) := by
    rw [h.eq,atomicSeries] at h₁
    exact h₁
  have h₃ := hasSum_integral_measure h₂
  rw [show Measure.sum (fun i => ENNReal.ofReal (w i) • Measure.dirac (θ i)) = P from h.eq.symm] at h₃
  convert h₃ using 2 with i
  rw [integral_smul_measure,integral_dirac,ENNReal.toReal_ofReal (h.nonneg i),smul_eq_mul]

/-- The difference of the integrals of one function under a countable and a finite mixing measure. -/
theorem integral_close_le [MeasurableSingletonClass E] {K : ℕ} {w : ℕ → ℝ} {θ : ℕ → E}
    (h : Series P w θ) {Q : Measure E} {z : Fin K → ℝ} {a : Fin K → E} (h' : Series Q z a)
    {g : E → ℝ} (hg : Measurable g) {u L s : ℝ} (h₀ : ∀ i, 0 ≤ g (θ i)) (hu : ∀ i, g (θ i) ≤ u) (hd : ∀ k : Fin K, abs (g (θ k)-g (a k)) ≤ L*s)
    (hw : ∀ k : Fin K, abs (w k-z k) ≤ s) (ht : 1-∑ k : Fin K, w k ≤ s) (hs : 0 ≤ s) : abs (∫ x, g x ∂P-∫ x, g x ∂Q) ≤ s*((K+1)*u+L) := by
  have hu₀ : 0 ≤ u := (h₀ 0).trans (hu 0)
  have h₁ := h.hasSum hg fun i => by rw [abs_of_nonneg (h₀ i)]; exact hu i
  have h₂ : ∫ x, g x ∂Q = ∑ k, z k*g (a k) := by
    have h₃ := h'.hasSum hg (B := ∑ k, abs (g (a k))) fun k => Finset.single_le_sum (f := fun k => abs (g (a k))) (fun _ _ => abs_nonneg _) (Finset.mem_univ k)
    exact h₃.unique (hasSum_fintype _)
  have h₃ := (hasSum_nat_add_iff' (f := fun i => w i*g (θ i)) K).mpr h₁
  have h₄ := (hasSum_nat_add_iff' (f := w) K).mpr h.total
  rw [Finset.sum_range] at h₃ h₄
  set r := ∫ x, g x ∂P-∑ k : Fin K, w k*g (θ k)
  have h₅ : 0 ≤ r := h₃.nonneg fun i => mul_nonneg (h.nonneg _) (h₀ _)
  have h₆ : r ≤ (1-∑ k : Fin K, w k)*u := hasSum_le (fun i => mul_le_mul_of_nonneg_left (hu _) (h.nonneg _)) h₃ (h₄.mul_right u)
  have h₇ : ∑ k, z k = 1 := (hasSum_fintype z).unique h'.total
  have h₈ : ∫ x, g x ∂P-∫ x, g x ∂Q = r+∑ k : Fin K, ((w k-z k)*g (θ k)+z k*(g (θ k)-g (a k))) := by
    rw [h₂,Finset.sum_congr rfl fun (k : Fin K) (_ : k ∈ Finset.univ) => (by ring : (w k-z k)*g (θ k)+z k*(g (θ k)-g (a k)) = w k*g (θ k)-z k*g (a k)),Finset.sum_sub_distrib]
    ring
  have h₉ (k : Fin K) : abs ((w k-z k)*g (θ k)+z k*(g (θ k)-g (a k))) ≤ s*u+z k*(L*s) := by
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul,abs_of_nonneg (h₀ k)]
      exact mul_le_mul (hw k) (hu k) (h₀ k) hs
    · rw [abs_mul,abs_of_nonneg (h'.nonneg k)]
      exact mul_le_mul_of_nonneg_left (hd k) (h'.nonneg k)
  rw [h₈]
  refine (abs_add_le _ _).trans ((add_le_add (le_of_eq (abs_of_nonneg h₅)) ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => h₉ k))).trans ?_)
  rw [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,← Finset.sum_mul,h₇]
  have h₁₀ : (1-∑ k : Fin K, w k)*u ≤ s*u := mul_le_mul_of_nonneg_right ht hu₀
  linarith
end Series

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- The density of a location mixture. -/
def density (f : E → ℝ) (P : Measure E) (x : E) : ℝ := ∫ θ, f (x-θ) ∂P

/-- Bounds for a kernel over a set of locations: from both sides, and a Lipschitz bound. The last condition says that the bounds are close enough. -/
structure Envelope (ρ : Measure E) (f : E → ℝ) (Θ : Set E) (l u L : E → ℝ) : Prop where
  measurable : Measurable f
  nonneg : ∀ x, 0 ≤ f x
  mass : ∫ x, f x ∂ρ = 1
  lower_measurable : Measurable l
  upper_measurable : Measurable u
  lipschitz_measurable : Measurable L
  pos : ∀ x, 0 < l x
  lower : ∀ x, ∀ θ ∈ Θ, l x ≤ f (x-θ)
  upper : ∀ x, ∀ θ ∈ Θ, f (x-θ) ≤ u x
  lipschitz_nonneg : ∀ x, 0 ≤ L x
  lipschitz : ∀ x, ∀ θ ∈ Θ, ∀ η ∈ Θ, abs (f (x-θ)-f (x-η)) ≤ L x*‖θ-η‖
  integrable : Integrable (fun x => (u x+L x)^2/l x) ρ

variable {ρ : Measure E} [ρ.IsAddHaarMeasure] {f : E → ℝ} {Θ : Set E} {l u L : E → ℝ}

omit [NormedSpace ℝ E] [BorelSpace E] [FiniteDimensional ℝ E] [ρ.IsAddHaarMeasure] in
theorem Envelope.kernel_integrable (h : Envelope ρ f Θ l u L) : Integrable f ρ := by
  by_contra h₁
  have h₂ := h.mass
  rw [integral_undef h₁] at h₂
  exact zero_ne_one h₂

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] [ρ.IsAddHaarMeasure] in
theorem measurable_density [SecondCountableTopology E] (hf : Measurable f) (P : Measure E) [SFinite P] : Measurable (density f P) := by
  have h : StronglyMeasurable (Function.uncurry fun x θ : E => f (x-θ)) := (hf.comp (measurable_fst.sub measurable_snd)).stronglyMeasurable
  exact h.integral_prod_right.measurable

/-- The convolution of the mixing measure and the noise has the mixture density. -/
theorem conv_eq (hf : Measurable f) (h₀ : ∀ x, 0 ≤ f x) {P : Measure E} [IsProbabilityMeasure P] {u : E → ℝ} (hu : ∀ x, ∀ᵐ θ ∂P, f (x-θ) ≤ u x) :
    P ∗ (DensityRatio.law ρ f) = DensityRatio.law ρ (density f P) := by
  have := FiniteDimensional.proper ℝ E
  have hi (x : E) : Integrable (fun θ => f (x-θ)) P := Integrable.of_bound (hf.comp (measurable_const.sub measurable_id)).aestronglyMeasurable (u x) ((hu x).mono fun θ hθ => by rwa [Real.norm_eq_abs,abs_of_nonneg (h₀ _)])
  have hm : Measurable fun p : E × E => ENNReal.ofReal (f (p.2-p.1)) := (hf.comp (measurable_snd.sub measurable_fst)).ennreal_ofReal
  have : SFinite (DensityRatio.law ρ f) := by unfold DensityRatio.law; infer_instance
  refine Measure.ext_of_lintegral _ fun g hg => ?_
  rw [Measure.lintegral_conv hg]
  have h₁ (θ : E) : ∫⁻ y, g (θ+y) ∂DensityRatio.law ρ f = ∫⁻ x, ENNReal.ofReal (f (x-θ))*g x ∂ρ := by
    have h₂ : Measurable fun y => g (θ+y) := hg.comp (measurable_const.add measurable_id)
    unfold DensityRatio.law
    rw [lintegral_withDensity_eq_lintegral_mul _ hf.ennreal_ofReal h₂,← lintegral_sub_right_eq_self _ θ]
    refine lintegral_congr fun x => ?_
    simp only [Pi.mul_apply,add_sub_cancel]
  simp only [h₁]
  rw [lintegral_lintegral_swap (hm.mul (hg.comp measurable_snd)).aemeasurable]
  unfold DensityRatio.law
  rw [lintegral_withDensity_eq_lintegral_mul _ (measurable_density hf P).ennreal_ofReal hg]
  refine lintegral_congr fun x => ?_
  have h₂ : Measurable fun θ => ENNReal.ofReal (f (x-θ)) := hm.comp (measurable_id.prodMk measurable_const)
  rw [Pi.mul_apply,lintegral_mul_const _ h₂,density,ofReal_integral_eq_lintegral_ofReal (hi x) (ae_of_all _ fun θ => h₀ _)]

/-- The mean of the likelihood ratio when the mixing measure is close to the true one. -/
theorem ratio_bound (h : Envelope ρ f Θ l u L) {K : ℕ} {P Q : Measure E} {w : ℕ → ℝ} {θ : ℕ → E} (hP : Series P w θ) {z : Fin K → ℝ} {a : Fin K → E} (hQ : Series Q z a)
    (hθ : ∀ i, θ i ∈ Θ) (ha : ∀ k, a k ∈ Θ) {s : ℝ} (hs : 0 ≤ s) (hd : ∀ k : Fin K, ‖θ k-a k‖ ≤ s) (hw : ∀ k : Fin K, abs (w k-z k) ≤ s) (ht : 1-∑ k : Fin K, w k ≤ s) :
    Q ∗ (DensityRatio.law ρ f) ≪ P ∗ (DensityRatio.law ρ f) ∧
      ∫⁻ x, (Q ∗ (DensityRatio.law ρ f)).rnDeriv (P ∗ (DensityRatio.law ρ f)) x ∂(Q ∗ (DensityRatio.law ρ f)) ≤ ENNReal.ofReal (1+s^2*((K+1)^2*∫ x, (u x+L x)^2/l x ∂ρ)) := by
  have := FiniteDimensional.proper ℝ E
  have p₁ := hP.isProbabilityMeasure_probability
  have p₂ := hQ.isProbabilityMeasure_probability
  have hm (x : E) : Measurable fun θ => f (x-θ) := h.measurable.comp (measurable_const.sub measurable_id)
  have ub {R : Measure E} (hR : ∀ᵐ θ ∂R, θ ∈ Θ) (x : E) : ∀ᵐ θ ∂R, f (x-θ) ≤ u x := hR.mono fun θ hθ => h.upper x θ hθ
  have a₁ : ∀ᵐ θ ∂P, θ ∈ Θ := hP.ae hθ
  have a₂ : ∀ᵐ θ ∂Q, θ ∈ Θ := hQ.ae ha
  have hi {R : Measure E} [IsProbabilityMeasure R] (hR : ∀ᵐ θ ∂R, θ ∈ Θ) (x : E) : Integrable (fun θ => f (x-θ)) R := Integrable.of_bound (hm x).aestronglyMeasurable (u x) ((ub hR x).mono fun θ hθ => by rwa [Real.norm_eq_abs,abs_of_nonneg (h.nonneg _)])
  have hn {R : Measure E} (x : E) : 0 ≤ density f R x := integral_nonneg fun _ => h.nonneg _
  have hl (x : E) : l x ≤ density f P x := by
    have h₁ : ∫ _θ, l x ∂P ≤ ∫ θ, f (x-θ) ∂P := integral_mono_ae (integrable_const _) (hi a₁ x) (a₁.mono fun θ hθ => h.lower x θ hθ)
    rwa [integral_const,probReal_univ,one_smul] at h₁
  have hc {R : Measure E} [IsProbabilityMeasure R] (hR : ∀ᵐ θ ∂R, θ ∈ Θ) : ∫⁻ x, ENNReal.ofReal (density f R x) ∂ρ = 1 := by
    have h₁ := conv_eq h.measurable h.nonneg (ub hR) (ρ := ρ)
    have h₂ : IsProbabilityMeasure (DensityRatio.law ρ f) := ⟨by
      unfold DensityRatio.law
      rw [withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,← ofReal_integral_eq_lintegral_ofReal h.kernel_integrable (ae_of_all _ h.nonneg),h.mass,ENNReal.ofReal_one]⟩
    have h₃ : (R ∗ (DensityRatio.law ρ f)) univ = 1 := measure_univ
    rw [h₁,DensityRatio.law,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ] at h₃
    exact h₃
  have hj {R : Measure E} [IsProbabilityMeasure R] (hR : ∀ᵐ θ ∂R, θ ∈ Θ) : Integrable (density f R) ρ ∧ ∫ x, density f R x ∂ρ = 1 := by
    have h₁ := measurable_density h.measurable R
    refine ⟨⟨h₁.aestronglyMeasurable,?_⟩,?_⟩
    · rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ hn),hc hR]
      exact ENNReal.one_lt_top
    · rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hn) h₁.aestronglyMeasurable,hc hR,ENNReal.toReal_one]
  have hsq (x : E) : (density f Q x-density f P x)^2 ≤ s^2*((K+1)^2*((u x+L x)^2/l x))*density f P x := by
    have h₁ : abs (density f P x-density f Q x) ≤ s*((K+1)*u x+L x) :=
        integral_close_le hP hQ (hm x) (fun i => h.nonneg _) (fun i => h.upper x _ (hθ i))
      (fun k => (h.lipschitz x _ (hθ k) _ (ha k)).trans (mul_le_mul_of_nonneg_left (hd k) (h.lipschitz_nonneg x))) hw ht hs
    have h₂ : 0 ≤ u x := (h.nonneg _).trans (h.upper x _ (hθ 0))
    have h₃ : abs (density f P x-density f Q x) ≤ s*((K+1)*(u x+L x)) := h₁.trans (mul_le_mul_of_nonneg_left (by nlinarith [h.lipschitz_nonneg x,(Nat.cast_nonneg K : (0 : ℝ) ≤ K)]) hs)
    have h₄ := h.pos x
    calc (density f Q x-density f P x)^2 = abs (density f P x-density f Q x)^2 := by rw [sq_abs]; ring
      _ ≤ (s*((K+1)*(u x+L x)))^2 := pow_le_pow_left₀ (abs_nonneg _) h₃ 2
      _ = s^2*((K+1)^2*((u x+L x)^2/l x))*l x := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left (hl x) (by positivity)
  rw [conv_eq h.measurable h.nonneg (ub a₁),conv_eq h.measurable h.nonneg (ub a₂)]
  have hp := fun x => (h.pos x).trans_le (hl x)
  refine ⟨DensityRatio.absolutelyContinuous_law (measurable_density h.measurable P)
      (measurable_density h.measurable Q) hp,?_⟩
  have h₁ := DensityRatio.mean_le (measurable_density h.measurable P) (measurable_density h.measurable Q) hp hn (hj a₁).1 (hj a₂).1 (hj a₁).2 (hj a₂).2 (h.integrable.const_mul ((K+1 : ℝ)^2)) hsq
  rwa [integral_const_mul] at h₁

end NonparametricBayes.AtomicMixture
end
