/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLogExp
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.MeasureTheory.Measure.GiryMonad
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Probability.Kernel.Composition.MeasureCompProd

/-! # Poisson random measures with a finite intensity
GV (2017), Appendix J, pp. 592–595. The law is a series over the number of points, so the intensity is never normalized. The Mecke formula adds one point with the law of the intensity.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology
namespace NonparametricBayes.FinitePoisson

/-- The function exp(-x) on [0, ∞], with the value zero at infinity. -/
def expNeg (x : ℝ≥0∞) : ℝ≥0∞ := (EReal.exp (x : EReal))⁻¹

theorem expNeg_zero : expNeg 0 = 1 := by simp [expNeg]

theorem expNeg_top : expNeg ⊤ = 0 := by simp [expNeg]

theorem expNeg_ofReal {x : ℝ} (hx : 0 ≤ x) : expNeg (ENNReal.ofReal x) = ENNReal.ofReal (Real.exp (-x)) := by
  rw [expNeg,EReal.coe_ennreal_ofReal,max_eq_left hx,EReal.exp_coe,← ENNReal.ofReal_inv_of_pos (Real.exp_pos _),Real.exp_neg]

theorem expNeg_add (x y : ℝ≥0∞) : expNeg (x+y) = expNeg x*expNeg y := by
  have h (z : ℝ≥0∞) : EReal.exp (z : EReal) ≠ 0 := by
    rw [Ne,EReal.exp_eq_zero_iff]
    exact EReal.coe_ennreal_ne_bot z
  rw [expNeg,EReal.coe_ennreal_add,EReal.exp_add,ENNReal.mul_inv (.inl (h x)) (.inr (h y))]
  rfl

theorem expNeg_le_one (x : ℝ≥0∞) : expNeg x ≤ 1 := by
  rw [expNeg,ENNReal.inv_le_one,EReal.one_le_exp_iff]
  exact EReal.coe_ennreal_nonneg x

theorem measurable_expNeg : Measurable expNeg := (EReal.measurable_exp.comp measurable_coe_ennreal_ereal).inv

theorem expNeg_sum {I : Type*} (s : Finset I) (f : I → ℝ≥0∞) : expNeg (∑ i ∈ s, f i) = ∏ i ∈ s, expNeg (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [expNeg_zero]
  | insert a s ha h => rw [Finset.sum_insert ha,Finset.prod_insert ha,expNeg_add,h]

variable {X : Type*} [MeasurableSpace X]

/-- The counting measure of finitely many points. -/
def points {k : ℕ} (y : Fin k → X) : Measure X := ∑ i, Measure.dirac (y i)

theorem measurable_points (k : ℕ) : Measurable (points (X := X) (k := k)) := by
  unfold points
  exact Finset.measurable_fun_sum _ fun i _ => Measure.measurable_dirac.comp (measurable_pi_apply i)

theorem lintegral_points {k : ℕ} (y : Fin k → X) {f : X → ℝ≥0∞} (hf : Measurable f) : ∫⁻ x, f x ∂points y = ∑ i, f (y i) := by
  rw [points,lintegral_finsetSum_measure]
  exact Finset.sum_congr rfl fun i _ => lintegral_dirac' _ hf

theorem points_insert {k : ℕ} (i : Fin (k+1)) (x : X) (y : Fin k → X) : points (i.insertNth x y : Fin (k+1) → X) = Measure.dirac x+points y := by
  rw [points,Fin.sum_univ_succAbove _ i]
  simp [points]

/-- The weight of k points, before the product measure. -/
def weight (ν : Measure X) (k : ℕ) : ℝ≥0∞ := expNeg (ν univ)/(k.factorial : ℝ≥0∞)

/-- The law of a Poisson random measure with a finite intensity. -/
def law (ν : Measure X) : Measure (Measure X) := Measure.sum fun k => weight ν k • (Measure.pi fun _ : Fin k => ν).map points

theorem lintegral_law (ν : Measure X) {H : Measure X → ℝ≥0∞} (hH : Measurable H) : ∫⁻ N, H N ∂law ν = ∑' k, weight ν k*∫⁻ y, H (points y) ∂(Measure.pi fun _ : Fin k => ν) := by
  rw [law,lintegral_sum_measure]
  exact tsum_congr fun k => by rw [lintegral_smul_measure,lintegral_map hH (measurable_points k),smul_eq_mul]

theorem tsum_eq_exp_toEReal {a : ℝ≥0∞} (ha : a ≠ ⊤) : ∑' k : ℕ, a^k/(k.factorial : ℝ≥0∞) =
    EReal.exp (a : EReal) := by
  lift a to ℝ≥0 using ha
  have h₁ : HasSum (fun k : ℕ => (a : ℝ)^k/(k.factorial : ℝ)) (Real.exp a) := by
    rw [Real.exp_eq_exp_ℝ]
    exact NormedSpace.expSeries_div_hasSum_exp (a : ℝ)
  have h₂ : EReal.exp ((a : ℝ≥0∞) : EReal) = ENNReal.ofReal (Real.exp a) := by
    rw [EReal.coe_nnreal_eq_coe_real,EReal.exp_coe]
  rw [h₂,← h₁.tsum_eq,ENNReal.ofReal_tsum_of_nonneg (fun k => by positivity) h₁.summable]
  refine tsum_congr fun k => ?_
  rw [ENNReal.ofReal_div_of_pos (by positivity),ENNReal.ofReal_pow (NNReal.coe_nonneg a),ENNReal.ofReal_coe_nnreal,ENNReal.ofReal_natCast]

theorem pi_power_eq (ν : Measure X) [SigmaFinite ν] {g : X → ℝ≥0∞} (hg : Measurable g) (k : ℕ) :
    ∫⁻ y, ∏ i, g (y i) ∂(Measure.pi fun _ : Fin k => ν) = (∫⁻ x, g x ∂ν)^k := by
  induction k with
  | zero => simp
  | succ k hk =>
    have h₁ := (measurePreserving_piFinSuccAbove (fun _ : Fin (k+1) => ν) 0).symm
    have h₂ (m : ℕ) : Measurable fun y : Fin m → X => ∏ i, g (y i) := Finset.measurable_fun_prod _ fun i _ => hg.comp (measurable_pi_apply i)
    rw [← h₁.lintegral_comp (h₂ _)]
    have h₃ (p : X × (Fin k → X)) : ∏ i, g ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k+1) => X) 0).symm p i) = g p.1*∏ i, g (p.2 i) := by
      have h₅ : (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k+1) => X) 0).symm p = (0 : Fin (k+1)).insertNth p.1 p.2 := rfl
      rw [h₅,Fin.prod_univ_succAbove _ 0]
      simp
    simp_rw [h₃]
    rw [lintegral_prod_mul hg.aemeasurable (h₂ k).aemeasurable,hk,pow_succ']

/-- The transform of a Poisson random measure at a nonnegative function. -/
theorem lintegral_law_eq_expNeg (ν : Measure X) [IsFiniteMeasure ν] {f : X → ℝ≥0∞}
    (hf : Measurable f) : ∫⁻ N, expNeg (∫⁻ x, f x ∂N) ∂law ν =
      expNeg (∫⁻ x, 1-expNeg (f x) ∂ν) := by
  have h₁ : Measurable fun x => expNeg (f x) := measurable_expNeg.comp hf
  let a := ∫⁻ x, expNeg (f x) ∂ν
  have ha : a ≠ ⊤ := ne_top_of_le_ne_top (measure_ne_top ν univ) (by
    calc a ≤ ∫⁻ _, 1 ∂ν := lintegral_mono fun x => expNeg_le_one _
      _ = ν univ := by simp)
  have h₀ : Measurable fun N : Measure X => expNeg (∫⁻ x, f x ∂N) := measurable_expNeg.comp (Measure.measurable_lintegral hf)
  rw [lintegral_law ν h₀]
  have h₂ (k : ℕ) : ∫⁻ y, expNeg (∫⁻ x, f x ∂points y) ∂(Measure.pi fun _ : Fin k => ν) = a^k := by
    simp_rw [lintegral_points _ hf,expNeg_sum]
    exact pi_power_eq ν h₁ k
  simp_rw [h₂,weight,div_eq_mul_inv,mul_assoc,mul_comm _ (a^_),← div_eq_mul_inv]
  rw [ENNReal.tsum_mul_left,tsum_eq_exp_toEReal ha]
  have h₃ : ν univ = (∫⁻ x, 1-expNeg (f x) ∂ν)+a := by
    rw [← lintegral_add_right _ h₁]
    simp_rw [tsub_add_cancel_of_le (expNeg_le_one _)]
    simp
  rw [h₃,expNeg_add,mul_assoc]
  have h₄ : expNeg a*EReal.exp (a : EReal) = 1 := ENNReal.inv_mul_cancel (by
    rw [Ne,EReal.exp_eq_zero_iff]; exact EReal.coe_ennreal_ne_bot a) (by
    rw [Ne,EReal.exp_eq_top_iff,EReal.coe_ennreal_eq_top_iff]; exact ha)
  rw [h₄,mul_one]

instance isProbabilityMeasure_law (ν : Measure X) [IsFiniteMeasure ν] : IsProbabilityMeasure (law ν) := ⟨by
  have h := lintegral_law_eq_expNeg ν (measurable_const (a := (0 : ℝ≥0∞)))
  simpa [expNeg_zero] using h⟩

theorem weight_succ (ν : Measure X) (k : ℕ) : weight ν (k+1)*((k+1 : ℕ) : ℝ≥0∞) = weight ν k := by
  have h₁ : ((k+1 : ℕ) : ℝ≥0∞) ≠ 0 := by simp
  rw [weight,weight,Nat.factorial_succ,Nat.cast_mul,div_eq_mul_inv,div_eq_mul_inv,ENNReal.mul_inv (.inl h₁) (.inl (ENNReal.natCast_ne_top _)),mul_comm ((k+1 : ℕ) : ℝ≥0∞)⁻¹,mul_assoc,mul_assoc,ENNReal.inv_mul_cancel h₁ (ENNReal.natCast_ne_top _),mul_one]

theorem peel_eq (ν : Measure X) [SigmaFinite ν] {k : ℕ} (i : Fin (k+1)) {F : X × Measure X → ℝ≥0∞}
    (hF : Measurable F) :
    ∫⁻ y, F (y i,points y) ∂(Measure.pi fun _ : Fin (k+1) => ν) = ∫⁻ y, ∫⁻ x, F (x,Measure.dirac x+points y) ∂ν ∂(Measure.pi fun _ : Fin k => ν) := by
  have h₁ := (measurePreserving_piFinSuccAbove (fun _ : Fin (k+1) => ν) i).symm
  have h₂ : Measurable fun y : Fin (k+1) → X => F (y i,points y) := hF.comp ((measurable_pi_apply i).prodMk (measurable_points _))
  rw [← h₁.lintegral_comp h₂]
  have h₃ : Measurable fun p : X × (Fin k → X) => F (p.1,Measure.dirac p.1+points p.2) :=
    hF.comp (measurable_fst.prodMk ((Measure.measurable_dirac.comp measurable_fst).add ((measurable_points k).comp measurable_snd)))
  have h₄ (p : X × (Fin k → X)) : F (((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k+1) => X) i).symm p) i,points ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k+1) => X) i).symm p)) = F (p.1,Measure.dirac p.1+points p.2) := by
    have h₅ : (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k+1) => X) i).symm p = i.insertNth p.1 p.2 := rfl
    rw [h₅,points_insert]
    simp
  simp_rw [h₄]
  exact lintegral_prod_symm' _ h₃

/-- The measure itself where its mass lies in [k, k+1), and zero elsewhere. -/
def massKernel (k : ℕ) : Kernel (Measure X) X where
  toFun N := {N : Measure X | (k : ℝ≥0∞) ≤ N univ ∧ N univ < k+1}.indicator id N
  measurable' := measurable_id.indicator ((measurableSet_le measurable_const (Measure.measurable_coe .univ)).inter (measurableSet_lt (Measure.measurable_coe .univ) measurable_const))

instance (k : ℕ) : IsFiniteKernel (massKernel (X := X) k) := ⟨k+1,by finiteness,fun N => by
  change ({N : Measure X | (k : ℝ≥0∞) ≤ N univ ∧ N univ < k+1}.indicator id N) univ ≤ _
  by_cases h : N ∈ {N : Measure X | (k : ℝ≥0∞) ≤ N univ ∧ N univ < k+1}
  · rw [indicator_of_mem h]
    exact h.2.le
  · rw [indicator_of_notMem h]
    simp⟩

/-- The identity kernel on finite measures. It is zero at infinite measures. -/
def selfKernel : Kernel (Measure X) X := Kernel.sum massKernel

instance : IsSFiniteKernel (selfKernel (X := X)) := by unfold selfKernel; infer_instance

theorem selfKernel_apply {N : Measure X} (hN : N univ < ⊤) : selfKernel N = N := by
  lift N univ to ℝ≥0 using hN.ne with a ha
  ext A hA
  have h₁ (k : ℕ) : massKernel k N = if k = ⌊a⌋₊ then N else 0 := by
    change ({N : Measure X | (k : ℝ≥0∞) ≤ N univ ∧ N univ < k+1}.indicator id N) = _
    have h₂ : N ∈ {N : Measure X | (k : ℝ≥0∞) ≤ N univ ∧ N univ < k+1} ↔ k = ⌊a⌋₊ := by
      rw [mem_ofPred_eq,← ha,eq_comm (a := k),Nat.floor_eq_iff (zero_le (a := a))]
      norm_cast
    by_cases h : k = ⌊a⌋₊
    · rw [indicator_of_mem (h₂.mpr h),ite_eq_left h,id]
    · rw [indicator_of_notMem (mt h₂.mp h),ite_eq_right h]
  rw [selfKernel,Kernel.sum_apply' _ _ hA,tsum_eq_single ⌊a⌋₊ fun k hk => by rw [h₁,ite_eq_right hk]; rfl,h₁,ite_eq_left rfl]

theorem ae_ae_finite_lt (ν : Measure X) : ∀ᵐ N ∂law ν, N univ < ⊤ := by
  have h : MeasurableSet {N : Measure X | N univ < ⊤} := measurableSet_lt (Measure.measurable_coe .univ) measurable_const
  rw [law,Measure.ae_sum_iff' h]
  refine fun k => Measure.ae_smul_measure ?_ _
  rw [ae_map_iff (measurable_points k).aemeasurable h]
  refine ae_of_all _ fun y => ?_
  simp [points]

/-- The Mecke formula. A point of the measure can be replaced by an added point with the law of the intensity. -/
theorem mecke_eq (ν : Measure X) [IsFiniteMeasure ν] {F : X × Measure X → ℝ≥0∞} (hF : Measurable F)
    :
    ∫⁻ N, ∫⁻ x, F (x,N) ∂N ∂law ν = ∫⁻ N, ∫⁻ x, F (x,Measure.dirac x+N) ∂ν ∂law ν := by
  have hi : Measurable fun N : Measure X => ∫⁻ x, F (x,N) ∂selfKernel N :=
    Measurable.lintegral_kernel_prod_right' (f := fun p : Measure X × X => F (p.2,p.1)) (hF.comp measurable_swap)
  have hc : ∫⁻ N, ∫⁻ x, F (x,N) ∂N ∂law ν = ∫⁻ N, ∫⁻ x, F (x,N) ∂selfKernel N ∂law ν :=
    lintegral_congr_ae
      ((ae_ae_finite_lt ν).mono fun N hN => by beta_reduce; rw [selfKernel_apply hN])
  rw [hc]
  have h₀ : Measurable fun N : Measure X => ∫⁻ x, F (x,Measure.dirac x+N) ∂ν :=
    Measurable.lintegral_prod_left' (f := fun p : X × Measure X => F (p.1,Measure.dirac p.1+p.2)) (hF.comp (measurable_fst.prodMk ((Measure.measurable_dirac.comp measurable_fst).add measurable_snd)))
  rw [lintegral_law ν hi,lintegral_law ν h₀,tsum_eq_zero_add' CompleteLattice.summable]
  have h₃ {k : ℕ} (y : Fin k → X) : selfKernel (points y) = points y := selfKernel_apply (by simp [points])
  simp_rw [h₃]
  have h₁ : ∫⁻ y, ∫⁻ x, F (x,points y) ∂points y ∂(Measure.pi fun _ : Fin 0 => ν) = 0 := by simp [points]
  rw [h₁,mul_zero,zero_add]
  refine tsum_congr fun k => ?_
  have h₂ (y : Fin (k+1) → X) : ∫⁻ x, F (x,points y) ∂points y = ∑ i, F (y i,points y) := lintegral_points y (hF.comp measurable_prodMk_right)
  simp_rw [h₂]
  have h₄ (i : Fin (k+1)) : Measurable fun y : Fin (k+1) → X => F (y i,points y) := hF.comp ((measurable_pi_apply i).prodMk (measurable_points _))
  rw [lintegral_finsetSum _ fun i _ => h₄ i]
  simp_rw [peel_eq ν _ hF]
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,← mul_assoc,weight_succ]

end NonparametricBayes.FinitePoisson
