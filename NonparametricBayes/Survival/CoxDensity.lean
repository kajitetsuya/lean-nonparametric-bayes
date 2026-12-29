/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Survival.CoxBounds
public import NonparametricBayes.Survival.CoxLipschitz
public import NonparametricBayes.Survival.PartialLikelihood
public import Mathlib.MeasureTheory.Integral.Prod

/-! # The posterior density of the regression coefficient in the proportional hazard model
GV (2017), Theorem 13.36, p. 427. The density with respect to the prior is the product of the Poisson factor and the norming constants of the jumps at the failure times. Its logarithm is the logarithm of the partial likelihood, up to a function with a Lipschitz constant of order n^(1-γ) on every ball.
-/
@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology
noncomputable section
namespace NonparametricBayes.CoxDensity
open HazardMoments hiding moment
open CoxFactors CoxNorming CoxTails CoxBounds CoxLipschitz PartialLikelihood

/-- The conditions on the prior intensity s⁻¹q(x,s) α(dx) ds on the interval [a,b]. -/
structure Intensity (α : Measure ℝ) (q : ℝ → ℝ → ℝ) (q₀ : ℝ → ℝ) (a b l A B C γ κ : ℝ) : Prop where
  measurable : Measurable (Function.uncurry q)
  nonneg : ∀ x, ∀ s ∈ Ioo (0 : ℝ) 1, 0 ≤ q x s
  start : α (Iio a) = 0
  mass : α (Iic b) ≠ ⊤
  lower_pos : 0 < l
  lower : ∀ x ∈ Icc a b, l ≤ q₀ x
  upper : ∀ x ∈ Icc a b, q₀ x ≤ A
  upper_nonneg : 0 ≤ A
  constant_nonneg : 0 ≤ C
  exponent_pos : 0 < γ
  exponent_le : γ ≤ 1
  singular_nonneg : 0 ≤ κ
  near : ∀ x ∈ Icc a b, Near (q x) (q₀ x) C γ κ
  integrable : ∀ x ∈ Icc a b, IntegrableOn (q x) (Ioo 0 1)
  integral_nonneg : 0 ≤ B
  integral_le : ∀ x ∈ Icc a b, ∫ s in Ioo (0 : ℝ) 1, q x s ≤ B

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {n : ℕ}

/-- The negative logarithm of the Poisson factor. -/
def poisson (α : Measure ℝ) (q : ℝ → ℝ → ℝ) (b : ℝ) (d : Fin n → ℝ × Bool) (Z : Fin n → E) (β : E) : ℝ := ∫ x in Iic b, cost (q x) (total d Z β x) ∂α

/-- The unnormalized posterior density of the regression coefficient with respect to the prior. -/
def density (α : Measure ℝ) (q : ℝ → ℝ → ℝ) (b : ℝ) (d : Fin n → ℝ × Bool) (Z : Fin n → E) (β : E) : ℝ :=
  Real.exp (-poisson α q b d Z β)*∏ i ∈ fails d, norming (q (d i).1) (rel Z β i) (total d Z β (d i).1)

section Measurability
variable [MeasurableSpace E] [BorelSpace E]

theorem measurable_rel (Z : Fin n → E) (i : Fin n) : Measurable fun β : E => rel Z β i :=
  (Real.continuous_exp.comp (continuous_id.inner continuous_const)).measurable

theorem measurable_total (d : Fin n → ℝ × Bool) (Z : Fin n → E) : Measurable fun p : E × ℝ => total d Z p.1 p.2 := by
  classical
  have e : (fun p : E × ℝ => total d Z p.1 p.2) = fun p => ∑ i, if p.2 ≤ (d i).1 then rel Z p.1 i else 0 := by
    funext p
    rw [total,risk,Finset.sum_filter]
  rw [e]
  exact Finset.measurable_fun_sum _ fun i _ => Measurable.ite (measurableSet_le measurable_snd measurable_const) ((measurable_rel Z i).comp measurable_fst) measurable_const

theorem measurable_cost {q : ℝ → ℝ → ℝ} (hq : Measurable (Function.uncurry q)) : Measurable fun p : ℝ × ℝ => cost (q p.1) p.2 := by
  have m₁ : Measurable fun p : (ℝ × ℝ) × ℝ => (1-(1-p.2)^p.1.2)/p.2*q p.1.1 p.2 :=
    ((measurable_const.sub ((measurable_const.sub measurable_snd).pow measurable_fst.snd)).div measurable_snd).mul (hq.comp (measurable_fst.fst.prodMk measurable_snd))
  exact (m₁.stronglyMeasurable.integral_prod_right' (ν := volume.restrict (Ioo (0 : ℝ) 1))).measurable

theorem measurable_norming {q : ℝ → ℝ} (hq : Measurable q) : Measurable fun p : ℝ × ℝ => norming q p.1 p.2 := by
  have p₁ : Measurable fun p : (ℝ × ℝ) × ℝ => 1-p.2 := measurable_const.sub measurable_snd
  have p₂ : Measurable fun p : (ℝ × ℝ) × ℝ => p.1.2-p.1.1 := measurable_fst.snd.sub measurable_fst.fst
  have p₃ : Measurable fun p : (ℝ × ℝ) × ℝ => (1-p.2)^(p.1.2-p.1.1) := p₁.pow p₂
  have p₄ : Measurable fun p : (ℝ × ℝ) × ℝ => CoxFactors.ratio p.1.1 p.2 := (measurable_const.sub (p₁.pow measurable_fst.fst)).div measurable_snd
  have p₅ : Measurable fun p : (ℝ × ℝ) × ℝ => q p.2 := hq.comp measurable_snd
  have m₁ : Measurable fun p : (ℝ × ℝ) × ℝ => weight p.1.1 p.1.2 p.2*q p.2 := (p₃.mul p₄).mul p₅
  have h := (m₁.stronglyMeasurable.integral_prod_right' (ν := volume.restrict (Ioo (0 : ℝ) 1))).measurable
  have e : (fun p : ℝ × ℝ => norming q p.1 p.2) = fun p => ∫ s in Ioo (0 : ℝ) 1, weight p.1 p.2 s*q s := funext fun p => norming_eq q p.1 p.2
  rw [e]
  exact h

theorem measurable_density (α : Measure ℝ) [SFinite α] {q : ℝ → ℝ → ℝ} (hq : Measurable (Function.uncurry q)) (b : ℝ) (d : Fin n → ℝ × Bool) (Z : Fin n → E) : Measurable (density α q b d Z) := by
  have m₀ : Measurable fun p : E × ℝ => (p.2,total d Z p.1 p.2) := measurable_snd.prodMk (measurable_total d Z)
  have m₁ : Measurable fun p : E × ℝ => cost (q p.2) (total d Z p.1 p.2) := Measurable.comp (g := fun p : ℝ × ℝ => cost (q p.1) p.2) (f := fun p : E × ℝ => (p.2,total d Z p.1 p.2)) (measurable_cost hq) m₀
  have m₂ : Measurable (poisson α q b d Z) := (m₁.stronglyMeasurable.integral_prod_right' (ν := α.restrict (Iic b))).measurable
  refine (Real.measurable_exp.comp m₂.neg).mul (Finset.measurable_fun_prod _ fun i _ => ?_)
  have m₃ : Measurable fun β : E => total d Z β (d i).1 := Measurable.comp (g := fun p : E × ℝ => total d Z p.1 p.2) (f := fun β : E => (β,(d i).1)) (measurable_total d Z) (measurable_id.prodMk measurable_const)
  have m₄ : Measurable (q (d i).1) := hq.comp (measurable_const.prodMk measurable_id)
  have m₅ : Measurable fun β : E => (rel Z β i,total d Z β (d i).1) := (measurable_rel Z i).prodMk m₃
  exact Measurable.comp (g := fun p : ℝ × ℝ => norming (q (d i).1) p.1 p.2) (f := fun β : E => (rel Z β i,total d Z β (d i).1)) (measurable_norming m₄) m₅

end Measurability

variable {α : Measure ℝ} {q : ℝ → ℝ → ℝ} {q₀ : ℝ → ℝ} {a b l A B C γ κ K : ℝ} {d : Fin n → ℝ × Bool} {Z : Fin n → E}

theorem rel_mem_Icc_exp_neg (hZ : ∀ i, ‖Z i‖ ≤ K) (β : E) (i : Fin n) :
    rel Z β i ∈ Icc (Real.exp (-(K*‖β‖))) (Real.exp (K*‖β‖)) := by
  have h := (abs_real_inner_le_norm β (Z i)).trans ((mul_le_mul_of_nonneg_left (hZ i) (norm_nonneg β)).trans_eq (mul_comm _ _))
  exact ⟨Real.exp_le_exp.mpr (abs_le.mp h).1,Real.exp_le_exp.mpr (abs_le.mp h).2⟩

theorem risk_mono (d : Fin n → ℝ × Bool) {x y : ℝ} (hxy : x ≤ y) : risk d y ⊆ risk d x :=
    fun _ hi => (mem_risk_iff_le_fst d).mpr (hxy.trans ((mem_risk_iff_le_fst d).mp hi))

theorem card_risk_le_total (hZ : ∀ i, ‖Z i‖ ≤ K) (β : E) {x : ℝ} (hx : x ≤ b) :
    ((risk d b).card : ℝ)*Real.exp (-(K*‖β‖)) ≤ total d Z β x := by
  have h₁ : ((risk d b).card : ℝ) ≤ (risk d x).card := by exact_mod_cast Finset.card_le_card (risk_mono d hx)
  refine (mul_le_mul_of_nonneg_right h₁ (Real.exp_pos _).le).trans ?_
  rw [← nsmul_eq_mul]
  exact Finset.card_nsmul_le_sum _ _ _ fun i _ => (rel_mem_Icc_exp_neg hZ β i).1

theorem total_le_exp_norm (hZ : ∀ i, ‖Z i‖ ≤ K) (β : E) (x : ℝ) : total d Z β x ≤
    n*Real.exp (K*‖β‖) := by
  have h₁ : ((risk d x).card : ℝ) ≤ n := by exact_mod_cast (Finset.card_le_univ _).trans_eq (Fintype.card_fin n)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right h₁ (Real.exp_pos _).le)
  rw [← nsmul_eq_mul]
  exact Finset.sum_le_card_nsmul _ _ _ fun i _ => (rel_mem_Icc_exp_neg hZ β i).2

theorem Intensity.ae_mem (h : Intensity α q q₀ a b l A B C γ κ) : ∀ᵐ x ∂α.restrict (Iic b), x ∈ Icc a b := by
  refine (ae_restrict_iff' measurableSet_Iic).mpr ?_
  filter_upwards [measure_eq_zero_iff_ae_notMem.mp h.start] with x hx hx'
  exact ⟨not_lt.mp hx,hx'⟩

theorem Intensity.center_le (h : Intensity α q q₀ a b l A B C γ κ) {x : ℝ} (hx : x ∈ Icc a b) : |q₀ x| ≤ A := by
  rw [abs_of_pos (h.lower_pos.trans_le (h.lower x hx))]
  exact h.upper x hx

/-- The logarithm of the density. -/
theorem log_density_eq_logPartial {β : E}
    (hp : ∀ i ∈ fails d, 0 < norming (q (d i).1) (rel Z β i) (total d Z β (d i).1)) :
    Real.log (density α q b d Z β) = logPartial d Z β+(∑ i ∈ fails d, logFactor (q (d i).1) (rel Z β i) (total d Z β (d i).1))-poisson α q b d Z β := by
  rw [density,Real.log_mul (Real.exp_pos _).ne' (Finset.prod_pos hp).ne',Real.log_exp,Real.log_prod fun i hi => (hp i hi).ne',logPartial,← Finset.sum_add_distrib]
  have e : ∑ i ∈ fails d, Real.log (norming (q (d i).1) (rel Z β i) (total d Z β (d i).1)) = ∑ i ∈ fails d, (inner ℝ β (Z i)-Real.log (total d Z β (d i).1)+logFactor (q (d i).1) (rel Z β i) (total d Z β (d i).1)) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [logFactor,Real.log_div (rel_pos Z β i).ne' (total_pos d Z β i).ne',rel,Real.log_exp]
    ring
  rw [e]
  ring

theorem density_pos {β : E} (hp : ∀ i ∈ fails d, 0 < norming (q (d i).1) (rel Z β i) (total d Z β (d i).1)) : 0 < density α q b d Z β :=
  mul_pos (Real.exp_pos _) (Finset.prod_pos hp)

theorem density_nonneg (hq : ∀ x, ∀ s ∈ Ioo (0 : ℝ) 1, 0 ≤ q x s) (β : E) : 0 ≤ density α q b d Z β :=
  mul_nonneg (Real.exp_pos _).le (Finset.prod_nonneg fun i _ => norming_nonneg (hq _) (rel_pos Z β i).le _)

theorem Intensity.poisson_nonneg (h : Intensity α q q₀ a b l A B C γ κ) (β : E) : 0 ≤ poisson α q b d Z β :=
  MeasureTheory.integral_nonneg fun x => cost_nonneg (h.nonneg x) (Finset.sum_nonneg fun i _ => (rel_pos Z β i).le)

variable [MeasurableSpace E] [BorelSpace E]

omit [MeasurableSpace E] [BorelSpace E] in
/-- The exponent of the Poisson factor is at most of the order √n on a ball. -/
theorem Intensity.poisson_le (h : Intensity α q q₀ a b l A B C γ κ) (hZ : ∀ i, ‖Z i‖ ≤ K) (β : E) (hr : 1 ≤ ((risk d b).card : ℝ)*Real.exp (-(K*‖β‖))) :
    (∀ᵐ x ∂α.restrict (Iic b), ‖cost (q x) (total d Z β x)‖ ≤ (4*(A+C*2^κ)+2*B)*√(n*Real.exp (K*‖β‖))) ∧ poisson α q b d Z β ≤ (4*(A+C*2^κ)+2*B)*√(n*Real.exp (K*‖β‖))*(α (Iic b)).toReal := by
  have hA := h.upper_nonneg
  have hB := h.integral_nonneg
  have hC := h.constant_nonneg
  have h₁ : ∀ᵐ x ∂α.restrict (Iic b), ‖cost (q x) (total d Z β x)‖ ≤ (4*(A+C*2^κ)+2*B)*√(n*Real.exp (K*‖β‖)) := h.ae_mem.mono fun x hx => by
    have h₂ := hr.trans (card_risk_le_total (d := d) hZ β hx.2)
    rw [Real.norm_of_nonneg (cost_nonneg (h.nonneg x) (by linarith))]
    exact (cost_le (h.near x hx) (h.nonneg x) (h.center_le hx) hC h.exponent_pos h.singular_nonneg
        (h.integrable x hx) (h.integral_le x hx) h₂).trans
          (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (total_le_exp_norm hZ β x)) (by positivity))
  refine ⟨h₁,?_⟩
  have : IsFiniteMeasure (α.restrict (Iic b)) := ⟨by rw [Measure.restrict_apply_univ]; exact h.mass.lt_top⟩
  have h₂ := norm_integral_le_of_norm_le_const h₁
  rw [measureReal_restrict_apply_univ] at h₂
  exact (le_abs_self _).trans h₂

omit [MeasurableSpace E] [BorelSpace E] in
theorem Intensity.abs_cost_le (h : Intensity α q q₀ a b l A B C γ κ) {R R' x z z₀ : ℝ} (hz : 0 ≤ z)
    (hz' : z ≤ z₀) (hx : x ∈ Icc a b) (hR : 0 < R) (hR' : 0 < R') (h₁ : R' ≤ Real.exp z*R)
      (h₂ : R ≤ Real.exp z*R') :
    |cost (q x) R'-cost (q x) R| ≤ (2*(A+C*2^κ)+2*B)*(z*Real.exp z₀) := by
  have hA := h.upper_nonneg
  have hB := h.integral_nonneg
  have hC := h.constant_nonneg
  have key {R R' : ℝ} (hR : 0 < R) (hRR : R ≤ R') (hR' : R' ≤ Real.exp z*R) : |cost (q x) R'-cost (q x) R| ≤ (2*(A+C*2^κ)+2*B)*(z*Real.exp z₀) := by
    obtain ⟨g₁,g₂⟩ := cost_gap (h.near x hx) (h.nonneg x) (h.center_le hx) hC h.exponent_pos h.singular_nonneg (h.integrable x hx) (h.integral_le x hx) hR hRR
    rw [abs_of_nonneg g₁]
    refine g₂.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    have g₃ := (ratio_bound hR (hR.trans_le hRR) hz hR' (hRR.trans (le_mul_of_one_le_left (hR.trans_le hRR).le (Real.one_le_exp hz)))).1
    rw [abs_of_nonneg (sub_nonneg.mpr hRR)] at g₃
    rw [div_le_iff₀ hR]
    exact g₃.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hz') hz) hR.le)
  rcases le_total R R' with hh | hh
  · exact key hR hh h₁
  · rw [abs_sub_comm]
    exact key hR' hh h₂

theorem Intensity.integrable_total (h : Intensity α q q₀ a b l A B C γ κ) (hZ : ∀ i, ‖Z i‖ ≤ K) (β : E) (hr : 1 ≤ ((risk d b).card : ℝ)*Real.exp (-(K*‖β‖))) : Integrable (fun x => cost (q x) (total d Z β x)) (α.restrict (Iic b)) := by
  have : IsFiniteMeasure (α.restrict (Iic b)) := ⟨by rw [Measure.restrict_apply_univ]; exact h.mass.lt_top⟩
  have m₀ : Measurable fun x : ℝ => (β,x) := measurable_const.prodMk measurable_id
  have m₁ : Measurable fun x => total d Z β x := Measurable.comp (g := fun p : E × ℝ => total d Z p.1 p.2) (f := fun x : ℝ => (β,x)) (measurable_total d Z) m₀
  have m₂ : Measurable fun x => (x,total d Z β x) := measurable_id.prodMk m₁
  have m₃ : Measurable fun x => cost (q x) (total d Z β x) := Measurable.comp (g := fun p : ℝ × ℝ => cost (q p.1) p.2) (f := fun x : ℝ => (x,total d Z β x)) (measurable_cost h.measurable) m₂
  exact Integrable.of_bound m₃.aestronglyMeasurable _ (h.poisson_le hZ β hr).1

/-- The exponent of the Poisson factor has a bounded Lipschitz constant on a ball. -/
theorem Intensity.abs_poisson_le (h : Intensity α q q₀ a b l A B C γ κ) (hZ : ∀ i, ‖Z i‖ ≤ K)
    (β β' : E) {M : ℝ} (hK : 0 ≤ K) (hM : ‖β‖ ≤ M) (hM' : ‖β'‖ ≤ M)
      (hr : 1 ≤ ((risk d b).card : ℝ)*Real.exp (-(K*M))) :
    |poisson α q b d Z β'-poisson α q b d Z β| ≤ (2*(A+C*2^κ)+2*B)*(K*‖β'-β‖*Real.exp (2*K*M))*(α (Iic b)).toReal := by
  have hA := h.upper_nonneg
  have hB := h.integral_nonneg
  have hC := h.constant_nonneg
  have hr' {β : E} (hβ : ‖β‖ ≤ M) : 1 ≤ ((risk d b).card : ℝ)*Real.exp (-(K*‖β‖)) := hr.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left hβ hK))) (Nat.cast_nonneg _))
  have : IsFiniteMeasure (α.restrict (Iic b)) := ⟨by rw [Measure.restrict_apply_univ]; exact h.mass.lt_top⟩
  obtain ⟨z,hz⟩ : ∃ z, z = K*‖β'-β‖ := ⟨_,rfl⟩
  have hz₀ : 0 ≤ z := by rw [hz]; positivity
  have hz₁ : z ≤ 2*K*M := by
    have h₁ := norm_sub_le β' β
    have h₂ : ‖β'-β‖ ≤ 2*M := by linarith
    have := mul_le_mul_of_nonneg_left h₂ hK
    rw [hz]
    linarith
  have h₁ : ∀ᵐ x ∂α.restrict (Iic b), ‖cost (q x) (total d Z β' x)-cost (q x) (total d Z β x)‖ ≤ (2*(A+C*2^κ)+2*B)*(z*Real.exp (2*K*M)) := h.ae_mem.mono fun x hx => by
    have p₁ : 0 <
        total d Z β x := by linarith [(hr' hM).trans (card_risk_le_total (d := d) hZ β hx.2)]
    have p₂ : 0 <
        total d Z β' x := by linarith [(hr' hM').trans (card_risk_le_total (d := d) hZ β' hx.2)]
    have c₁ := PartialLikelihood.total_le_exp_norm d hZ β β' x
    have c₂ := PartialLikelihood.total_le_exp_norm d hZ β' β x
    rw [norm_sub_rev] at c₂
    rw [← hz] at c₁ c₂
    rw [Real.norm_eq_abs]
    exact h.abs_cost_le hz₀ hz₁ hx p₁ p₂ c₁ c₂
  have h₂ := norm_integral_le_of_norm_le_const h₁
  rw [measureReal_restrict_apply_univ,integral_sub (h.integrable_total hZ β' (hr' hM')) (h.integrable_total hZ β (hr' hM)),Real.norm_eq_abs] at h₂
  rw [← hz]
  exact h₂

omit [MeasurableSpace E] [BorelSpace E] in
/-- The change of the logarithm of one factor along a segment in a ball. -/
theorem abs_logFactor_le {q : ℝ → ℝ} {w₀ W η₀ D Y M : ℝ} (hK : 0 ≤ K) (hZ : ∀ i, ‖Z i‖ ≤ K)
    (i : Fin n) (β β' : E) (hβ : ‖β‖ ≤ M) (hβ' : ‖β'‖ ≤ M) (hη : K*‖β'-β‖ ≤ η₀)
    (hw : ∀ β : E, ‖β‖ ≤ M → rel Z β i ∈ Icc w₀ W) (hR : ∀ β : E, ‖β‖ ≤ M → Y ≤ total d Z β (d i).1)
    (h : ∀ (w R : ℝ → ℝ) (η : ℝ), 0 ≤ η → η ≤ η₀ → (∀ t ∈ Icc (0 : ℝ) 1, w t ∈ Icc w₀ W) → (∀ t ∈ Icc (0 : ℝ) 1, Y ≤ R t) →
      (∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, w t ≤ Real.exp (η*abs (t-s))*w s) → (∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, R t ≤ Real.exp (η*abs (t-s))*R s) →
      |logFactor q (w 1) (R 1)-logFactor q (w 0) (R 0)| ≤ D*(η*Y^(-γ))) :
    |logFactor q (rel Z β' i) (total d Z β' (d i).1)-logFactor q (rel Z β i) (total d Z β (d i).1)| ≤ D*(K*‖β'-β‖*Y^(-γ)) := by
  have hpath (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : ‖β+t • (β'-β)‖ ≤ M := by
    have e : β+t • (β'-β) = (1-t) • β+t • β' := by rw [sub_smul,one_smul,smul_sub]; abel
    rw [e]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul,norm_smul,Real.norm_of_nonneg ht.1,Real.norm_of_nonneg (sub_nonneg.mpr ht.2)]
    have g₁ := mul_le_mul_of_nonneg_left hβ (sub_nonneg.mpr ht.2)
    have g₂ := mul_le_mul_of_nonneg_left hβ' ht.1
    linarith
  have hdist (s t : ℝ) : K*‖β+t • (β'-β)-(β+s • (β'-β))‖ = K*‖β'-β‖*abs (t-s) := by
    rw [add_sub_add_left_eq_sub,← sub_smul,norm_smul,Real.norm_eq_abs]
    ring
  have h₅ := h (fun t => rel Z (β+t • (β'-β)) i) (fun t => total d Z (β+t • (β'-β)) (d i).1) (K*‖β'-β‖) (by positivity) hη (fun t ht => hw _ (hpath t ht)) (fun t ht => hR _ (hpath t ht))
    (fun s _ t _ => by rw [← hdist s t]; exact rel_le_exp_norm hZ _ _ i)
      (fun s _ t _ => by rw [← hdist s t]; exact PartialLikelihood.total_le_exp_norm d hZ _ _ _)
  simp only [one_smul,zero_smul,add_zero,add_sub_cancel] at h₅
  exact h₅

/-- On a ball, the logarithm of the density is the logarithm of the partial likelihood, up to a function with a Lipschitz constant of order n^(1-γ). -/
theorem Intensity.exists_compact (h : Intensity α q q₀ a b l A B C γ κ) (hK : 0 ≤ K) {r : ℝ}
    (hr : 0 < r) {M : ℝ} (hM : 0 ≤ M) :
    ∃ D N : ℝ, 0 ≤ D ∧ ∀ (n : ℕ) (d : Fin n → ℝ × Bool) (Z : Fin n → E), N ≤ n → (∀ i, (d i).1 ∈ Icc a b) → (∀ i, ‖Z i‖ ≤ K) → r*n ≤ (risk d b).card →
      (∀ β : E, ‖β‖ ≤ M → ∀ i, l/4*(rel Z β i/total d Z β (d i).1) ≤ norming (q (d i).1) (rel Z β i) (total d Z β (d i).1)) ∧
      ∀ β β' : E, ‖β‖ ≤ M → ‖β'‖ ≤ M → |Real.log (density α q b d Z β')-Real.log (density α q b d Z β)-(logPartial d Z β'-logPartial d Z β)| ≤ D*((n : ℝ)^(1-γ)*‖β'-β‖) := by
  have hA := h.upper_nonneg
  have hB := h.integral_nonneg
  have hC := h.constant_nonneg
  have hw₀ : 0 < Real.exp (-(K*M)) := Real.exp_pos _
  have hW : Real.exp (-(K*M)) ≤ Real.exp (K*M) := Real.exp_le_exp.mpr (by linarith [mul_nonneg hK hM])
  obtain ⟨D₁,Y₁,hD₁,hY₁,h₁⟩ :=
      exists_factor (η₀ := 2*K*M) h.lower_pos hA hC h.exponent_pos h.exponent_le h.singular_nonneg
        hw₀ hW
  obtain ⟨Y₂,hY₂,h₂⟩ :=
      exists_norming_floor h.lower_pos hA hC h.exponent_pos h.exponent_le h.singular_nonneg hw₀ hW
  obtain ⟨ρ,hρ⟩ : ∃ ρ, ρ = r*Real.exp (-(K*M)) := ⟨_,rfl⟩
  have hρ₀ : 0 < ρ := by rw [hρ]; positivity
  refine ⟨D₁*(K*ρ^(-γ))+(2*(A+C*2^κ)+2*B)*(K*Real.exp (2*K*M))*(α (Iic b)).toReal,max 1 ((Y₁+Y₂)/ρ),by positivity,fun n d Z hN hd hZ hrisk => ?_⟩
  have n₁ : (1 : ℝ) ≤ n := (le_max_left _ _).trans hN
  have n₀ : (0 : ℝ) < n := by linarith
  have n₂ : Y₁+Y₂ ≤ ρ*n := by
    have := (le_max_right _ _).trans hN
    rw [div_le_iff₀ hρ₀] at this
    linarith
  have hR {β : E} (hβ : ‖β‖ ≤ M) {x : ℝ} (hx : x ≤ b) : ρ*n ≤ total d Z β x := by
    refine le_trans ?_ (card_risk_le_total (d := d) hZ β hx)
    calc ρ*n = r*n*Real.exp (-(K*M)) := by rw [hρ]; ring
      _ ≤ _ := mul_le_mul hrisk (Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left hβ hK))) (Real.exp_pos _).le (Nat.cast_nonneg _)
  have hw {β : E} (hβ : ‖β‖ ≤ M) (i : Fin n) : rel Z β i ∈ Icc (Real.exp (-(K*M))) (Real.exp (K*M)) := by
    have h₃ := rel_mem_Icc_exp_neg hZ β i
    have h₄ := mul_le_mul_of_nonneg_left hβ hK
    exact ⟨(Real.exp_le_exp.mpr (neg_le_neg h₄)).trans h₃.1,h₃.2.trans (Real.exp_le_exp.mpr h₄)⟩
  have floor (β : E) (hβ : ‖β‖ ≤ M) (i : Fin n) : l/4*(rel Z β i/total d Z β (d i).1) ≤ norming (q (d i).1) (rel Z β i) (total d Z β (d i).1) :=
    h₂ _ _ (h.near _ (hd i)) (h.lower _ (hd i)) (h.upper _ (hd i)) _ (hw hβ i) _ (by linarith [hR hβ (hd i).2])
  have pos (β : E) (hβ : ‖β‖ ≤ M) (i : Fin n) : 0 < norming (q (d i).1) (rel Z β i) (total d Z β (d i).1) :=
    lt_of_lt_of_le (mul_pos (by linarith [h.lower_pos]) (div_pos (rel_pos Z β i) (total_pos d Z β i))) (floor β hβ i)
  refine ⟨floor,fun β β' hβ hβ' => ?_⟩
  rw [log_density_eq_logPartial fun i _ => pos β hβ i,
      log_density_eq_logPartial fun i _ => pos β' hβ' i]
  have hη : K*‖β'-β‖ ≤ 2*K*M := by
    have h₁ := norm_sub_le β' β
    have h₂ : ‖β'-β‖ ≤ 2*M := by linarith
    have := mul_le_mul_of_nonneg_left h₂ hK
    linarith
  have f₁ (i : Fin n) : |logFactor (q (d i).1) (rel Z β' i) (total d Z β' (d i).1)-logFactor (q (d i).1) (rel Z β i) (total d Z β (d i).1)| ≤ D₁*(K*‖β'-β‖*(ρ*n)^(-γ)) := by
    exact abs_logFactor_le hK hZ i β β' hβ hβ' hη (fun β hβ => hw hβ i) (fun β hβ => hR hβ (hd i).2)
        fun w R η hη₀ hη₁ hw' hR' c₁ c₂ =>
      h₁ (q (d i).1) (q₀ (d i).1) (h.near _ (hd i)) (h.nonneg _) (h.lower _ (hd i)) (h.upper _ (hd i)) w R η (ρ*n) hη₀ hη₁ (by linarith) hw' hR' c₁ c₂
  have f₂ : |∑ i ∈ fails d, (logFactor (q (d i).1) (rel Z β' i) (total d Z β' (d i).1)-logFactor (q (d i).1) (rel Z β i) (total d Z β (d i).1))| ≤ D₁*(K*ρ^(-γ))*((n : ℝ)^(1-γ)*‖β'-β‖) := by
    have g₀ : 0 ≤ D₁*(K*‖β'-β‖*(ρ*n)^(-γ)) := by positivity
    refine ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_card_nsmul _ _ _ fun i _ => f₁ i)).trans ?_
    have g₁ : ((fails d).card : ℝ) ≤ n := by exact_mod_cast (Finset.card_le_univ _).trans_eq (Fintype.card_fin n)
    rw [nsmul_eq_mul]
    refine (mul_le_mul_of_nonneg_right g₁ g₀).trans_eq ?_
    have g₂ : (n : ℝ)^(1-γ) = n*(n : ℝ)^(-γ) := by rw [sub_eq_add_neg,Real.rpow_add n₀,Real.rpow_one]
    rw [Real.mul_rpow hρ₀.le n₀.le,g₂]
    ring
  have f₃ : |poisson α q b d Z β'-poisson α q b d Z β| ≤ (2*(A+C*2^κ)+2*B)*(K*Real.exp (2*K*M))*(α (Iic b)).toReal*((n : ℝ)^(1-γ)*‖β'-β‖) := by
    have g₁ : 1 ≤ ((risk d b).card : ℝ)*Real.exp (-(K*M)) := by
      have g₂ := mul_le_mul_of_nonneg_right hrisk hw₀.le
      have g₃ : r*n*Real.exp (-(K*M)) = ρ*n := by rw [hρ]; ring
      linarith
    refine (h.abs_poisson_le hZ β β' hK hβ hβ' g₁).trans ?_
    have g₄ : 1 ≤ (n : ℝ)^(1-γ) := Real.one_le_rpow n₁ (by linarith [h.exponent_le])
    have g₅ : ‖β'-β‖ ≤ (n : ℝ)^(1-γ)*‖β'-β‖ := le_mul_of_one_le_left (norm_nonneg _) g₄
    calc _ = (2*(A+C*2^κ)+2*B)*(K*Real.exp (2*K*M))*(α (Iic b)).toReal*‖β'-β‖ := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left g₅ (by positivity)
  rw [Finset.sum_sub_distrib] at f₂
  have f₄ := abs_le.mp f₂
  have f₅ := abs_le.mp f₃
  rw [abs_le]
  constructor <;> linarith [f₄.1,f₄.2,f₅.1,f₅.2]

end NonparametricBayes.CoxDensity
end
