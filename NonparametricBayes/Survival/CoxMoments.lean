/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Survival.CoxDirection
public import NonparametricBayes.Survival.CoxScore

/-! # The mean averages over the risk sets of the Cox model
Ning and Castillo, arXiv:2205.12489v3, (3)–(5), pp. 7 and 8 of the PDF. The functions M₀, M₁, and M₂ are means over the individuals at risk. They are bounded for bounded covariates. They are Lipschitz if the observed time has a bounded density before the end of the study. The function M₀ is bounded away from zero if some individuals are at risk at the end of the study.
-/
@[expose] public section
noncomputable section
open MeasureTheory Set
open scoped ENNReal
namespace NonparametricBayes.CoxMoments
open CoxExpansion CoxPairing CoxDirection CoxScore

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MeasurableSpace V]

/-- The mean of a function of the covariates over the individuals at risk. -/
def meanRisk (P : Measure (ℝ × Bool × V)) (q : V → ℝ) (x : ℝ) : ℝ := ∫ z, (if x ≤ z.1 then q z.2.2 else 0) ∂P

/-- The functions M₀, M₁, and M₂. -/
def population (θ₀ : V) (P : Measure (ℝ × Bool × V)) : Moments V :=
  ⟨meanRisk P (link θ₀),fun v => meanRisk P fun z => link θ₀ z*inner ℝ v z,fun u v => meanRisk P fun z => link θ₀ z*(inner ℝ u z*inner ℝ v z)⟩

/-- The conditions on the law of one observation: bounded covariates, times in the unit interval with a bounded density before one, and individuals at risk at time one. -/
structure Design (P : Measure (ℝ × Bool × V)) (c D ρ : ℝ) : Prop where
  bound_nonneg : 0 ≤ c
  covariate : ∀ᵐ z ∂P, ‖z.2.2‖ ≤ c
  support : ∀ᵐ z ∂P, z.1 ∈ Icc (0 : ℝ) 1
  density_nonneg : 0 ≤ D
  density : ∀ s t : ℝ, 0 < s → s ≤ t → t ≤ 1 → P.real {z | z.1 ∈ Ico s t} ≤ D*(t-s)
  survivors_pos : 0 < ρ
  survivors : ρ ≤ P.real {z | 1 ≤ z.1}

variable {P : Measure (ℝ × Bool × V)} [IsProbabilityMeasure P] {θ₀ : V} {q q' : V → ℝ} {c C D ρ : ℝ}

omit [NormedAddCommGroup V] [InnerProductSpace ℝ V] in
theorem measurable_atRisk (hq : Measurable q) : Measurable fun p : ℝ × (ℝ × Bool × V) => if p.1 ≤ p.2.1 then q p.2.2.2 else 0 :=
  Measurable.ite (measurableSet_le measurable_fst (measurable_fst.comp measurable_snd)) (hq.comp (measurable_snd.comp (measurable_snd.comp measurable_snd))) measurable_const

omit [NormedAddCommGroup V] [InnerProductSpace ℝ V] in
theorem measurable_one (hq : Measurable q) (x : ℝ) : Measurable fun z : ℝ × Bool × V => if x ≤ z.1 then q z.2.2 else 0 := (measurable_atRisk hq).comp (measurable_const.prodMk measurable_id)

omit [NormedAddCommGroup V] [InnerProductSpace ℝ V] in
theorem measurable_meanRisk (hq : Measurable q) : Measurable (meanRisk P q) := (measurable_atRisk hq).stronglyMeasurable.integral_prod_right.measurable

omit [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MeasurableSpace V] in
theorem atRisk_le {z : ℝ × Bool × V} (hC : 0 ≤ C) (h : |q z.2.2| ≤ C) (x : ℝ) : |if x ≤ z.1 then q z.2.2 else 0| ≤ C := by
  split_ifs
  · exact h
  · rwa [abs_zero]

omit [NormedAddCommGroup V] [InnerProductSpace ℝ V] in
theorem integrable_atRisk (hq : Measurable q) (hC : 0 ≤ C) (h : ∀ᵐ z ∂P, |q z.2.2| ≤ C) (x : ℝ) : Integrable (fun z : ℝ × Bool × V => if x ≤ z.1 then q z.2.2 else 0) P :=
  Integrable.of_bound (measurable_one hq x).aestronglyMeasurable C (h.mono fun _ hz => atRisk_le hC hz x)

omit [NormedAddCommGroup V] [InnerProductSpace ℝ V] in
theorem meanRisk_le (hC : 0 ≤ C) (h : ∀ᵐ z ∂P, |q z.2.2| ≤ C) (x : ℝ) : |meanRisk P q x| ≤ C := by
  have := norm_integral_le_of_norm_le_const (μ := P) (f := fun z : ℝ × Bool × V => if x ≤ z.1 then q z.2.2 else 0) (C := C) (h.mono fun _ hz => atRisk_le hC hz x)
  rw [meanRisk]
  simpa using this

omit [NormedAddCommGroup V] [InnerProductSpace ℝ V] [IsProbabilityMeasure P] in
theorem meanRisk_mul (r : ℝ) (x : ℝ) : meanRisk P (fun z => r*q z) x = r*meanRisk P q x := by
  rw [meanRisk,meanRisk,← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  change (if x ≤ z.1 then r*q z.2.2 else 0) = r*(if x ≤ z.1 then q z.2.2 else 0)
  split_ifs <;> simp

omit [NormedAddCommGroup V] [InnerProductSpace ℝ V] in
theorem meanRisk_add (hq : Measurable q) (hq' : Measurable q') (hC : 0 ≤ C) (h : ∀ᵐ z ∂P, |q z.2.2| ≤ C) (h' : ∀ᵐ z ∂P, |q' z.2.2| ≤ C) (x : ℝ) : meanRisk P (fun z => q z+q' z) x = meanRisk P q x+meanRisk P q' x := by
  rw [meanRisk,meanRisk,meanRisk,← integral_add (integrable_atRisk hq hC h x) (integrable_atRisk hq' hC h' x)]
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  change (if x ≤ z.1 then q z.2.2+q' z.2.2 else 0) = (if x ≤ z.1 then q z.2.2 else 0)+(if x ≤ z.1 then q' z.2.2 else 0)
  split_ifs <;> simp

omit [InnerProductSpace ℝ V] in
/-- The Lipschitz bound for the averages. -/
theorem Design.abs_meanRisk_le_abs_sub (h : Design P c D ρ) (hq : Measurable q) (hC : 0 ≤ C)
    (hb : ∀ᵐ z ∂P, |q z.2.2| ≤ C) {x y : ℝ} (hx : x ∈ Ioc (0 : ℝ) 1) (hy : y ∈ Ioc (0 : ℝ) 1) :
      |meanRisk P q x-meanRisk P q y| ≤ C*D*|x-y| := by
  have step (s t : ℝ) (hs : 0 < s) (hst : s ≤ t) (ht : t ≤ 1) : |meanRisk P q s-meanRisk P q t| ≤ C*D*(t-s) := by
    have ms : MeasurableSet {z : ℝ × Bool × V | z.1 ∈ Ico s t} := measurable_fst measurableSet_Ico
    have i : Integrable (fun z : ℝ × Bool × V => {z : ℝ × Bool × V | z.1 ∈ Ico s t}.indicator (fun _ => C) z) P := (integrable_const C).indicator ms
    rw [meanRisk,meanRisk,← integral_sub (integrable_atRisk hq hC hb s) (integrable_atRisk hq hC hb t)]
    refine (norm_integral_le_of_norm_le (f := fun z : ℝ × Bool × V => (if s ≤ z.1 then q z.2.2 else 0)-(if t ≤ z.1 then q z.2.2 else 0)) i (hb.mono fun z hz => ?_)).trans ?_
    · rw [Real.norm_eq_abs]
      by_cases h₁ : s ≤ z.1
      · by_cases h₂ : t ≤ z.1
        · have h₃ : z ∉ {z : ℝ × Bool × V | z.1 ∈ Ico s t} := fun h' => absurd h'.2 (not_lt.mpr h₂)
          simp [h₁,h₂]
        · have h₃ : z ∈ {z : ℝ × Bool × V | z.1 ∈ Ico s t} := ⟨h₁,not_le.mp h₂⟩
          rw [indicator_of_mem h₃,ite_eq_left h₁,ite_eq_right h₂,sub_zero]
          exact hz
      · have h₂ : ¬ t ≤ z.1 := fun h' => h₁ (hst.trans h')
        have h₃ : z ∉ {z : ℝ × Bool × V | z.1 ∈ Ico s t} := fun h' => h₁ h'.1
        rw [indicator_of_notMem h₃,ite_eq_right h₁,ite_eq_right h₂,sub_zero,abs_zero]
    · rw [integral_indicator_const _ ms,smul_eq_mul,mul_comm,mul_assoc]
      exact mul_le_mul_of_nonneg_left (h.density s t hs hst ht) hC
  rcases le_total x y with hxy | hxy
  · rw [abs_sub_comm x y,abs_of_nonneg (sub_nonneg.mpr hxy)]
    exact step x y hx.1 hxy hy.2
  · rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr hxy)]
    exact step y x hy.1 hxy hx.2

variable [BorelSpace V]

omit [MeasurableSpace V] [BorelSpace V] in
theorem weight_one_le (_ : 0 ≤ c) {z : V} (hz : ‖z‖ ≤ c) (v : V) : |link θ₀ z*inner ℝ v z| ≤
    Real.exp (‖θ₀‖*c)*c*‖v‖ := by
  rw [abs_mul,abs_of_pos (link_pos _ _),mul_assoc,mul_comm c]
  exact mul_le_mul (link_le hz θ₀) ((abs_real_inner_le_norm v z).trans (mul_le_mul_of_nonneg_left hz (norm_nonneg v))) (abs_nonneg _) (Real.exp_nonneg _)

omit [MeasurableSpace V] [BorelSpace V] in
theorem weight_two_le (hc : 0 ≤ c) {z : V} (hz : ‖z‖ ≤ c) (u v : V) :
    |link θ₀ z*(inner ℝ u z*inner ℝ v z)| ≤ Real.exp (‖θ₀‖*c)*c^2*(‖u‖*‖v‖) := by
  have h (w : V) : |inner ℝ w z| ≤ ‖w‖*c := (abs_real_inner_le_norm w z).trans (mul_le_mul_of_nonneg_left hz (norm_nonneg w))
  rw [abs_mul,abs_of_pos (link_pos _ _),abs_mul]
  refine (mul_le_mul (link_le hz θ₀) (mul_le_mul (h u) (h v) (abs_nonneg _) (by positivity)) (by positivity) (Real.exp_nonneg _)).trans (le_of_eq ?_)
  ring

theorem measurable_weight_one (v : V) : Measurable fun z => link θ₀ z*inner ℝ v z := (measurable_link θ₀).mul (measurable_covariate v)

theorem measurable_weight_two (u v : V) : Measurable fun z => link θ₀ z*(inner ℝ u z*inner ℝ v z) := (measurable_link θ₀).mul ((measurable_covariate u).mul (measurable_covariate v))

/-- The constant for the bounds of the averages. -/
def momentBound (θ₀ : V) (c : ℝ) : ℝ := Real.exp (‖θ₀‖*c)*(1+c)^2

omit [InnerProductSpace ℝ V] [MeasurableSpace V] [BorelSpace V] in
theorem momentBound_le (hc : 0 ≤ c) : 0 ≤ momentBound θ₀ c ∧ Real.exp (‖θ₀‖*c) ≤ momentBound θ₀ c ∧ Real.exp (‖θ₀‖*c)*c ≤ momentBound θ₀ c ∧ Real.exp (‖θ₀‖*c)*c^2 ≤ momentBound θ₀ c := by
  have h := Real.exp_nonneg (‖θ₀‖*c)
  refine ⟨by unfold momentBound; positivity,?_,mul_le_mul_of_nonneg_left ?_ h,mul_le_mul_of_nonneg_left ?_ h⟩
  · exact le_mul_of_one_le_right h (one_le_pow₀ (by linarith))
  · nlinarith
  · nlinarith

omit [IsProbabilityMeasure P] [BorelSpace V] in
theorem population_one (v : V) (x : ℝ) : (population θ₀ P).one v x = meanRisk P (fun z => link θ₀ z*inner ℝ v z) x := rfl

omit [IsProbabilityMeasure P] [BorelSpace V] in
theorem population_two (u v : V) (x : ℝ) : (population θ₀ P).two u v x = meanRisk P (fun z => link θ₀ z*(inner ℝ u z*inner ℝ v z)) x := rfl

/-- The averages satisfy the conditions for the least favorable directions. -/
theorem Design.smooth (h : Design P c D ρ) (θ₀ : V) : Smooth (population θ₀ P) (momentBound θ₀ c) (Real.exp (-(‖θ₀‖*c))*ρ) (momentBound θ₀ c*D) := by
  have hc := h.bound_nonneg
  have hD := h.density_nonneg
  obtain ⟨k₀,k₁,k₂,k₃⟩ := momentBound_le (θ₀ := θ₀) hc
  have he := Real.exp_nonneg (‖θ₀‖*c)
  have b₀ : ∀ᵐ z ∂P, |link θ₀ z.2.2| ≤ Real.exp (‖θ₀‖*c) := h.covariate.mono fun z hz => by
    rw [abs_of_pos (link_pos _ _)]
    exact link_le hz θ₀
  have b₁ (v : V) : ∀ᵐ z ∂P, |link θ₀ z.2.2*inner ℝ v z.2.2| ≤ Real.exp (‖θ₀‖*c)*c*‖v‖ :=
      h.covariate.mono fun z hz => weight_one_le hc hz v
  have b₂ (u v : V) : ∀ᵐ z ∂P, |link θ₀ z.2.2*(inner ℝ u z.2.2*inner ℝ v z.2.2)| ≤
      Real.exp (‖θ₀‖*c)*c^2*(‖u‖*‖v‖) := h.covariate.mono fun z hz => weight_two_le hc hz u v
  have addOne (u v : V) (x : ℝ) : (population θ₀ P).one (u+v) x = (population θ₀ P).one u x+(population θ₀ P).one v x := by
    have e := meanRisk_add (P := P) (C := Real.exp (‖θ₀‖*c)*c*(‖u‖+‖v‖)) (measurable_weight_one (θ₀ := θ₀) u) (measurable_weight_one (θ₀ := θ₀) v) (by positivity) ((b₁ u).mono fun z hz => hz.trans (mul_le_mul_of_nonneg_left (by linarith [norm_nonneg v]) (by positivity))) ((b₁ v).mono fun z hz => hz.trans (mul_le_mul_of_nonneg_left (by linarith [norm_nonneg u]) (by positivity))) x
    refine Eq.trans ?_ e
    rw [population_one]
    congr 1
    funext z
    rw [inner_add_left,mul_add]
  have smulOne (r : ℝ) (v : V) (x : ℝ) : (population θ₀ P).one (r • v) x = r*(population θ₀ P).one v x := by
    refine Eq.trans ?_ (meanRisk_mul (P := P) (q := fun z => link θ₀ z*inner ℝ v z) r x)
    rw [population_one]
    congr 1
    funext z
    rw [real_inner_smul_left]
    ring
  have comm (u v : V) (x : ℝ) : (population θ₀ P).two u v x = (population θ₀ P).two v u x := by
    rw [population_two,population_two]
    congr 1
    funext z
    rw [mul_comm (inner ℝ u z)]
  have addTwo (u v w : V) (x : ℝ) : (population θ₀ P).two (u+v) w x = (population θ₀ P).two u w x+(population θ₀ P).two v w x := by
    have e := meanRisk_add (P := P) (C := Real.exp (‖θ₀‖*c)*c^2*((‖u‖+‖v‖)*‖w‖)) (measurable_weight_two (θ₀ := θ₀) u w) (measurable_weight_two (θ₀ := θ₀) v w) (by positivity) ((b₂ u w).mono fun z hz => hz.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (by linarith [norm_nonneg v]) (norm_nonneg w)) (by positivity))) ((b₂ v w).mono fun z hz => hz.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (by linarith [norm_nonneg u]) (norm_nonneg w)) (by positivity))) x
    refine Eq.trans ?_ e
    rw [population_two]
    congr 1
    funext z
    rw [inner_add_left]
    ring
  have smulTwo (r : ℝ) (v w : V) (x : ℝ) : (population θ₀ P).two (r • v) w x = r*(population θ₀ P).two v w x := by
    refine Eq.trans ?_ (meanRisk_mul (P := P) (q := fun z => link θ₀ z*(inner ℝ v z*inner ℝ w z)) r x)
    rw [population_two]
    congr 1
    funext z
    rw [real_inner_smul_left]
    ring
  refine
    { zero_measurable := measurable_meanRisk (measurable_link θ₀)
      one_measurable := fun v => measurable_meanRisk (measurable_weight_one v)
      two_measurable := fun u v => measurable_meanRisk (measurable_weight_two u v)
      zero_le := fun x => (meanRisk_le he b₀ x).trans k₁
      one_le := fun v x => (population_one (P := P) (θ₀ := θ₀) v x) ▸ (meanRisk_le (q := fun z => link θ₀ z*inner ℝ v z) (by positivity) (b₁ v) x).trans (mul_le_mul_of_nonneg_right k₂ (norm_nonneg v))
      two_le := fun u v x => (population_two (P := P) (θ₀ := θ₀) u v x) ▸ (meanRisk_le (q := fun z => link θ₀ z*(inner ℝ u z*inner ℝ v z)) (by positivity) (b₂ u v) x).trans (mul_le_mul_of_nonneg_right k₃ (by positivity))
      one_add := addOne
      one_smul := smulOne
      two_comm := comm
      two_add_left := addTwo
      two_smul_left := smulTwo
      two_add_right := fun u v w x => by rw [comm,addTwo,comm v u,comm w u]
      two_smul_right := fun r u v x => by rw [comm,smulTwo,comm v u]
      bound_nonneg := k₀
      lower_pos := mul_pos (Real.exp_pos _) h.survivors_pos
      lower := fun x hx => ?_
      constant_nonneg := mul_nonneg k₀ hD
      zero_lipschitz :=
        fun x hx y hy => (h.abs_meanRisk_le_abs_sub (measurable_link θ₀) he b₀ hx hy).trans
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right k₁ hD) (abs_nonneg _))
      one_lipschitz :=
        fun v x hx y hy =>
          (h.abs_meanRisk_le_abs_sub (measurable_weight_one v) (by positivity) (b₁ v) hx hy).trans
            (mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)) }
  · have ms : MeasurableSet {z : ℝ × Bool × V | 1 ≤ z.1} := measurableSet_le measurable_const measurable_fst
    have i₁ : Integrable (fun z : ℝ × Bool × V => {z : ℝ × Bool × V | 1 ≤ z.1}.indicator (fun _ => Real.exp (-(‖θ₀‖*c))) z) P := (integrable_const _).indicator ms
    have k : ∫ z, {z : ℝ × Bool × V | 1 ≤ z.1}.indicator (fun _ => Real.exp (-(‖θ₀‖*c))) z ∂P ≤ meanRisk P (link θ₀) x := by
      refine integral_mono_ae i₁ (integrable_atRisk (measurable_link θ₀) he b₀ x) (h.covariate.mono fun z hz => ?_)
      change {z : ℝ × Bool × V | 1 ≤ z.1}.indicator (fun _ => Real.exp (-(‖θ₀‖*c))) z ≤ if x ≤ z.1 then link θ₀ z.2.2 else 0
      by_cases h₁ : 1 ≤ z.1
      · rw [indicator_of_mem (s := {z : ℝ × Bool × V | 1 ≤ z.1}) h₁,ite_eq_left (hx.2.trans h₁)]
        refine Real.exp_le_exp.mpr ?_
        have h₂ := (abs_le.mp (abs_real_inner_le_norm θ₀ z.2.2)).1
        have h₃ := mul_le_mul_of_nonneg_left hz (norm_nonneg θ₀)
        linarith
      · rw [indicator_of_notMem (s := {z : ℝ × Bool × V | 1 ≤ z.1}) h₁]
        split_ifs
        · exact (link_pos _ _).le
        · exact le_rfl
    rw [integral_indicator_const _ ms,smul_eq_mul,mul_comm] at k
    exact (mul_le_mul_of_nonneg_left h.survivors (Real.exp_nonneg _)).trans k
  · have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right k₂ (norm_nonneg v)) hD
    linarith

end NonparametricBayes.CoxMoments
end
