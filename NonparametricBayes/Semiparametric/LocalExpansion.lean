/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Semiparametric.NoiseSums

/-! # Uniform local expansion for nonlinear regression
Monard, Nickl, and Paternain, Annals of Statistics, DOI 10.1214/21-AOS2082, Conditions 3.1–3.3, Proposition 4.2, and Lemmas 4.3 and 4.4, journal pp. 3265–3266 and 3271–3274 (PDF pp. 11–12 and 17–20). The square is centered by its own expectation, and the difference of the expectations gives the information term. The remainder class has a sup-norm bound of the order of the shift, so only the localized radius enters the entropy of the squares.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter Metric
open scoped ENNReal NNReal Topology
namespace NonparametricBayes.NonlinearInverseProblem
open Chain

variable {X V E : Type*} [MeasurableSpace X] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] {n : ℕ}

/-- A forward map with a linear approximation at the truth. The Lipschitz bounds use the norm of the
parameter space and the supremum over the design. -/
structure ForwardMap (G : E → X → V) (T : E →ₗ[ℝ] X → V) (C : ℝ) : Prop where
  measurable : Measurable (Function.uncurry G)
  linear_measurable : ∀ u, Measurable (T u)
  nonneg : 0 ≤ C
  lipschitz : ∀ θ η x, ‖G θ x-G η x‖ ≤ C*‖θ-η‖
  linear_bound : ∀ u x, ‖T u x‖ ≤ C*‖u‖

/-- The error of the linear approximation. -/
def remainder (G : E → X → V) (T : E →ₗ[ℝ] X → V) (θ₀ θ : E) (x : X) : V := G θ x-G θ₀ x-T (θ-θ₀) x

/-- The increment of the forward map along a shift, minus its linear part. -/
def shiftError (G : E → X → V) (T : E →ₗ[ℝ] X → V) (s θ : E) (x : X) : V := G θ x-G (θ-s) x-T s x

/-- The difference of the squared distances to the truth. -/
def squareGap (G : E → X → V) (θ₀ s θ : E) (x : X) : ℝ := ‖G θ x-G θ₀ x‖^2-‖G (θ-s) x-G θ₀ x‖^2

/-- The logarithm of the likelihood ratio at the truth, in terms of the noise. -/
def logRatio (G : E → X → V) (θ₀ θ : E) (ω : Fin n → X × V) : ℝ :=
  ∑ i, (inner ℝ (ω i).2 (G θ (ω i).1-G θ₀ (ω i).1)-‖G θ (ω i).1-G θ₀ (ω i).1‖^2/2)

variable {G : E → X → V} {T : E →ₗ[ℝ] X → V} {C : ℝ} {θ₀ θ η s : E}

omit [FiniteDimensional ℝ V] [BorelSpace V] in
theorem ForwardMap.section_measurable (hG : ForwardMap G T C) (θ : E) : Measurable (G θ) :=
  hG.measurable.comp measurable_prodMk_left

theorem ForwardMap.remainder_measurable (hG : ForwardMap G T C) (θ₀ θ : E) : Measurable (remainder G T θ₀ θ) :=
  ((hG.section_measurable θ).sub (hG.section_measurable θ₀)).sub (hG.linear_measurable _)

theorem ForwardMap.shift_measurable (hG : ForwardMap G T C) (s θ : E) : Measurable (shiftError G T s θ) :=
  ((hG.section_measurable θ).sub (hG.section_measurable _)).sub (hG.linear_measurable _)

theorem ForwardMap.square_measurable (hG : ForwardMap G T C) (θ₀ s θ : E) : Measurable (squareGap G θ₀ s θ) :=
  (((hG.section_measurable θ).sub (hG.section_measurable θ₀)).norm.pow_const 2).sub
    (((hG.section_measurable _).sub (hG.section_measurable θ₀)).norm.pow_const 2)

omit [FiniteDimensional ℝ V] [MeasurableSpace X] [MeasurableSpace V] [BorelSpace V] [MeasurableSpace E] in
theorem shiftError_eq_remainder (θ₀ s θ : E) (x : X) :
    shiftError G T s θ x = remainder G T θ₀ θ x-remainder G T θ₀ (θ-s) x := by
  have h : T (θ-θ₀) x-T (θ-s-θ₀) x = T s x := by
    rw [← Pi.sub_apply,← map_sub,show θ-θ₀-(θ-s-θ₀) = s by abel]
  rw [shiftError,remainder,remainder,← h]
  abel

omit [FiniteDimensional ℝ V] [BorelSpace V] in
theorem ForwardMap.shift_le (hG : ForwardMap G T C) (s θ : E) (x : X) :
    ‖shiftError G T s θ x‖ ≤ 2*C*‖s‖ := by
  have h₁ := hG.lipschitz θ (θ-s) x
  rw [sub_sub_cancel] at h₁
  have h₂ := norm_sub_le (G θ x-G (θ-s) x) (T s x)
  have h₃ := hG.linear_bound s x
  rw [shiftError]
  linarith

omit [FiniteDimensional ℝ V] [BorelSpace V] in
theorem ForwardMap.shift_increment_le (hG : ForwardMap G T C) (s θ η : E) (x : X) :
    ‖shiftError G T s θ x-shiftError G T s η x‖ ≤ 2*C*‖θ-η‖ := by
  have h₁ := hG.lipschitz θ η x
  have h₂ := hG.lipschitz (θ-s) (η-s) x
  rw [sub_sub_sub_cancel_right] at h₂
  have h₃ := norm_sub_le (G θ x-G η x) (G (θ-s) x-G (η-s) x)
  have h₄ : shiftError G T s θ x-shiftError G T s η x = (G θ x-G η x)-(G (θ-s) x-G (η-s) x) := by
    simp only [shiftError]
    abel
  rw [h₄]
  linarith

omit [FiniteDimensional ℝ V] [InnerProductSpace ℝ V] [MeasurableSpace V] [BorelSpace V] in
theorem norm_square_gap_le (a b : V) : |‖a‖^2-‖b‖^2| ≤ ‖a-b‖*(‖a‖+‖b‖) := by
  rw [sq_sub_sq,abs_mul,abs_of_nonneg (add_nonneg (norm_nonneg a) (norm_nonneg b)),mul_comm]
  exact mul_le_mul_of_nonneg_right (abs_norm_sub_norm_le a b) (by positivity)

omit [FiniteDimensional ℝ V] [BorelSpace V] in
theorem ForwardMap.square_le (hG : ForwardMap G T C) {b : ℝ} (h : ‖θ-θ₀‖ ≤ b) (x : X) :
    |squareGap G θ₀ s θ x| ≤ 2*C^2*‖s‖*(b+‖s‖) := by
  have hC := hG.nonneg
  have h₁ := hG.lipschitz θ (θ-s) x
  rw [sub_sub_cancel] at h₁
  have h₂ := (hG.lipschitz θ θ₀ x).trans (mul_le_mul_of_nonneg_left h hC)
  have h₃ : ‖G (θ-s) x-G θ₀ x‖ ≤ C*(b+‖s‖) := by
    refine (hG.lipschitz _ _ x).trans (mul_le_mul_of_nonneg_left ?_ hC)
    rw [sub_right_comm]
    exact (norm_sub_le _ _).trans (by linarith)
  refine (norm_square_gap_le _ _).trans ?_
  rw [sub_sub_sub_cancel_right]
  have hs := norm_nonneg s
  calc ‖G θ x-G (θ-s) x‖*(‖G θ x-G θ₀ x‖+‖G (θ-s) x-G θ₀ x‖)
      ≤ C*‖s‖*(C*b+C*(b+‖s‖)) := mul_le_mul h₁ (add_le_add h₂ h₃) (by positivity) (by positivity)
    _ ≤ _ := by nlinarith [mul_nonneg (mul_nonneg hC hC) (mul_nonneg hs hs)]

omit [FiniteDimensional ℝ V] [BorelSpace V] in
theorem ForwardMap.square_increment_le (hG : ForwardMap G T C) {b : ℝ} (h : ‖θ-θ₀‖ ≤ b)
    (h' : ‖η-θ₀‖ ≤ b)
    (x : X) : |squareGap G θ₀ s θ x-squareGap G θ₀ s η x| ≤ 4*C^2*(b+‖s‖)*‖θ-η‖ := by
  have hC := hG.nonneg
  have hs := norm_nonneg s
  have hb : 0 ≤ b := (norm_nonneg _).trans h
  have h₂ {ξ : E} (h : ‖ξ-θ₀‖ ≤ b) : ‖G ξ x-G θ₀ x‖ ≤ C*b :=
    (hG.lipschitz ξ θ₀ x).trans (mul_le_mul_of_nonneg_left h hC)
  have h₃ {ξ : E} (h : ‖ξ-θ₀‖ ≤ b) : ‖G (ξ-s) x-G θ₀ x‖ ≤ C*(b+‖s‖) := by
    refine (hG.lipschitz _ _ x).trans (mul_le_mul_of_nonneg_left ?_ hC)
    rw [sub_right_comm]
    exact (norm_sub_le _ _).trans (by linarith)
  have h₄ := norm_square_gap_le (G θ x-G θ₀ x) (G η x-G θ₀ x)
  have h₅ := norm_square_gap_le (G (θ-s) x-G θ₀ x) (G (η-s) x-G θ₀ x)
  rw [sub_sub_sub_cancel_right] at h₄ h₅
  have h₆ := hG.lipschitz θ η x
  have h₇ := hG.lipschitz (θ-s) (η-s) x
  rw [sub_sub_sub_cancel_right] at h₇
  have hd := norm_nonneg (θ-η)
  have e₁ : ‖G θ x-G η x‖*(‖G θ x-G θ₀ x‖+‖G η x-G θ₀ x‖) ≤ C*‖θ-η‖*(C*b+C*b) :=
    mul_le_mul h₆ (add_le_add (h₂ h) (h₂ h')) (by positivity) (by positivity)
  have e₂ : ‖G (θ-s) x-G (η-s) x‖*(‖G (θ-s) x-G θ₀ x‖+‖G (η-s) x-G θ₀ x‖) ≤
      C*‖θ-η‖*(C*(b+‖s‖)+C*(b+‖s‖)) :=
    mul_le_mul h₇ (add_le_add (h₃ h) (h₃ h')) (by positivity) (by positivity)
  have e₃ : squareGap G θ₀ s θ x-squareGap G θ₀ s η x =
      (‖G θ x-G θ₀ x‖^2-‖G η x-G θ₀ x‖^2)-(‖G (θ-s) x-G θ₀ x‖^2-‖G (η-s) x-G θ₀ x‖^2) := by
    simp only [squareGap]
    ring
  rw [e₃]
  refine (abs_sub _ _).trans ?_
  have e₄ : 0 ≤ C^2*‖s‖*‖θ-η‖ := by positivity
  nlinarith

variable {Λ : Measure X} [IsProbabilityMeasure Λ]

/-- The means of the squares give the information term, up to the approximation error. -/
theorem ForwardMap.abs_integral_squareGap_le_add_norm (hG : ForwardMap G T C) {b σ : ℝ} (hσ : 0 < σ)
    (h : ‖θ-θ₀‖ ≤ b)
    (h₁ : ∫ x, ‖remainder G T θ₀ θ x‖^2 ∂Λ ≤ σ^2) (h₂ : ∫ x, ‖remainder G T θ₀ (θ-s) x‖^2 ∂Λ ≤ σ^2) :
    |(∫ x, squareGap G θ₀ s θ x ∂Λ)-(2*(∫ x, inner ℝ (T s x) (T (θ-θ₀) x) ∂Λ)-∫ x, ‖T s x‖^2 ∂Λ)| ≤
      4*C*(b+‖s‖)*σ+2*σ^2 := by
  have hC := hG.nonneg
  have hs := norm_nonneg s
  have hb : 0 ≤ b := (norm_nonneg _).trans h
  let R := remainder G T θ₀ θ
  let R' := remainder G T θ₀ (θ-s)
  let p := T (θ-θ₀)
  let k := T s
  have hR : Measurable R := hG.remainder_measurable _ _
  have hR' : Measurable R' := hG.remainder_measurable _ _
  have hp : Measurable p := hG.linear_measurable _
  have hk : Measurable k := hG.linear_measurable _
  have hpb (x) : ‖p x‖ ≤ C*b := (hG.linear_bound _ x).trans (mul_le_mul_of_nonneg_left h hC)
  have hkb (x) : ‖k x‖ ≤ C*‖s‖ := hG.linear_bound _ x
  have hrb (ξ : E) (x : X) : ‖remainder G T θ₀ ξ x‖ ≤ 2*C*‖ξ-θ₀‖ := by
    have h₃ := norm_sub_le (G ξ x-G θ₀ x) (T (ξ-θ₀) x)
    have h₄ := hG.lipschitz ξ θ₀ x
    have h₅ := hG.linear_bound (ξ-θ₀) x
    rw [remainder]
    linarith
  have hi (ξ : E) : Integrable (fun x => ‖remainder G T θ₀ ξ x‖^2) Λ :=
    Integrable.of_bound ((hG.remainder_measurable θ₀ ξ).norm.pow_const 2).aestronglyMeasurable
      ((2*C*‖ξ-θ₀‖)^2) (ae_of_all _ fun x => by
        rw [norm_of_nonneg (sq_nonneg _)]
        exact pow_le_pow_left₀ (norm_nonneg _) (hrb ξ x) 2)
  have hiq : Integrable (squareGap G θ₀ s θ) Λ :=
    Integrable.of_bound (hG.square_measurable _ _ _).aestronglyMeasurable _
      (ae_of_all _ fun x => hG.square_le h x)
  have hii : Integrable (fun x => inner ℝ (k x) (p x)) Λ :=
    Integrable.of_bound (by fun_prop) (C*‖s‖*(C*b)) (ae_of_all _ fun x => (norm_inner_le_norm _ _).trans
      (mul_le_mul (hkb x) (hpb x) (norm_nonneg _) (by positivity)))
  have hik : Integrable (fun x => ‖k x‖^2) Λ :=
    Integrable.of_bound (by fun_prop) ((C*‖s‖)^2) (ae_of_all _ fun x => by
      rw [norm_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀ (norm_nonneg _) (hkb x) 2)
  have he (x : X) : squareGap G θ₀ s θ x-(2*inner ℝ (k x) (p x)-‖k x‖^2) =
      2*inner ℝ (p x) (R x)+‖R x‖^2-2*inner ℝ (p x-k x) (R' x)-‖R' x‖^2 := by
    have h₃ : G θ x-G θ₀ x = p x+R x := by simp only [p,R,remainder];abel
    have h₄ : G (θ-s) x-G θ₀ x = p x-k x+R' x := by
      have h₅ : T (θ-s-θ₀) x = p x-k x := by
        simp only [p,k]
        rw [← Pi.sub_apply,← map_sub,sub_right_comm]
      simp only [R',remainder,h₅]
      abel
    rw [squareGap,h₃,h₄,norm_add_sq_real,norm_add_sq_real,norm_sub_sq_real,real_inner_comm (p x) (k x)]
    ring
  let Q (x : X) := (2*(C*(b+‖s‖))*(1/(2*σ))+1)*(‖R x‖^2+‖R' x‖^2)+2*(C*(b+‖s‖))*σ
  have hle (x : X) : |squareGap G θ₀ s θ x-(2*inner ℝ (k x) (p x)-‖k x‖^2)| ≤ Q x := by
    rw [he]
    have h₃ := abs_real_inner_le_norm (p x) (R x)
    have h₄ := abs_real_inner_le_norm (p x-k x) (R' x)
    have h₅ : ‖p x-k x‖ ≤ C*(b+‖s‖) := (norm_sub_le _ _).trans (by linarith [hpb x,hkb x])
    have h₆ : ‖p x‖ ≤ C*(b+‖s‖) := (hpb x).trans (by nlinarith)
    have h₇ (y : V) : ‖y‖ ≤ 1/(2*σ)*‖y‖^2+σ/2 := by
      have h₈ : 1/(2*σ)*‖y‖^2+σ/2-‖y‖ = (‖y‖-σ)^2/(2*σ) := by
        field_simp
        ring
      have : 0 ≤ (‖y‖-σ)^2/(2*σ) := by positivity
      linarith
    have h₈ : 0 ≤ C*(b+‖s‖) := by positivity
    have h₉ : ‖p x‖*‖R x‖ ≤ C*(b+‖s‖)*(1/(2*σ)*‖R x‖^2+σ/2) :=
      mul_le_mul h₆ (h₇ _) (norm_nonneg _) h₈
    have h₁₀ : ‖p x-k x‖*‖R' x‖ ≤ C*(b+‖s‖)*(1/(2*σ)*‖R' x‖^2+σ/2) :=
      mul_le_mul h₅ (h₇ _) (norm_nonneg _) h₈
    have h₁₁ := abs_le.mp (h₃.trans h₉)
    have h₁₂ := abs_le.mp (h₄.trans h₁₀)
    have h₁₃ := sq_nonneg ‖R x‖
    have h₁₄ := sq_nonneg ‖R' x‖
    have h₁₅ : Q x = 2*(C*(b+‖s‖)*(1/(2*σ)*‖R x‖^2+σ/2))+2*(C*(b+‖s‖)*(1/(2*σ)*‖R' x‖^2+σ/2))+
        ‖R x‖^2+‖R' x‖^2 := by
      simp only [Q]
      ring
    rw [h₁₅,abs_le]
    constructor <;> linarith
  have hd : (∫ x, squareGap G θ₀ s θ x ∂Λ)-(2*(∫ x, inner ℝ (k x) (p x) ∂Λ)-∫ x, ‖k x‖^2 ∂Λ) =
      ∫ x, squareGap G θ₀ s θ x-(2*inner ℝ (k x) (p x)-‖k x‖^2) ∂Λ := by
    have e₁ := integral_sub (f := squareGap G θ₀ s θ) (g := fun x => 2*inner ℝ (k x) (p x)-‖k x‖^2) hiq
      ((hii.const_mul 2).sub hik)
    have e₂ := integral_sub (f := fun x => 2*inner ℝ (k x) (p x)) (g := fun x => ‖k x‖^2) (hii.const_mul 2) hik
    rw [e₁,e₂,integral_const_mul]
  change |(∫ x, squareGap G θ₀ s θ x ∂Λ)-(2*(∫ x, inner ℝ (k x) (p x) ∂Λ)-∫ x, ‖k x‖^2 ∂Λ)| ≤ _
  rw [hd]
  have hiQ : Integrable Q Λ := (((hi θ).add (hi (θ-s))).const_mul _).add (integrable_const _)
  refine (abs_integral_le_integral_abs).trans ((integral_mono_of_nonneg (ae_of_all _ fun _ => abs_nonneg _) hiQ
    (ae_of_all _ hle)).trans ?_)
  have hQ : ∫ x, Q x ∂Λ = (2*(C*(b+‖s‖))*(1/(2*σ))+1)*((∫ x, ‖R x‖^2 ∂Λ)+∫ x, ‖R' x‖^2 ∂Λ)+
      2*(C*(b+‖s‖))*σ := by
    have e₁ := integral_add (f := fun x => (2*(C*(b+‖s‖))*(1/(2*σ))+1)*(‖R x‖^2+‖R' x‖^2))
      (g := fun _ => 2*(C*(b+‖s‖))*σ) (((hi θ).add (hi (θ-s))).const_mul _) (integrable_const (μ := Λ) _)
    have e₂ := integral_add (f := fun x => ‖R x‖^2) (g := fun x => ‖R' x‖^2) (hi θ) (hi (θ-s))
    refine e₁.trans ?_
    rw [integral_const_mul,e₂]
    simp
  rw [hQ]
  have h₈ : 0 ≤ C*(b+‖s‖) := by positivity
  calc _ ≤ (2*(C*(b+‖s‖))*(1/(2*σ))+1)*(σ^2+σ^2)+2*(C*(b+‖s‖))*σ :=
        add_le_add_left (mul_le_mul_of_nonneg_left (add_le_add h₁ h₂) (by positivity)) _
    _ = _ := by
        field_simp
        ring

theorem ForwardMap.square_integrable (hG : ForwardMap G T C) (θ₀ s θ : E) :
    Integrable (squareGap G θ₀ s θ) Λ :=
  Integrable.of_bound (hG.square_measurable _ _ _).aestronglyMeasurable _
    (ae_of_all _ fun x => hG.square_le le_rfl x)

omit [MeasurableSpace E] [IsProbabilityMeasure Λ] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
/-- The exact decomposition of the difference of two log ratios. -/
theorem logRatio_sub_logRatio_eq_noiseSum (θ₀ s θ : E) (ω : Fin n → X × V) :
    logRatio G θ₀ θ ω-logRatio G θ₀ (θ-s) ω = noiseSum (T s) ω+noiseSum (shiftError G T s θ) ω-
      centeredSum Λ (squareGap G θ₀ s θ) ω/2-n*(∫ x, squareGap G θ₀ s θ x ∂Λ)/2 := by
  have h₁ : centeredSum Λ (squareGap G θ₀ s θ) ω =
      (∑ i, squareGap G θ₀ s θ (ω i).1)-n*∫ x, squareGap G θ₀ s θ x ∂Λ := by
    simp [centeredSum,Finset.sum_sub_distrib]
  rw [h₁]
  simp only [logRatio,noiseSum]
  rw [← Finset.sum_sub_distrib,← Finset.sum_add_distrib]
  have h₂ : ∑ i, ((inner ℝ (ω i).2 (G θ (ω i).1-G θ₀ (ω i).1)-‖G θ (ω i).1-G θ₀ (ω i).1‖^2/2)-
      (inner ℝ (ω i).2 (G (θ-s) (ω i).1-G θ₀ (ω i).1)-‖G (θ-s) (ω i).1-G θ₀ (ω i).1‖^2/2)) =
      ∑ i, ((inner ℝ (ω i).2 (T s (ω i).1)+inner ℝ (ω i).2 (shiftError G T s θ (ω i).1))-
        squareGap G θ₀ s θ (ω i).1/2) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← inner_add_right]
    have h₃ : T s (ω i).1+shiftError G T s θ (ω i).1 =
        (G θ (ω i).1-G θ₀ (ω i).1)-(G (θ-s) (ω i).1-G θ₀ (ω i).1) := by
      simp only [shiftError]
      abel
    rw [h₃,inner_sub_right _ (G θ (ω i).1-G θ₀ (ω i).1),squareGap]
    ring
  rw [h₂,Finset.sum_sub_distrib,← Finset.sum_div]
  ring

/-- The noise sums of the shift errors are uniformly small. -/
theorem ForwardMap.exists_noise_row (hG : ForwardMap G T C) {S : Set E} (hS : S.Nonempty) {σ a : ℝ}
    (hσ : 0 < σ)
    (ha : 0 < a) (hB : a^2*(2*C*‖s‖)^2 ≤ 2) (hJ : entropyIntegral S σ ≠ ∞)
    (h₁ : ∀ θ ∈ S, ∫ x, ‖remainder G T θ₀ θ x‖^2 ∂Λ ≤ σ^2)
    (h₂ : ∀ θ ∈ S, ∫ x, ‖remainder G T θ₀ (θ-s) x‖^2 ∂Λ ≤ σ^2) :
    ∃ F : (Fin n → X × V) → ℝ≥0∞, Measurable F ∧
      (∀ᵐ ω ∂noiseLaw V Λ n, ∀ θ ∈ S, ‖noiseSum (shiftError G T s θ) ω‖ₑ ≤ F ω) ∧
      ∫⁻ ω, F ω ∂noiseLaw V Λ n ≤
        ENNReal.ofReal ((log (2*(coveringNumber σ.toNNReal S).toNat)+n*(a^2*(4*σ^2))+1)/a)+
        12*ENNReal.ofReal (√n*(2*C))*entropyIntegral S σ := by
  have hC := hG.nonneg
  have hm (θ : E) (hθ : θ ∈ S) : ∫ x, ‖shiftError G T s θ x‖^2 ∂Λ ≤ 4*σ^2 := by
    have hi (ξ : E) : Integrable (fun x => ‖remainder G T θ₀ ξ x‖^2) Λ :=
      Integrable.of_bound ((hG.remainder_measurable θ₀ ξ).norm.pow_const 2).aestronglyMeasurable
        ((2*C*‖ξ-θ₀‖)^2) (ae_of_all _ fun x => by
          rw [norm_of_nonneg (sq_nonneg _)]
          refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
          have h₃ := norm_sub_le (G ξ x-G θ₀ x) (T (ξ-θ₀) x)
          have h₄ := hG.lipschitz ξ θ₀ x
          have h₅ := hG.linear_bound (ξ-θ₀) x
          rw [remainder]
          linarith)
    refine (integral_mono_of_nonneg (ae_of_all _ fun _ => sq_nonneg _)
      (((hi θ).const_mul 2).add ((hi (θ-s)).const_mul 2)) (ae_of_all _ fun x => ?_)).trans ?_
    · change ‖shiftError G T s θ x‖^2 ≤ 2*‖remainder G T θ₀ θ x‖^2+2*‖remainder G T θ₀ (θ-s) x‖^2
      rw [shiftError_eq_remainder θ₀]
      have h₃ := pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le (remainder G T θ₀ θ x) (remainder G T θ₀ (θ-s) x)) 2
      nlinarith [sq_nonneg (‖remainder G T θ₀ θ x‖-‖remainder G T θ₀ (θ-s) x‖)]
    · simp only [Pi.add_apply]
      rw [integral_add ((hi θ).const_mul 2) ((hi (θ-s)).const_mul 2),integral_const_mul,integral_const_mul]
      linarith [h₁ θ hθ,h₂ θ hθ]
  refine exists_chain (P := noiseLaw V Λ n) hS (Z := fun θ => noiseSum (shiftError G T s θ))
    (fun θ _ => noiseSum_measurable (hG.shift_measurable s θ)) hσ ha (by positivity) (by positivity) hJ
    (fun θ hθ => ⟨?_,?_⟩) (fun θ _ η _ => ?_) (ae_of_all _ fun ω => ?_)
  · exact noise_le (hG.shift_measurable s θ) (hG.shift_le s θ) hB (hm θ hθ)
  · have :=
      noise_le (n := n) (hG.shift_measurable s θ) (hG.shift_le s θ) (t := -a) (by rwa [neg_sq])
        (hm θ hθ)
    rwa [neg_sq] at this
  · simp_rw [noiseSum_sub]
    have := noise_gaussian (Λ := Λ) (n := n) ((hG.shift_measurable s θ).sub (hG.shift_measurable s η))
      (hG.shift_increment_le s θ η)
    rw [dist_eq_norm,mul_assoc]
    exact this
  · refine Continuous.continuousOn ?_
    unfold noiseSum
    refine continuous_finsetSum _ fun i _ => continuous_const.inner ?_
    refine (LipschitzWith.of_dist_le_mul (K := (2*C).toNNReal) fun θ η => ?_).continuous
    rw [dist_eq_norm,dist_eq_norm,coe_toNNReal _ (by positivity)]
    exact hG.shift_increment_le s θ η _

/-- The centered sums of the squares are uniformly small. -/
theorem ForwardMap.exists_centered_row (hG : ForwardMap G T C) {S : Set E} (hS : S.Nonempty)
    {b a : ℝ} (hb : 0 < b)
    (ha : 0 < a) (hJ : entropyIntegral S b ≠ ∞) (h : ∀ θ ∈ S, ‖θ-θ₀‖ ≤ b) :
    ∃ F : (Fin n → X × V) → ℝ≥0∞, Measurable F ∧
      (∀ᵐ ω ∂noiseLaw V Λ n, ∀ θ ∈ S, ‖centeredSum Λ (squareGap G θ₀ s θ) ω‖ₑ ≤ F ω) ∧
      ∫⁻ ω, F ω ∂noiseLaw V Λ n ≤
        ENNReal.ofReal ((log (2*(coveringNumber b.toNNReal S).toNat)+
          a^2*(√n*(2*C^2*‖s‖*(b+‖s‖)))^2/2+1)/a)+
        12*ENNReal.ofReal (√n*(4*C^2*(b+‖s‖)))*entropyIntegral S b := by
  have hC := hG.nonneg
  refine exists_chain (P := noiseLaw V Λ n) hS (Z := fun θ => centeredSum Λ (squareGap G θ₀ s θ))
    (fun θ _ => centeredSum_measurable Λ (hG.square_measurable _ s θ)) hb ha (by positivity) (by positivity) hJ
    (fun θ hθ => ⟨?_,?_⟩) (fun θ hθ η hη => ?_) (ae_of_all _ fun ω => ?_)
  · exact centered_gaussian (hG.square_measurable _ s θ) (hG.square_le (h θ hθ)) a
  · have :=
      centered_gaussian (V := V) (Λ := Λ) (n := n) (hG.square_measurable θ₀ s θ)
        (hG.square_le (h θ hθ)) (-a)
    rwa [neg_sq] at this
  · simp_rw [centeredSum_sub (hG.square_integrable (Λ := Λ) θ₀ s θ) (hG.square_integrable (Λ := Λ) θ₀ s η)]
    have := centered_gaussian (V := V) (Λ := Λ) (n := n)
      ((hG.square_measurable θ₀ s θ).sub (hG.square_measurable θ₀ s η))
        (hG.square_increment_le (h θ hθ) (h η hη))
    rw [dist_eq_norm,mul_assoc]
    exact this
  · have hl (x : X) : ∀ θ ∈ S, ∀ η ∈ S, dist (squareGap G θ₀ s θ x) (squareGap G θ₀ s η x) ≤
        (4*C^2*(b+‖s‖)).toNNReal*dist θ η := fun θ hθ η hη => by
      rw [Real.dist_eq,dist_eq_norm,coe_toNNReal _ (by positivity)]
      exact hG.square_increment_le (h θ hθ) (h η hη) x
    unfold centeredSum
    refine continuousOn_finsetSum _ fun i _ => ContinuousOn.sub ?_ ?_
    · exact (LipschitzOnWith.of_dist_le_mul (hl (ω i).1)).continuousOn
    · refine (LipschitzOnWith.of_dist_le_mul (K := (4*C^2*(b+‖s‖)).toNNReal) fun θ hθ η hη => ?_).continuousOn
      rw [Real.dist_eq,← integral_sub (hG.square_integrable θ₀ s θ) (hG.square_integrable θ₀ s η)]
      refine (norm_integral_le_of_norm_le_const (C := (4*C^2*(b+‖s‖)).toNNReal*dist θ η)
        (f := fun x => squareGap G θ₀ s θ x-squareGap G θ₀ s η x)
        (ae_of_all _ fun x => by rw [Real.norm_eq_abs,← Real.dist_eq];exact hl x θ hθ η hη)).trans_eq ?_
      simp

end NonparametricBayes.NonlinearInverseProblem
