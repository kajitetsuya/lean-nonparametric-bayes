/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Semiparametric.LogisticExpansion
public import NonparametricBayes.DirichletLimit.PerturbMean

/-! # The missing response model and its likelihood expansion
Ray and van der Vaart, Annals of Statistics 48 (2020), (2.2), p. 5, (3.2), p. 8, and (5.1), p. 14 of the PDF. An observation is a covariate with a binary response that can be missing. The logit of the response probability is shifted in the least favorable direction. The bounds hold for each sample and each parameter.
-/
@[expose] public section
noncomputable section
open Real Set
namespace NonparametricBayes.CausalInference

variable {Z : Type*} {n : ℕ}

/-- The response part of an observation. The response is missing or a recorded binary value. -/
inductive Response where
  | missing : Response
  | recorded : Bool → Response
  deriving DecidableEq, Fintype

/-- The indicator that the response is observed. -/
def observed : Response → ℝ
  | .missing => 0
  | .recorded _ => 1

/-- The indicator of an observed success. -/
def success : Response → ℝ
  | .missing => 0
  | .recorded y => if y then 1 else 0

/-- The log-likelihood of the response in its logit. It is zero for a missing response. -/
def responseScore : Response → ℝ → ℝ
  | .missing, _ => 0
  | .recorded y, x => logitScore y x

/-- The part of the log-likelihood that depends on the response probability with logit `η`. -/
def responseLog (η : Z → ℝ) (x : Fin n → Z × Response) : ℝ := ∑ i, responseScore (x i).2 (η (x i).1)

/-- The logit shifted in the direction `a`. -/
def shiftedLogit (a : Z → ℝ) (n : ℕ) (t : ℝ) (η : Z → ℝ) (z : Z) : ℝ := η z-t/√n*a z

/-- The inverse probability multiplier minus one. -/
def multiplierError (a : Z → ℝ) (x : Z × Response) : ℝ := observed x.2*a x.1-1

/-- The terms whose sample mean is the efficient center. -/
def influenceTerm (a b : Z → ℝ) (x : Z × Response) : ℝ := b x.1+a x.1*(success x.2-observed x.2*b x.1)

theorem observed_mem (o : Response) : observed o ∈ Icc (0:ℝ) 1 := by
  cases o <;> simp [observed]

theorem abs_responseScore_le_abs_pow (o : Response) (x s : ℝ) :
    |responseScore o x-responseScore o (x-s)-s*(success o-observed o*sigmoid x)-s^2/2*(observed o*(sigmoid x*(1-sigmoid x)))| ≤ |s|^3 := by
  cases o with
  | missing => simp [responseScore,success,observed]
  | recorded y =>
    have h := abs_logitScore_le_abs_pow y x s
    simpa [responseScore,success,observed] using h

theorem mul_le_one_of_nonneg {o p : ℝ} (ho : o ∈ Icc (0:ℝ) 1) (hq : 0 ≤ p*(1-p)) (hp : 0 ≤ p ∧ p ≤ 1) : o*(p*(1-p)) ≤ 1 :=
  (mul_le_of_le_one_left hq ho.2).trans (by nlinarith [hp.1,hp.2])

theorem bernoulli_variance_close_le {p q : ℝ} (hp : p ∈ Icc (0:ℝ) 1) (hq : q ∈ Icc (0:ℝ) 1) :
    |p*(1-p)-q*(1-q)| ≤ |p-q| := by
  have h : p*(1-p)-q*(1-q) = (p-q)*(1-p-q) := by ring
  rw [h,abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) (abs_le.mpr ⟨by linarith [hp.2,hq.2],by linarith [hp.1,hq.1]⟩)

theorem mean_abs_le {f : Fin n → ℝ} {δ : ℝ} (hδ : 0 ≤ δ) (h : ∑ i, f i^2 ≤ δ^2*n) : ∑ i, |f i| ≤ δ*n := by
  have h₁ := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i => |f i|) fun _ => 1
  simp only [mul_one,sq_abs,one_pow,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at h₁
  refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
  calc _ ≤ (∑ i, f i^2)*n := h₁
    _ ≤ δ^2*n*n := by gcongr
    _ = _ := by ring

/-- The exponent of the posterior transform after the shift is close to its limit. -/
theorem exponent_le (hn : 0 < n) {η a b : Z → ℝ} {A δ V c : ℝ} (ha : ∀ z, |a z| ≤ A)
    (hb : ∀ z, b z ∈ Icc (0:ℝ) 1)
    (hδ : 0 ≤ δ) (x : Fin n → Z × Response) (h₁ : |∑ i, multiplierError a (x i)*(sigmoid (η (x i).1)-b (x i).1)| ≤ δ*√n)
    (h₂ : ∑ i, (sigmoid (η (x i).1)-b (x i).1)^2 ≤ δ^2*n)
    (h₃ : |(n:ℝ)⁻¹*∑ i, observed (x i).2*a (x i).1^2*(b (x i).1*(1-b (x i).1))-V| ≤ δ)
    (h₄ : |√n*((n:ℝ)⁻¹*∑ i, influenceTerm a b (x i)-c)| ≤ δ) (t : ℝ) :
    |t*√n*((n:ℝ)⁻¹*∑ i, sigmoid (η (x i).1)-c)+(responseLog η x-responseLog (shiftedLogit a n t η) x)-t^2/2*V| ≤
      2*abs t*δ+t^2/2*(A^2+1)*δ+|t|^3*A^3/√n := by
  have hn₀ : (0:ℝ) < n := by positivity
  have hr : 0 < √(n:ℝ) := sqrt_pos.mpr hn₀
  have hr₂ : √(n:ℝ)*√n = n := mul_self_sqrt hn₀.le
  set s := t/√n with hs
  have hs₁ : t*√n*(n:ℝ)⁻¹ = s := by
    rw [hs,eq_div_iff hr.ne']
    calc _ = t*(√n*√n)*(n:ℝ)⁻¹ := by ring
      _ = t := by rw [hr₂]; field_simp
  have hs₂ : s^2 = t^2*(n:ℝ)⁻¹ := by
    rw [hs,div_pow,sq_sqrt hn₀.le,div_eq_mul_inv]
  let p := fun i => sigmoid (η (x i).1)
  let q := fun i => b (x i).1
  let a' := fun i => a (x i).1
  let o := fun i => observed (x i).2
  have hp (i : Fin n) : p i ∈ Icc (0:ℝ) 1 := ⟨sigmoid_nonneg _,sigmoid_le_one _⟩
  let R := ∑ i, (responseScore (x i).2 (η (x i).1)-responseScore (x i).2 (η (x i).1-s*a' i)-s*a' i*(success (x i).2-o i*p i)-
    (s*a' i)^2/2*(o i*(p i*(1-p i))))
  have hR : |R| ≤ |t|^3*A^3/√n := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans
        ((Finset.sum_le_sum fun i _ => (abs_responseScore_le_abs_pow _ _ _).trans
      (show |s*a' i|^3 ≤ (abs s*A)^3 from ?_)).trans_eq ?_)
    · rw [abs_mul]
      have h := ha (x i).1
      gcongr
    · rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,hs,abs_div,abs_of_pos hr]
      calc _ = √(n:ℝ)*√n*(|t|/√n*A)^3 := by rw [hr₂]
        _ = _ := by field_simp
  let U := (n:ℝ)⁻¹*∑ i, o i*a' i^2*(p i*(1-p i)-q i*(1-q i))
  have hU : |U| ≤ A^2*δ := by
    have h : |∑ i, o i*a' i^2*(p i*(1-p i)-q i*(1-q i))| ≤ A^2*(δ*n) := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun i _ => ?_).trans
        ((Finset.mul_sum _ _ _).symm.le.trans (mul_le_mul_of_nonneg_left (mean_abs_le hδ h₂) (sq_nonneg A))))
      rw [abs_mul,abs_mul,abs_of_nonneg (observed_mem _).1,abs_of_nonneg (sq_nonneg _)]
      have h₅ : a' i^2 ≤ A^2 := sq_le_sq' (abs_le.mp (ha _)).1 (abs_le.mp (ha _)).2
      have h₆ : o i*a' i^2 ≤ A^2 := (mul_le_of_le_one_left (sq_nonneg _) (observed_mem _).2).trans h₅
      exact mul_le_mul h₆ (bernoulli_variance_close_le (hp i) (hb _)) (abs_nonneg _) (sq_nonneg _)
    rw [abs_mul,abs_of_pos (inv_pos.mpr hn₀)]
    calc _ ≤ (n:ℝ)⁻¹*(A^2*(δ*n)) := mul_le_mul_of_nonneg_left h (by positivity)
      _ = _ := by field_simp
  have key : t*√n*((n:ℝ)⁻¹*∑ i, sigmoid (η (x i).1)-c)+(responseLog η x-responseLog (shiftedLogit a n t η) x)-t^2/2*V =
      t*(√n*((n:ℝ)⁻¹*∑ i, influenceTerm a b (x i)-c))-s*(∑ i, multiplierError a (x i)*(sigmoid (η (x i).1)-b (x i).1))+
        t^2/2*(U+((n:ℝ)⁻¹*(∑ i, observed (x i).2*a (x i).1^2*(b (x i).1*(1-b (x i).1)))-V))+R := by
    have e₁ : ∑ i, influenceTerm a b (x i)-∑ i, multiplierError a (x i)*(sigmoid (η (x i).1)-b (x i).1) =
        ∑ i, p i+∑ i, a' i*(success (x i).2-o i*p i) := by
      rw [← Finset.sum_sub_distrib,← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [influenceTerm,multiplierError,p,o,a']
      ring
    have e₂ : R = responseLog η x-responseLog (shiftedLogit a n t η) x-s*∑ i, a' i*(success (x i).2-o i*p i)-
        s^2/2*∑ i, o i*a' i^2*(p i*(1-p i)) := by
      simp only [R,responseLog,shiftedLogit,Finset.mul_sum,← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      ring
    have e₃ : U+(n:ℝ)⁻¹*(∑ i, observed (x i).2*a (x i).1^2*(b (x i).1*(1-b (x i).1))) = (n:ℝ)⁻¹*∑ i, o i*a' i^2*(p i*(1-p i)) := by
      simp only [U]
      rw [← mul_add,← Finset.sum_add_distrib]
      refine congrArg _ (Finset.sum_congr rfl fun i _ => ?_)
      simp only [o,a',q]
      ring
    have e₄ : ∑ i, influenceTerm a b (x i) = ∑ i, multiplierError a (x i)*(sigmoid (η (x i).1)-b (x i).1)+
        (∑ i, p i+∑ i, a' i*(success (x i).2-o i*p i)) := by linarith
    rw [e₂,← add_sub_assoc U,e₃,e₄,hs₂]
    simp only [mul_sub,mul_add,← mul_assoc,hs₁]
    simp only [p]
    ring
  rw [key]
  have b₁ : |t*(√n*((n:ℝ)⁻¹*∑ i, influenceTerm a b (x i)-c))| ≤ abs t*δ := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left h₄ (abs_nonneg _)
  have b₂ : |s*(∑ i, multiplierError a (x i)*(sigmoid (η (x i).1)-b (x i).1))| ≤ abs t*δ := by
    rw [abs_mul,hs,abs_div,abs_of_pos hr]
    calc _ ≤ abs t/√n*(δ*√n) := mul_le_mul_of_nonneg_left h₁ (by positivity)
      _ = _ := by field_simp
  have b₃ : |t^2/2*(U+((n:ℝ)⁻¹*(∑ i, observed (x i).2*a (x i).1^2*(b (x i).1*(1-b (x i).1)))-V))| ≤ t^2/2*((A^2+1)*δ) := by
    rw [abs_mul,abs_of_nonneg (by positivity : 0 ≤ t^2/2)]
    exact mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (by linarith)) (by positivity)
  rw [abs_le] at *
  constructor <;> linarith [b₁.1,b₁.2,b₂.1,b₂.2,b₃.1,b₃.2,hR.1,hR.2]

end NonparametricBayes.CausalInference
