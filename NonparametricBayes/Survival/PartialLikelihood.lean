/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-! # The partial likelihood of the proportional hazard model
GV (2017), Section 13.6.2, p. 427. The derivatives of the logarithm of Cox's partial likelihood along a line are sums of weighted means and weighted variances of the covariates over the observations at risk. The weighted variances change by at most a factor exp(2K‖β'-β‖) if the covariates are bounded by K.
-/
@[expose] public section
open Set Filter
open scoped Topology
noncomputable section
namespace NonparametricBayes.PartialLikelihood

section Weighted
variable {ι : Type*} (s : Finset ι) (a b : ι → ℝ)

/-- The weighted mean. -/
def wmean : ℝ := (∑ i ∈ s, a i*b i)/∑ i ∈ s, a i

/-- The weighted variance. -/
def wvar : ℝ := (∑ i ∈ s, a i*(b i-wmean s a b)^2)/∑ i ∈ s, a i

variable {s a b}

theorem wvar_nonneg (ha : ∀ i ∈ s, 0 ≤ a i) : 0 ≤ wvar s a b :=
  div_nonneg (Finset.sum_nonneg fun i hi => mul_nonneg (ha i hi) (sq_nonneg _)) (Finset.sum_nonneg ha)

theorem sum_center (h : 0 < ∑ i ∈ s, a i) (c : ℝ) : ∑ i ∈ s, a i*(b i-c)^2 = ∑ i ∈ s, a i*(b i-wmean s a b)^2+(∑ i ∈ s, a i)*(wmean s a b-c)^2 := by
  have h₁ : ∑ i ∈ s, a i*b i = wmean s a b*∑ i ∈ s, a i := by rw [wmean,div_mul_cancel₀ _ h.ne']
  generalize wmean s a b = m at *
  have e (c : ℝ) : ∑ i ∈ s, a i*(b i-c)^2 = ∑ i ∈ s, a i*b i^2-2*c*∑ i ∈ s, a i*b i+c^2*∑ i ∈ s, a i := by
    rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_sub_distrib,← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [e c,e m,h₁]
  ring

theorem wvar_eq (h : 0 < ∑ i ∈ s, a i) : wvar s a b = (∑ i ∈ s, a i*b i^2)/(∑ i ∈ s, a i)-wmean s a b^2 := by
  have h₁ := sum_center (b := b) h 0
  simp only [sub_zero] at h₁
  rw [wvar,h₁,add_div,mul_div_cancel_left₀ _ h.ne',add_sub_cancel_right]

/-- The weighted variance changes by at most a factor exp(2c) if the weights change by at most factors exp(±c). -/
theorem wvar_le_exp {a' : ι → ℝ} {c : ℝ} (ha : ∀ i ∈ s, 0 ≤ a i) (h : 0 < ∑ i ∈ s, a i)
    (h' : 0 < ∑ i ∈ s, a' i) (h₁ : ∀ i ∈ s, a' i ≤ Real.exp c*a i)
      (h₂ : ∀ i ∈ s, a i ≤ Real.exp c*a' i) :
    wvar s a' b ≤ Real.exp (2*c)*wvar s a b := by
  have k₁ : ∑ i ∈ s, a' i*(b i-wmean s a' b)^2 ≤ Real.exp c*∑ i ∈ s, a i*(b i-wmean s a b)^2 := by
    have := sum_center (b := b) h' (wmean s a b)
    have h₃ : 0 ≤ (∑ i ∈ s, a' i)*(wmean s a' b-wmean s a b)^2 := by positivity
    have h₄ : ∑ i ∈ s, a' i*(b i-wmean s a b)^2 ≤ Real.exp c*∑ i ∈ s, a i*(b i-wmean s a b)^2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun i hi => ?_
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (h₁ i hi) (sq_nonneg _)
    linarith
  have k₂ : ∑ i ∈ s, a i ≤ Real.exp c*∑ i ∈ s, a' i := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum h₂
  have k₃ : 0 ≤ ∑ i ∈ s, a i*(b i-wmean s a b)^2 := Finset.sum_nonneg fun i hi => mul_nonneg (ha i hi) (sq_nonneg _)
  rw [wvar,wvar,div_le_iff₀ h']
  calc _ ≤ Real.exp c*∑ i ∈ s, a i*(b i-wmean s a b)^2 := k₁
    _ = Real.exp c*((∑ i ∈ s, a i*(b i-wmean s a b)^2)/∑ i ∈ s, a i)*∑ i ∈ s, a i := by field_simp
    _ ≤ Real.exp c*((∑ i ∈ s, a i*(b i-wmean s a b)^2)/∑ i ∈ s, a i)*(Real.exp c*∑ i ∈ s, a' i) := mul_le_mul_of_nonneg_left k₂ (mul_nonneg (Real.exp_pos _).le (div_nonneg k₃ h.le))
    _ = _ := by rw [two_mul,Real.exp_add]; ring

theorem hasDerivAt_sum (c : ι → ℝ) (t : ℝ) : HasDerivAt (fun t => ∑ i ∈ s, a i*Real.exp (t*b i)*c i) (∑ i ∈ s, a i*Real.exp (t*b i)*(b i*c i)) t := by
  refine HasDerivAt.fun_sum fun i _ => ?_
  have h := (((hasDerivAt_id t).mul_const (b i)).exp.const_mul (a i)).mul_const (c i)
  refine h.congr_deriv ?_
  simp only [id]
  ring

theorem hasDerivAt_log (h : ∀ t : ℝ, 0 < ∑ i ∈ s, a i*Real.exp (t*b i)) (t : ℝ) : HasDerivAt (fun t => Real.log (∑ i ∈ s, a i*Real.exp (t*b i))) (wmean s (fun i => a i*Real.exp (t*b i)) b) t := by
  have h₁ := hasDerivAt_sum (s := s) (a := a) (b := b) (fun _ => 1) t
  simp only [mul_one] at h₁
  exact h₁.log (h t).ne'

theorem hasDerivAt_mean (h : ∀ t : ℝ, 0 < ∑ i ∈ s, a i*Real.exp (t*b i)) (t : ℝ) : HasDerivAt (fun t => wmean s (fun i => a i*Real.exp (t*b i)) b) (wvar s (fun i => a i*Real.exp (t*b i)) b) t := by
  have h₀ := hasDerivAt_sum (s := s) (a := a) (b := b) (fun _ => 1) t
  simp only [mul_one] at h₀
  have h₁ := hasDerivAt_sum (s := s) (a := a) (b := b) b t
  refine (h₁.div h₀ (h t).ne').congr_deriv ?_
  rw [wvar_eq (h t),wmean]
  have := (h t).ne'
  simp only [pow_two]
  field_simp

end Weighted

/-- A lower bound for the second derivative gives a lower bound for the function. -/
theorem le_taylor {f f' f'' : ℝ → ℝ} {l : ℝ} (h : ∀ t, HasDerivAt f (f' t) t)
    (h' : ∀ t, HasDerivAt f' (f'' t) t) (hl : ∀ t ∈ Icc (0 : ℝ) 1, l ≤ f'' t) : f 0+f' 0+l/2 ≤
      f 1 := by
  have h₁ : MonotoneOn (fun t => f' t-l*t) (Icc 0 1) := by
    have hd (t : ℝ) : HasDerivAt (fun t => f' t-l*t) (f'' t-l) t := ((h' t).sub ((hasDerivAt_id t).const_mul l)).congr_deriv (by rw [mul_one])
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 1) (fun t _ => (hd t).continuousAt.continuousWithinAt) (fun t _ => (hd t).differentiableAt.differentiableWithinAt) fun t ht => ?_
    rw [interior_Icc] at ht
    rw [(hd t).deriv]
    exact sub_nonneg.mpr (hl t ⟨ht.1.le,ht.2.le⟩)
  have h₂ : MonotoneOn (fun t => f t-f' 0*t-l/2*t^2) (Icc 0 1) := by
    have hd (t : ℝ) : HasDerivAt (fun t => f t-f' 0*t-l/2*t^2) (f' t-f' 0-l*t) t := (((h t).sub ((hasDerivAt_id t).const_mul (f' 0))).sub (((hasDerivAt_id t).pow 2).const_mul (l/2))).congr_deriv (by simp only [id]; push_cast; ring)
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 1) (fun t _ => (hd t).continuousAt.continuousWithinAt) (fun t _ => (hd t).differentiableAt.differentiableWithinAt) fun t ht => ?_
    rw [interior_Icc] at ht
    rw [(hd t).deriv]
    have h₃ : f' 0-l*0 ≤ f' t-l*t := h₁ ⟨le_rfl,zero_le_one⟩ ⟨ht.1.le,ht.2.le⟩ ht.1.le
    linarith
  have h₃ : f 0-f' 0*0-l/2*0^2 ≤ f 1-f' 0*1-l/2*1^2 := h₂ ⟨le_rfl,zero_le_one⟩ ⟨zero_le_one,le_rfl⟩ zero_le_one
  linarith

theorem taylor_le {f f' f'' : ℝ → ℝ} {u : ℝ} (h : ∀ t, HasDerivAt f (f' t) t)
    (h' : ∀ t, HasDerivAt f' (f'' t) t) (hu : ∀ t ∈ Icc (0 : ℝ) 1, f'' t ≤ u) : f 1 ≤
      f 0+f' 0+u/2 := by
  have := le_taylor (f := fun t => -f t) (f' := fun t => -f' t) (f'' := fun t => -f'' t) (l := -u)
      (fun t => (h t).neg) (fun t => (h' t).neg) fun t ht => neg_le_neg (hu t ht)
  linarith

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {n : ℕ} (d : Fin n → ℝ × Bool) (Z : Fin n → E)

/-- The observations at risk at time x. -/
def risk (x : ℝ) : Finset (Fin n) := by classical exact Finset.univ.filter fun i => x ≤ (d i).1

/-- The observed failures. -/
def fails : Finset (Fin n) := Finset.univ.filter fun i => (d i).2 = true

theorem mem_risk_iff_le_fst {x : ℝ} {i : Fin n} : i ∈ risk d x ↔ x ≤ (d i).1 := by
  classical
  exact Finset.mem_filter.trans (and_iff_right (Finset.mem_univ i))

theorem mem_fails_iff_snd_eq_true {i : Fin n} : i ∈ fails d ↔ (d i).2 = true :=
    Finset.mem_filter.trans (and_iff_right (Finset.mem_univ i))

/-- The relative risk of an observation. -/
def rel (β : E) (i : Fin n) : ℝ := Real.exp (inner ℝ β (Z i))

theorem rel_pos (β : E) (i : Fin n) : 0 < rel Z β i := Real.exp_pos _

/-- The sum of the relative risks of the observations at risk. -/
def total (β : E) (x : ℝ) : ℝ := ∑ i ∈ risk d x, rel Z β i

theorem total_pos (β : E) (i : Fin n) : 0 < total d Z β (d i).1 :=
    Finset.sum_pos (fun j _ => rel_pos Z β j) ⟨i,(mem_risk_iff_le_fst d).mpr le_rfl⟩

theorem rel_le_total (β : E) (i : Fin n) : rel Z β i ≤ total d Z β (d i).1 :=
    Finset.single_le_sum (f := rel Z β) (fun j _ => (rel_pos Z β j).le)
      ((mem_risk_iff_le_fst d).mpr le_rfl)

/-- The logarithm of Cox's partial likelihood. -/
def logPartial (β : E) : ℝ := ∑ i ∈ fails d, (inner ℝ β (Z i)-Real.log (total d Z β (d i).1))

/-- The derivative of the logarithm of the partial likelihood in the direction v. -/
def score (β v : E) : ℝ := ∑ i ∈ fails d, (inner ℝ v (Z i)-wmean (risk d (d i).1) (rel Z β) fun j => inner ℝ v (Z j))

/-- The negative second derivative of the logarithm of the partial likelihood in the direction v. -/
def info (β v : E) : ℝ := ∑ i ∈ fails d, wvar (risk d (d i).1) (rel Z β) fun j => inner ℝ v (Z j)

theorem info_nonneg (β v : E) : 0 ≤ info d Z β v := Finset.sum_nonneg fun _ _ => wvar_nonneg fun j _ => (rel_pos Z β j).le

theorem rel_line_eq (β v : E) (t : ℝ) (i : Fin n) : rel Z (β+t • v) i =
    rel Z β i*Real.exp (t*inner ℝ v (Z i)) := by
  rw [rel,rel,inner_add_left,inner_smul_left,Real.exp_add]
  rfl

theorem hasDerivAt_logPartial (β v : E) (t : ℝ) : HasDerivAt (fun t : ℝ => logPartial d Z (β+t • v)) (score d Z (β+t • v) v) t := by
  refine HasDerivAt.fun_sum fun i _ => ?_
  have hp (t : ℝ) : 0 < ∑ j ∈ risk d (d i).1, rel Z β j*Real.exp (t*inner ℝ v (Z j)) := by
    simp only [← rel_line_eq]
    exact total_pos d Z _ i
  have h₁ := hasDerivAt_log hp t
  have h₂ : HasDerivAt (fun t : ℝ => inner ℝ (β+t • v) (Z i)) (inner ℝ v (Z i)) t := by
    have e (t : ℝ) : inner ℝ (β+t • v) (Z i) = inner ℝ β (Z i)+t*inner ℝ v (Z i) := by
      rw [inner_add_left,inner_smul_left]
      rfl
    simp only [e]
    exact (((hasDerivAt_id t).mul_const _).const_add _).congr_deriv (one_mul _)
  simp only [← rel_line_eq] at h₁
  exact h₂.sub h₁

theorem hasDerivAt_score (β v : E) (t : ℝ) : HasDerivAt (fun t : ℝ => score d Z (β+t • v) v) (-info d Z (β+t • v) v) t := by
  rw [info,← Finset.sum_neg_distrib]
  refine HasDerivAt.fun_sum fun i _ => ?_
  have hp (t : ℝ) : 0 < ∑ j ∈ risk d (d i).1, rel Z β j*Real.exp (t*inner ℝ v (Z j)) := by
    simp only [← rel_line_eq]
    exact total_pos d Z _ i
  have h₁ := hasDerivAt_mean hp t
  simp only [← rel_line_eq] at h₁
  exact h₁.const_sub _

theorem line_zero_eq (β v : E) : β+(0 : ℝ) • v = β := by rw [zero_smul,add_zero]
theorem line_one_eq (β v : E) : β+(1 : ℝ) • v = β+v := by rw [one_smul]

/-- Upper bound of the logarithm of the partial likelihood by its quadratic expansion. -/
theorem logPartial_le {β v : E} {l : ℝ} (hl : ∀ t ∈ Icc (0 : ℝ) 1, l ≤ info d Z (β+t • v) v) : logPartial d Z (β+v) ≤ logPartial d Z β+score d Z β v-l/2 := by
  have := taylor_le (u := -l) (hasDerivAt_logPartial d Z β v) (hasDerivAt_score d Z β v) fun t ht =>
      neg_le_neg (hl t ht)
  simp only [line_zero_eq,line_one_eq] at this
  linarith

theorem le_logPartial {β v : E} {u : ℝ} (hu : ∀ t ∈ Icc (0 : ℝ) 1, info d Z (β+t • v) v ≤ u) : logPartial d Z β+score d Z β v-u/2 ≤ logPartial d Z (β+v) := by
  have := le_taylor (l := -u) (hasDerivAt_logPartial d Z β v) (hasDerivAt_score d Z β v) fun t ht =>
      neg_le_neg (hu t ht)
  simp only [line_zero_eq,line_one_eq] at this
  linarith

variable {Z} {K : ℝ}

theorem rel_le_exp_norm (hZ : ∀ i, ‖Z i‖ ≤ K) (β β' : E) (i : Fin n) : rel Z β' i ≤
    Real.exp (K*‖β'-β‖)*rel Z β i := by
  rw [rel,rel,← Real.exp_add,Real.exp_le_exp]
  have h₁ : inner ℝ (β'-β) (Z i) ≤ K*‖β'-β‖ := (real_inner_le_norm _ _).trans ((mul_le_mul_of_nonneg_left (hZ i) (norm_nonneg _)).trans_eq (mul_comm _ _))
  rw [inner_sub_left] at h₁
  linarith

theorem total_le_exp_norm (hZ : ∀ i, ‖Z i‖ ≤ K) (β β' : E) (x : ℝ) : total d Z β' x ≤
    Real.exp (K*‖β'-β‖)*total d Z β x := by
  rw [total,total,Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ => rel_le_exp_norm hZ β β' i

/-- The second derivatives at two parameters differ by at most a factor. -/
theorem info_le_exp (hZ : ∀ i, ‖Z i‖ ≤ K) (β β' v : E) : info d Z β' v ≤
    Real.exp (2*(K*‖β'-β‖))*info d Z β v := by
  rw [info,info,Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => wvar_le_exp (fun j _ => (rel_pos Z β j).le)
      (total_pos d Z β i) (total_pos d Z β' i) (fun j _ => rel_le_exp_norm hZ β β' j) fun j _ => ?_
  have := rel_le_exp_norm hZ β' β j
  rwa [norm_sub_rev] at this

/-- The derivative is linear in the direction. -/
theorem score_smul (β v : E) (c : ℝ) : score d Z β (c • v) = c*score d Z β v := by
  rw [score,score,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have e (j : Fin n) : inner ℝ (c • v) (Z j) = c*inner ℝ v (Z j) := by
    rw [inner_smul_left]
    rfl
  simp only [e,wmean]
  rw [mul_sub,← mul_div_assoc,Finset.mul_sum]
  congr 2
  exact Finset.sum_congr rfl fun j _ => by ring

theorem info_smul (β v : E) (c : ℝ) : info d Z β (c • v) = c^2*info d Z β v := by
  rw [info,info,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have e (j : Fin n) : inner ℝ (c • v) (Z j) = c*inner ℝ v (Z j) := by
    rw [inner_smul_left]
    rfl
  have e₁ : wmean (risk d (d i).1) (rel Z β) (fun j => inner ℝ (c • v) (Z j)) = c*wmean (risk d (d i).1) (rel Z β) fun j => inner ℝ v (Z j) := by
    simp only [e,wmean]
    rw [← mul_div_assoc,Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [wvar,wvar,e₁,← mul_div_assoc,Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [e]
  ring

end NonparametricBayes.PartialLikelihood
end
