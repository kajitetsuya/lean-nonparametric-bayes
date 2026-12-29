/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Survival.CoxPairing

/-! # The Gaussian form of the change of the log likelihood of the Cox model
Ning and Castillo, arXiv:2205.12489v3, Section 3.2, pp. 11 and 12 of the PDF. For a parameter close to the true one, √n times the LAN inner product of the difference of the parameters with a direction, minus the score of the direction, is the change of the log likelihood along the direction plus half of the squared LAN norm, up to a small error.
-/
@[expose] public section
noncomputable section
open MeasureTheory Set
namespace NonparametricBayes.CoxFunctional
open HazardExpansion HazardLaplace CoxExpansion CoxPairing

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {n : ℕ}
variable {ν : Measure ℝ} {d : Fin n → ℝ × Bool × V} {θ θ₀ a : V} {l l₀ g : ℝ → ℝ} {B c δ ε K κ : ℝ} {M : Moments V}

/-- A bound for the factor exp⟨θ,z⟩ near θ₀. -/
def linkBound (θ₀ : V) (c : ℝ) : ℝ := Real.exp (‖θ₀‖*c)*Real.exp c

theorem link_le_linkBound (hc : 0 ≤ c) {z : V} (hz : ‖z‖ ≤ c) (hu : ‖θ-θ₀‖ ≤ ε) (hε : ε ≤ 1) :
    link θ z ≤ linkBound θ₀ c := by
  have h₁ : ‖θ‖ ≤ ‖θ₀‖+1 := by
    have := norm_add_le θ₀ (θ-θ₀)
    rw [add_sub_cancel] at this
    linarith
  refine (link_le hz θ).trans ?_
  rw [linkBound,← Real.exp_add]
  refine Real.exp_le_exp.mpr ?_
  have := mul_le_mul_of_nonneg_right h₁ hc
  linarith

/-- The error of the quadratic term. -/
def quadraticError (n : ℕ) (θ₀ a : V) (c B δ ε I₀ t : ℝ) : ℝ :=
  linkBound θ₀ c*(abs t^3*(‖a‖*c+B)^3*Real.exp (abs t*(‖a‖*c+B)/√(n : ℝ))/√(n : ℝ))*(I₀+1)+t^2/2*((‖a‖*c+B)^2*(ε*(linkBound θ₀ c*((c+1)+(c^2+c)*I₀)))+δ/√(n : ℝ)*((‖a‖+B)^2*I₀))

/-- The difference of the hazard rates. -/
theorem abs_link_le_linkBound (hc : 0 ≤ c) {z : V} (hz : ‖z‖ ≤ c) (hu : ‖θ-θ₀‖ ≤ ε) (hε : ε ≤ 1)
    {y y₀ : ℝ} (hy₀ : 0 ≤ y₀) : |link θ z*y-link θ₀ z*y₀| ≤
      linkBound θ₀ c*((c+1)*|y-y₀|+ε*(c^2+c)*y₀) := by
  have hε₀ : 0 ≤ ε := (norm_nonneg _).trans hu
  have h₁ := abs_link_le_exp hc hz hu hε (y := y) hy₀
  have hv : |inner ℝ (θ-θ₀) z| ≤ ε*c := (abs_real_inner_le_norm _ z).trans (mul_le_mul hu hz (norm_nonneg _) hε₀)
  have hE := Real.one_le_exp hc
  have hW := Real.exp_nonneg (‖θ₀‖*c)
  have h₂ : |link θ₀ z*((y-y₀)+y₀*inner ℝ (θ-θ₀) z)| ≤ Real.exp (‖θ₀‖*c)*(|y-y₀|+y₀*(ε*c)) := by
    rw [abs_mul,abs_of_pos (link_pos _ _)]
    refine mul_le_mul (link_le hz θ₀) ((abs_add_le _ _).trans (add_le_add le_rfl ?_)) (abs_nonneg _) hW
    rw [abs_mul,abs_of_nonneg hy₀]
    exact mul_le_mul_of_nonneg_left hv hy₀
  have h₃ : |link θ z*y-link θ₀ z*y₀| ≤ Real.exp (‖θ₀‖*c)*(ε*c*Real.exp c*|y-y₀|+(ε*c)^2*Real.exp c*y₀)+Real.exp (‖θ₀‖*c)*(|y-y₀|+y₀*(ε*c)) := by
    have := abs_add_le ((link θ z*y-link θ₀ z*y₀)-link θ₀ z*((y-y₀)+y₀*inner ℝ (θ-θ₀) z)) (link θ₀ z*((y-y₀)+y₀*inner ℝ (θ-θ₀) z))
    rw [sub_add_cancel] at this
    linarith
  refine h₃.trans ?_
  rw [← mul_add]
  refine (mul_le_mul_of_nonneg_left (c := Real.exp c*((c+1)*|y-y₀|+ε*(c^2+c)*y₀)) ?_ hW).trans_eq (by rw [linkBound]; ring)
  have k₀ := abs_nonneg (y-y₀)
  have p₁ : ε*c*Real.exp c*|y-y₀| ≤ Real.exp c*(c*|y-y₀|) := by
    have := mul_le_mul_of_nonneg_right hε (by positivity : 0 ≤ c*Real.exp c*|y-y₀|)
    linarith
  have p₂ : |y-y₀| ≤ Real.exp c*|y-y₀| := le_mul_of_one_le_left k₀ hE
  have p₃ : (ε*c)^2*Real.exp c*y₀ ≤ Real.exp c*(ε*c^2*y₀) := by
    have := mul_le_mul_of_nonneg_right hε (by positivity : 0 ≤ ε*c^2*Real.exp c*y₀)
    linarith
  have p₄ : y₀*(ε*c) ≤ Real.exp c*(ε*c*y₀) := by
    have := le_mul_of_one_le_left (by positivity : 0 ≤ ε*c*y₀) hE
    linarith
  linarith

/-- The scaled remainder for one argument. -/
theorem scaled_rest_le (hn : 0 < n) {D x : ℝ} (hx : |x| ≤ D) (t : ℝ) : n*rest (t/√(n : ℝ)*x) ≤
    t^2*Real.exp (abs t*D/√(n : ℝ))*x^2 ∧ |n*rest (t/√(n : ℝ)*x)-t^2/2*x^2| ≤
      abs t^3*D^3*Real.exp (abs t*D/√(n : ℝ))/√(n : ℝ) := by
  have hr : 0 < √(n : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)
  have hq : √(n : ℝ)^2 = n := Real.sq_sqrt (Nat.cast_nonneg n)
  have hD : 0 ≤ D := (abs_nonneg _).trans hx
  have hu : |t/√(n : ℝ)*x| ≤ abs t*D/√(n : ℝ) := by
    rw [abs_mul,abs_div,abs_of_pos hr,div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hx (abs_nonneg t)) hr.le
  have e : (n : ℝ)*(t/√(n : ℝ)*x)^2 = t^2*x^2 := by
    rw [mul_pow,div_pow,hq]
    have : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
    field_simp
  constructor
  · calc (n : ℝ)*rest (t/√(n : ℝ)*x) ≤ n*((t/√(n : ℝ)*x)^2*Real.exp (abs t*D/√(n : ℝ))) := mul_le_mul_of_nonneg_left ((rest_le _).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hu) (sq_nonneg _))) (Nat.cast_nonneg n)
      _ = n*(t/√(n : ℝ)*x)^2*Real.exp (abs t*D/√(n : ℝ)) := by ring
      _ = _ := by rw [e]; ring
  · have e₂ : n*rest (t/√(n : ℝ)*x)-t^2/2*x^2 = n*(rest (t/√(n : ℝ)*x)-(t/√(n : ℝ)*x)^2/2) := by linarith
    rw [e₂,abs_mul,Nat.abs_cast]
    calc (n : ℝ)*|rest (t/√(n : ℝ)*x)-(t/√(n : ℝ)*x)^2/2| ≤ n*((abs t*D/√(n : ℝ))^3*Real.exp (abs t*D/√(n : ℝ))) := by
          refine mul_le_mul_of_nonneg_left
              ((abs_rest_le _).trans
                (mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) hu 3) (Real.exp_le_exp.mpr hu)
                  (Real.exp_nonneg _) ?_)) (Nat.cast_nonneg n)
          exact pow_nonneg (div_nonneg (mul_nonneg (abs_nonneg _) hD) hr.le) 3
      _ = √(n : ℝ)^2*((abs t*D/√(n : ℝ))^3*Real.exp (abs t*D/√(n : ℝ))) := by rw [hq]
      _ = _ := by field_simp

theorem measurable_rest {f : ℝ → ℝ} (hf : Measurable f) : Measurable fun x => rest (f x) := by
  unfold rest
  exact ((Real.measurable_exp.comp hf.neg).sub_const 1).add hf

omit [NormedAddCommGroup V] [InnerProductSpace ℝ V] in
theorem riskMean_const_mul (r : ℝ) (f : V → ℝ → ℝ) : riskMean ν d (fun z x => r*f z x) = r*riskMean ν d f := by
  simp only [riskMean,integral_const_mul]
  rw [← Finset.mul_sum,mul_div_assoc]

/-- The remainder is integrable. -/
theorem integrable_rest (hn : 0 < n) (hl : Integrable l ν) (hg : Measurable g) (hB : ∀ x, |g x| ≤ B) (t : ℝ) (z : V) : Integrable (fun x => link θ z*l x*(n*rest (t/√(n : ℝ)*joint a g z x))) ν := by
  have mj := measurable_joint hg a z
  refine integrable_mul (B := t^2*Real.exp (abs t*(‖a‖*‖z‖+B)/√(n : ℝ))*(‖a‖*‖z‖+B)^2) (hl.const_mul _) ((measurable_rest (mj.const_mul _)).const_mul _) fun x => ?_
  have hj := abs_joint_le hB a z x
  rw [abs_of_nonneg (mul_nonneg (Nat.cast_nonneg n) (rest_nonneg _))]
  refine (scaled_rest_le hn hj t).1.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  rw [← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) hj 2

/-- The quadratic term is close to half of the squared LAN norm. -/
theorem abs_riskMean_le_quadraticError (hn : 0 < n) (hc : 0 ≤ c) (hz : ∀ i, ‖(d i).2.2‖ ≤ c)
    (hM : M.Bounded K) (hd : Close θ₀ d M δ) (hδ : 0 ≤ δ) (hl : Integrable l ν) (hp : ∀ x, 0 ≤ l x)
      (hl₀ : Integrable l₀ ν) (hp₀ : ∀ x, 0 ≤ l₀ x) (hg : Measurable g) (hB : ∀ x, |g x| ≤ B)
        (hu : ‖θ-θ₀‖ ≤ ε) (hε : ε ≤ 1) (h₁ : ∫ x, |l x-l₀ x| ∂ν ≤ ε) (t : ℝ) :
    |n*riskMean ν d (fun z x => link θ z*l x*rest (t/√(n : ℝ)*joint a g z x))-t^2/2*information ν l₀ M a g| ≤ quadraticError n θ₀ a c B δ ε (∫ x, l₀ x ∂ν) t := by
  have hr : 0 < √(n : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)
  have hB₀ : 0 ≤ B := (abs_nonneg _).trans (hB 0)
  have hε₀ : 0 ≤ ε := (norm_nonneg _).trans hu
  have hI₀ : 0 ≤ ∫ x, l₀ x ∂ν := integral_nonneg hp₀
  have hW : 0 ≤ linkBound θ₀ c := mul_nonneg (Real.exp_nonneg _) (Real.exp_nonneg _)
  have i₀ : Integrable (fun x => l x-l₀ x) ν := hl.sub hl₀
  have hI : ∫ x, l x ∂ν ≤ ∫ x, l₀ x ∂ν+1 := by
    have h₂ : ∫ x, l x ∂ν-∫ x, l₀ x ∂ν ≤ ∫ x, |l x-l₀ x| ∂ν := by
      rw [← integral_sub hl hl₀]
      exact integral_mono i₀ i₀.abs fun x => le_abs_self _
    linarith
  set D : ℝ := ‖a‖*c+B
  have hD : 0 ≤ D := by positivity
  have mj (z : V) := measurable_joint hg a z
  have bj (z : V) := abs_joint_le hB a z
  have bd (i : Fin n) (x : ℝ) : |joint a g (d i).2.2 x| ≤ D := (bj _ x).trans (add_le_add (mul_le_mul_of_nonneg_left (hz i) (norm_nonneg a)) le_rfl)
  have bs (i : Fin n) (x : ℝ) : joint a g (d i).2.2 x^2 ≤ D^2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (bd i x) 2
  have sq (z : V) (x : ℝ) : |joint a g z x^2| ≤ (‖a‖*‖z‖+B)^2 := by
    rw [abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) (bj z x) 2
  -- the three functions
  have f₁ (z : V) : Integrable (fun x => link θ z*l x*(n*rest (t/√(n : ℝ)*joint a g z x))) ν := integrable_rest hn hl hg hB t z
  have f₂ (z : V) : Integrable (fun x => t^2/2*(link θ z*l x*joint a g z x^2)) ν := (integrable_mul (hl.const_mul _) ((mj z).pow_const 2) (sq z)).const_mul _
  have f₃ (z : V) : Integrable (fun x => t^2/2*(link θ₀ z*l₀ x*joint a g z x^2)) ν := (integrable_mul (hl₀.const_mul _) ((mj z).pow_const 2) (sq z)).const_mul _
  set T : ℝ := abs t^3*D^3*Real.exp (abs t*D/√(n : ℝ))/√(n : ℝ)
  have hT : 0 ≤ T := by positivity
  have s₁ : |riskMean ν d (fun z x => link θ z*l x*(n*rest (t/√(n : ℝ)*joint a g z x)))-riskMean ν d (fun z x => t^2/2*(link θ z*l x*joint a g z x^2))| ≤ ∫ x, linkBound θ₀ c*T*l x ∂ν := by
    refine riskMean_sub_le hn f₁ f₂ (hl.const_mul _) fun i x => ?_
    rw [show link θ (d i).2.2*l x*(n*rest (t/√(n : ℝ)*joint a g (d i).2.2 x))-t^2/2*(link θ (d i).2.2*l x*joint a g (d i).2.2 x^2) = link θ (d i).2.2*l x*(n*rest (t/√(n : ℝ)*joint a g (d i).2.2 x)-t^2/2*joint a g (d i).2.2 x^2) by ring,abs_mul,abs_of_nonneg (mul_nonneg (link_pos _ _).le (hp x))]
    calc link θ (d i).2.2*l x*|n*rest (t/√(n : ℝ)*joint a g (d i).2.2 x)-t^2/2*joint a g (d i).2.2
           x^2| ≤ linkBound θ₀ c*l x*T :=
             mul_le_mul (mul_le_mul_of_nonneg_right (link_le_linkBound hc (hz i) hu hε) (hp x))
               (scaled_rest_le hn (bd i x) t).2 (abs_nonneg _) (mul_nonneg hW (hp x))
      _ = _ := by ring
  have s₂ : |riskMean ν d (fun z x => t^2/2*(link θ z*l x*joint a g z x^2))-riskMean ν d (fun z x => t^2/2*(link θ₀ z*l₀ x*joint a g z x^2))| ≤ ∫ x, t^2/2*D^2*(linkBound θ₀ c*((c+1)*|l x-l₀ x|+ε*(c^2+c)*l₀ x)) ∂ν := by
    refine riskMean_sub_le hn f₂ f₃ ((((i₀.abs.const_mul _).add (hl₀.const_mul _)).const_mul _).const_mul _) fun i x => ?_
    rw [show t^2/2*(link θ (d i).2.2*l x*joint a g (d i).2.2 x^2)-t^2/2*(link θ₀ (d i).2.2*l₀ x*joint a g (d i).2.2 x^2) = t^2/2*joint a g (d i).2.2 x^2*(link θ (d i).2.2*l x-link θ₀ (d i).2.2*l₀ x) by ring,abs_mul,abs_of_nonneg (by positivity : 0 ≤ t^2/2*joint a g (d i).2.2 x^2)]
    exact mul_le_mul (mul_le_mul_of_nonneg_left (bs i x) (by positivity))
        (abs_link_le_linkBound hc (hz i) hu hε (hp₀ x)) (abs_nonneg _) (by positivity)
  -- the integrals of the bounds
  have v₁ : ∫ x, linkBound θ₀ c*T*l x ∂ν ≤ linkBound θ₀ c*T*(∫ x, l₀ x ∂ν+1) := by
    rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left hI (by positivity)
  have v₂ : ∫ x, t^2/2*D^2*(linkBound θ₀ c*((c+1)*|l x-l₀ x|+ε*(c^2+c)*l₀ x)) ∂ν ≤ t^2/2*(D^2*(ε*(linkBound θ₀ c*((c+1)+(c^2+c)*∫ x, l₀ x ∂ν)))) := by
    rw [integral_const_mul,integral_const_mul,integral_add (i₀.abs.const_mul _) (hl₀.const_mul _),integral_const_mul,integral_const_mul]
    calc t^2/2*D^2*(linkBound θ₀ c*((c+1)*∫ x, |l x-l₀ x| ∂ν+ε*(c^2+c)*∫ x, l₀ x ∂ν)) ≤ t^2/2*D^2*(linkBound θ₀ c*((c+1)*ε+ε*(c^2+c)*∫ x, l₀ x ∂ν)) := by gcongr
      _ = _ := by ring
  -- the averages of the data
  have k₂ : Integrable (fun x => l₀ x*g x) ν := integrable_mul hl₀ hg hB
  have e₃ : riskMean ν d (fun z x => t^2/2*(link θ₀ z*l₀ x*joint a g z x^2)) = t^2/2*pairing ν l₀ (sample θ₀ d) a (fun x => l₀ x*g x) a g := by
    rw [riskMean_const_mul,← riskMean_eq_pairing (a := a) (u := a) hn hc hz k₂ hl₀ hg hB]
    congr 2
    funext z x
    rw [joint]
    ring
  have s₃ := pairing_close_le (a := a) (u := a) hn hc hz hM hd k₂ hl₀ hp₀ hg hB
  have v₃ : |pairing ν l₀ (sample θ₀ d) a (fun x => l₀ x*g x) a g-information ν l₀ M a g| ≤ δ/√(n : ℝ)*((‖a‖+B)^2*∫ x, l₀ x ∂ν) := by
    have h₂ : ∫ x, |l₀ x*g x| ∂ν ≤ B*∫ x, l₀ x ∂ν := by
      rw [← integral_const_mul]
      refine integral_mono k₂.abs (hl₀.const_mul _) fun x => ?_
      change |l₀ x*g x| ≤ B*l₀ x
      rw [abs_mul,abs_of_nonneg (hp₀ x),mul_comm]
      exact mul_le_mul_of_nonneg_right (hB x) (hp₀ x)
    rw [div_mul_eq_mul_div,le_div_iff₀ hr,mul_comm]
    refine s₃.trans ?_
    have h₃ := (mass_le k₂.abs (fun x => abs_nonneg _) hg hB ‖a‖).trans (mul_le_mul_of_nonneg_left h₂ (by positivity : 0 ≤ ‖a‖+B))
    have h₄ := mul_le_mul_of_nonneg_left (mass_le hl₀ hp₀ hg hB ‖a‖) (norm_nonneg a)
    have h₅ := mul_le_mul_of_nonneg_left (add_le_add h₃ h₄) hδ
    linarith
  have e₁ : n*riskMean ν d (fun z x => link θ z*l x*rest (t/√(n : ℝ)*joint a g z x)) = riskMean ν d (fun z x => link θ z*l x*(n*rest (t/√(n : ℝ)*joint a g z x))) := by
    rw [← riskMean_const_mul]
    congr 1
    funext z x
    ring
  rw [e₁]
  rw [e₃] at s₂
  have v₄ := mul_le_mul_of_nonneg_left v₃ (by positivity : 0 ≤ t^2/2)
  set X₁ := riskMean ν d (fun z x => link θ z*l x*(n*rest (t/√(n : ℝ)*joint a g z x)))
  set X₂ := riskMean ν d (fun z x => t^2/2*(link θ z*l x*joint a g z x^2))
  set Y := pairing ν l₀ (sample θ₀ d) a (fun x => l₀ x*g x) a g
  have e₂ : X₁-t^2/2*information ν l₀ M a g = (X₁-X₂)+(X₂-t^2/2*Y)+t^2/2*(Y-information ν l₀ M a g) := by ring
  rw [e₂]
  refine (abs_add_three _ _ _).trans ?_
  rw [abs_mul (t^2/2),abs_of_nonneg (by positivity : 0 ≤ t^2/2),quadraticError]
  linarith

/-- An upper bound for the quadratic term. -/
theorem quadratic_le (hn : 0 < n) (hc : 0 ≤ c) (hz : ∀ i, ‖(d i).2.2‖ ≤ c) (hl : Integrable l ν) (hp : ∀ x, 0 ≤ l x) (hg : Measurable g) (hB : ∀ x, |g x| ≤ B) (hu : ‖θ-θ₀‖ ≤ ε) (hε : ε ≤ 1) (t : ℝ) :
    n*riskMean ν d (fun z x => link θ z*l x*rest (t/√(n : ℝ)*joint a g z x)) ≤ t^2*Real.exp (abs t*(‖a‖*c+B)/√(n : ℝ))*(linkBound θ₀ c*(2*(‖a‖*c)^2*(∫ x, l x ∂ν)+2*∫ x, l x*g x^2 ∂ν)) := by
  have hW : 0 ≤ linkBound θ₀ c := mul_nonneg (Real.exp_nonneg _) (Real.exp_nonneg _)
  have i₂ : Integrable (fun x => l x*g x^2) ν := integrable_mul (B := B^2) hl (hg.pow_const 2) fun x => by
    rw [abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) (hB x) 2
  set E : ℝ := t^2*Real.exp (abs t*(‖a‖*c+B)/√(n : ℝ))
  have hE : 0 ≤ E := by positivity
  rw [← riskMean_const_mul]
  refine (le_abs_self _).trans ((riskMean_le hn (F := fun x => E*(linkBound θ₀ c*(2*(‖a‖*c)^2*l x+2*(l x*g x^2)))) ((((hl.const_mul _).add (i₂.const_mul _)).const_mul _).const_mul _) fun i x => ?_).trans (le_of_eq ?_))
  · have bi : |inner ℝ a (d i).2.2| ≤ ‖a‖*c := (abs_real_inner_le_norm a _).trans (mul_le_mul_of_nonneg_left (hz i) (norm_nonneg a))
    have bd : |joint a g (d i).2.2 x| ≤ ‖a‖*c+B := (abs_add_le _ _).trans (add_le_add bi (hB x))
    have h₁ : joint a g (d i).2.2 x^2 ≤ 2*(‖a‖*c)^2+2*g x^2 := by
      have h₂ : inner ℝ a (d i).2.2^2 ≤ (‖a‖*c)^2 := by
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) bi 2
      rw [joint]
      nlinarith [sq_nonneg (inner ℝ a (d i).2.2-g x)]
    have hlw : 0 ≤ link θ (d i).2.2*l x := mul_nonneg (link_pos _ _).le (hp x)
    have h₀ : 0 ≤ (n : ℝ)*(link θ (d i).2.2*l x*rest (t/√(n : ℝ)*joint a g (d i).2.2 x)) := mul_nonneg (Nat.cast_nonneg n) (mul_nonneg hlw (rest_nonneg _))
    rw [abs_of_nonneg h₀]
    calc (n : ℝ)*(link θ (d i).2.2*l x*rest (t/√(n : ℝ)*joint a g (d i).2.2 x)) = link θ (d i).2.2*l x*(n*rest (t/√(n : ℝ)*joint a g (d i).2.2 x)) := by ring
      _ ≤ linkBound θ₀ c*l x*(E*(2*(‖a‖*c)^2+2*g x^2)) :=
        mul_le_mul (mul_le_mul_of_nonneg_right (link_le_linkBound hc (hz i) hu hε) (hp x))
          ((scaled_rest_le hn bd t).1.trans (mul_le_mul_of_nonneg_left h₁ hE))
            (mul_nonneg (Nat.cast_nonneg n) (rest_nonneg _)) (mul_nonneg hW (hp x))
      _ = _ := by ring
  · rw [integral_const_mul,integral_const_mul,integral_add (hl.const_mul _) (i₂.const_mul _),integral_const_mul,integral_const_mul]

/-- The centered functional T(θ-θ₀,λ-λ₀), where the value T is given. -/
def centered (ν : Measure ℝ) (θ₀ : V) (l₀ : ℝ → ℝ) (d : Fin n → ℝ × Bool × V) (a : V) (g : ℝ → ℝ) (T : ℝ) : ℝ := √(n : ℝ)*T-coxScore ν θ₀ l₀ d a g

/-- The Gaussian form, for a functional within κ of the LAN inner product with the direction. -/
theorem abs_centered_le (hn : 0 < n) (hc : 0 ≤ c) (hz : ∀ i, ‖(d i).2.2‖ ≤ c) (hM : M.Bounded K)
    (hd : Close θ₀ d M δ) (hδ : 0 ≤ δ) (hl : Integrable l ν) (hp : ∀ x, 0 < l x)
      (hl₀ : Integrable l₀ ν) (hp₀ : ∀ x, 0 ≤ l₀ x) (hg : Measurable g) (hB : ∀ x, |g x| ≤ B)
        (hu : ‖θ-θ₀‖ ≤ ε) (hε : ε ≤ 1) (h₁ : ∫ x, |l x-l₀ x| ∂ν ≤ ε) {T : ℝ}
          (hT : |T-pairing ν l₀ M (θ-θ₀) (fun x => l x-l₀ x) a g| ≤ κ) (t : ℝ) :
    |t*centered ν θ₀ l₀ d a g T+coxLik ν d θ l-coxLik ν d (θ-(t/√(n : ℝ)) • a) (tilt l g (t/√(n : ℝ)))-t^2/2*information ν l₀ M a g| ≤ abs t*(√(n : ℝ)*κ+linearError n θ₀ c δ ε (mass ν (‖a‖*(1+c)) g fun x => |l x-l₀ x|) (mass ν (‖a‖*(1+c)) g l₀))+quadraticError n θ₀ a c B δ ε (∫ x, l₀ x ∂ν) t := by
  have hr := Real.sqrt_nonneg (n : ℝ)
  have e₁ :=
      coxLik_sub_coxLik_eq_coxScore (d := d) (θ := θ) (θ₀ := θ₀) (a := a) hn hl hp hl₀ hg hB t
  have e₂ := abs_le_linearError (a := a) hn hc hz hM hd hδ hl hl₀ hp₀ hg hB hu hε
  have e₃ :=
      abs_riskMean_le_quadraticError (a := a) hn hc hz hM hd hδ hl (fun x => (hp x).le) hl₀ hp₀ hg
        hB hu hε h₁ t
  set X := riskMean ν d (fun z x => (link θ z*l x-link θ₀ z*l₀ x)*joint a g z x)
  set Y := riskMean ν d (fun z x => link θ z*l x*rest (t/√(n : ℝ)*joint a g z x))
  set Q := pairing ν l₀ M (θ-θ₀) (fun x => l x-l₀ x) a g
  have e₄ : t*centered ν θ₀ l₀ d a g T+coxLik ν d θ l-coxLik ν d (θ-(t/√(n : ℝ)) • a) (tilt l g (t/√(n : ℝ)))-t^2/2*information ν l₀ M a g = t*(√(n : ℝ)*(T-Q)-(√(n : ℝ)*X-√(n : ℝ)*Q))+(n*Y-t^2/2*information ν l₀ M a g) := by
    rw [centered]
    linarith
  rw [e₄]
  refine (abs_add_le _ _).trans (add_le_add ?_ e₃)
  rw [abs_mul]
  refine mul_le_mul_of_nonneg_left ((abs_sub _ _).trans (add_le_add ?_ e₂)) (abs_nonneg t)
  rw [abs_mul,abs_of_nonneg hr]
  exact mul_le_mul_of_nonneg_left hT hr

/-- The upper bound for the exponent. -/
theorem cox_le (hn : 0 < n) (hc : 0 ≤ c) (hz : ∀ i, ‖(d i).2.2‖ ≤ c) (hM : M.Bounded K) (hd : Close θ₀ d M δ) (hδ : 0 ≤ δ) (hl : Integrable l ν) (hp : ∀ x, 0 < l x) (hl₀ : Integrable l₀ ν) (hp₀ : ∀ x, 0 ≤ l₀ x) (hg : Measurable g) (hB : ∀ x, |g x| ≤ B) (hu : ‖θ-θ₀‖ ≤ ε) (hε : ε ≤ 1) {T : ℝ} (hT : |T-pairing ν l₀ M (θ-θ₀) (fun x => l x-l₀ x) a g| ≤ κ) (t : ℝ) :
    t*centered ν θ₀ l₀ d a g T+coxLik ν d θ l ≤ coxLik ν d (θ-(t/√(n : ℝ)) • a) (tilt l g (t/√(n : ℝ)))+(abs t*(√(n : ℝ)*κ+linearError n θ₀ c δ ε (mass ν (‖a‖*(1+c)) g fun x => |l x-l₀ x|) (mass ν (‖a‖*(1+c)) g l₀))+t^2*Real.exp (abs t*(‖a‖*c+B)/√(n : ℝ))*(linkBound θ₀ c*(2*(‖a‖*c)^2*(∫ x, l x ∂ν)+2*∫ x, l x*g x^2 ∂ν))) := by
  have hr := Real.sqrt_nonneg (n : ℝ)
  have e₁ :=
      coxLik_sub_coxLik_eq_coxScore (d := d) (θ := θ) (θ₀ := θ₀) (a := a) hn hl hp hl₀ hg hB t
  have e₂ := abs_le_linearError (a := a) hn hc hz hM hd hδ hl hl₀ hp₀ hg hB hu hε
  have e₃ := quadratic_le (d := d) (a := a) hn hc hz hl (fun x => (hp x).le) hg hB hu hε t
  set X := riskMean ν d (fun z x => (link θ z*l x-link θ₀ z*l₀ x)*joint a g z x)
  set Q := pairing ν l₀ M (θ-θ₀) (fun x => l x-l₀ x) a g
  have e₅ : t*(√(n : ℝ)*(T-Q)-(√(n : ℝ)*X-√(n : ℝ)*Q)) ≤ abs t*(√(n : ℝ)*κ+linearError n θ₀ c δ ε (mass ν (‖a‖*(1+c)) g fun x => |l x-l₀ x|) (mass ν (‖a‖*(1+c)) g l₀)) := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    refine mul_le_mul_of_nonneg_left ((abs_sub _ _).trans (add_le_add ?_ e₂)) (abs_nonneg t)
    rw [abs_mul,abs_of_nonneg hr]
    exact mul_le_mul_of_nonneg_left hT hr
  rw [centered]
  linarith

end NonparametricBayes.CoxFunctional
end
