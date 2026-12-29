/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Survival.CoxExpansion

/-! # The LAN inner product of the Cox model
Ning and Castillo, arXiv:2205.12489v3, (3)–(7), pp. 7 and 8 of the PDF. The averages over the risk sets of 1, of the covariate, and of its square, each with the weight exp⟨θ₀,z⟩, have limits M₀, M₁, and M₂. The integral of the difference of the hazard rates is close to a bilinear form of the difference of the parameters and the direction. The error has the size of the squared distance of the parameters times √n, plus the distance times the error of the averages.
-/
@[expose] public section
noncomputable section
open MeasureTheory Set
namespace NonparametricBayes.CoxPairing
open HazardExpansion HazardLaplace CoxExpansion

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {n : ℕ}

/-- The average of a function of the covariates over the observations at risk. -/
def weightedRisk (d : Fin n → ℝ × Bool × V) (q : V → ℝ) (x : ℝ) : ℝ := (∑ i, if x ≤ (d i).1 then q (d i).2.2 else 0)/n

/-- The limits of the averages over the risk sets, as functions of the time and the directions. -/
structure Moments (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℝ V] where
  zero : ℝ → ℝ
  one : V → ℝ → ℝ
  two : V → V → ℝ → ℝ

/-- The averages of the data. -/
def sample (θ₀ : V) (d : Fin n → ℝ × Bool × V) : Moments V :=
  ⟨weightedRisk d (link θ₀),fun v => weightedRisk d fun z => link θ₀ z*inner ℝ v z,fun u v => weightedRisk d fun z => link θ₀ z*(inner ℝ u z*inner ℝ v z)⟩

/-- Measurable limits with a bound. -/
structure Moments.Bounded (M : Moments V) (K : ℝ) : Prop where
  zero_measurable : Measurable M.zero
  one_measurable : ∀ v, Measurable (M.one v)
  two_measurable : ∀ u v, Measurable (M.two u v)
  zero_le : ∀ x, |M.zero x| ≤ K
  one_le : ∀ v x, |M.one v x| ≤ K*‖v‖
  two_le : ∀ u v x, |M.two u v x| ≤ K*(‖u‖*‖v‖)

/-- The averages of the data are within δ/√n of the limits. -/
structure Close (θ₀ : V) (d : Fin n → ℝ × Bool × V) (M : Moments V) (δ : ℝ) : Prop where
  zero : ∀ x, √(n : ℝ)*|(sample θ₀ d).zero x-M.zero x| ≤ δ
  one : ∀ v x, √(n : ℝ)*|(sample θ₀ d).one v x-M.one v x| ≤ δ*‖v‖
  two : ∀ u v x, √(n : ℝ)*|(sample θ₀ d).two u v x-M.two u v x| ≤ δ*(‖u‖*‖v‖)

/-- The bilinear form of a difference (u,k) of the parameters and a direction (a,g). -/
def pairing (ν : Measure ℝ) (l₀ : ℝ → ℝ) (M : Moments V) (u : V) (k : ℝ → ℝ) (a : V) (g : ℝ → ℝ) : ℝ :=
  ∫ x, k x*(M.one a x+g x*M.zero x) ∂ν+∫ x, l₀ x*(M.two u a x+g x*M.one u x) ∂ν

/-- The squared LAN norm of a direction. -/
def information (ν : Measure ℝ) (l₀ : ℝ → ℝ) (M : Moments V) (a : V) (g : ℝ → ℝ) : ℝ := pairing ν l₀ M a (fun x => l₀ x*g x) a g

/-- The integral of the size of a direction against a function f. -/
def mass (ν : Measure ℝ) (r : ℝ) (g f : ℝ → ℝ) : ℝ := ∫ x, f x*(r+|g x|) ∂ν

variable {ν : Measure ℝ} {d : Fin n → ℝ × Bool × V} {θ θ₀ a u : V} {l l₀ g k : ℝ → ℝ} {B c δ ε K : ℝ} {M : Moments V}

theorem integrable_size (hk : Integrable k ν) (hg : Measurable g) (hB : ∀ x, |g x| ≤ B) (r : ℝ) : Integrable (fun x => k x*(r+|g x|)) ν :=
  integrable_mul (B := |r|+B) hk (measurable_const.add (continuous_abs.measurable.comp hg)) fun x => (abs_add_le _ _).trans (add_le_add le_rfl ((abs_abs _).trans_le (hB x)))

/-- A bound for the integral of the size of a direction. -/
theorem mass_le (hk : Integrable k ν) (hp : ∀ x, 0 ≤ k x) (hg : Measurable g) (hB : ∀ x, |g x| ≤ B) (r : ℝ) : mass ν r g k ≤ (r+B)*∫ x, k x ∂ν := by
  rw [mass,← integral_const_mul]
  refine integral_mono (integrable_size hk hg hB r) (hk.const_mul _) fun x => ?_
  change k x*(r+|g x|) ≤ (r+B)*k x
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_right (add_le_add le_rfl (hB x)) (hp x)

theorem mass_nonneg {r : ℝ} (hr : 0 ≤ r) (hp : ∀ x, 0 ≤ k x) : 0 ≤ mass ν r g k := integral_nonneg fun x => mul_nonneg (hp x) (add_nonneg hr (abs_nonneg _))

omit [NormedAddCommGroup V] [InnerProductSpace ℝ V] in
theorem weightedRisk_le (hn : 0 < n) {q : V → ℝ} {C : ℝ} (hC : 0 ≤ C) (h : ∀ i, |q (d i).2.2| ≤ C) (x : ℝ) : |weightedRisk d q x| ≤ C := by
  rw [weightedRisk,abs_div,Nat.abs_cast,div_le_iff₀ (Nat.cast_pos.mpr hn)]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum (g := fun _ => C) fun i _ => ?_).trans_eq ?_)
  · split_ifs
    · exact h i
    · rwa [abs_zero]
  · rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_comm]

omit [NormedAddCommGroup V] [InnerProductSpace ℝ V] in
theorem measurable_weightedRisk (d : Fin n → ℝ × Bool × V) (q : V → ℝ) : Measurable (weightedRisk d q) := by
  refine Measurable.div_const (Finset.measurable_fun_sum _ fun i _ => ?_) _
  exact Measurable.ite measurableSet_Iic measurable_const measurable_const

theorem link_le {z : V} (hz : ‖z‖ ≤ c) (θ : V) : link θ z ≤ Real.exp (‖θ‖*c) :=
  Real.exp_le_exp.mpr ((real_inner_le_norm θ z).trans (mul_le_mul_of_nonneg_left hz (norm_nonneg θ)))

theorem sample_bounded (hn : 0 < n) (hc : 0 ≤ c) (hz : ∀ i, ‖(d i).2.2‖ ≤ c) (θ₀ : V) : (sample θ₀ d).Bounded (Real.exp (‖θ₀‖*c)*(1+c)^2) := by
  have hi (v : V) (i : Fin n) : |inner ℝ v (d i).2.2| ≤ ‖v‖*c := (abs_real_inner_le_norm v _).trans (mul_le_mul_of_nonneg_left (hz i) (norm_nonneg v))
  have he (i : Fin n) : |link θ₀ (d i).2.2| ≤ Real.exp (‖θ₀‖*c) := by
    rw [abs_of_pos (link_pos _ _)]
    exact link_le (hz i) θ₀
  have hE := Real.exp_nonneg (‖θ₀‖*c)
  let q₁ : V → V → ℝ := fun v z => link θ₀ z*inner ℝ v z
  let q₂ : V → V → V → ℝ := fun u v z => link θ₀ z*(inner ℝ u z*inner ℝ v z)
  refine ⟨measurable_weightedRisk d (link θ₀),fun v => measurable_weightedRisk d (q₁ v),fun u v => measurable_weightedRisk d (q₂ u v),fun x => ?_,fun v x => ?_,fun u v x => ?_⟩
  · refine (weightedRisk_le (q := link θ₀) hn hE he x).trans (le_mul_of_one_le_right hE ?_)
    nlinarith
  · refine (weightedRisk_le (d := d) (q := q₁ v) hn (C := Real.exp (‖θ₀‖*c)*(‖v‖*c)) (by positivity) (fun i => ?_) x).trans ?_
    · change |link θ₀ (d i).2.2*inner ℝ v (d i).2.2| ≤ _
      rw [abs_mul]
      exact mul_le_mul (he i) (hi v i) (abs_nonneg _) hE
    · have : ‖v‖*c ≤ (1+c)^2*‖v‖ := by
        have h₂ : c ≤ (1+c)^2 := by nlinarith
        rw [mul_comm]
        exact mul_le_mul_of_nonneg_right h₂ (norm_nonneg v)
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left this hE
  · refine (weightedRisk_le (d := d) (q := q₂ u v) hn (C := Real.exp (‖θ₀‖*c)*((‖u‖*c)*(‖v‖*c))) (by positivity) (fun i => ?_) x).trans ?_
    · change |link θ₀ (d i).2.2*(inner ℝ u (d i).2.2*inner ℝ v (d i).2.2)| ≤ _
      rw [abs_mul,abs_mul]
      exact mul_le_mul (he i) (mul_le_mul (hi u i) (hi v i) (abs_nonneg _) (by positivity)) (by positivity) hE
    · have h₁ : 0 ≤ ‖u‖*‖v‖ := by positivity
      have : (‖u‖*c)*(‖v‖*c) ≤ (1+c)^2*(‖u‖*‖v‖) := by
        have h₂ : c^2 ≤ (1+c)^2 := by nlinarith
        have h₃ := mul_le_mul_of_nonneg_right h₂ h₁
        linarith
      exact (mul_le_mul_of_nonneg_left this hE).trans_eq (by ring)

omit [NormedAddCommGroup V] [InnerProductSpace ℝ V] in
/-- The average of a product of a function of the time and a function of the covariate. -/
theorem riskMean_mul (hk : Integrable k ν) (q : V → ℝ) : riskMean ν d (fun z x => k x*q z) = ∫ x, k x*weightedRisk d q x ∂ν := by
  have h₁ (i : Fin n) : ∫ x in Iic (d i).1, k x*q (d i).2.2 ∂ν = ∫ x, (Iic (d i).1).indicator (fun x => k x*q (d i).2.2) x ∂ν := (integral_indicator measurableSet_Iic).symm
  rw [riskMean]
  simp only [h₁]
  rw [← integral_finsetSum _ fun i _ => (hk.mul_const _).indicator measurableSet_Iic,div_eq_mul_inv,← integral_mul_const]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  change (∑ i, (Iic (d i).1).indicator (fun x => k x*q (d i).2.2) x)*(n : ℝ)⁻¹ = k x*weightedRisk d q x
  have h₂ (i : Fin n) : (Iic (d i).1).indicator (fun x => k x*q (d i).2.2) x = k x*(if x ≤ (d i).1 then q (d i).2.2 else 0) := by
    by_cases hx : x ≤ (d i).1
    · rw [indicator_of_mem (s := Iic (d i).1) hx,ite_eq_left hx]
    · rw [indicator_of_notMem (s := Iic (d i).1) hx,ite_eq_right hx,mul_zero]
  simp only [h₂]
  rw [← Finset.mul_sum,weightedRisk]
  ring

omit [NormedAddCommGroup V] [InnerProductSpace ℝ V] in
theorem riskMean_add {f f' : V → ℝ → ℝ} (h : ∀ z, Integrable (f z) ν) (h' : ∀ z, Integrable (f' z) ν) : riskMean ν d (fun z x => f z x+f' z x) = riskMean ν d f+riskMean ν d f' := by
  simp only [riskMean]
  rw [← add_div,← Finset.sum_add_distrib]
  congr 1
  exact Finset.sum_congr rfl fun i _ => integral_add (h _).restrict (h' _).restrict

omit [NormedAddCommGroup V] [InnerProductSpace ℝ V] in
theorem riskMean_sub_le (hn : 0 < n) {f f' : V → ℝ → ℝ} (h : ∀ z, Integrable (f z) ν) (h' : ∀ z, Integrable (f' z) ν) {F : ℝ → ℝ} (hF : Integrable F ν) (hb : ∀ i x, |f (d i).2.2 x-f' (d i).2.2 x| ≤ F x) : |riskMean ν d f-riskMean ν d f'| ≤ ∫ x, F x ∂ν := by
  have e : riskMean ν d f-riskMean ν d f' = riskMean ν d (fun z x => f z x-f' z x) := by
    simp only [riskMean]
    rw [← sub_div,← Finset.sum_sub_distrib]
    congr 1
    exact Finset.sum_congr rfl fun i _ => (integral_sub (h _).restrict (h' _).restrict).symm
  rw [e]
  exact riskMean_le hn hF hb

/-- The bilinear form with the averages of the data is an average over the data. -/
theorem riskMean_eq_pairing (hn : 0 < n) (hc : 0 ≤ c) (hz : ∀ i, ‖(d i).2.2‖ ≤ c)
    (hk : Integrable k ν) (hl₀ : Integrable l₀ ν) (hg : Measurable g) (hB : ∀ x, |g x| ≤ B) :
    riskMean ν d (fun z x => link θ₀ z*(k x+l₀ x*inner ℝ u z)*joint a g z x) = pairing ν l₀ (sample θ₀ d) u k a g := by
  have hS := sample_bounded hn hc hz θ₀
  have k₁ : Integrable (fun x => k x*g x) ν := integrable_mul hk hg hB
  have k₂ : Integrable (fun x => l₀ x*g x) ν := integrable_mul hl₀ hg hB
  have e : (fun (z : V) (x : ℝ) => link θ₀ z*(k x+l₀ x*inner ℝ u z)*joint a g z x) = fun z x => (k x*(link θ₀ z*inner ℝ a z)+k x*g x*link θ₀ z)+(l₀ x*(link θ₀ z*(inner ℝ u z*inner ℝ a z))+l₀ x*g x*(link θ₀ z*inner ℝ u z)) := by
    funext z x
    rw [joint]
    ring
  have p₁ := integrable_mul hk (hS.one_measurable a) (hS.one_le a)
  have p₂ := integrable_mul k₁ hS.zero_measurable hS.zero_le
  have p₃ := integrable_mul hl₀ (hS.two_measurable u a) (hS.two_le u a)
  have p₄ := integrable_mul k₂ (hS.one_measurable u) (hS.one_le u)
  rw [e,riskMean_add (f := fun z x => k x*(link θ₀ z*inner ℝ a z)+k x*g x*link θ₀ z) (f' := fun z x => l₀ x*(link θ₀ z*(inner ℝ u z*inner ℝ a z))+l₀ x*g x*(link θ₀ z*inner ℝ u z)) (fun z => (hk.mul_const _).add (k₁.mul_const _)) fun z => (hl₀.mul_const _).add (k₂.mul_const _),
    riskMean_add (f := fun z x => k x*(link θ₀ z*inner ℝ a z)) (f' := fun z x => k x*g x*link θ₀ z) (fun z => hk.mul_const _) fun z => k₁.mul_const _,
    riskMean_add (f := fun z x => l₀ x*(link θ₀ z*(inner ℝ u z*inner ℝ a z))) (f' := fun z x => l₀ x*g x*(link θ₀ z*inner ℝ u z)) (fun z => hl₀.mul_const _) fun z => k₂.mul_const _,
    riskMean_mul hk fun z => link θ₀ z*inner ℝ a z,riskMean_mul k₁ (link θ₀),riskMean_mul hl₀ fun z => link θ₀ z*(inner ℝ u z*inner ℝ a z),riskMean_mul k₂ fun z => link θ₀ z*inner ℝ u z,pairing]
  congr 1
  · refine Eq.trans (integral_add p₁ p₂).symm (integral_congr_ae (Filter.Eventually.of_forall fun x => ?_))
    change k x*(sample θ₀ d).one a x+k x*g x*(sample θ₀ d).zero x = k x*((sample θ₀ d).one a x+g x*(sample θ₀ d).zero x)
    ring
  · refine Eq.trans (integral_add p₃ p₄).symm (integral_congr_ae (Filter.Eventually.of_forall fun x => ?_))
    change l₀ x*(sample θ₀ d).two u a x+l₀ x*g x*(sample θ₀ d).one u x = l₀ x*((sample θ₀ d).two u a x+g x*(sample θ₀ d).one u x)
    ring

/-- The bilinear forms of the data and of the limits. -/
theorem pairing_close_le (hn : 0 < n) (hc : 0 ≤ c) (hz : ∀ i, ‖(d i).2.2‖ ≤ c) (hM : M.Bounded K)
    (hd : Close θ₀ d M δ) (hk : Integrable k ν) (hl₀ : Integrable l₀ ν) (hp₀ : ∀ x, 0 ≤ l₀ x)
      (hg : Measurable g) (hB : ∀ x, |g x| ≤ B) :
    √(n : ℝ)*|pairing ν l₀ (sample θ₀ d) u k a g-pairing ν l₀ M u k a g| ≤ δ*(mass ν ‖a‖ g (fun x => |k x|)+‖u‖*mass ν ‖a‖ g l₀) := by
  have hr := Real.sqrt_nonneg (n : ℝ)
  have hB₀ : 0 ≤ B := (abs_nonneg _).trans (hB 0)
  have hS := sample_bounded hn hc hz θ₀
  have sm (x : ℝ) : √(n : ℝ)*|x| = |√(n : ℝ)*x| := by rw [abs_mul,abs_of_nonneg hr]
  -- the coefficients of k and l₀
  have m₁ {K' : ℝ} {N : Moments V} (hN : N.Bounded K') : Integrable (fun x => k x*(N.one a x+g x*N.zero x)) ν := by
    refine integrable_mul (B := K'*‖a‖+B*K') hk ((hN.one_measurable a).add (hg.mul hN.zero_measurable)) fun x => (abs_add_le _ _).trans (add_le_add (hN.one_le a x) ?_)
    rw [abs_mul]
    exact mul_le_mul (hB x) (hN.zero_le x) (abs_nonneg _) hB₀
  have m₂ {K' : ℝ} {N : Moments V} (hN : N.Bounded K') : Integrable (fun x => l₀ x*(N.two u a x+g x*N.one u x)) ν := by
    refine integrable_mul (B := K'*(‖u‖*‖a‖)+B*(K'*‖u‖)) hl₀ ((hN.two_measurable u a).add (hg.mul (hN.one_measurable u))) fun x => (abs_add_le _ _).trans (add_le_add (hN.two_le u a x) ?_)
    rw [abs_mul]
    exact mul_le_mul (hB x) (hN.one_le u x) (abs_nonneg _) hB₀
  have b₁ (x : ℝ) : √(n : ℝ)*|((sample θ₀ d).one a x+g x*(sample θ₀ d).zero x)-(M.one a x+g x*M.zero x)| ≤ δ*(‖a‖+|g x|) := by
    have e : ((sample θ₀ d).one a x+g x*(sample θ₀ d).zero x)-(M.one a x+g x*M.zero x) = ((sample θ₀ d).one a x-M.one a x)+g x*((sample θ₀ d).zero x-M.zero x) := by ring
    have h₁ : abs (g x)*(√(n : ℝ)*|(sample θ₀ d).zero x-M.zero x|) ≤ abs (g x)*δ := mul_le_mul_of_nonneg_left (hd.zero x) (abs_nonneg _)
    have h₂ := mul_le_mul_of_nonneg_left (abs_add_le ((sample θ₀ d).one a x-M.one a x) (g x*((sample θ₀ d).zero x-M.zero x))) hr
    rw [abs_mul] at h₂
    rw [e]
    linarith [hd.one a x]
  have b₂ (x : ℝ) : √(n : ℝ)*|((sample θ₀ d).two u a x+g x*(sample θ₀ d).one u x)-(M.two u a x+g x*M.one u x)| ≤ δ*(‖a‖+|g x|)*‖u‖ := by
    have e : ((sample θ₀ d).two u a x+g x*(sample θ₀ d).one u x)-(M.two u a x+g x*M.one u x) = ((sample θ₀ d).two u a x-M.two u a x)+g x*((sample θ₀ d).one u x-M.one u x) := by ring
    have h₁ : abs (g x)*(√(n : ℝ)*|(sample θ₀ d).one u x-M.one u x|) ≤ abs (g x)*(δ*‖u‖) := mul_le_mul_of_nonneg_left (hd.one u x) (abs_nonneg _)
    have h₂ := mul_le_mul_of_nonneg_left (abs_add_le ((sample θ₀ d).two u a x-M.two u a x) (g x*((sample θ₀ d).one u x-M.one u x))) hr
    rw [abs_mul] at h₂
    rw [e]
    linarith [hd.two u a x]
  have c₁ : √(n : ℝ)*|∫ x, k x*((sample θ₀ d).one a x+g x*(sample θ₀ d).zero x) ∂ν-∫ x, k x*(M.one a x+g x*M.zero x) ∂ν| ≤ δ*mass ν ‖a‖ g (fun x => |k x|) := by
    rw [← integral_sub (m₁ hS) (m₁ hM),sm,← integral_const_mul,mass,← integral_const_mul]
    refine norm_integral_le_of_norm_le (f := fun x => √(n : ℝ)*(k x*((sample θ₀ d).one a x+g x*(sample θ₀ d).zero x)-k x*(M.one a x+g x*M.zero x))) ((integrable_size hk.abs hg hB _).const_mul _) (Filter.Eventually.of_forall fun x => ?_)
    rw [← mul_sub,Real.norm_eq_abs,abs_mul,abs_mul,abs_of_nonneg hr]
    have := mul_le_mul_of_nonneg_right (b₁ x) (abs_nonneg (k x))
    linarith
  have c₂ : √(n : ℝ)*|∫ x, l₀ x*((sample θ₀ d).two u a x+g x*(sample θ₀ d).one u x) ∂ν-∫ x, l₀ x*(M.two u a x+g x*M.one u x) ∂ν| ≤ δ*‖u‖*mass ν ‖a‖ g l₀ := by
    rw [← integral_sub (m₂ hS) (m₂ hM),sm,← integral_const_mul,mass,← integral_const_mul]
    refine norm_integral_le_of_norm_le (f := fun x => √(n : ℝ)*(l₀ x*((sample θ₀ d).two u a x+g x*(sample θ₀ d).one u x)-l₀ x*(M.two u a x+g x*M.one u x))) ((integrable_size hl₀ hg hB _).const_mul _) (Filter.Eventually.of_forall fun x => ?_)
    rw [← mul_sub,Real.norm_eq_abs,abs_mul,abs_mul,abs_of_nonneg hr,abs_of_nonneg (hp₀ x)]
    have := mul_le_mul_of_nonneg_right (b₂ x) (hp₀ x)
    linarith
  rw [pairing,pairing,add_sub_add_comm]
  refine (mul_le_mul_of_nonneg_left (abs_add_le _ _) hr).trans ?_
  linarith

/-- The difference of the hazard rates and its linear part. -/
theorem abs_link_le_exp (hc : 0 ≤ c) {z : V} (hz : ‖z‖ ≤ c) (hu : ‖θ-θ₀‖ ≤ ε) (hε : ε ≤ 1)
    {y y₀ : ℝ} (hy₀ : 0 ≤ y₀) :
    |(link θ z*y-link θ₀ z*y₀)-link θ₀ z*((y-y₀)+y₀*inner ℝ (θ-θ₀) z)| ≤ Real.exp (‖θ₀‖*c)*(ε*c*Real.exp c*|y-y₀|+(ε*c)^2*Real.exp c*y₀) := by
  set v : ℝ := inner ℝ (θ-θ₀) z
  have hε₀ : 0 ≤ ε := (norm_nonneg _).trans hu
  have hv : |v| ≤ ε*c := (abs_real_inner_le_norm _ z).trans (mul_le_mul hu hz (norm_nonneg _) hε₀)
  have hv' : |v| ≤ c := hv.trans (mul_le_of_le_one_left hc hε)
  have e : link θ z = link θ₀ z*Real.exp v := by
    rw [link,link,← Real.exp_add]
    congr 1
    simp only [v]
    rw [inner_sub_left]
    ring
  have h₂ : |Real.exp v-1-v| ≤ (ε*c)^2*Real.exp c := by
    have h₃ : Real.exp v-1-v = rest (-v) := by
      rw [rest,neg_neg]
      ring
    rw [h₃,abs_of_nonneg (rest_nonneg _)]
    refine (rest_le _).trans ?_
    rw [neg_sq,abs_neg,← sq_abs]
    exact mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) hv 2) (Real.exp_le_exp.mpr hv') (Real.exp_nonneg _) (sq_nonneg _)
  have h₁ : |Real.exp v-1| ≤ ε*c*Real.exp c := by
    have h₃ : |Real.exp v-1| ≤ abs v*Real.exp |v| := by
      rcases le_total 0 v with h | h
      · rw [abs_of_nonneg h,abs_of_nonneg (by linarith [Real.one_le_exp h])]
        have h₄ := Real.add_one_le_exp (-v)
        have h₅ : Real.exp (-v)*Real.exp v = 1 := by rw [← Real.exp_add,neg_add_cancel,Real.exp_zero]
        nlinarith [Real.exp_pos v]
      · rw [abs_of_nonpos h,abs_of_nonpos (by linarith [Real.exp_le_one_iff.mpr h])]
        have h₄ := Real.add_one_le_exp v
        have h₅ := Real.one_le_exp (neg_nonneg.mpr h)
        nlinarith
    exact h₃.trans (mul_le_mul hv (Real.exp_le_exp.mpr hv') (Real.exp_nonneg _) ((abs_nonneg _).trans hv))
  have e₂ : (link θ z*y-link θ₀ z*y₀)-link θ₀ z*((y-y₀)+y₀*v) = link θ₀ z*((Real.exp v-1)*(y-y₀)+(Real.exp v-1-v)*y₀) := by
    rw [e]
    ring
  rw [e₂,abs_mul,abs_of_pos (link_pos _ _)]
  refine mul_le_mul (link_le hz θ₀) ((abs_add_le _ _).trans (add_le_add ?_ ?_)) (abs_nonneg _) (Real.exp_nonneg _)
  · rw [abs_mul]
    exact mul_le_mul_of_nonneg_right h₁ (abs_nonneg _)
  · rw [abs_mul,abs_of_nonneg hy₀]
    exact mul_le_mul_of_nonneg_right h₂ hy₀

/-- The error of the linear term, from the integrals D₁ and D₀ of the size of the direction. -/
def linearError (n : ℕ) (θ₀ : V) (c δ ε D₁ D₀ : ℝ) : ℝ := δ*(D₁+ε*D₀)+√(n : ℝ)*(Real.exp (‖θ₀‖*c)*Real.exp c*(ε*c*D₁+(ε*c)^2*D₀))

/-- The integral of the difference of the hazard rates against a direction is close to the bilinear form. -/
theorem abs_le_linearError (hn : 0 < n) (hc : 0 ≤ c) (hz : ∀ i, ‖(d i).2.2‖ ≤ c) (hM : M.Bounded K)
    (hd : Close θ₀ d M δ) (hδ : 0 ≤ δ) (hl : Integrable l ν) (hl₀ : Integrable l₀ ν)
      (hp₀ : ∀ x, 0 ≤ l₀ x) (hg : Measurable g) (hB : ∀ x, |g x| ≤ B) (hu : ‖θ-θ₀‖ ≤ ε) (hε : ε ≤ 1)
        :
    |√(n : ℝ)*riskMean ν d (fun z x => (link θ z*l x-link θ₀ z*l₀ x)*joint a g z x)-√(n : ℝ)*pairing ν l₀ M (θ-θ₀) (fun x => l x-l₀ x) a g| ≤
      linearError n θ₀ c δ ε (mass ν (‖a‖*(1+c)) g fun x => |l x-l₀ x|) (mass ν (‖a‖*(1+c)) g l₀) := by
  have hr := Real.sqrt_nonneg (n : ℝ)
  have hε₀ : 0 ≤ ε := (norm_nonneg _).trans hu
  have i₀ : Integrable (fun x => l x-l₀ x) ν := hl.sub hl₀
  have ha : ‖a‖ ≤ ‖a‖*(1+c) := le_mul_of_one_le_right (norm_nonneg a) (by linarith)
  have mono {k : ℝ → ℝ} (hk : Integrable k ν) (hp : ∀ x, 0 ≤ k x) : mass ν ‖a‖ g k ≤ mass ν (‖a‖*(1+c)) g k :=
    integral_mono (integrable_size hk hg hB _) (integrable_size hk hg hB _) fun x => mul_le_mul_of_nonneg_left (add_le_add ha le_rfl) (hp x)
  have mj (z : V) := measurable_joint hg a z
  have bj (z : V) := abs_joint_le hB a z
  have f₁ (z : V) : Integrable (fun x => (link θ z*l x-link θ₀ z*l₀ x)*joint a g z x) ν := integrable_mul ((hl.const_mul _).sub (hl₀.const_mul _)) (mj z) (bj z)
  have f₂ (z : V) : Integrable (fun x => link θ₀ z*((l x-l₀ x)+l₀ x*inner ℝ (θ-θ₀) z)*joint a g z x) ν := integrable_mul ((i₀.add (hl₀.mul_const _)).const_mul _) (mj z) (bj z)
  let W : ℝ := Real.exp (‖θ₀‖*c)*Real.exp c
  have hW : 0 ≤ W := by positivity
  let s : ℝ → ℝ := fun x => ‖a‖*(1+c)+|g x|
  let F : ℝ → ℝ := fun x => W*(ε*c)*(abs (l x-l₀ x)*s x)+W*(ε*c)^2*(l₀ x*s x)
  have j₁ := integrable_size i₀.abs hg hB (‖a‖*(1+c))
  have j₀ := integrable_size hl₀ hg hB (‖a‖*(1+c))
  have hF : Integrable F ν := (j₁.const_mul _).add (j₀.const_mul _)
  have s₁ := riskMean_sub_le (d := d) hn f₁ f₂ hF fun i x => by
    have h₁ : |joint a g (d i).2.2 x| ≤ s x := by
      refine (abs_add_le _ _).trans (add_le_add ((abs_real_inner_le_norm a _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg a))) le_rfl)
      linarith [hz i]
    rw [← sub_mul,abs_mul]
    refine (mul_le_mul (abs_link_le_exp hc (hz i) hu hε (hp₀ x)) h₁ (abs_nonneg _)
        (by have := hp₀ x; positivity)).trans (le_of_eq ?_)
    simp only [F,W]
    ring
  have s₂ : ∫ x, F x ∂ν = W*(ε*c*mass ν (‖a‖*(1+c)) g (fun x => |l x-l₀ x|)+(ε*c)^2*mass ν (‖a‖*(1+c)) g l₀) := by
    simp only [F]
    rw [integral_add (j₁.const_mul _) (j₀.const_mul _),integral_const_mul,integral_const_mul,mass,mass]
    ring
  rw [riskMean_eq_pairing (a := a) (u := θ-θ₀) hn hc hz i₀ hl₀ hg hB,s₂] at s₁
  have s₃ := pairing_close_le (a := a) (u := θ-θ₀) hn hc hz hM hd i₀ hl₀ hp₀ hg hB
  have m₀ : 0 ≤ mass ν ‖a‖ g l₀ := mass_nonneg (norm_nonneg a) hp₀
  have s₄ : δ*(mass ν ‖a‖ g (fun x => |l x-l₀ x|)+‖θ-θ₀‖*mass ν ‖a‖ g l₀) ≤ δ*(mass ν (‖a‖*(1+c)) g (fun x => |l x-l₀ x|)+ε*mass ν (‖a‖*(1+c)) g l₀) :=
    mul_le_mul_of_nonneg_left (add_le_add (mono i₀.abs fun x => abs_nonneg _) (mul_le_mul hu (mono hl₀ hp₀) m₀ hε₀)) hδ
  set X := riskMean ν d (fun z x => (link θ z*l x-link θ₀ z*l₀ x)*joint a g z x)
  set Y := pairing ν l₀ (sample θ₀ d) (θ-θ₀) (fun x => l x-l₀ x) a g
  rw [show √(n : ℝ)*X-√(n : ℝ)*pairing ν l₀ M (θ-θ₀) (fun x => l x-l₀ x) a g = √(n : ℝ)*(X-Y)+√(n : ℝ)*(Y-pairing ν l₀ M (θ-θ₀) (fun x => l x-l₀ x) a g) by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul,abs_of_nonneg hr,linearError]
  have s₅ := mul_le_mul_of_nonneg_left s₁ hr
  linarith

end NonparametricBayes.CoxPairing
end
