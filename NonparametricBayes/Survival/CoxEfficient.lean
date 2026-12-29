/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Survival.CoxHaar
public import NonparametricBayes.Survival.DyadicTime

/-! # Efficient directions of linear functionals in the Cox model
The vector part of the least favorable direction of a functional is the solution of a linear equation with the efficient information. It is unique, it is linear in the functional, and it depends continuously on the functional. For a step function the projection of the direction has a small bias. These are the directions in (6), (18), and (19) of Ning and Castillo, arXiv:2205.12489v3, pp. 8 and 13 of the PDF.
-/
@[expose] public section
noncomputable section
open MeasureTheory Set Filter unitInterval
open scoped Topology
namespace NonparametricBayes.CoxEfficient
open DyadicMean HaarDensity HaarBias HazardExpansion HazardPath HazardFunctional DyadicTime CoxExpansion CoxPairing CoxDirection CoxMarginal CoxFamily CoxHaar

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- The vector part of the least favorable direction of the functional with the vector w and the function b. -/
def leastVector (l₀ : ℝ → ℝ) (M : Moments V) (w : V) (b : ℝ → ℝ) : V := by
  classical
  exact if h : ∃ a, ∀ u, efficient l₀ M u a = inner ℝ w u-mixed l₀ M b u then h.choose else 0

/-- A functional with its direction. -/
def element (l₀ : ℝ → ℝ) (M : Moments V) (w : V) (b : ℝ → ℝ) : Index V := (w,b,leastVector l₀ M w b)

variable {M : Moments V} {C m L κ F B B' : ℝ} {l₀ b b' : ℝ → ℝ} {w w' a a' u v : V}

section
variable (h : Smooth M C m L)
include h

theorem integrable_mixed (hl₀ : Integrable l₀ unit) (hb : Measurable b) (hB : ∀ x, |b x| ≤ B) (u : V) : Integrable (fun x => l₀ x*(b x*(M.one u x/M.zero x))) unit :=
  integrable_unit hl₀ (hb.mul (h.measurable_quotient u)) (C := B*(C*‖u‖*m⁻¹)) fun x hx => by
    rw [abs_mul]
    exact mul_le_mul (hB x) (h.one_quotient_le u hx) (abs_nonneg _) ((abs_nonneg _).trans (hB x))

theorem mixed_vector_add (hl₀ : Integrable l₀ unit) (hb : Measurable b) (hB : ∀ x, |b x| ≤ B) (u v : V) : mixed l₀ M b (u+v) = mixed l₀ M b u+mixed l₀ M b v := by
  rw [mixed,mixed,mixed,← integral_add (integrable_mixed h hl₀ hb hB u) (integrable_mixed h hl₀ hb hB v)]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  change l₀ x*(b x*(M.one (u+v) x/M.zero x)) = l₀ x*(b x*(M.one u x/M.zero x))+l₀ x*(b x*(M.one v x/M.zero x))
  rw [h.one_add]
  ring

theorem mixed_vector_smul (r : ℝ) (u : V) : mixed l₀ M b (r • u) = r*mixed l₀ M b u := by
  rw [mixed,mixed,← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  change l₀ x*(b x*(M.one (r • u) x/M.zero x)) = r*(l₀ x*(b x*(M.one u x/M.zero x)))
  rw [h.one_smul]
  ring

/-- The equation of the vector part. -/
theorem efficient_eq_inner [FiniteDimensional ℝ V] (hl₀ : Integrable l₀ unit) (hκ : 0 < κ)
    (hI : ∀ a, κ*‖a‖^2 ≤ efficient l₀ M a a) (hb : Measurable b) (hB : ∀ x, |b x| ≤ B) (w u : V) :
      efficient l₀ M u (leastVector l₀ M w b) = inner ℝ w u-mixed l₀ M b u := by
  let f : V →ₗ[ℝ] ℝ := ⟨⟨fun u => inner ℝ w u-mixed l₀ M b u,fun u v => by
    change (inner ℝ w (u+v) : ℝ)-mixed l₀ M b (u+v) = inner ℝ w u-mixed l₀ M b u+(inner ℝ w v-mixed l₀ M b v)
    rw [inner_add_right,mixed_vector_add h hl₀ hb hB]
    ring⟩,fun r u => by
    change (inner ℝ w (r • u) : ℝ)-mixed l₀ M b (r • u) = r*(inner ℝ w u-mixed l₀ M b u)
    rw [real_inner_smul_right,mixed_vector_smul h]
    ring⟩
  have he : ∃ a, ∀ u, efficient l₀ M u a = inner ℝ w u-mixed l₀ M b u :=
      exists_efficient_eq h hl₀ hκ hI f
  rw [leastVector,dite_eq_left he]
  exact he.choose_spec u

theorem efficient_sub (hl₀ : Integrable l₀ unit) (u a a' : V) : efficient l₀ M u (a-a') = efficient l₀ M u a-efficient l₀ M u a' := by
  have := efficient_add h hl₀ u (a-a') a'
  rw [sub_add_cancel] at this
  linarith

theorem mixed_sub (hl₀ : Integrable l₀ unit) (hb : Measurable b) (hB : ∀ x, |b x| ≤ B) (hb' : Measurable b') (hB' : ∀ x, |b' x| ≤ B') (u : V) : mixed l₀ M (fun x => b x-b' x) u = mixed l₀ M b u-mixed l₀ M b' u := by
  have k := mixed_add h hl₀ (hb.sub hb') (fun x => (abs_sub _ _).trans (add_le_add (hB x) (hB' x))) hb' hB' u
  have e : (fun x => (b x-b' x)+b' x) = b := funext fun x => sub_add_cancel _ _
  change mixed l₀ M (fun x => (b x-b' x)+b' x) u = mixed l₀ M (fun x => b x-b' x) u+mixed l₀ M b' u at k
  rw [e] at k
  linarith

/-- The efficient information determines a vector. -/
theorem vector_unique (hl₀ : Integrable l₀ unit) (hκ : 0 < κ) (hI : ∀ a, κ*‖a‖^2 ≤ efficient l₀ M a a) (he : ∀ u, efficient l₀ M u a = efficient l₀ M u a') : a = a' := by
  have k := hI (a-a')
  rw [efficient_sub h hl₀,he,sub_self] at k
  have h₁ : ‖a-a'‖^2 ≤ 0 := by
    by_contra hn
    exact absurd k (not_le.mpr (mul_pos hκ (not_le.mp hn)))
  exact sub_eq_zero.mp (norm_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp (le_antisymm h₁ (sq_nonneg _))))

/-- Two functionals with the same vector have close directions if the functions are close in L₁. -/
theorem vector_close_le (hl₀ : Integrable l₀ unit) (hp₀ : ∀ x, 0 ≤ l₀ x)
    (hF : ∀ x ∈ Ioc (0 : ℝ) 1, l₀ x ≤ F) (hκ : 0 < κ) (hI : ∀ a, κ*‖a‖^2 ≤ efficient l₀ M a a)
      (hb : Measurable b) (hB : ∀ x, |b x| ≤ B) (hb' : Measurable b') (hB' : ∀ x, |b' x| ≤ B')
    (ha : ∀ u, efficient l₀ M u a = inner ℝ w u-mixed l₀ M b u) (ha' : ∀ u, efficient l₀ M u a' = inner ℝ w u-mixed l₀ M b' u) : ‖a-a'‖ ≤ F*C*m⁻¹/κ*∫ x, |b x-b' x| ∂unit := by
  have hd (x : ℝ) : |b x-b' x| ≤ B+B' := (abs_sub _ _).trans (add_le_add (hB x) (hB' x))
  refine vector_le (b := fun x => b x-b' x) h hp₀ hF hκ hI
      (Integrable.of_bound (hb.sub hb').aestronglyMeasurable (B+B') (ae_of_all _ hd)) fun u => ?_
  rw [efficient_sub h hl₀,ha,ha',mixed_sub h hl₀ hb hB hb' hB']
  ring

omit h in
theorem integral_unit_le {f : ℝ → ℝ} {q : ℝ} (hf : ∀ x ∈ Ioc (0 : ℝ) 1, |f x| ≤ q) : |∫ x, f x ∂unit| ≤ q := by
  have k := norm_integral_le_of_norm_le_const (μ := unit) (f := f) (C := q) (ae_unit hf)
  have e : unit.real univ = 1 := by simp [unit]
  rwa [e,mul_one] at k

theorem abs_efficient_le (hp₀ : ∀ x, 0 ≤ l₀ x) (hF : ∀ x ∈ Ioc (0 : ℝ) 1, l₀ x ≤ F) (u a : V) :
    |efficient l₀ M u a| ≤ F*(C+C*C*m⁻¹)*(‖u‖*‖a‖) := by
  have hF₀ : 0 ≤ F := (hp₀ 1).trans (hF 1 ⟨one_pos,le_rfl⟩)
  refine integral_unit_le fun x hx => ?_
  rw [abs_mul,abs_of_nonneg (hp₀ x)]
  have k : |M.two u a x-M.one u x*(M.one a x/M.zero x)| ≤ C*(‖u‖*‖a‖)+C*‖u‖*(C*‖a‖*m⁻¹) := by
    refine (abs_sub _ _).trans (add_le_add (h.two_le u a x) ?_)
    rw [abs_mul]
    exact mul_le_mul (h.one_le u x) (h.one_quotient_le a hx) (abs_nonneg _)
        (mul_nonneg h.bound_nonneg (norm_nonneg u))
  refine (mul_le_mul (hF x hx) k (abs_nonneg _) hF₀).trans (le_of_eq ?_)
  ring

/-- The covariances of two functionals with the same vector and a third functional are close. -/
theorem abs_covariance_le (hl₀ : Integrable l₀ unit) (hp₀ : ∀ x, 0 ≤ l₀ x)
    (hF : ∀ x ∈ Ioc (0 : ℝ) 1, l₀ x ≤ F) {x x' y : Index V} (mx : Measurable x.2.1)
      (hB : ∀ t, |x.2.1 t| ≤ B) (mx' : Measurable x'.2.1) (hB' : ∀ t, |x'.2.1 t| ≤ B)
        (my : Measurable y.2.1) {D : ℝ} (hD : ∀ t, |y.2.1 t| ≤ D) :
    |covariance l₀ M x y-covariance l₀ M x' y| ≤ F*(C+C*C*m⁻¹)*(‖x.2.2-x'.2.2‖*‖y.2.2‖)+F*(D*m⁻¹)*∫ t, |x.2.1 t-x'.2.1 t| ∂unit := by
  have hF₀ : 0 ≤ F := (hp₀ 1).trans (hF 1 ⟨one_pos,le_rfl⟩)
  have hD₀ : 0 ≤ D := (abs_nonneg _).trans (hD 0)
  have i {f : ℝ → ℝ} (hf : Measurable f) (hf' : ∀ t, |f t| ≤ B) : Integrable (fun t => l₀ t*(f t*(y.2.1 t/M.zero t))) unit := by
    refine integrable_unit hl₀ (hf.mul (my.div h.zero_measurable)) (C := B*(D*m⁻¹)) fun t ht => ?_
    have p := h.inv_zero_pos_and_inv_zero_le_inv ht
    rw [abs_mul,div_eq_mul_inv,abs_mul,abs_of_pos p.1]
    exact mul_le_mul (hf' t) (mul_le_mul (hD t) p.2 p.1.le hD₀) (mul_nonneg (abs_nonneg _) p.1.le) ((abs_nonneg _).trans (hf' t))
  have e₁ : efficient l₀ M x.2.2 y.2.2-efficient l₀ M x'.2.2 y.2.2 = efficient l₀ M (x.2.2-x'.2.2) y.2.2 := by
    rw [efficient_comm h x.2.2,efficient_comm h x'.2.2,efficient_comm h (x.2.2-x'.2.2),efficient_sub h hl₀]
  have e₂ : |∫ t, l₀ t*(x.2.1 t*(y.2.1 t/M.zero t)) ∂unit-∫ t, l₀ t*(x'.2.1 t*(y.2.1 t/M.zero t)) ∂unit| ≤ F*(D*m⁻¹)*∫ t, |x.2.1 t-x'.2.1 t| ∂unit := by
    rw [← integral_sub (i mx hB) (i mx' hB'),← integral_const_mul]
    have hi : Integrable (fun t => |x.2.1 t-x'.2.1 t|) unit := (Integrable.of_bound (mx.sub mx').aestronglyMeasurable (B+B) (ae_of_all _ fun t => (abs_sub _ _).trans (add_le_add (hB t) (hB' t)))).abs
    refine norm_integral_le_of_norm_le (f := fun t => l₀ t*(x.2.1 t*(y.2.1 t/M.zero t))-l₀ t*(x'.2.1 t*(y.2.1 t/M.zero t))) (hi.const_mul _) (ae_unit fun t ht => ?_)
    have p := h.inv_zero_pos_and_inv_zero_le_inv ht
    rw [show l₀ t*(x.2.1 t*(y.2.1 t/M.zero t))-l₀ t*(x'.2.1 t*(y.2.1 t/M.zero t)) = l₀ t*(y.2.1 t*(M.zero t)⁻¹)*(x.2.1 t-x'.2.1 t) by ring,Real.norm_eq_abs,abs_mul,abs_mul,abs_mul,abs_of_nonneg (hp₀ t),abs_of_pos p.1]
    exact mul_le_mul_of_nonneg_right (mul_le_mul (hF t ht) (mul_le_mul (hD t) p.2 p.1.le hD₀) (mul_nonneg (abs_nonneg _) p.1.le) hF₀) (abs_nonneg _)
  rw [covariance,covariance,add_sub_add_comm,e₁]
  exact (abs_add_le _ _).trans (add_le_add (abs_efficient_le h hp₀ hF _ _) e₂)

/-- Every bounded function gives an admissible functional for the rate zero. -/
theorem admissible_zero (hb : Measurable b) (hB : ∀ x, |b x| ≤ B) (ha : ∀ u, efficient l₀ M u a = inner ℝ w u-mixed l₀ M b u) (K : ℕ → ℕ) : Admissible K l₀ M (fun _ => 0) w b a := by
  have hs : 0 ≤ size C m B a := size_nonneg h.bound_nonneg h.lower_pos ((abs_nonneg _).trans (hB 0))
  refine ⟨hb,⟨B,hB⟩,ha,
      ⟨fun _ => size C m B a+size C m B a,fun _ => add_nonneg hs hs,
        fun n x hx => (abs_sub _ _).trans
          (add_le_add (abs_projection_le_size h hb hB x) (abs_slope_le_size h hB hx)),?_⟩⟩
  simp only [mul_zero,zero_mul]
  exact tendsto_const_nhds

/-- A step function gives an admissible functional if the bias of the depth K is smaller than the rate. -/
theorem admissible_step {K : ℕ → ℕ} {ε : ℕ → ℝ} (hK : Tendsto K atTop atTop) (hc : Tendsto (fun n : ℕ => √(n : ℝ)*ε n*((2 : ℝ)^(K n))⁻¹) atTop (𝓝 0)) {J : ℕ} (hb : IsStep J b) (hB : ∀ x, |b x| ≤ B) (ha : ∀ u, efficient l₀ M u a = inner ℝ w u-mixed l₀ M b u) : Admissible K l₀ M ε w b a := by
  classical
  have hC := h.bound_nonneg
  have hL := h.constant_nonneg
  have hm := h.lower_pos
  have hB₀ : 0 ≤ B := (abs_nonneg _).trans (hB 0)
  have hs : 0 ≤ size C m B a := size_nonneg hC hm hB₀
  let R : ℝ := (B+C*‖a‖)*(L/m^2)+L*‖a‖*m⁻¹
  have hR : 0 ≤ R := by positivity
  refine ⟨hb.measurable,⟨B,hB⟩,ha,⟨fun n => if J ≤ K n then R*((2 : ℝ)^(K n))⁻¹ else size C m B a+size C m B a,fun n => ?_,fun n x hx => ?_,?_⟩⟩
  · dsimp only
    split_ifs
    · positivity
    · exact add_nonneg hs hs
  · dsimp only
    split_ifs with hn
    · refine (h.projection_error_le (hb.mono hn) hx).trans ?_
      have := hB x
      change _ ≤ ((B+C*‖a‖)*(L/m^2)+L*‖a‖*m⁻¹)*((2 : ℝ)^(K n))⁻¹
      gcongr
    · exact (abs_sub _ _).trans
        (add_le_add (abs_projection_le_size h hb.measurable hB x) (abs_slope_le_size h hB hx))
  · have t := hc.mul_const R
    rw [zero_mul] at t
    refine t.congr' ?_
    filter_upwards [hK.eventually_ge_atTop J] with n hn
    rw [ite_eq_left hn]
    ring

variable [FiniteDimensional ℝ V] (hl₀ : Integrable l₀ unit) (hκ : 0 < κ) (hI : ∀ a, κ*‖a‖^2 ≤ efficient l₀ M a a)
include hl₀ hκ hI

/-- The functional with its direction is linear in the functional. -/
theorem element_sum {ι : Type*} (s : Finset ι) (q : ι → ℝ) (w : ι → V) (b : ι → ℝ → ℝ) (hb : ∀ i, Measurable (b i)) (hB : ∀ i, ∃ B, ∀ x, |b i x| ≤ B) :
    element l₀ M (∑ i ∈ s, q i • w i) (fun x => ∑ i ∈ s, q i*b i x) = ∑ i ∈ s, q i • element l₀ M (w i) (b i) := by
  have ha (i : ι) : Admissible (fun _ => 0) l₀ M (fun _ => 0) (element l₀ M (w i) (b i)).1 (element l₀ M (w i) (b i)).2.1 (element l₀ M (w i) (b i)).2.2 := by
    obtain ⟨B,hB⟩ := hB i
    exact admissible_zero h (hb i) hB (efficient_eq_inner h hl₀ hκ hI (hb i) hB (w i)) _
  have hs := admissible_sum h hl₀ s q (x := fun i => element l₀ M (w i) (b i)) ha
  have e₁ : (∑ i ∈ s, q i • element l₀ M (w i) (b i)).1 = ∑ i ∈ s, q i • w i := by
    rw [Prod.fst_sum]
    rfl
  have e₂ : (∑ i ∈ s, q i • element l₀ M (w i) (b i)).2.1 = fun x => ∑ i ∈ s, q i*b i x := by
    rw [Prod.snd_sum,Prod.fst_sum]
    funext x
    rw [Finset.sum_apply]
    rfl
  have hm := hs.measurable
  obtain ⟨B,hB'⟩ := hs.bounded
  have hq := hs.equation
  rw [e₁,e₂] at hq
  rw [e₂] at hm hB'
  refine Prod.ext e₁.symm (Prod.ext e₂.symm ?_)
  change leastVector l₀ M (∑ i ∈ s, q i • w i) (fun x => ∑ i ∈ s, q i*b i x) = _
  refine vector_unique h hl₀ hκ hI fun u => ?_
  rw [efficient_eq_inner h hl₀ hκ hI hm hB',hq]

/-- The vector of a function is bounded by the integral of the function. -/
theorem norm_leastVector_le_inv_div (hp₀ : ∀ x, 0 ≤ l₀ x) (hF : ∀ x ∈ Ioc (0 : ℝ) 1, l₀ x ≤ F)
    (hb : Measurable b) (hB : ∀ x, |b x| ≤ B) (hi : ∫ x, |b x| ∂unit ≤ 1) : ‖leastVector l₀ M 0 b‖ ≤
      F*C*m⁻¹/κ := by
  have hF₀ : 0 ≤ F := (hp₀ 1).trans (hF 1 ⟨one_pos,le_rfl⟩)
  have hC := h.bound_nonneg
  have hm := h.lower_pos
  refine (vector_le (b := b) h hp₀ hF hκ hI
      (Integrable.of_bound hb.aestronglyMeasurable B (ae_of_all _ hB)) fun u => ?_).trans
        (mul_le_of_le_one_right (by positivity) hi)
  rw [efficient_eq_inner h hl₀ hκ hI hb hB,inner_zero_left,zero_sub]
end

/-- The distance of two indicators in L₁. -/
theorem before_distance_le (s t : I) : ∫ x, |before s x-before t x| ∂unit ≤ |(s : ℝ)-t| := by
  have key (s t : I) (hst : (s : ℝ) ≤ t) : ∫ x, |before s x-before t x| ∂unit ≤ |(s : ℝ)-t| := by
    have e : (fun x => |before s x-before t x|) = (Ioc (s : ℝ) t).indicator 1 := by
      funext x
      unfold before
      by_cases h₁ : x ∈ Ioc (0 : ℝ) s
      · rw [indicator_of_mem (s := Ioc (0 : ℝ) s) h₁,indicator_of_mem (s := Ioc (0 : ℝ) t) ⟨h₁.1,h₁.2.trans hst⟩,indicator_of_notMem (s := Ioc (s : ℝ) t) fun h => not_lt.mpr h₁.2 h.1,sub_self,abs_zero]
      · rw [indicator_of_notMem (s := Ioc (0 : ℝ) s) h₁]
        by_cases h₂ : x ∈ Ioc (0 : ℝ) t
        · have h₃ : (s : ℝ) < x := not_le.mp fun h => h₁ ⟨h₂.1,h⟩
          rw [indicator_of_mem (s := Ioc (0 : ℝ) t) h₂,indicator_of_mem (s := Ioc (s : ℝ) t) ⟨h₃,h₂.2⟩]
          simp
        · rw [indicator_of_notMem (s := Ioc (0 : ℝ) t) h₂,indicator_of_notMem (s := Ioc (s : ℝ) t) fun h => h₂ ⟨s.2.1.trans_lt h.1,h.2⟩]
          simp
    rw [e,unit,setIntegral_indicator measurableSet_Ioc]
    change ∫ x in Ioc (0 : ℝ) 1 ∩ Ioc (s : ℝ) t, (1 : ℝ) ≤ _
    rw [setIntegral_const,smul_eq_mul,mul_one,abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr hst),← Real.volume_real_Ioc_of_le hst]
    exact measureReal_mono inter_subset_right measure_Ioc_lt_top.ne
  rcases le_total (s : ℝ) t with h | h
  · exact key s t h
  · simp only [abs_sub_comm (before s _)]
    rw [abs_sub_comm]
    exact key t s h

theorem before_mass_le (s : I) : ∫ x, |before s x| ∂unit ≤ 1 := by
  refine (integral_mono_of_nonneg (ae_of_all _ fun _ => abs_nonneg _) (integrable_const (1 : ℝ))
      (ae_of_all _ (abs_before_le_one s))).trans (le_of_eq ?_)
  simp [unit]

end NonparametricBayes.CoxEfficient
end
