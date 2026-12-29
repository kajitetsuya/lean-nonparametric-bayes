/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Survival.CoxMarginal

/-! # Linear combinations of functionals in the Cox model
The linear functionals of the coefficient and the baseline hazard rate that have a least favorable direction with a small bias are a linear space. The centered functionals are linear on this space, and the variance of the limit is a quadratic form.
-/
@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology
namespace NonparametricBayes.CoxFamily
open DyadicMean HaarBias HazardExpansion HazardLaplace HazardPath CoxExpansion CoxPairing CoxFunctional CoxDirection CoxMarginal

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- A functional (w,b) and the vector part a of its least favorable direction. -/
abbrev Index (V : Type*) := V × (ℝ → ℝ) × V

/-- A function that is additive and homogeneous commutes with linear combinations. -/
theorem linear_sum {E F : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F] {f : E → F} (h₁ : ∀ x y, f (x+y) = f x+f y) (h₂ : ∀ (r : ℝ) x, f (r • x) = r • f x) {ι : Type*} (s : Finset ι) (q : ι → ℝ) (x : ι → E) : f (∑ i ∈ s, q i • x i) = ∑ i ∈ s, q i • f (x i) := by
  let g : E →ₗ[ℝ] F := ⟨⟨f,h₁⟩,h₂⟩
  change g (∑ i ∈ s, q i • x i) = ∑ i ∈ s, q i • g (x i)
  rw [map_sum]
  exact Finset.sum_congr rfl fun i _ => map_smul g _ _

section score
variable {ν : Measure ℝ} {n : ℕ} {d : Fin n → ℝ × Bool × V} {θ₀ : V} {l₀ g g' : ℝ → ℝ} {B B' : ℝ}

/-- The score is additive. -/
theorem coxScore_add (hl₀ : Integrable l₀ ν) (hg : Measurable g) (hB : ∀ x, |g x| ≤ B) (hg' : Measurable g') (hB' : ∀ x, |g' x| ≤ B') (a a' : V) :
    coxScore ν θ₀ l₀ d (a+a') (fun x => g x+g' x) = coxScore ν θ₀ l₀ d a g+coxScore ν θ₀ l₀ d a' g' := by
  have e (z : V) (x : ℝ) : joint (a+a') (fun x => g x+g' x) z x = joint a g z x+joint a' g' z x := by
    simp only [joint,inner_add_left]
    ring
  rw [coxScore,coxScore,coxScore,← add_div,← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  have k : ∫ x in Iic (d i).1, l₀ x*joint (a+a') (fun x => g x+g' x) (d i).2.2 x ∂ν = ∫ x in Iic (d i).1, l₀ x*joint a g (d i).2.2 x ∂ν+∫ x in Iic (d i).1, l₀ x*joint a' g' (d i).2.2 x ∂ν := by
    rw [← integral_add (integrable_mul hl₀.restrict (measurable_joint hg a _) (abs_joint_le hB a _))
        (integrable_mul hl₀.restrict (measurable_joint hg' a' _) (abs_joint_le hB' a' _))]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    change l₀ x*joint (a+a') (fun x => g x+g' x) (d i).2.2 x = l₀ x*joint a g (d i).2.2 x+l₀ x*joint a' g' (d i).2.2 x
    rw [e,mul_add]
  rw [k]
  split_ifs
  · rw [e]
    ring
  · ring

/-- The score is homogeneous. -/
theorem coxScore_smul (r : ℝ) (a : V) (g : ℝ → ℝ) : coxScore ν θ₀ l₀ d (r • a) (fun x => r*g x) = r*coxScore ν θ₀ l₀ d a g := by
  have e (z : V) (x : ℝ) : joint (r • a) (fun x => r*g x) z x = r*joint a g z x := by
    simp only [joint,real_inner_smul_left]
    ring
  rw [coxScore,coxScore,← mul_div_assoc,Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  have k : ∫ x in Iic (d i).1, l₀ x*joint (r • a) (fun x => r*g x) (d i).2.2 x ∂ν = r*∫ x in Iic (d i).1, l₀ x*joint a g (d i).2.2 x ∂ν := by
    rw [← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    change l₀ x*joint (r • a) (fun x => r*g x) (d i).2.2 x = r*(l₀ x*joint a g (d i).2.2 x)
    rw [e]
    ring
  rw [k]
  split_ifs
  · rw [e]
    ring
  · ring
end score

variable {M : Moments V} {C m L : ℝ} {l₀ b b' : ℝ → ℝ} {a a' w w' : V} {B B' : ℝ} {K : ℕ → ℕ} {ε : ℕ → ℝ}

section directions
variable (h : Smooth M C m L)
include h

theorem slope_add (a a' : V) (b b' : ℝ → ℝ) (x : ℝ) : slope M (a+a') (fun y => b y+b' y) x = slope M a b x+slope M a' b' x := by
  simp only [CoxDirection.slope]
  rw [h.one_add]
  ring

theorem slope_smul (r : ℝ) (a : V) (b : ℝ → ℝ) (x : ℝ) : slope M (r • a) (fun y => r*b y) x = r*slope M a b x := by
  simp only [CoxDirection.slope]
  rw [h.one_smul]
  ring

theorem least_add (a a' : V) (b b' : ℝ → ℝ) : least M (a+a') (fun y => b y+b' y) = fun x => least M a b x+least M a' b' x := by
  funext x
  by_cases hx : x ∈ Ioc (0 : ℝ) 1
  · rw [least_apply hx,least_apply hx,least_apply hx,slope_add h]
  · simp only [least,indicator_of_notMem hx,add_zero]

theorem least_smul (r : ℝ) (a : V) (b : ℝ → ℝ) : least M (r • a) (fun y => r*b y) = fun x => r*least M a b x := by
  funext x
  by_cases hx : x ∈ Ioc (0 : ℝ) 1
  · rw [least_apply hx,least_apply hx,slope_smul h]
  · simp only [least,indicator_of_notMem hx,mul_zero]

theorem integrableOn_slope (hb : Measurable b) (hB : ∀ x, |b x| ≤ B) (a : V) (J : ℕ) {x : ℝ}
    (hx : x ∈ Ioc (0 : ℝ) 1) : IntegrableOn (slope M a b) (cell J x) :=
  Measure.integrableOn_of_bounded (M := size C m B a) (volume_cell_ne_top J x)
      (h.measurable_slope hb a).aestronglyMeasurable
        ((ae_restrict_iff' (measurableSet_cell J x)).mpr
          (ae_of_all _ fun _ hy => abs_slope_le_size h hB (cell_unit_le hx hy)))

theorem projection_add (hb : Measurable b) (hB : ∀ x, |b x| ≤ B) (hb' : Measurable b') (hB' : ∀ x, |b' x| ≤ B') (a a' : V) (J : ℕ) : projection J M (a+a') (fun y => b y+b' y) = fun x => projection J M a b x+projection J M a' b' x := by
  funext x
  by_cases hx : x ∈ Ioc (0 : ℝ) 1
  · rw [projection_apply hx,projection_apply hx,projection_apply hx,cellMean,cellMean,cellMean,
      ← mul_add,← integral_add (integrableOn_slope h hb hB a J hx)
        (integrableOn_slope h hb' hB' a' J hx)]
    congr 1
    exact integral_congr_ae (ae_of_all _ fun y => slope_add h a a' b b' y)
  · have z (a : V) (b : ℝ → ℝ) : projection J M a b x = 0 := direction_zero hx
    simp only [z,add_zero]

theorem projection_smul (r : ℝ) (a : V) (b : ℝ → ℝ) (J : ℕ) : projection J M (r • a) (fun y => r*b y) = fun x => r*projection J M a b x := by
  funext x
  by_cases hx : x ∈ Ioc (0 : ℝ) 1
  · have e : ∫ y in cell J x, CoxDirection.slope M (r • a) (fun y => r*b y) y = r*∫ y in cell J x, CoxDirection.slope M a b y := by
      rw [← integral_const_mul]
      exact integral_congr_ae (ae_of_all _ fun y => slope_smul h r a b y)
    rw [projection_apply hx,projection_apply hx,cellMean,cellMean,e]
    ring
  · have z (a : V) (b : ℝ → ℝ) : projection J M a b x = 0 := direction_zero hx
    simp only [z,mul_zero]

theorem integrable_efficient (hl₀ : Integrable l₀ unit) (u a : V) : Integrable (fun x => l₀ x*(M.two u a x-M.one u x*(M.one a x/M.zero x))) unit := integrable_unit hl₀ ((h.two_measurable u a).sub ((h.one_measurable u).mul (h.measurable_quotient a))) (C := C*(‖u‖*‖a‖)+C*‖u‖*(C*‖a‖*m⁻¹)) fun x hx => by
  refine (abs_sub _ _).trans (add_le_add (h.two_le u a x) ?_)
  rw [abs_mul]
  exact mul_le_mul (h.one_le u x) (h.one_quotient_le a hx) (abs_nonneg _)
      (mul_nonneg h.bound_nonneg (norm_nonneg u))

theorem efficient_comm (u a : V) : efficient l₀ M u a = efficient l₀ M a u := by
  rw [efficient,efficient]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  change l₀ x*(M.two u a x-M.one u x*(M.one a x/M.zero x)) = l₀ x*(M.two a u x-M.one a x*(M.one u x/M.zero x))
  rw [h.two_comm]
  ring

theorem efficient_add (hl₀ : Integrable l₀ unit) (u a a' : V) : efficient l₀ M u (a+a') = efficient l₀ M u a+efficient l₀ M u a' := by
  rw [efficient,efficient,efficient,← integral_add (integrable_efficient h hl₀ u a) (integrable_efficient h hl₀ u a')]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  change l₀ x*(M.two u (a+a') x-M.one u x*(M.one (a+a') x/M.zero x)) = l₀ x*(M.two u a x-M.one u x*(M.one a x/M.zero x))+l₀ x*(M.two u a' x-M.one u x*(M.one a' x/M.zero x))
  rw [h.two_add_right,h.one_add]
  ring

theorem efficient_smul (r : ℝ) (u a : V) : efficient l₀ M u (r • a) = r*efficient l₀ M u a := by
  rw [efficient,efficient,← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  change l₀ x*(M.two u (r • a) x-M.one u x*(M.one (r • a) x/M.zero x)) = r*(l₀ x*(M.two u a x-M.one u x*(M.one a x/M.zero x)))
  rw [h.two_smul_right,h.one_smul]
  ring

theorem mixed_add (hl₀ : Integrable l₀ unit) (hb : Measurable b) (hB : ∀ x, |b x| ≤ B) (hb' : Measurable b') (hB' : ∀ x, |b' x| ≤ B') (u : V) : mixed l₀ M (fun x => b x+b' x) u = mixed l₀ M b u+mixed l₀ M b' u := by
  have i {f : ℝ → ℝ} {F : ℝ} (hf : Measurable f) (hF : ∀ x, |f x| ≤ F) : Integrable (fun x => l₀ x*(f x*(M.one u x/M.zero x))) unit := integrable_unit hl₀ (hf.mul (h.measurable_quotient u)) (C := F*(C*‖u‖*m⁻¹)) fun x hx => by
    rw [abs_mul]
    exact mul_le_mul (hF x) (h.one_quotient_le u hx) (abs_nonneg _) ((abs_nonneg _).trans (hF x))
  rw [mixed,mixed,mixed,← integral_add (i hb hB) (i hb' hB')]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  change l₀ x*((b x+b' x)*(M.one u x/M.zero x)) = l₀ x*(b x*(M.one u x/M.zero x))+l₀ x*(b' x*(M.one u x/M.zero x))
  ring

omit h in
theorem mixed_smul (r : ℝ) (b : ℝ → ℝ) (u : V) : mixed l₀ M (fun x => r*b x) u = r*mixed l₀ M b u := by
  rw [mixed,mixed,← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  change l₀ x*(r*b x*(M.one u x/M.zero x)) = r*(l₀ x*(b x*(M.one u x/M.zero x)))
  ring

/-- The linear space of the functionals with their directions. -/
def space (hl₀ : Integrable l₀ unit) (K : ℕ → ℕ) (ε : ℕ → ℝ) : Submodule ℝ (Index V) where
  carrier := {x | Admissible K l₀ M ε x.1 x.2.1 x.2.2}
  zero_mem' := by
    have s (x : ℝ) : slope M 0 (0 : ℝ → ℝ) x = 0 := by
      have := h.one_smul 0 0 x
      rw [zero_smul,zero_mul] at this
      change ((0 : ℝ)-M.one 0 x)/M.zero x = 0
      rw [this,sub_zero,zero_div]
    refine ⟨measurable_const,⟨0,fun x => by simp⟩,fun u => ?_,⟨fun _ => 0,fun _ => le_rfl,fun n x hx => ?_,by simp⟩⟩
    · have e₁ : efficient l₀ M u 0 = 0 := by
        have := efficient_smul (l₀ := l₀) h 0 u 0
        rwa [zero_smul,zero_mul] at this
      have e₂ : mixed l₀ M (0 : ℝ → ℝ) u = 0 := by simp [mixed]
      change efficient l₀ M u 0 = inner ℝ (0 : V) u-mixed l₀ M (0 : ℝ → ℝ) u
      rw [e₁,e₂,inner_zero_left,sub_zero]
    · change |projection (K n) M 0 (0 : ℝ → ℝ) x-slope M 0 (0 : ℝ → ℝ) x| ≤ 0
      rw [projection_apply hx,s,cellMean]
      simp [s]
  add_mem' := by
    rintro ⟨w,b,a⟩ ⟨w',b',a'⟩ hx hy
    obtain ⟨B,hB⟩ := hx.bounded
    obtain ⟨B',hB'⟩ := hy.bounded
    obtain ⟨r,r₁,r₂,r₃⟩ := hx.bias
    obtain ⟨r',r₁',r₂',r₃'⟩ := hy.bias
    refine ⟨hx.measurable.add hy.measurable,⟨B+B',fun x => (abs_add_le _ _).trans (add_le_add (hB x) (hB' x))⟩,fun u => ?_,⟨fun n => r n+r' n,fun n => add_nonneg (r₁ n) (r₁' n),fun n x hu => ?_,?_⟩⟩
    · have e₁ := hx.equation u
      have e₂ := hy.equation u
      have e₃ := mixed_add h hl₀ hx.measurable hB hy.measurable hB' u
      change efficient l₀ M u (a+a') = inner ℝ (w+w') u-mixed l₀ M (fun x => b x+b' x) u
      dsimp only at e₁ e₂ e₃
      rw [efficient_add h hl₀,inner_add_left,e₁,e₂,e₃]
      ring
    · have p₁ := r₂ n x hu
      have p₂ := r₂' n x hu
      change |projection (K n) M (a+a') (fun x => b x+b' x) x-slope M (a+a') (fun x => b x+b' x) x| ≤ r n+r' n
      rw [projection_add h hx.measurable hB hy.measurable hB',slope_add h,add_sub_add_comm]
      exact (abs_add_le _ _).trans (add_le_add p₁ p₂)
    · have := r₃.add r₃'
      rw [add_zero] at this
      exact this.congr fun n => (mul_add _ _ _).symm
  smul_mem' := by
    rintro t ⟨w,b,a⟩ hx
    obtain ⟨B,hB⟩ := hx.bounded
    obtain ⟨r,r₁,r₂,r₃⟩ := hx.bias
    refine ⟨hx.measurable.const_mul t,⟨abs t*B,fun x => ?_⟩,fun u => ?_,⟨fun n => abs t*r n,fun n => mul_nonneg (abs_nonneg t) (r₁ n),fun n x hu => ?_,?_⟩⟩
    · change |t*b x| ≤ abs t*B
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (hB x) (abs_nonneg t)
    · have e₁ := hx.equation u
      have e₃ := mixed_smul (l₀ := l₀) (M := M) t b u
      change efficient l₀ M u (t • a) = inner ℝ (t • w) u-mixed l₀ M (fun x => t*b x) u
      dsimp only at e₁
      rw [efficient_smul h,real_inner_smul_left,e₁,e₃]
      ring
    · change |projection (K n) M (t • a) (fun x => t*b x) x-slope M (t • a) (fun x => t*b x) x| ≤ abs t*r n
      rw [projection_smul h,slope_smul h,← mul_sub,abs_mul]
      exact mul_le_mul_of_nonneg_left (r₂ n x hu) (abs_nonneg t)
    · have := r₃.const_mul |t|
      rw [mul_zero] at this
      exact this.congr fun n => by ring

/-- A combination of functionals has a least favorable direction. -/
theorem admissible_sum (hl₀ : Integrable l₀ unit) {ι : Type*} (s : Finset ι) (q : ι → ℝ) {x : ι → Index V} (hx : ∀ i, Admissible K l₀ M ε (x i).1 (x i).2.1 (x i).2.2) : Admissible K l₀ M ε (∑ i ∈ s, q i • x i).1 (∑ i ∈ s, q i • x i).2.1 (∑ i ∈ s, q i • x i).2.2 :=
  (space h hl₀ K ε).sum_mem fun i _ => (space h hl₀ K ε).smul_mem (q i) (hx i)

/-- Linear functions on the space of functionals commute with combinations. -/
theorem space_sum (hl₀ : Integrable l₀ unit) {f : Index V → ℝ} (h₁ : ∀ x y : Index V, Admissible K l₀ M ε x.1 x.2.1 x.2.2 → Admissible K l₀ M ε y.1 y.2.1 y.2.2 → f (x+y) = f x+f y) (h₂ : ∀ (r : ℝ) (x : Index V), f (r • x) = r*f x)
    {ι : Type*} (s : Finset ι) (q : ι → ℝ) {x : ι → Index V} (hx : ∀ i, Admissible K l₀ M ε (x i).1 (x i).2.1 (x i).2.2) : f (∑ i ∈ s, q i • x i) = ∑ i ∈ s, q i*f (x i) := by
  have k := linear_sum (E := space h hl₀ K ε) (F := ℝ) (f := fun y => f y) (fun y z => h₁ y z y.2 z.2) (fun r y => h₂ r y) s q fun i => ⟨x i,hx i⟩
  have e : ((∑ i ∈ s, q i • (⟨x i,hx i⟩ : space h hl₀ K ε) : space h hl₀ K ε) : Index V) = ∑ i ∈ s, q i • x i := by
    rw [Submodule.coe_sum]
    rfl
  rw [e] at k
  exact k

/-- The centered functional of a combination. -/
theorem scaled_sum (hl₀ : Integrable l₀ unit) {n : ℕ} (θ₀ : V) (d : Fin n → ℝ × Bool × V) (θ : V) {l : ℝ → ℝ} (hl : Integrable l unit) {ι : Type*} (s : Finset ι) (q : ι → ℝ) {x : ι → Index V} (hx : ∀ i, Admissible K l₀ M ε (x i).1 (x i).2.1 (x i).2.2) :
    scaled θ₀ l₀ M d (∑ i ∈ s, q i • x i).1 (∑ i ∈ s, q i • x i).2.1 (∑ i ∈ s, q i • x i).2.2 θ l = ∑ i ∈ s, q i*scaled θ₀ l₀ M d (x i).1 (x i).2.1 (x i).2.2 θ l := by
  refine space_sum h hl₀ (K := K) (ε := ε) (f := fun x => scaled θ₀ l₀ M d x.1 x.2.1 x.2.2 θ l) ?_ ?_ s q hx
  · rintro ⟨w,b,a⟩ ⟨w',b',a'⟩ hx hy
    obtain ⟨B,hB⟩ := hx.bounded
    obtain ⟨B',hB'⟩ := hy.bounded
    have e₁ : functional θ₀ l₀ (w+w') (fun x => b x+b' x) θ l = functional θ₀ l₀ w b θ l+functional θ₀ l₀ w' b' θ l := by
      have k : ∫ x, (l x-l₀ x)*(b x+b' x) ∂unit = ∫ x, (l x-l₀ x)*b x ∂unit+∫ x, (l x-l₀ x)*b' x ∂unit := by
        have i₁ : Integrable (fun x => (l x-l₀ x)*b x) unit := integrable_mul (hl.sub hl₀) hx.measurable hB
        have i₂ : Integrable (fun x => (l x-l₀ x)*b' x) unit := integrable_mul (hl.sub hl₀) hy.measurable hB'
        rw [← integral_add i₁ i₂]
        exact integral_congr_ae (ae_of_all _ fun x => mul_add _ _ _)
      rw [functional,functional,functional,k,inner_add_left]
      ring
    have e₂ :=
        coxScore_add (θ₀ := θ₀) (d := d) hl₀ (measurable_least (a := a) h hx.measurable)
          (abs_least_le_size h hB) (measurable_least (a := a') h hy.measurable)
            (abs_least_le_size h hB') a a'
    change scaled θ₀ l₀ M d (w+w') (fun x => b x+b' x) (a+a') θ l = scaled θ₀ l₀ M d w b a θ l+scaled θ₀ l₀ M d w' b' a' θ l
    dsimp only at e₂
    rw [scaled,scaled,scaled,least_add h,e₁,e₂]
    ring
  · rintro r ⟨w,b,a⟩
    have e₁ : functional θ₀ l₀ (r • w) (fun x => r*b x) θ l = r*functional θ₀ l₀ w b θ l := by
      have k : ∫ x, (l x-l₀ x)*(r*b x) ∂unit = r*∫ x, (l x-l₀ x)*b x ∂unit := by
        rw [← integral_const_mul]
        exact integral_congr_ae (ae_of_all _ fun x => mul_left_comm _ _ _)
      rw [functional,functional,k,real_inner_smul_left]
      ring
    change scaled θ₀ l₀ M d (r • w) (fun x => r*b x) (r • a) θ l = r*scaled θ₀ l₀ M d w b a θ l
    rw [scaled,scaled,least_smul h,e₁,coxScore_smul]
    ring

/-- The score of the projection error is linear. -/
theorem coxScore_sub_coxScore_eq (hl₀ : Integrable l₀ unit) {n : ℕ} (θ₀ : V)
    (d : Fin n → ℝ × Bool × V) (J : ℕ) {ι : Type*} (s : Finset ι) (q : ι → ℝ) {x : ι → Index V}
      (hx : ∀ i, Admissible K l₀ M ε (x i).1 (x i).2.1 (x i).2.2) :
    coxScore unit θ₀ l₀ d (∑ i ∈ s, q i • x i).2.2 (projection J M (∑ i ∈ s, q i • x i).2.2 (∑ i ∈ s, q i • x i).2.1)-coxScore unit θ₀ l₀ d (∑ i ∈ s, q i • x i).2.2 (least M (∑ i ∈ s, q i • x i).2.2 (∑ i ∈ s, q i • x i).2.1) =
      ∑ i ∈ s, q i*(coxScore unit θ₀ l₀ d (x i).2.2 (projection J M (x i).2.2 (x i).2.1)-coxScore unit θ₀ l₀ d (x i).2.2 (least M (x i).2.2 (x i).2.1)) := by
  refine space_sum h hl₀ (K := K) (ε := ε) (f := fun x => coxScore unit θ₀ l₀ d x.2.2 (projection J M x.2.2 x.2.1)-coxScore unit θ₀ l₀ d x.2.2 (least M x.2.2 x.2.1)) ?_ ?_ s q hx
  · rintro ⟨w,b,a⟩ ⟨w',b',a'⟩ hx hy
    obtain ⟨B,hB⟩ := hx.bounded
    obtain ⟨B',hB'⟩ := hy.bounded
    have e₂ :=
        coxScore_add (θ₀ := θ₀) (d := d) hl₀ (measurable_least (a := a) h hx.measurable)
          (abs_least_le_size h hB) (measurable_least (a := a') h hy.measurable)
            (abs_least_le_size h hB') a a'
    have e₃ :=
        coxScore_add (θ₀ := θ₀) (d := d) hl₀
          (measurable_projection (J := J) (M := M) (a := a) (b := b))
            (abs_projection_le_size h hx.measurable hB)
              (measurable_projection (J := J) (M := M) (a := a') (b := b'))
                (abs_projection_le_size h hy.measurable hB') a a'
    change coxScore unit θ₀ l₀ d (a+a') (projection J M (a+a') fun x => b x+b' x)-coxScore unit θ₀ l₀ d (a+a') (least M (a+a') fun x => b x+b' x) = _
    dsimp only at e₂
    rw [least_add h,projection_add h hx.measurable hB hy.measurable hB',e₂,e₃]
    ring
  · rintro r ⟨w,b,a⟩
    change coxScore unit θ₀ l₀ d (r • a) (projection J M (r • a) fun x => r*b x)-coxScore unit θ₀ l₀ d (r • a) (least M (r • a) fun x => r*b x) = _
    rw [least_smul h,projection_smul h,coxScore_smul,coxScore_smul]
    ring

end directions

/-- The covariance of the limit. -/
def covariance (l₀ : ℝ → ℝ) (M : Moments V) (x y : Index V) : ℝ := efficient l₀ M x.2.2 y.2.2+∫ u, l₀ u*(x.2.1 u*(y.2.1 u/M.zero u)) ∂unit

theorem covariance_comm (h : Smooth M C m L) (x y : Index V) : covariance l₀ M x y = covariance l₀ M y x := by
  rw [covariance,covariance,efficient_comm h]
  congr 1
  refine integral_congr_ae (ae_of_all _ fun u => ?_)
  change l₀ u*(x.2.1 u*(y.2.1 u/M.zero u)) = l₀ u*(y.2.1 u*(x.2.1 u/M.zero u))
  ring

/-- The covariance with a combination. -/
theorem covariance_sum (h : Smooth M C m L) (hl₀ : Integrable l₀ unit) {x : Index V} (hx : Admissible K l₀ M ε x.1 x.2.1 x.2.2) {ι : Type*} (s : Finset ι) (q : ι → ℝ) {y : ι → Index V} (hy : ∀ i, Admissible K l₀ M ε (y i).1 (y i).2.1 (y i).2.2) :
    covariance l₀ M x (∑ i ∈ s, q i • y i) = ∑ i ∈ s, q i*covariance l₀ M x (y i) := by
  obtain ⟨X,hX⟩ := hx.bounded
  refine space_sum h hl₀ (K := K) (ε := ε) (f := fun y => covariance l₀ M x y) ?_ ?_ s q hy
  · rintro ⟨w,b,a⟩ ⟨w',b',a'⟩ hb hb'
    have i {f : ℝ → ℝ} (hf : Measurable f) (hF : ∃ F, ∀ u, |f u| ≤ F) : Integrable (fun u => l₀ u*(x.2.1 u*(f u/M.zero u))) unit := by
      obtain ⟨F,hF⟩ := hF
      refine integrable_unit hl₀ (hx.measurable.mul (hf.div h.zero_measurable)) (C := X*(F*m⁻¹)) fun u hu => ?_
      have p := Smooth.inv_zero_pos_and_inv_zero_le_inv h hu
      rw [abs_mul,div_eq_mul_inv,abs_mul,abs_of_pos p.1]
      exact mul_le_mul (hX u) (mul_le_mul (hF u) p.2 p.1.le ((abs_nonneg _).trans (hF u))) (mul_nonneg (abs_nonneg _) p.1.le) ((abs_nonneg _).trans (hX u))
    have k : ∫ u, l₀ u*(x.2.1 u*((b u+b' u)/M.zero u)) ∂unit = ∫ u, l₀ u*(x.2.1 u*(b u/M.zero u)) ∂unit+∫ u, l₀ u*(x.2.1 u*(b' u/M.zero u)) ∂unit := by
      rw [← integral_add (i hb.measurable hb.bounded) (i hb'.measurable hb'.bounded)]
      refine integral_congr_ae (ae_of_all _ fun u => ?_)
      change l₀ u*(x.2.1 u*((b u+b' u)/M.zero u)) = l₀ u*(x.2.1 u*(b u/M.zero u))+l₀ u*(x.2.1 u*(b' u/M.zero u))
      ring
    change efficient l₀ M x.2.2 (a+a')+∫ u, l₀ u*(x.2.1 u*((b u+b' u)/M.zero u)) ∂unit = (efficient l₀ M x.2.2 a+∫ u, l₀ u*(x.2.1 u*(b u/M.zero u)) ∂unit)+(efficient l₀ M x.2.2 a'+∫ u, l₀ u*(x.2.1 u*(b' u/M.zero u)) ∂unit)
    rw [efficient_add h hl₀,k]
    ring
  · rintro r ⟨w,b,a⟩
    have k : ∫ u, l₀ u*(x.2.1 u*(r*b u/M.zero u)) ∂unit = r*∫ u, l₀ u*(x.2.1 u*(b u/M.zero u)) ∂unit := by
      rw [← integral_const_mul]
      refine integral_congr_ae (ae_of_all _ fun u => ?_)
      change l₀ u*(x.2.1 u*(r*b u/M.zero u)) = r*(l₀ u*(x.2.1 u*(b u/M.zero u)))
      ring
    change efficient l₀ M x.2.2 (r • a)+∫ u, l₀ u*(x.2.1 u*(r*b u/M.zero u)) ∂unit = r*(efficient l₀ M x.2.2 a+∫ u, l₀ u*(x.2.1 u*(b u/M.zero u)) ∂unit)
    rw [efficient_smul h,k]
    ring

/-- The variance of a combination is a quadratic form. -/
theorem information_sum (h : Smooth M C m L) (hl₀ : Integrable l₀ unit) {ι : Type*} (s : Finset ι) (q : ι → ℝ) {x : ι → Index V} (hx : ∀ i, Admissible K l₀ M ε (x i).1 (x i).2.1 (x i).2.2) :
    information unit l₀ M (∑ i ∈ s, q i • x i).2.2 (least M (∑ i ∈ s, q i • x i).2.2 (∑ i ∈ s, q i • x i).2.1) = ∑ i ∈ s, ∑ j ∈ s, q i*q j*covariance l₀ M (x i) (x j) := by
  have hs := admissible_sum h hl₀ s q hx
  obtain ⟨B,hB⟩ := hs.bounded
  rw [information_eq h hl₀ hs.measurable hB hs.equation]
  change covariance l₀ M (∑ i ∈ s, q i • x i) (∑ i ∈ s, q i • x i) = _
  rw [covariance_sum h hl₀ hs s q hx]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [covariance_comm h,covariance_sum h hl₀ (hx i) s q hx,Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => (mul_assoc _ _ _).symm

end NonparametricBayes.CoxFamily
end
