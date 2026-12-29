/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.PolyaTree.EmpiricalHaar
public import NonparametricBayes.PolyaTree.BridgeContrasts
public import NonparametricBayes.PolyaTree.MultiscaleSupport
public import Mathlib.MeasureTheory.Measure.LevyConvergence

/-! # A central limit theorem for cell counts under changing laws
Castillo and Mismer, arXiv:1911.12106v2, Theorem 4, p. 15 of the PDF. The source does not state this step. The sampling law can change with the sample size. If its cell masses converge, the scaled errors of the empirical cell masses at a fixed depth converge jointly to a Gaussian bridge.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Topology
namespace NonparametricBayes

/-- The characteristic function at one of a bounded centered sum converges to the Gaussian value when the law and the function change with the sample size. Multiples of the function give the other arguments. -/
theorem tendsto_changing_transform {X : Type*} [MeasurableSpace X] {P : ℕ → Measure X}
    [∀ n, IsProbabilityMeasure (P n)] {g : ℕ → X → ℝ}
    (hg : ∀ n, Measurable (g n)) {B : ℝ} (hB : ∀ n x, |g n x| ≤ B) (h₀ : ∀ n, ∫ x, g n x ∂P n = 0) {v : ℝ}
    (hv : Tendsto (fun n => ∫ x, g n x^2 ∂P n) atTop (𝓝 v)) :
    Tendsto (fun n : ℕ => ∫ y, Complex.exp (((∑ i, g n (y i))/√n : ℝ)*Complex.I) ∂sampleLaw (P n) n) atTop
      (𝓝 (Complex.exp (-(v/2:ℝ)))) := by
  let z := fun (n : ℕ) (x : X) => ((g n x/√n : ℝ):ℂ)*Complex.I
  let G := fun n : ℕ => (∫ x, Complex.exp (z n x) ∂P n)-1
  have hz (n : ℕ) : Measurable (z n) := (Complex.measurable_ofReal.comp ((hg n).div_const _)).mul_const _
  have he (n : ℕ) (x : X) : ‖Complex.exp (z n x)‖ = 1 := Complex.norm_exp_ofReal_mul_I _
  have hi (n : ℕ) : Integrable (fun x => Complex.exp (z n x)) (P n) :=
    Integrable.of_bound (Complex.measurable_exp.comp (hz n)).aestronglyMeasurable 1 (ae_of_all _ fun x => (he n x).le)
  have h₁ (n : ℕ) : ∫ y, Complex.exp (((∑ i, g n (y i))/√n : ℝ)*Complex.I) ∂sampleLaw (P n) n = (1+G n)^n := by
    have h := integral_fintype_prod_eq_pow (ι := Fin n) (μ := P n) fun x => Complex.exp (z n x)
    rw [Fintype.card_fin] at h
    simp only [G,add_sub_cancel]
    rw [← h]
    refine integral_congr_ae (ae_of_all _ fun y => ?_)
    change _ = ∏ i, Complex.exp (z n (y i))
    rw [← Complex.exp_sum]
    simp only [z]
    rw [← Finset.sum_mul,Finset.sum_div]
    push_cast
    rfl
  simp_rw [h₁]
  refine Complex.tendsto_one_add_pow_exp_of_tendsto ?_
  have hB₀ (n : ℕ) : 0 ≤ B := by
    obtain ⟨x⟩ := nonempty_of_isProbabilityMeasure (P n)
    exact (abs_nonneg _).trans (hB n x)
  have h₂ : ∀ᶠ n : ℕ in atTop, ‖(n:ℂ)*G n+((∫ x, g n x^2 ∂P n)/2:ℝ)‖ ≤ B^3*exp B*(√n)⁻¹ := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn₀ : (0:ℝ) < n := by exact_mod_cast hn
    have hn₁ : 1 ≤ √(n:ℝ) := one_le_sqrt.mpr (by exact_mod_cast hn)
    have hs : √(n:ℝ)*√n = n := mul_self_sqrt n.cast_nonneg
    have i₁ : Integrable (g n) (P n) := Integrable.of_bound (hg n).aestronglyMeasurable B (ae_of_all _ (hB n))
    have i₂ : Integrable (fun x => g n x^2) (P n) := Integrable.of_bound ((hg n).pow_const 2).aestronglyMeasurable (B^2)
      (ae_of_all _ fun x => by
        rw [norm_eq_abs,abs_pow]
        exact pow_le_pow_left₀ (abs_nonneg _) (hB n x) 2)
    let q := fun x => Complex.exp (z n x)-(1+z n x+z n x^2/2)
    have hq (x : X) : ‖q x‖ ≤ B^3*exp B*(√n)⁻¹/n := by
      have h₃ : ‖z n x‖ ≤ B/√n := by
        simp only [z]
        rw [norm_mul,Complex.norm_I,mul_one,Complex.norm_real,norm_eq_abs,abs_div,abs_of_nonneg (sqrt_nonneg _)]
        exact div_le_div_of_nonneg_right (hB n x) (sqrt_nonneg _)
      have h₄ := Complex.norm_exp_sub_sum_le_norm_mul_exp (z n x) 3
      have h₅ : ∑ m ∈ Finset.range 3, z n x^m/(m.factorial:ℂ) = 1+z n x+z n x^2/2 := by
        simp [Finset.sum_range_succ,Nat.factorial]
      rw [h₅] at h₄
      refine h₄.trans ?_
      have h₆ : B/√n ≤ B := div_le_self (hB₀ n) hn₁
      have h₇ : 0 ≤ B/√n := div_nonneg (hB₀ n) (sqrt_nonneg _)
      have h₈ : √(n:ℝ)^3 = √n*n := by rw [pow_succ,sq_sqrt n.cast_nonneg,mul_comm]
      calc _ ≤ (B/√n)^3*exp B :=
            mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) h₃ 3) (exp_le_exp.mpr (h₃.trans h₆)) (exp_pos _).le (pow_nonneg h₇ 3)
        _ = _ := by
          rw [div_pow,h₈]
          field_simp
    have i₃ : Integrable (z n) (P n) := (i₁.div_const _).ofReal.mul_const _
    have e₂ (x : X) : z n x^2 = -((g n x^2/n:ℝ):ℂ) := by
      simp only [z]
      rw [mul_pow,Complex.I_sq,mul_neg_one,← Complex.ofReal_pow,div_pow,sq_sqrt n.cast_nonneg]
    have i₄ : Integrable (fun x => z n x^2/2) (P n) := by
      simp_rw [e₂]
      exact ((i₂.div_const _).ofReal.neg).div_const _
    have e₃ : ∫ x, q x ∂P n = G n+((∫ x, g n x^2 ∂P n)/n/2:ℝ) := by
      have j₁ : ∫ x, z n x ∂P n = 0 := by
        have j : ∫ x, ((g n x/√n:ℝ):ℂ) ∂P n = ((∫ x, g n x/√n ∂P n:ℝ):ℂ) := integral_ofReal
        simp only [z]
        rw [integral_mul_const,j,integral_div,h₀,zero_div,Complex.ofReal_zero,zero_mul]
      have j₂ : ∫ x, z n x^2/2 ∂P n = -(((∫ x, g n x^2 ∂P n)/n/2:ℝ):ℂ) := by
        have j : ∫ x, ((g n x^2/n:ℝ):ℂ) ∂P n = ((∫ x, g n x^2/n ∂P n:ℝ):ℂ) := integral_ofReal
        have j' : ∫ x, z n x^2/2 ∂P n = (∫ x, -((g n x^2/n:ℝ):ℂ) ∂P n)/2 := by
          rw [← integral_div (2:ℂ)]
          exact integral_congr_ae (ae_of_all _ fun x => congrArg (·/2) (e₂ x))
        rw [j',integral_neg,j,integral_div]
        push_cast
        ring
      have i₅ : Integrable (fun x => 1+z n x) (P n) := (integrable_const _).add i₃
      have i₆ : Integrable (fun x => 1+z n x+z n x^2/2) (P n) := i₅.add i₄
      refine (integral_sub (hi n) i₆).trans ?_
      rw [integral_add i₅ i₄,integral_add (integrable_const _) i₃,j₁,j₂]
      simp only [integral_const,probReal_univ,one_smul,G]
      ring
    have h₇ : ‖∫ x, q x ∂P n‖ ≤ B^3*exp B*(√n)⁻¹/n := by
      have h := norm_integral_le_of_norm_le_const (μ := P n) (ae_of_all _ hq)
      rwa [probReal_univ,mul_one] at h
    have h₈ : (n:ℂ)*G n+((∫ x, g n x^2 ∂P n)/2:ℝ) = n*∫ x, q x ∂P n := by
      rw [e₃]
      have : (n:ℂ) ≠ 0 := by exact_mod_cast hn₀.ne'
      push_cast
      field_simp
    rw [h₈,norm_mul,Complex.norm_natCast]
    exact (mul_le_mul_of_nonneg_left h₇ hn₀.le).trans_eq (by field_simp)
  have h₃ : Tendsto (fun n : ℕ => B^3*exp B*(√(n:ℝ))⁻¹) atTop (𝓝 0) := by
    simpa using (tendsto_inv_atTop_zero.comp (tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)).const_mul (B^3*exp B)
  have h₄ := squeeze_zero_norm' h₂ h₃
  have h₅ : Tendsto (fun n => (((∫ x, g n x^2 ∂P n)/2:ℝ):ℂ)) atTop (𝓝 ((v/2:ℝ):ℂ)) :=
    (Complex.continuous_ofReal.tendsto _).comp (hv.div_const 2)
  have h₆ := h₄.sub h₅
  rw [zero_sub] at h₆
  exact h₆.congr fun n => by ring

/-- A step function at depth `N` evaluates one weight. -/
theorem sum_binaryLevel_eq (N : ℕ) (w : List Bool → ℝ) (x : ℕ → Bool) :
    ∑ l ∈ binaryLevel N, w l*(binaryCell l).indicator (1 : (ℕ → Bool) → ℝ) x = w (pathNode x N) := by
  rw [Finset.sum_eq_single_of_mem (pathNode x N)
      (mem_binaryLevel_iff_length_eq.mpr (length_pathNode_eq _ _))]
  · have h : x ∈ binaryCell (pathNode x N) := by
      change pathNode x (pathNode x N).length = pathNode x N
      rw [length_pathNode_eq]
    rw [indicator_of_mem h,Pi.one_apply,mul_one]
  · intro l hl hn
    have h : x ∉ binaryCell l := fun h => hn (by
      change pathNode x l.length = l at h
      rw [mem_binaryLevel_iff_length_eq.mp hl] at h
      exact h.symm)
    rw [indicator_of_notMem h,mul_zero]

theorem level_integral (P : Measure (ℕ → Bool)) [IsProbabilityMeasure P] (N : ℕ) (w : List Bool → ℝ) :
    ∫ x, ∑ l ∈ binaryLevel N, w l*(binaryCell l).indicator (1 : (ℕ → Bool) → ℝ) x ∂P = ∑ l ∈ binaryLevel N, binaryMass P l*w l := by
  have hi (l : List Bool) : Integrable (fun x => w l*(binaryCell l).indicator (1 : (ℕ → Bool) → ℝ) x) P :=
    ((integrable_const (1:ℝ)).indicator (measurableSet_binaryCell l)).const_mul _
  refine (integral_finsetSum _ fun l _ => hi l).trans (Finset.sum_congr rfl fun l _ => ?_)
  rw [integral_const_mul,integral_indicator_one (measurableSet_binaryCell l),mul_comm]
  rfl

/-- Scaled errors of the empirical cell masses. -/
def massError (P : Measure (ℕ → Bool)) {n : ℕ} (y : TreeData n) (l : List Bool) : ℝ := √n*(visits y l/n-binaryMass P l)

/-- The characteristic function of a contrast of the cell masses at one depth. -/
theorem tendsto_mass_transform {P : ℕ → Measure (ℕ → Bool)} [∀ n, IsProbabilityMeasure (P n)]
    {Q : Measure (ℕ → Bool)}
    [IsProbabilityMeasure Q] (h : ∀ l, Tendsto (fun n => binaryMass (P n) l) atTop (𝓝 (binaryMass Q l))) (N : ℕ) (w : List Bool → ℝ) :
    Tendsto (fun n : ℕ => ∫ y, Complex.exp ((∑ l ∈ binaryLevel N, w l*massError (P n) y l : ℝ)*Complex.I) ∂sampleLaw (P n) n) atTop
      (𝓝 (Complex.exp (-(levelVariance Q N w/2:ℝ)))) := by
  let f := fun x : ℕ → Bool => ∑ l ∈ binaryLevel N, w l*(binaryCell l).indicator (1 : (ℕ → Bool) → ℝ) x
  let a := fun n => ∑ l ∈ binaryLevel N, binaryMass (P n) l*w l
  let S := ∑ l ∈ binaryLevel N, |w l|
  have hf : Measurable f := Finset.measurable_sum _ fun l _ => (measurable_one.indicator (measurableSet_binaryCell l)).const_mul _
  have hS (x : ℕ → Bool) : |f x| ≤ S := by
    simp only [f]
    rw [sum_binaryLevel_eq]
    exact Finset.single_le_sum (f := fun l => |w l|) (fun _ _ => abs_nonneg _)
        (mem_binaryLevel_iff_length_eq.mpr (length_pathNode_eq x N))
  have ha (n : ℕ) : ∫ x, f x ∂P n = a n := level_integral (P n) N w
  have hi (n : ℕ) : Integrable f (P n) := Integrable.of_bound hf.aestronglyMeasurable S (ae_of_all _ hS)
  have ha₁ (n : ℕ) : |a n| ≤ S := by
    rw [← ha]
    have h := norm_integral_le_of_norm_le_const (μ := P n) (f := f) (ae_of_all _ hS)
    rwa [probReal_univ,mul_one] at h
  have hq (n : ℕ) : ∫ x, (f x-a n)^2 ∂P n = levelVariance (P n) N w := by
    have e₁ (x : ℕ → Bool) : f x^2 = ∑ l ∈ binaryLevel N, w l^2*(binaryCell l).indicator (1 : (ℕ → Bool) → ℝ) x := by
      rw [sum_binaryLevel_eq N (fun l => w l^2)]
      simp only [f]
      rw [sum_binaryLevel_eq]
    have i₂ : Integrable (fun x => f x^2) (P n) := by
      simp_rw [e₁]
      exact integrable_finsetSum _ fun l _ => ((integrable_const (1:ℝ)).indicator (measurableSet_binaryCell l)).const_mul _
    have e₂ (x : ℕ → Bool) : (f x-a n)^2 = f x^2-2*a n*f x+a n^2 := by ring
    simp_rw [e₂]
    have i₃ : Integrable (fun x => f x^2-2*a n*f x) (P n) := i₂.sub ((hi n).const_mul _)
    rw [integral_add i₃ (integrable_const _),integral_sub i₂ ((hi n).const_mul _),integral_const_mul,ha]
    simp_rw [e₁]
    rw [level_integral (P n) N fun l => w l^2]
    simp only [integral_const,probReal_univ,one_smul,levelVariance]
    change _-2*a n*a n+a n^2 = _-(a n)^2
    ring
  have hl : Tendsto (fun n => levelVariance (P n) N w) atTop (𝓝 (levelVariance Q N w)) :=
    (tendsto_finsetSum _ fun l _ => (h l).mul_const _).sub ((tendsto_finsetSum _ fun l _ => (h l).mul_const _).pow 2)
  have h₁ :=
      tendsto_changing_transform (P := P) (g := fun n x => f x-a n) (B := 2*S)
        (fun n => hf.sub_const _)
    (fun n x => (abs_sub _ _).trans (by linarith [hS x,ha₁ n]))
    (fun n => by rw [integral_sub (hi n) (integrable_const _),ha,integral_const,probReal_univ,one_smul,sub_self])
    (hl.congr fun n => (hq n).symm)
  refine h₁.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn₀ : (0:ℝ) < n := by exact_mod_cast hn
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  have e₃ : (∑ i, (f (y i)-a n))/√n = ∑ l ∈ binaryLevel N, w l*massError (P n) y l := by
    have e₄ : ∑ i, f (y i) = ∑ l ∈ binaryLevel N, w l*visits y l := by
      simp only [f,visits]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun l _ => (Finset.mul_sum _ _ _).symm
    have hs : √(n:ℝ)*√n = n := mul_self_sqrt n.cast_nonneg
    have hs₀ : √(n:ℝ) ≠ 0 := (sqrt_pos.mpr hn₀).ne'
    rw [Finset.sum_sub_distrib,e₄,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Finset.mul_sum,← Finset.sum_sub_distrib,
      Finset.sum_div]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [massError,div_eq_iff hs₀]
    have e₅ : √(n:ℝ)*(visits y l/n-binaryMass (P n) l)*√n = visits y l-n*binaryMass (P n) l := by
      rw [mul_right_comm,hs]
      field_simp
    linear_combination -w l*e₅
  change Complex.exp (((∑ i, (f (y i)-a n))/√n:ℝ)*Complex.I) = _
  rw [e₃]

theorem measurable_massError (P : Measure (ℕ → Bool)) {n : ℕ} (l : List Bool) : Measurable fun y : TreeData n => massError P y l :=
  (((Finset.measurable_sum _ fun i _ => (measurable_one.indicator (measurableSet_binaryCell l)).comp (measurable_pi_apply i)).div_const _).sub_const
    _).const_mul _

attribute [local instance] isProbabilityMeasure_normalRows

/-- Joint convergence of the scaled errors at depth `N`, for continuous bounded functions of the cell masses. -/
theorem tendsto_mass {P : ℕ → Measure (ℕ → Bool)} [∀ n, IsProbabilityMeasure (P n)]
    {Q : Measure (ℕ → Bool)}
    [IsProbabilityMeasure Q] (h : ∀ l, Tendsto (fun n => binaryMass (P n) l) atTop (𝓝 (binaryMass Q l))) (N : ℕ)
    {F : (binaryLevel N → ℝ) → ℝ} (hF : Continuous F) {B : ℝ} (hB : ∀ x, |F x| ≤ B) :
    Tendsto (fun n : ℕ => ∫ y, F (fun l => massError (P n) y l) ∂sampleLaw (P n) n) atTop
      (𝓝 (∫ z, F (fun l => bridgeMass Q z l) ∂normalRows (List Bool))) := by
  let E := EuclideanSpace ℝ (binaryLevel N)
  let f := fun (n : ℕ) (y : TreeData n) => (WithLp.toLp 2 fun l : binaryLevel N => massError (P n) y l : E)
  let g := fun z : List Bool → Bool → ℝ => (WithLp.toLp 2 fun l : binaryLevel N => bridgeMass Q z l : E)
  have hf (n : ℕ) : Measurable (f n) := (WithLp.measurable_toLp 2 _).comp (Measurable.of_eval fun l => measurable_massError (P n) l)
  have hg : Measurable g := (WithLp.measurable_toLp 2 _).comp (Measurable.of_eval fun l => measurable_bridgeMass Q l)
  let μ : ℕ → ProbabilityMeasure E := fun n =>
    ⟨(sampleLaw (P n) n).map (f n),(Measure.isProbabilityMeasure_map_iff (hf n).aemeasurable).mpr inferInstance⟩
  let ν : ProbabilityMeasure E := ⟨(normalRows (List Bool)).map g,(Measure.isProbabilityMeasure_map_iff hg.aemeasurable).mpr inferInstance⟩
  have hw : Tendsto μ atTop (𝓝 ν) := by
    refine ProbabilityMeasure.tendsto_of_tendsto_charFun fun t => ?_
    let w := fun l : List Bool => if hl : l ∈ binaryLevel N then t ⟨l,hl⟩ else 0
    have e (x : List Bool → ℝ) : inner ℝ (WithLp.toLp 2 fun l : binaryLevel N => x l : E) t = ∑ l ∈ binaryLevel N, w l*x l := by
      rw [PiLp.inner_apply,← Finset.sum_coe_sort (binaryLevel N)]
      refine Finset.sum_congr rfl fun l _ => ?_
      simp only [w,dite_eq_left l.2]
      simp
    have e₁ (n : ℕ) : charFun (μ n : Measure E) t =
        ∫ y, Complex.exp ((∑ l ∈ binaryLevel N, w l*massError (P n) y l : ℝ)*Complex.I) ∂sampleLaw (P n) n := by
      rw [charFun_apply]
      change ∫ x, _ ∂(sampleLaw (P n) n).map (f n) = _
      rw [integral_map (hf n).aemeasurable (by fun_prop)]
      exact integral_congr_ae (ae_of_all _ fun y => by
        change Complex.exp ((inner ℝ (f n y) t:ℝ)*Complex.I) = _
        rw [e])
    have e₂ : charFun (ν : Measure E) t = Complex.exp (-(levelVariance Q N w/2:ℝ)) := by
      have h₁ := bridge_contrasts_charFun_eq Q N w 1
      have hm : Measurable fun z => ∑ l ∈ binaryLevel N, w l*bridgeMass Q z l :=
        Finset.measurable_sum _ fun l _ => (measurable_bridgeMass Q l).const_mul _
      rw [charFun_apply_real,integral_map hm.aemeasurable (by fun_prop)] at h₁
      rw [charFun_apply]
      change ∫ x, _ ∂(normalRows (List Bool)).map g = _
      rw [integral_map hg.aemeasurable (by fun_prop)]
      refine Eq.trans (integral_congr_ae (ae_of_all _ fun z => ?_)) (h₁.trans ?_)
      · change Complex.exp ((inner ℝ (g z) t:ℝ)*Complex.I) = _
        rw [e]
        simp
      · congr 1
        push_cast
        ring
    rw [e₂]
    exact (tendsto_mass_transform h N w).congr fun n => (e₁ n).symm
  let G : BoundedContinuousFunction E ℝ := BoundedContinuousFunction.ofNormedAddCommGroup (fun x : E => F (WithLp.ofLp x))
    (hF.comp (PiLp.continuous_ofLp 2 _)) B fun x => hB _
  have h₂ := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hw G
  have e₃ (n : ℕ) : ∫ x, G x ∂(μ n : Measure E) = ∫ y, F (fun l => massError (P n) y l) ∂sampleLaw (P n) n :=
    integral_map (hf n).aemeasurable G.continuous.aestronglyMeasurable
  have e₄ : ∫ x, G x ∂(ν : Measure E) = ∫ z, F (fun l => bridgeMass Q z l) ∂normalRows (List Bool) :=
    integral_map hg.aemeasurable G.continuous.aestronglyMeasurable
  rw [← e₄]
  exact h₂.congr e₃

end NonparametricBayes
