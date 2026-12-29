/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.PolyaTree.SpikeSplit
public import NonparametricBayes.Divergence.PinskerScalar
public import Mathlib.Data.Bool.Count

/-! # Posterior concentration of one split
Castillo and Mismer, arXiv:1911.12106v2, proof of Theorem 2, PDF pp. 20 and 31–35. The prior law of a split only needs mass proportional to the length of short intervals in the interior. The posterior then concentrates around the empirical split at a Gaussian rate, up to the root of the number of labels. The condition holds for a spike-and-slab law with a thick slab. A strong signal therefore needs no separate comparison of the spike with the slab. All beta slabs are covered.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Finset InformationTheory
open scoped ENNReal NNReal
namespace NonparametricBayes

/-- The law gives short intervals in the interior a mass of at least a multiple of their length. -/
def ThickSlab (ν : Measure (Bool → ℝ)) (η c : ℝ) : Prop :=
  ∀ r ∈ Icc η (1-η), ∀ δ ∈ Ioc 0 (η/2), c*δ ≤ ν.real {p | |p false-r| ≤ δ}

/-- The divergence between two binary laws. -/
def splitDivergence (r q : ℝ) : ℝ := r*log (r/q)+(1-r)*log ((1-r)/(1-q))

variable {r q : ℝ}

theorem two_le_splitDivergence (hr : r ∈ Ioo (0:ℝ) 1) (hq : q ∈ Ioo (0:ℝ) 1) : 2*(q-r)^2 ≤
    splitDivergence r q := by
  have hr₁ : 0 < 1-r := by linarith [hr.2]
  have hq₁ : 0 < 1-q := by linarith [hq.2]
  let t := |q-r|
  have h {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
      2*t*|y-x| ≤ x*log (x/y)+y-x+t^2*((4*y+2*x)/3) := by
    have h₁ := mul_le_mul_of_nonneg_left (two_le_klFun (div_pos hx hy).le t) hy.le
    have h₂ : y*|1-x/y| = |y-x| := by
      rw [← abs_of_pos hy,← abs_mul,abs_of_pos hy]
      congr 1
      field_simp
    have h₃ : y*klFun (x/y) = x*log (x/y)+y-x := by
      unfold klFun
      field_simp
    have h₄ : y*(t^2*((4+2*(x/y))/3)) = t^2*((4*y+2*x)/3) := by field_simp
    have h₅ : y*(2*t*|1-x/y|) = 2*t*|y-x| := by rw [← h₂];ring
    rw [h₅,mul_add,h₃,h₄] at h₁
    exact h₁
  have h₁ := h hr.1 hq.1
  have h₂ := h hr₁ hq₁
  have h₃ : |1-q-(1-r)| = t := by
    rw [show 1-q-(1-r) = -(q-r) by ring,abs_neg]
  rw [h₃] at h₂
  have h₄ : t*t = (q-r)^2 := by rw [← pow_two];exact sq_abs _
  change 2*t*t ≤ _ at h₁
  unfold splitDivergence
  nlinarith

theorem splitDivergence_le (hr : r ∈ Ioo (0:ℝ) 1) (hq : q ∈ Ioo (0:ℝ) 1) :
    splitDivergence r q ≤ (q-r)^2/(q*(1-q)) := by
  have hr₁ : 0 < 1-r := by linarith [hr.2]
  have hq₁ : 0 < 1-q := by linarith [hq.2]
  have h₁ := mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (div_pos hr.1 hq.1)) hr.1.le
  have h₂ := mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (div_pos hr₁ hq₁)) hr₁.le
  have h₃ : r*(r/q-1)+(1-r)*((1-r)/(1-q)-1) = (q-r)^2/(q*(1-q)) := by
    have hq₀ := hq.1.ne'
    have hq₂ := hq₁.ne'
    field_simp
    ring
  unfold splitDivergence
  linarith

/-- The binary likelihood, written with the divergence from the empirical split. -/
theorem binary_likelihood_eq {k j : ℕ} (hr : r ∈ Ioo (0:ℝ) 1) (hq : q ∈ Ioo (0:ℝ) 1)
    (hk : (k:ℝ) = (k+j)*r) :
    q^k*(1-q)^j = r^k*(1-r)^j*exp (-((k+j)*splitDivergence r q)) := by
  have hr₁ : 0 < 1-r := by linarith [hr.2]
  have hq₁ : 0 < 1-q := by linarith [hq.2]
  have hj : (j:ℝ) = (k+j)*(1-r) := by linarith
  have h₁ : (k+j)*splitDivergence r q = k*(log r-log q)+j*(log (1-r)-log (1-q)) := by
    rw [splitDivergence,log_div hr.1.ne' hq.1.ne',log_div hr₁.ne' hq₁.ne',mul_add,← mul_assoc,← mul_assoc,← hk,← hj]
  have h₂ (x : ℝ) (hx : 0 < x) (i : ℕ) : x^i = exp (i*log x) := by rw [exp_natCast_mul,exp_log hx]
  rw [h₁,h₂ q hq.1,h₂ _ hq₁,h₂ r hr.1,h₂ _ hr₁,← exp_add,← exp_add,← exp_add]
  congr 1
  ring

theorem categorical_counts_eq {p : Bool → ℝ} (hp : ∀ i, 0 < p i) (y : List Bool) :
    categoricalWeight y p = ENNReal.ofReal (p false^y.count false*p true^y.count true) := by
  induction y with
  | nil => simp [categoricalWeight]
  | cons b y ih =>
    have h : categoricalWeight (b::y) p = ENNReal.ofReal (p b)*categoricalWeight y p := by simp [categoricalWeight]
    rw [h,ih,← ENNReal.ofReal_mul (hp b).le]
    congr 1
    cases b <;> simp [pow_succ] <;> ring

variable {ρ : Measure (Bool → ℝ)} [IsProbabilityMeasure ρ] {η c : ℝ}

/-- The posterior of one split concentrates around the empirical split. -/
theorem measure_splitUpdate_le (h : ∀ᵐ p ∂ρ, (∀ i, 0 < p i) ∧ ∑ i, p i = 1) (hρ : ThickSlab ρ η c)
    (hη : 0 < η)
    (hc : 0 < c) {y : List Bool} (hy : 0 < y.length) (hr : (y.count false:ℝ)/y.length ∈ Icc η (1-η))
    {t : ℝ} (ht : 0 ≤ t) :
    splitUpdate ρ y {p | t < |p false-(y.count false:ℝ)/y.length|} ≤
      ENNReal.ofReal (2*√(y.length:ℝ)/(c*η)*exp (1-2*y.length*t^2)) := by
  let m : ℝ := y.length
  let r := (y.count false:ℝ)/y.length
  let δ := η/(2*√m)
  let A := r^y.count false*(1-r)^y.count true
  have hm : 1 ≤ m := Nat.one_le_cast.mpr hy
  have hm₀ : 0 < m := one_pos.trans_le hm
  have hs : 1 ≤ √m := one_le_sqrt.mpr hm
  have hr₀ : r ∈ Ioo (0:ℝ) 1 := ⟨hη.trans_le hr.1,by linarith [hr.2]⟩
  have hA : 0 < A := mul_pos (pow_pos hr₀.1 _) (pow_pos (by linarith [hr₀.2]) _)
  have hδ : δ ∈ Ioc 0 (η/2) := ⟨by positivity,div_le_div_of_nonneg_left hη.le two_pos (by linarith)⟩
  have hδ₂ : m*(4*δ^2/η) = η := by
    have h₁ : √m^2 = m := sq_sqrt hm₀.le
    simp only [δ,div_pow,mul_pow,h₁]
    field_simp
    ring
  have hm₁ : (y.count false:ℝ)+y.count true = m := by
    rw [← Nat.cast_add]
    exact congrArg Nat.cast (List.count_false_add_count_true y)
  have hk : (y.count false:ℝ) = (y.count false+y.count true)*r := by
    rw [hm₁]
    exact (mul_div_cancel₀ _ hm₀.ne').symm
  have hl {p : Bool → ℝ} (hp : (∀ i, 0 < p i) ∧ ∑ i, p i = 1) : p false ∈ Ioo (0:ℝ) 1 ∧
      categoricalWeight y p = ENNReal.ofReal (A*exp (-(m*splitDivergence r (p false)))) := by
    have h₁ := hp.2
    rw [Fintype.sum_bool] at h₁
    have h₂ : p true = 1-p false := by linarith
    have hq : p false ∈ Ioo (0:ℝ) 1 := ⟨hp.1 false,by linarith [hp.1 true]⟩
    refine ⟨hq,?_⟩
    rw [categorical_counts_eq hp.1,h₂,binary_likelihood_eq hr₀ hq hk,hm₁]
  have hS : MeasurableSet {p : Bool → ℝ | |p false-r| ≤ δ} := measurableSet_le (by fun_prop) measurable_const
  have hT : MeasurableSet {p : Bool → ℝ | t < |p false-r|} := measurableSet_lt measurable_const (by fun_prop)
  have hz := lintegral_categoricalWeight_mem_Ioo_zero h y
  have h₁ : ENNReal.ofReal (A*exp (-1)*(c*δ)) ≤ ∫⁻ p, categoricalWeight y p ∂ρ := by
    have h₂ : ∀ᵐ p ∂ρ, p ∈ {p : Bool → ℝ | |p false-r| ≤ δ} → ENNReal.ofReal (A*exp (-1)) ≤ categoricalWeight y p := by
      filter_upwards [h] with p hp hx
      have hx := abs_le.mp hx
      obtain ⟨hq,he⟩ := hl hp
      have hq₁ : p false ∈ Icc (η/2) (1-η/2) := ⟨by linarith [hr.1,hδ.2],by linarith [hr.2,hδ.2]⟩
      have hη₁ : η ≤ 1/2 := by linarith [hr.1,hr.2]
      have h₃ : η/4 ≤ p false*(1-p false) := by nlinarith [mul_nonneg (sub_nonneg.mpr hq₁.1) (sub_nonneg.mpr hq₁.2)]
      have h₄ : (p false-r)^2/(p false*(1-p false)) ≤ 4*δ^2/η := by
        calc _ ≤ δ^2/(η/4) := div_le_div₀ (sq_nonneg _) (sq_le_sq' hx.1 hx.2) (by positivity) h₃
          _ = _ := by field_simp
      have h₅ := mul_le_mul_of_nonneg_left ((splitDivergence_le hr₀ hq).trans h₄) hm₀.le
      rw [he]
      refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_) hA.le)
      linarith
    calc _ ≤ ENNReal.ofReal (A*exp (-1))*ρ {p : Bool → ℝ | |p false-r| ≤ δ} := by
          rw [ENNReal.ofReal_mul (by positivity)]
          refine mul_le_mul_right ?_ _
          rw [← ofReal_measureReal]
          exact ENNReal.ofReal_le_ofReal (hρ r hr δ hδ)
      _ = ∫⁻ _ in {p : Bool → ℝ | |p false-r| ≤ δ}, ENNReal.ofReal (A*exp (-1)) ∂ρ := (setLIntegral_const _ _).symm
      _ ≤ ∫⁻ p in {p : Bool → ℝ | |p false-r| ≤ δ}, categoricalWeight y p ∂ρ :=
          lintegral_mono_ae ((ae_restrict_iff' hS).mpr h₂)
      _ ≤ _ := setLIntegral_le_lintegral _ _
  have h₂ : ∫⁻ p in {p : Bool → ℝ | t < |p false-r|}, categoricalWeight y p ∂ρ ≤
      ENNReal.ofReal (A*exp (-(2*m*t^2))) := by
    have h₃ : ∀ᵐ p ∂ρ, p ∈ {p : Bool → ℝ | t < |p false-r|} →
        categoricalWeight y p ≤ ENNReal.ofReal (A*exp (-(2*m*t^2))) := by
      filter_upwards [h] with p hp hx
      obtain ⟨hq,he⟩ := hl hp
      have h₄ : t^2 ≤ (p false-r)^2 := sq_le_sq.mpr (by rw [abs_of_nonneg ht];exact (show t < |p false-r| from hx).le)
      have h₅ := mul_le_mul_of_nonneg_left (two_le_splitDivergence hr₀ hq) hm₀.le
      rw [he]
      refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_) hA.le)
      nlinarith
    refine (lintegral_mono_ae ((ae_restrict_iff' hT).mpr h₃)).trans ?_
    rw [setLIntegral_const]
    exact mul_le_of_le_one_right' prob_le_one
  change splitUpdate ρ y {p : Bool → ℝ | t < |p false-r|} ≤ _
  rw [splitUpdate,weightedUpdate_apply hz hT]
  refine ENNReal.div_le_of_le_mul (h₂.trans (le_trans (le_of_eq ?_) (mul_le_mul_right h₁ _)))
  rw [← ENNReal.ofReal_mul (by positivity)]
  congr 1
  have h₃ : exp (1-2*m*t^2) = exp 1*exp (-(2*m*t^2)) := by rw [← exp_add];congr 1
  change _ = 2*√m/(c*η)*exp (1-2*m*t^2)*_
  rw [h₃,exp_neg 1]
  simp only [δ]
  have hs₀ : √m ≠ 0 := by positivity
  have he := (exp_pos 1).ne'
  field_simp

omit [IsProbabilityMeasure ρ] in
/-- A spike-and-slab law with a thick slab is thick. -/
theorem thickSlab_spikeSlab {w : ℝ} (hw : 0 ≤ w) [IsFiniteMeasure ρ] (hρ : ThickSlab ρ η c) :
    ThickSlab (spikeSlab w ρ) η (w*c) := by
  intro r hr δ hδ
  have h := mul_le_mul_of_nonneg_left (hρ r hr δ hδ) hw
  rw [← mul_assoc] at h
  refine h.trans ?_
  let S := {p : Bool → ℝ | |p false-r| ≤ δ}
  change w*(ρ S).toReal ≤ (spikeSlab w ρ S).toReal
  rw [← ENNReal.toReal_ofReal hw,← ENNReal.toReal_mul,ENNReal.toReal_ofReal hw]
  refine ENNReal.toReal_mono ?_ ?_
  · rw [spikeSlab]
    simp only [add_apply,smul_apply,smul_eq_mul]
    exact ENNReal.add_ne_top.mpr ⟨ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _),
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)⟩
  · rw [spikeSlab]
    simp only [add_apply,smul_apply,smul_eq_mul]
    exact le_add_self

omit [IsProbabilityMeasure ρ] in
/-- Beta slabs with positive shapes are thick. -/
theorem exists_beta_thick {a : Bool → ℝ≥0} (ha : ∀ i, 0 < a i) (hη : 0 < η) (hη₁ : η ≤ 1/2) :
    ∃ c > 0, ThickSlab (dirichletLaw a) η c := by
  have h₀ : (0:ℝ) < a false := ha false
  have h₁ : (0:ℝ) < a true := ha true
  let g := fun x : ℝ => 1/beta (a false) (a true)*x^((a false:ℝ)-1)*(1-x)^((a true:ℝ)-1)
  have hx {x : ℝ} (hx : x ∈ Icc (η/2) (1-η/2)) : 0 < x ∧ 0 < 1-x := ⟨by linarith [hx.1],by linarith [hx.2]⟩
  have hg : ContinuousOn g (Icc (η/2) (1-η/2)) :=
    (continuousOn_const.mul (continuousOn_id.rpow_const fun x h => Or.inl (hx h).1.ne')).mul
      ((continuousOn_const.sub continuousOn_id).rpow_const fun x h => Or.inl (hx h).2.ne')
  obtain ⟨z,hz,hm⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr (by linarith : η/2 ≤ 1-η/2)) hg
  have hp : 0 < g z := mul_pos (mul_pos (one_div_pos.mpr (beta_pos h₀ h₁)) (rpow_pos_of_pos (hx hz).1 _))
    (rpow_pos_of_pos (hx hz).2 _)
  refine ⟨g z,hp,fun r hr δ hδ => ?_⟩
  have hl : (dirichletLaw a).map (fun p => p false) = betaMeasure (a false) (a true) :=
    map_dirichletLaw_eq_betaMeasure a false (ha false) (ha true) (by rw [Fintype.sum_bool,add_comm])
  have hS : MeasurableSet (Icc (r-δ) (r+δ)) := measurableSet_Icc
  have he : {p : Bool → ℝ | |p false-r| ≤ δ} = (fun p => p false) ⁻¹' Icc (r-δ) (r+δ) := by
    ext p
    change |p false-r| ≤ δ ↔ r-δ ≤ p false ∧ p false ≤ r+δ
    rw [abs_le]
    constructor <;> rintro ⟨h₂,h₃⟩ <;> constructor <;> linarith
  have := isProbabilityMeasureBeta h₀ h₁
  rw [he,measureReal_def,← Measure.map_apply (measurable_pi_apply false) hS,hl]
  refine (ENNReal.ofReal_le_iff_le_toReal (measure_ne_top _ _)).mp ?_
  rw [betaMeasure,withDensity_apply _ hS]
  calc _ ≤ ENNReal.ofReal (g z)*volume (Icc (r-δ) (r+δ)) := by
        rw [Real.volume_Icc,← ENNReal.ofReal_mul hp.le]
        refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ?_ hp.le)
        linarith [hδ.1]
    _ = ∫⁻ _ in Icc (r-δ) (r+δ), ENNReal.ofReal (g z) := (setLIntegral_const _ _).symm
    _ ≤ _ := by
        refine setLIntegral_mono' hS fun x h => ?_
        have h₂ : x ∈ Icc (η/2) (1-η/2) := ⟨by linarith [hr.1,h.1,hδ.2],by linarith [hr.2,h.2,hδ.2]⟩
        rw [betaPDF_eq,ite_eq_left ⟨(hx h₂).1,by linarith [(hx h₂).2]⟩]
        exact ENNReal.ofReal_le_ofReal (hm h₂)

theorem dirichlet_interior {a : Bool → ℝ≥0} (ha : ∀ i, 0 < a i) :
    ∀ᵐ p ∂dirichletLaw a, (∀ i, 0 < p i) ∧ ∑ i, p i = 1 :=
  (dirichletLaw_onFace ⟨false,ha false⟩).mono fun _ hp => ⟨fun i => (hp.2 i).2.mpr (ha i),hp.1⟩

end NonparametricBayes
