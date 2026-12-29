/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Survival.HaarDensity
public import NonparametricBayes.Survival.HazardCoefficient

/-! # The centering of the cumulative hazard
Castillo and van der Pas, arXiv:2005.02889v3, (12) and (13), pp. 9 and 10 of the PDF. The centering density has the Haar coefficients of the true hazard rate plus the scores of the Haar functions divided by the probability at risk, up to a level K. For a hazard rate that is a step function of depth K, the scaled and centered cumulative hazard is a tent expansion, whose coefficients are the centered coefficients of the hazard rate.
-/
@[expose] public section
noncomputable section
open MeasureTheory Set unitInterval
namespace NonparametricBayes.HazardPath
open DyadicMean HaarDensity HazardExpansion HazardCoefficient

/-- Lebesgue measure on the unit interval. -/
def unit : Measure ℝ := volume.restrict (Ioc 0 1)

/-- The constant function one on the unit interval. -/
def base : ℝ → ℝ := (Ioc (0 : ℝ) 1).indicator 1

/-- The coefficient of the centering for a function b. -/
def centerCoefficient {n : ℕ} (l₀ m : ℝ → ℝ) (d : Fin n → ℝ × Bool) (b : ℝ → ℝ) : ℝ := ∫ x, l₀ x*b x ∂unit+scoreAt unit l₀ d (fun x => b x/m x)/√(n : ℝ)

/-- The density of the centering with the Haar levels below K. -/
def center {n : ℕ} (K : ℕ) (l₀ m : ℝ → ℝ) (d : Fin n → ℝ × Bool) (x : ℝ) : ℝ :=
  centerCoefficient l₀ m d base*base x+∑ k ∈ Finset.range K, ∑ l ∈ binaryLevel k, centerCoefficient l₀ m d (haar l)*haar l x

/-- The scaled and centered cumulative hazard. -/
def path {n : ℕ} (K : ℕ) (l₀ m : ℝ → ℝ) (d : Fin n → ℝ × Bool) (l : ℝ → ℝ) (x : I) : ℝ := √(n : ℝ)*((∫ u in Ioc (0 : ℝ) x, l u)-∫ u in Ioc (0 : ℝ) x, center K l₀ m d u)

/-- The primitive of the indicator of a dyadic interval. -/
theorem integral_restrict_volume_eq_dyadicRamp (l : List Bool) (x : I) : ∫ u in Ioc (0 : ℝ) x,
    (wordCell l).indicator (1 : ℝ → ℝ) u = dyadicRamp l x/2^l.length := by
  have hp : (0 : ℝ) < 2^l.length := by positivity
  have hw : (0 : ℝ) ≤ wordIndex l/2^l.length := by positivity
  rw [setIntegral_indicator (measurableSet_wordCell l),wordCell,Ioc_inter_Ioc]
  have e : max 0 ((wordIndex l : ℝ)/2^l.length) = wordIndex l/2^l.length := max_eq_right hw
  change ∫ u in Ioc (max 0 ((wordIndex l : ℝ)/2^l.length)) (min (x : ℝ) (((wordIndex l : ℝ)+1)/2^l.length)), (1 : ℝ) = _
  rw [e,setIntegral_const,smul_eq_mul,mul_one,Real.volume_real_Ioc,dyadicRamp,dyadicUnitRamp]
  have h₁ : (min (x : ℝ) (((wordIndex l : ℝ)+1)/2^l.length)-wordIndex l/2^l.length) = min 1 ((x : ℝ)*2^l.length-wordIndex l)/2^l.length := by
    rw [← min_sub_sub_right,← min_div_div_right hp.le,min_comm]
    congr 1 <;> field_simp
    ring
  rw [h₁,max_comm,← zero_div ((2 : ℝ)^l.length),max_div_div_right hp.le,zero_div]

theorem integrableOn_indicator_wordCell (l : List Bool) (s : Set ℝ) (hs : volume s ≠ ⊤) :
    IntegrableOn ((wordCell l).indicator (1 : ℝ → ℝ)) s :=
  (integrableOn_const (C := (1 : ℝ)) hs).indicator (measurableSet_wordCell l)

theorem integrableOn_haar (l : List Bool) (s : Set ℝ) (hs : volume s ≠ ⊤) :
    IntegrableOn (haar l) s :=
  ((integrableOn_indicator_wordCell (false::l) s hs).sub
      (integrableOn_indicator_wordCell (true::l) s hs)).const_mul _

/-- The primitive of a Haar function. -/
theorem integral_restrict_volume_eq_dyadicTent (l : List Bool) (x : I) : ∫ u in Ioc (0 : ℝ) x,
    haar l u = dyadicTent l x/(2*(√2)^l.length) := by
  have hx : volume (Ioc (0 : ℝ) x) ≠ ⊤ := measure_Ioc_lt_top.ne
  unfold haar
  rw [integral_const_mul,
      integral_sub (integrableOn_indicator_wordCell _ _ hx)
        (integrableOn_indicator_wordCell _ _
          hx),integral_restrict_volume_eq_dyadicRamp,integral_restrict_volume_eq_dyadicRamp,dyadicTent,List.length_cons,List.length_cons]
  have h : (√2)^l.length*(√2)^l.length = (2 : ℝ)^l.length := by rw [← mul_pow,Real.mul_self_sqrt zero_le_two]
  have hp : (√2 : ℝ)^l.length ≠ 0 := by positivity
  rw [pow_succ,← h]
  field_simp

theorem integral_restrict_volume_eq_centerCoefficient {n : ℕ} (K : ℕ) (l₀ m : ℝ → ℝ)
    (d : Fin n → ℝ × Bool) (x : I) :
    ∫ u in Ioc (0 : ℝ) x, center K l₀ m d u = centerCoefficient l₀ m d base*x+∑ k ∈ Finset.range K, tentLevel (fun l => centerCoefficient l₀ m d (haar l)) k x := by
  have hx : volume (Ioc (0 : ℝ) x) ≠ ⊤ := measure_Ioc_lt_top.ne
  have i₁ : IntegrableOn (fun u => centerCoefficient l₀ m d base*base u) (Ioc (0 : ℝ) x) := ((integrableOn_const (C := (1 : ℝ)) hx).indicator measurableSet_Ioc).const_mul _
  have i₂ (l : List Bool) :
      IntegrableOn (fun u => centerCoefficient l₀ m d (haar l)*haar l u) (Ioc (0 : ℝ) x) :=
        (integrableOn_haar l _ hx).const_mul _
  have i₃ (k : ℕ) : IntegrableOn (fun u => ∑ l ∈ binaryLevel k, centerCoefficient l₀ m d (haar l)*haar l u) (Ioc (0 : ℝ) x) := integrable_finsetSum _ fun l _ => i₂ l
  unfold center
  rw [integral_add i₁ (integrable_finsetSum _ fun k _ => i₃ k),integral_const_mul,integral_finsetSum _ fun k _ => i₃ k,base]
  congr 1
  · rw [setIntegral_indicator measurableSet_Ioc,inter_eq_self_of_subset_left (Ioc_subset_Ioc_right x.2.2)]
    congr 1
    change ∫ u in Ioc (0 : ℝ) x, (1 : ℝ) = _
    rw [setIntegral_const,smul_eq_mul,mul_one,Real.volume_real_Ioc_of_le x.2.1,sub_zero]
  · refine Finset.sum_congr rfl fun k _ => ?_
    rw [integral_finsetSum _ fun l _ => i₂ l,tentLevel]
    refine Finset.sum_congr rfl fun l hl => ?_
    rw [integral_const_mul,integral_restrict_volume_eq_dyadicTent,
        mem_binaryLevel_iff_length_eq.mp hl]
    ring

variable {n K : ℕ} {l₀ m l b : ℝ → ℝ} {d : Fin n → ℝ × Bool}

/-- The centered coefficient of a function, with the centering of the paper. -/
theorem coefficient_eq (hn : 0 < n) (i₁ : Integrable (fun x => l x*b x) unit) (i₀ : Integrable (fun x => l₀ x*b x) unit) :
    √(n : ℝ)*(∫ x, l x*b x ∂unit-centerCoefficient l₀ m d b) = coefficient unit d l₀ b (fun x => b x/m x) l := by
  have hr : √(n : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)).ne'
  have e : ∫ x, (l x-l₀ x)*b x ∂unit = ∫ x, l x*b x ∂unit-∫ x, l₀ x*b x ∂unit := by
    rw [← integral_sub i₁ i₀]
    exact integral_congr_ae (Filter.Eventually.of_forall fun x => sub_mul _ _ _)
  rw [centerCoefficient,coefficient,e]
  field_simp
  ring

theorem tentLevel_smul_sub (r : ℝ) (y z : List Bool → ℝ) (k : ℕ) (x : I) : r*(tentLevel y k x-tentLevel z k x) = tentLevel (fun l => r*(y l-z l)) k x := by
  unfold tentLevel
  rw [← Finset.sum_sub_distrib,Finset.mul_sum]
  exact Finset.sum_congr rfl fun l _ => by ring

theorem integrable_mul_haar (hl : Integrable l unit) (w : List Bool) : Integrable (fun x => l x*haar w x) unit := by
  refine integrable_mul (B := (√2)^w.length) hl ?_ (abs_haar_le_sqrt w)
  exact ((measurable_one.indicator (measurableSet_wordCell _)).sub (measurable_one.indicator (measurableSet_wordCell _))).const_mul _

theorem base_ae_eq (f : ℝ → ℝ) : (fun x => f x*base x) =ᵐ[unit] f := by
  refine (ae_restrict_iff' measurableSet_Ioc).mpr (Filter.Eventually.of_forall fun x hx => ?_)
  change f x*(Ioc (0 : ℝ) 1).indicator 1 x = f x
  rw [indicator_of_mem (s := Ioc (0 : ℝ) 1) hx,Pi.one_apply,mul_one]

/-- The path is a tent expansion with the centered coefficients. -/
theorem path_eq (hn : 0 < n) (hs : IsStep K l) (hl : Integrable l unit) (hl₀ : Integrable l₀ unit) (x : I) :
    path K l₀ m d l x = coefficient unit d l₀ base (fun x => base x/m x) l*x+∑ k ∈ Finset.range K, tentLevel (fun w => coefficient unit d l₀ (haar w) (fun x => haar w x/m x) l) k x := by
  have h₁ : √(n : ℝ)*((∫ u in Ioc (0 : ℝ) 1, l u)-centerCoefficient l₀ m d base) = coefficient unit d l₀ base (fun x => base x/m x) l := by
    have i {f : ℝ → ℝ} (hf : Integrable f unit) : Integrable (fun x => f x*base x) unit :=
        hf.congr (base_ae_eq f).symm
    rw [← coefficient_eq (m := m) (d := d) (b := base) hn (i hl) (i hl₀),
        integral_congr_ae (base_ae_eq l)]
    rfl
  have h₂ (w : List Bool) : √(n : ℝ)*(haarMass (cellMass l) w-centerCoefficient l₀ m d (haar w)) = coefficient unit d l₀ (haar w) (fun x => haar w x/m x) l := by
    rw [haarMass_eq hl]
    exact coefficient_eq hn (integrable_mul_haar hl w) (integrable_mul_haar hl₀ w)
  rw [path,primitive_sum_eq hs hl,integral_restrict_volume_eq_centerCoefficient,← h₁]
  simp only [← h₂,← tentLevel_smul_sub]
  rw [← Finset.mul_sum,Finset.sum_sub_distrib]
  ring

end NonparametricBayes.HazardPath
end
