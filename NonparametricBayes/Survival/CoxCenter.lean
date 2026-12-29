/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Survival.CoxEfficient

/-! # The centered cumulative baseline hazard in the Cox model
The centering T_n of Ning and Castillo, arXiv:2205.12489v3, p. 14 of the PDF, for the cumulative baseline hazard. The coefficients of the centering with respect to the constant function and the Haar functions of the levels below the cutoff are the coefficients of the true hazard rate plus the efficient scores. The other coefficients are zero. The centered cumulative hazard is a sum of tent functions, and its value at a dyadic time is the centered functional of the indicator of the times before it.
-/
@[expose] public section
noncomputable section
open MeasureTheory Set unitInterval
namespace NonparametricBayes.CoxCenter
open DyadicMean HaarDensity HazardExpansion HazardCoefficient HazardPath HazardFunctional CoxExpansion CoxPairing CoxDirection CoxMarginal CoxFamily CoxEfficient

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- The coefficient of the centering for a function b. -/
def centerCoefficient {n : ℕ} (θ₀ : V) (l₀ : ℝ → ℝ) (M : Moments V) (d : Fin n → ℝ × Bool × V) (b : ℝ → ℝ) : ℝ := ∫ x, l₀ x*b x ∂unit+coxScore unit θ₀ l₀ d (leastVector l₀ M 0 b) (least M (leastVector l₀ M 0 b) b)/√(n : ℝ)

/-- The density of the centering with the Haar levels below K. -/
def center {n : ℕ} (K : ℕ) (θ₀ : V) (l₀ : ℝ → ℝ) (M : Moments V) (d : Fin n → ℝ × Bool × V) (x : ℝ) : ℝ :=
  centerCoefficient θ₀ l₀ M d base*base x+∑ k ∈ Finset.range K, ∑ w ∈ binaryLevel k, centerCoefficient θ₀ l₀ M d (haar w)*haar w x

/-- The scaled and centered cumulative baseline hazard. -/
def path {n : ℕ} (K : ℕ) (θ₀ : V) (l₀ : ℝ → ℝ) (M : Moments V) (d : Fin n → ℝ × Bool × V) (l : ℝ → ℝ) (x : I) : ℝ := √(n : ℝ)*((∫ u in Ioc (0 : ℝ) x, l u)-∫ u in Ioc (0 : ℝ) x, center K θ₀ l₀ M d u)

/-- The primitive of a Haar sum. -/
theorem primitive_eq (K : ℕ) (r : ℝ) (c : List Bool → ℝ) (x : I) : ∫ u in Ioc (0 : ℝ) x,
    (r*base u+∑ k ∈ Finset.range K, ∑ w ∈ binaryLevel k, c w*haar w u) = r*x+∑ k ∈ Finset.range K,
      tentLevel c k x := by
  have hx : volume (Ioc (0 : ℝ) x) ≠ ⊤ := measure_Ioc_lt_top.ne
  have i₁ : IntegrableOn (fun u => r*base u) (Ioc (0 : ℝ) x) := ((integrableOn_const (C := (1 : ℝ)) hx).indicator measurableSet_Ioc).const_mul _
  have i₂ (w : List Bool) : IntegrableOn (fun u => c w*haar w u) (Ioc (0 : ℝ) x) :=
      (integrableOn_haar w _ hx).const_mul _
  have i₃ (k : ℕ) : IntegrableOn (fun u => ∑ w ∈ binaryLevel k, c w*haar w u) (Ioc (0 : ℝ) x) := integrable_finsetSum _ fun w _ => i₂ w
  rw [integral_add i₁ (integrable_finsetSum _ fun k _ => i₃ k),integral_const_mul,integral_finsetSum _ fun k _ => i₃ k,base]
  congr 1
  · rw [setIntegral_indicator measurableSet_Ioc,inter_eq_self_of_subset_left (Ioc_subset_Ioc_right x.2.2)]
    congr 1
    change ∫ u in Ioc (0 : ℝ) x, (1 : ℝ) = _
    rw [setIntegral_const,smul_eq_mul,mul_one,Real.volume_real_Ioc_of_le x.2.1,sub_zero]
  · refine Finset.sum_congr rfl fun k _ => ?_
    rw [integral_finsetSum _ fun w _ => i₂ w,tentLevel]
    refine Finset.sum_congr rfl fun w hw => ?_
    rw [integral_const_mul,integral_restrict_volume_eq_dyadicTent,
        mem_binaryLevel_iff_length_eq.mp hw]
    ring

variable {n K : ℕ} {θ₀ : V} {l₀ l b : ℝ → ℝ} {M : Moments V} {d : Fin n → ℝ × Bool × V}

/-- The scaled and centered functional of a function b. It does not depend on the regression vector. -/
def coefficientAt {n : ℕ} (θ₀ : V) (l₀ : ℝ → ℝ) (M : Moments V) (d : Fin n → ℝ × Bool × V) (b l : ℝ → ℝ) : ℝ := scaled θ₀ l₀ M d 0 b (leastVector l₀ M 0 b) θ₀ l

theorem scaled_eq_coefficientAt (θ : V) : scaled θ₀ l₀ M d 0 b (leastVector l₀ M 0 b) θ l =
    coefficientAt θ₀ l₀ M d b l := by
  rw [coefficientAt,scaled,scaled,functional,functional,inner_zero_left,inner_zero_left]

theorem coefficient_eq (hn : 0 < n) (i₁ : Integrable (fun x => l x*b x) unit) (i₀ : Integrable (fun x => l₀ x*b x) unit) : √(n : ℝ)*(∫ x, l x*b x ∂unit-centerCoefficient θ₀ l₀ M d b) = coefficientAt θ₀ l₀ M d b l := by
  have hr : √(n : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)).ne'
  have e : ∫ x, (l x-l₀ x)*b x ∂unit = ∫ x, l x*b x ∂unit-∫ x, l₀ x*b x ∂unit := by
    rw [← integral_sub i₁ i₀]
    exact integral_congr_ae (Filter.Eventually.of_forall fun x => sub_mul _ _ _)
  rw [centerCoefficient,coefficientAt,scaled,functional,inner_zero_left,zero_add,e]
  field_simp
  ring

/-- The path is a tent expansion with the centered coefficients. -/
theorem path_eq (hn : 0 < n) (hs : IsStep K l) (hl : Integrable l unit) (hl₀ : Integrable l₀ unit) (x : I) :
    path K θ₀ l₀ M d l x = coefficientAt θ₀ l₀ M d base l*x+∑ k ∈ Finset.range K, tentLevel (fun w => coefficientAt θ₀ l₀ M d (haar w) l) k x := by
  have h₁ : √(n : ℝ)*((∫ u in Ioc (0 : ℝ) 1, l u)-centerCoefficient θ₀ l₀ M d base) = coefficientAt θ₀ l₀ M d base l := by
    have i {f : ℝ → ℝ} (hf : Integrable f unit) : Integrable (fun x => f x*base x) unit :=
        hf.congr (base_ae_eq f).symm
    rw [← coefficient_eq hn (i hl) (i hl₀),integral_congr_ae (base_ae_eq l)]
    rfl
  have h₂ (w : List Bool) : √(n : ℝ)*(haarMass (cellMass l) w-centerCoefficient θ₀ l₀ M d (haar w)) = coefficientAt θ₀ l₀ M d (haar w) l := by
    rw [haarMass_eq hl]
    exact coefficient_eq hn (integrable_mul_haar hl w) (integrable_mul_haar hl₀ w)
  have h₃ : ∫ u in Ioc (0 : ℝ) x, center K θ₀ l₀ M d u =
      centerCoefficient θ₀ l₀ M d base*x+∑ k ∈ Finset.range K,
        tentLevel (fun w => centerCoefficient θ₀ l₀ M d (haar w)) k x := primitive_eq K _ _ x
  rw [path,primitive_sum_eq hs hl,h₃,← h₁]
  simp only [← h₂,← tentLevel_smul_sub]
  rw [← Finset.mul_sum,Finset.sum_sub_distrib]
  ring

theorem measurable_basis (o : Option (List Bool)) : Measurable (basis o) := by
  cases o with
  | none => exact measurable_one.indicator measurableSet_Ioc
  | some w => exact (haar_isStep w).measurable

theorem exists_abs_basis_le (o : Option (List Bool)) : ∃ B, ∀ x, |basis o x| ≤ B := by
  cases o with
  | none => exact ⟨1,DyadicTime.abs_before_le_one 1⟩
  | some w => exact ⟨(√2)^w.length,abs_haar_le_sqrt w⟩

/-- The indicator of the times before s as a sum of the basis functions. -/
theorem before_sum {s : I} (hs : IsStep K (before s)) : before s = fun x => ∑ o ∈ Finset.insertNone (words K), (o.elim (s : ℝ) fun w => dyadicTent w s/(2*(√2)^w.length))*basis o x := by
  funext x
  rw [Finset.sum_insertNone,sum_words]
  by_cases hx : x ∈ Ioc (0 : ℝ) 1
  · rw [before_eq hs hx]
    congr 1
    · change (s : ℝ) = s*(Ioc (0 : ℝ) 1).indicator 1 x
      rw [indicator_of_mem (s := Ioc (0 : ℝ) 1) hx,Pi.one_apply,mul_one]
    · refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun w hw => ?_
      change haar w x/(2*(√2)^k)*dyadicTent w s = dyadicTent w s/(2*(√2)^w.length)*haar w x
      rw [mem_binaryLevel_iff_length_eq.mp hw]
      ring
  · have h₂ : basis none x = 0 := indicator_of_notMem (s := Ioc (0 : ℝ) 1) hx _
    have h₃ (w : List Bool) : basis (some w) x = 0 := HaarBias.haar_zero w hx
    simp [DyadicTime.before_zero s hx,h₂,h₃]

/-- The value of the path at a time that is a boundary point of the cells. -/
theorem path_eq_coefficientAt [FiniteDimensional ℝ V] {C m L κ : ℝ} (h : Smooth M C m L)
    (hκ : 0 < κ) (hI : ∀ a, κ*‖a‖^2 ≤ efficient l₀ M a a) (hn : 0 < n) (hs : IsStep K l)
      (hl : Integrable l unit) (hl₀ : Integrable l₀ unit) {s : I} (hb : IsStep K (before s)) :
    path K θ₀ l₀ M d l s = coefficientAt θ₀ l₀ M d (before s) l := by
  let q : Option (List Bool) → ℝ := fun o => o.elim (s : ℝ) fun w => dyadicTent w s/(2*(√2)^w.length)
  have e₁ : before s = fun x => ∑ o ∈ Finset.insertNone (words K), q o*basis o x := before_sum hb
  have e₂ :=
      element_sum h hl₀ hκ hI (Finset.insertNone (words K)) q (fun _ => (0 : V)) basis
        measurable_basis exists_abs_basis_le
  simp only [smul_zero,Finset.sum_const_zero] at e₂
  rw [← e₁] at e₂
  have ha (o : Option (List Bool)) : Admissible (fun _ => 0) l₀ M (fun _ => 0) (element l₀ M 0 (basis o)).1 (element l₀ M 0 (basis o)).2.1 (element l₀ M 0 (basis o)).2.2 := by
    obtain ⟨B,hB⟩ := exists_abs_basis_le o
    exact admissible_zero h (measurable_basis o) hB
        (efficient_eq_inner h hl₀ hκ hI (measurable_basis o) hB 0) _
  have e₃ := scaled_sum h hl₀ θ₀ d θ₀ hl (Finset.insertNone (words K)) q ha
  rw [← e₂] at e₃
  change coefficientAt θ₀ l₀ M d (before s) l = ∑ o ∈ Finset.insertNone (words K), q o*coefficientAt θ₀ l₀ M d (basis o) l at e₃
  rw [e₃,Finset.sum_insertNone,sum_words,path_eq hn hs hl hl₀]
  congr 1
  · exact mul_comm _ _
  · refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun w hw => ?_
    change _ = dyadicTent w s/(2*(√2)^w.length)*coefficientAt θ₀ l₀ M d (haar w) l
    rw [mem_binaryLevel_iff_length_eq.mp hw]
    ring

end NonparametricBayes.CoxCenter
end
