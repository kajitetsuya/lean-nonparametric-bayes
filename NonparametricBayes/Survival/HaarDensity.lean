/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Survival.DyadicMean
public import NonparametricBayes.PolyaTree.DyadicIntegral

/-! # Haar coefficients of densities and their primitives
The dyadic intervals and the Haar functions are indexed by binary words. The Haar coefficients of an integrable function are the scaled differences of its integrals over the two halves of a dyadic interval. The primitive of a function that is constant on the dyadic cells of depth J is a finite sum of tents, whose heights are the Haar coefficients of the first J levels. Castillo and van der Pas, arXiv:2005.02889v3, pp. 5 and 10 of the PDF.
-/
@[expose] public section
noncomputable section
open MeasureTheory Set unitInterval
namespace NonparametricBayes.HaarDensity
open DyadicMean

/-- The dyadic interval of a word. -/
def wordCell (l : List Bool) : Set ℝ := Ioc ((wordIndex l : ℝ)/2^l.length) (((wordIndex l : ℝ)+1)/2^l.length)

/-- The Haar function of a word. -/
def haar (l : List Bool) (y : ℝ) : ℝ := (√2)^l.length*((wordCell (false::l)).indicator 1 y-(wordCell (true::l)).indicator 1 y)

/-- The integrals of a function over the dyadic intervals. -/
def cellMass (f : ℝ → ℝ) (l : List Bool) : ℝ := ∫ y in wordCell l, f y

theorem measurableSet_wordCell (l : List Bool) : MeasurableSet (wordCell l) := measurableSet_Ioc

theorem mem_wordCell_iff {l : List Bool} {y : ℝ} : y ∈ wordCell l ↔ (wordIndex l : ℝ) <
    2^l.length*y ∧ 2^l.length*y ≤ wordIndex l+1 := by
  have hp : (0 : ℝ) < 2^l.length := by positivity
  rw [wordCell,mem_Ioc,div_lt_iff₀ hp,le_div_iff₀ hp,mul_comm y]

theorem wordCell_nil : wordCell [] = Ioc 0 1 := by simp [wordCell,wordIndex]

theorem wordCell_split_eq (l : List Bool) (y : ℝ) :
    (wordCell (false::l)).indicator (1 : ℝ → ℝ) y+(wordCell (true::l)).indicator 1 y =
      (wordCell l).indicator 1 y := by
  have h₀ : y ∈ wordCell (false::l) ↔ (wordIndex l : ℝ) < 2^l.length*y ∧ 2^l.length*y ≤ wordIndex l+1/2 := by
    rw [mem_wordCell_iff]
    simp only [wordIndex,List.length_cons,pow_succ,Bool.toNat_false]
    push_cast
    constructor <;> rintro ⟨h₁,h₂⟩ <;> constructor <;> linarith
  have h₁ : y ∈ wordCell (true::l) ↔ (wordIndex l : ℝ)+1/2 < 2^l.length*y ∧ 2^l.length*y ≤ wordIndex l+1 := by
    rw [mem_wordCell_iff]
    simp only [wordIndex,List.length_cons,pow_succ,Bool.toNat_true]
    push_cast
    constructor <;> rintro ⟨h₁,h₂⟩ <;> constructor <;> linarith
  have h₂ := mem_wordCell_iff (l := l) (y := y)
  by_cases a : y ∈ wordCell (false::l)
  · have b : y ∉ wordCell (true::l) := fun b => by linarith [(h₀.mp a).2,(h₁.mp b).1]
    have c : y ∈ wordCell l := h₂.mpr ⟨(h₀.mp a).1,by linarith [(h₀.mp a).2]⟩
    simp [a,b,c]
  by_cases b : y ∈ wordCell (true::l)
  · have c : y ∈ wordCell l := h₂.mpr ⟨by linarith [(h₁.mp b).1],(h₁.mp b).2⟩
    simp [a,b,c]
  have c : y ∉ wordCell l := fun c => by
    rcases le_or_gt (2^l.length*y) (wordIndex l+1/2) with h | h
    · exact a (h₀.mpr ⟨(h₂.mp c).1,h⟩)
    · exact b (h₁.mpr ⟨h,(h₂.mp c).2⟩)
  simp [a,b,c]

/-- The dyadic intervals of a level are a partition of the unit interval. -/
theorem sum_wordCell (J : ℕ) (y : ℝ) : ∑ l ∈ binaryLevel J, (wordCell l).indicator (1 : ℝ → ℝ) y = (Ioc (0 : ℝ) 1).indicator 1 y := by
  induction J with
  | zero => rw [binaryLevel_zero,Finset.sum_singleton,wordCell_nil]
  | succ J ih => rw [sum_binaryLevel_succ,← ih]; exact Finset.sum_congr rfl fun l _ => wordCell_split_eq l y

theorem wordCell_subset {l : List Bool} : wordCell l ⊆ Ioc 0 1 := by
  intro y hy
  have h := sum_wordCell l.length y
  by_contra hn
  rw [indicator_of_notMem (s := Ioc (0 : ℝ) 1) hn] at h
  have h₁ :=
      (Finset.sum_eq_zero_iff_of_nonneg fun l _ => indicator_nonneg (fun _ _ => zero_le_one) y).mp h
        l (mem_binaryLevel_iff_length_eq.mpr rfl)
  rw [indicator_of_mem (s := wordCell l) hy] at h₁
  exact one_ne_zero h₁

theorem wordCell_eq {l : List Bool} {y : ℝ} (hy : y ∈ wordCell l) : wordCell l = cell l.length y := by
  have e : ⌈(2 : ℝ)^l.length*y⌉ = (wordIndex l : ℤ)+1 := by
    rw [Int.ceil_eq_iff]
    push_cast
    exact ⟨by linarith [(mem_wordCell_iff.mp hy).1],(mem_wordCell_iff.mp hy).2⟩
  rw [cell_eq,e,wordCell]
  push_cast
  rw [add_sub_cancel_right]

theorem volume_wordCell_eq (l : List Bool) : volume.real (wordCell l) = ((2 : ℝ)^l.length)⁻¹ := by
  have hp : (0 : ℝ) < 2^l.length := by positivity
  rw [wordCell,Real.volume_real_Ioc_of_le (div_le_div_of_nonneg_right (by linarith) hp.le)]
  field_simp
  ring

variable {f : ℝ → ℝ}

theorem cellMass_add_cellMass_eq_cellMass (hf : IntegrableOn f (Ioc 0 1)) (l : List Bool) :
    cellMass f (false::l)+cellMass f (true::l) = cellMass f l := by
  have e (k : List Bool) : cellMass f k = ∫ y in Ioc (0 : ℝ) 1, (wordCell k).indicator 1 y*f y := by
    have h : ∀ y, (wordCell k).indicator (1 : ℝ → ℝ) y*f y = (wordCell k).indicator f y := fun y => by
      by_cases hy : y ∈ wordCell k <;> simp [hy]
    simp only [h]
    rw [setIntegral_indicator (measurableSet_wordCell k),inter_eq_self_of_subset_right wordCell_subset,cellMass]
  have hi (k : List Bool) : IntegrableOn (fun y => (wordCell k).indicator 1 y*f y) (Ioc 0 1) := by
    have h : (fun y => (wordCell k).indicator (1 : ℝ → ℝ) y*f y) = (wordCell k).indicator f := by
      funext y
      by_cases hy : y ∈ wordCell k <;> simp [hy]
    rw [h]
    exact Integrable.indicator hf (measurableSet_wordCell k)
  rw [e,e,e,← integral_add (hi _) (hi _)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
  simp only [← add_mul,wordCell_split_eq]

/-- The Haar coefficient is the scaled difference of the integrals over the two halves. -/
theorem haarMass_eq (hf : IntegrableOn f (Ioc 0 1)) (l : List Bool) : haarMass (cellMass f) l = ∫ y in Ioc (0 : ℝ) 1, f y*haar l y := by
  have h (k : List Bool) : IntegrableOn ((wordCell k).indicator f) (Ioc 0 1) := Integrable.indicator hf (measurableSet_wordCell k)
  have e (k : List Bool) : cellMass f k = ∫ y in Ioc (0 : ℝ) 1, (wordCell k).indicator f y := by
    rw [setIntegral_indicator (measurableSet_wordCell k),inter_eq_self_of_subset_right wordCell_subset,cellMass]
  rw [haarMass,e,e,← integral_sub (h _) (h _),← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
  change _ = f y*((√2)^l.length*((wordCell (false::l)).indicator 1 y-(wordCell (true::l)).indicator 1 y))
  by_cases h₀ : y ∈ wordCell (false::l) <;> by_cases h₁ : y ∈ wordCell (true::l) <;> simp [h₀,h₁] <;> ring

theorem haar_isStep (l : List Bool) : IsStep (l.length+1) (haar l) := by
  have h (k : List Bool) : IsStep k.length ((wordCell k).indicator (1 : ℝ → ℝ)) := fun x y hy => by
    by_cases hx : x ∈ wordCell k
    · have : y ∈ wordCell k := by rwa [wordCell_eq hx]
      rw [indicator_of_mem (s := wordCell k) hx,indicator_of_mem (s := wordCell k) this]
      rfl
    · have : y ∉ wordCell k := fun hn => hx (by
        rw [wordCell_eq hn]
        exact (Eq.symm hy : ⌈(2 : ℝ)^k.length*x⌉ = ⌈(2 : ℝ)^k.length*y⌉))
      rw [indicator_of_notMem (s := wordCell k) hx,indicator_of_notMem (s := wordCell k) this]
  intro x y hy
  rw [haar,haar,h (false::l) x y hy,h (true::l) x y hy]

theorem abs_haar_eq_sqrt (l : List Bool) (y : ℝ) : |haar l y| =
    (√2)^l.length*(wordCell l).indicator 1 y := by
  have hs := wordCell_split_eq l y
  have hp : (0 : ℝ) ≤ (√2)^l.length := by positivity
  rw [haar,abs_mul,abs_of_nonneg hp,← hs]
  congr 1
  by_cases h₀ : y ∈ wordCell (false::l) <;> by_cases h₁ : y ∈ wordCell (true::l)
  · have : (wordCell l).indicator (1 : ℝ → ℝ) y ≤ 1 := indicator_apply_le' (fun _ => le_rfl) fun _ => zero_le_one
    rw [← hs] at this
    simp only [indicator_of_mem h₀,indicator_of_mem h₁,Pi.one_apply] at this
    norm_num at this
  · simp [h₀,h₁]
  · simp [h₀,h₁]
  · simp [h₀,h₁]

theorem abs_haar_le_sqrt (l : List Bool) (y : ℝ) : |haar l y| ≤ (√2)^l.length := by
  rw [abs_haar_eq_sqrt]
  exact mul_le_of_le_one_right (by positivity) (indicator_apply_le' (fun _ => le_rfl) fun _ => zero_le_one)

/-- The primitive of a step function is the piecewise linear function of its integrals. -/
theorem primitive_eq {J : ℕ} (hs : IsStep J f) (x : I) : ∫ y in Ioc (0 : ℝ) x, f y = levelIntegral (cellMass f) J x := by
  have hp : (0 : ℝ) < 2^J := by positivity
  -- the integral over a part of one interval
  have part {l : List Bool} (hl : l.length = J) : ∫ y in Ioc (0 : ℝ) x, (wordCell l).indicator f y = cellMass f l*dyadicRamp l x := by
    have hq : ((wordIndex l : ℝ)+1)/2^J ∈ wordCell l := by
      rw [mem_wordCell_iff,hl,mul_div_cancel₀ _ hp.ne']
      exact ⟨by linarith,le_rfl⟩
    have hc : ∀ y ∈ wordCell l, f y = f (((wordIndex l : ℝ)+1)/2^J) := fun y hy => hs _ y (by
      have h := wordCell_eq hq
      rw [hl] at h
      rwa [← h])
    have h₁ : cellMass f l = f (((wordIndex l : ℝ)+1)/2^J)*((2 : ℝ)^J)⁻¹ := by
      rw [cellMass,setIntegral_congr_fun (measurableSet_wordCell l) hc,setIntegral_const,
          volume_wordCell_eq,hl,smul_eq_mul,mul_comm]
    have h₂ : Ioc (0 : ℝ) x ∩ wordCell l = Ioc ((wordIndex l : ℝ)/2^J) (min x (((wordIndex l : ℝ)+1)/2^J)) := by
      rw [wordCell,hl,Ioc_inter_Ioc]
      congr 1
      exact max_eq_right (div_nonneg (Nat.cast_nonneg _) hp.le)
    have h₃ : volume.real (Ioc (0 : ℝ) x ∩ wordCell l) = ((2 : ℝ)^J)⁻¹*dyadicRamp l x := by
      rw [h₂,Real.volume_real_Ioc,dyadicRamp,dyadicUnitRamp,hl]
      have e : min (x : ℝ) (((wordIndex l : ℝ)+1)/2^J)-(wordIndex l : ℝ)/2^J = ((2 : ℝ)^J)⁻¹*min 1 ((x : ℝ)*2^J-wordIndex l) := by
        rw [mul_min_of_nonneg _ _ (inv_nonneg.mpr hp.le),min_comm,← min_sub_sub_right]
        congr 1
        · field_simp
          ring
        · field_simp
      rw [e,max_comm,mul_max_of_nonneg _ _ (inv_nonneg.mpr hp.le),mul_zero]
    rw [setIntegral_indicator (measurableSet_wordCell l),setIntegral_congr_fun (measurableSet_Ioc.inter (measurableSet_wordCell l)) fun y hy => hc y hy.2,setIntegral_const,h₃,h₁,smul_eq_mul]
    ring
  have hi {l : List Bool} (hl : l.length = J) : IntegrableOn ((wordCell l).indicator f) (Ioc 0 x) := by
    have hq : ((wordIndex l : ℝ)+1)/2^J ∈ wordCell l := by
      rw [mem_wordCell_iff,hl,mul_div_cancel₀ _ hp.ne']
      exact ⟨by linarith,le_rfl⟩
    have hc : (wordCell l).indicator f = (wordCell l).indicator fun _ => f (((wordIndex l : ℝ)+1)/2^J) := indicator_congr fun y hy => hs _ y (by
      have h := wordCell_eq hq
      rw [hl] at h
      rwa [← h])
    rw [hc]
    exact Integrable.indicator (integrableOn_const measure_Ioc_lt_top.ne) (measurableSet_wordCell l)
  have e : ∫ y in Ioc (0 : ℝ) x, f y = ∫ y in Ioc (0 : ℝ) x, ∑ l ∈ binaryLevel J, (wordCell l).indicator f y := by
    refine setIntegral_congr_fun measurableSet_Ioc fun y hy => ?_
    have h := sum_wordCell J y
    rw [indicator_of_mem (s := Ioc (0 : ℝ) 1) ⟨hy.1,hy.2.trans x.2.2⟩] at h
    have h₁ : ∀ l, (wordCell l).indicator f y = (wordCell l).indicator 1 y*f y := fun l => by
      by_cases hy : y ∈ wordCell l <;> simp [hy]
    simp only [h₁]
    rw [← Finset.sum_mul,h,Pi.one_apply,one_mul]
  rw [e,integral_finsetSum _ fun l hl => hi (mem_binaryLevel_iff_length_eq.mp hl),levelIntegral]
  exact Finset.sum_congr rfl fun l hl => part (mem_binaryLevel_iff_length_eq.mp hl)

/-- The expansion of the primitive of a step function in tents. -/
theorem primitive_sum_eq {J : ℕ} (hs : IsStep J f) (hf : IntegrableOn f (Ioc 0 1)) (x : I) :
    ∫ y in Ioc (0 : ℝ) x, f y = (∫ y in Ioc (0 : ℝ) 1, f y)*x+∑ k ∈ Finset.range J, tentLevel (haarMass (cellMass f)) k x := by
  rw [primitive_eq hs,levelIntegral_sum (cellMass_add_cellMass_eq_cellMass hf),cellMass,
      wordCell_nil]

end NonparametricBayes.HaarDensity
end
