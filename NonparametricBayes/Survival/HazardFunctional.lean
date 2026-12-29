/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Survival.HazardPath

/-! # Linear combinations of the values of the cumulative hazard
At a time s that is a multiple of 2^(-K), the indicator of (0,s] is the sum of its Haar expansion with the levels below K. Hence the value at s of the centered cumulative hazard is the centered linear functional of the hazard rate with this indicator. This gives the finite-dimensional limits in Theorem 3 of Castillo and van der Pas, arXiv:2005.02889v3.
-/
@[expose] public section
noncomputable section
open MeasureTheory Set unitInterval
namespace NonparametricBayes.HazardFunctional
open DyadicMean HaarDensity HazardExpansion HazardCoefficient HazardPath

/-- The indicator of the times up to s. -/
def before (s : I) : ℝ → ℝ := (Ioc (0 : ℝ) s).indicator 1

/-- The scaled indicator of a dyadic interval. -/
def bump (K : ℕ) (u : ℝ) : ℝ → ℝ := fun y => 2^K*(cell K u).indicator 1 y

theorem bump_isStep (K : ℕ) (u : ℝ) : IsStep K (bump K u) := fun x y hy => by
  have e : cell K y = cell K x := cell_congr hy
  have h : y ∈ cell K u ↔ x ∈ cell K u := ⟨fun h => by rw [← cell_congr h,e]; exact mem_cell K x,fun h => by rw [← cell_congr h]; exact hy⟩
  unfold bump
  by_cases hx : x ∈ cell K u
  · rw [indicator_of_mem (s := cell K u) hx,indicator_of_mem (s := cell K u) (h.mpr hx),Pi.one_apply,Pi.one_apply]
  · rw [indicator_of_notMem (s := cell K u) hx,indicator_of_notMem (s := cell K u) (mt h.mp hx)]

/-- The integral of a step function against the scaled indicator. -/
theorem integral_bump {K : ℕ} {u : ℝ} {g : ℝ → ℝ} {S : Set ℝ} (hS : cell K u ⊆ S) (hg : IsStep K g) : ∫ y in S, bump K u y*g y = g u := by
  have e : ∀ y, bump K u y*g y = 2^K*(cell K u).indicator g y := fun y => by
    unfold bump
    by_cases hy : y ∈ cell K u <;> simp [hy]
  simp only [e]
  rw [integral_const_mul,setIntegral_indicator (measurableSet_cell K u),inter_eq_self_of_subset_right hS]
  exact hg.cellMean_eq u

theorem integrableOn_bump (K : ℕ) (u : ℝ) (S : Set ℝ) (hS : volume S ≠ ⊤) :
    IntegrableOn (bump K u) S :=
  ((integrableOn_const (C := (1 : ℝ)) hS).indicator (measurableSet_cell K u)).const_mul _

/-- The Haar expansion of the indicator of (0,s]. -/
theorem before_eq {K : ℕ} {s : I} (hs : IsStep K (before s)) {u : ℝ} (hu : u ∈ Ioc (0 : ℝ) 1) :
    before s u = s+∑ k ∈ Finset.range K, tentLevel (fun l => haar l u) k s := by
  have hc : cell K u ⊆ Ioc (0 : ℝ) 1 := fun y hy => cell_unit_le hu hy
  have h₁ : ∫ y in Ioc (0 : ℝ) s, bump K u y = before s u := by
    rw [← integral_bump hc hs]
    have e : ∀ y, bump K u y*before s y = (Ioc (0 : ℝ) s).indicator (bump K u) y := fun y => by
      unfold before
      by_cases hy : y ∈ Ioc (0 : ℝ) s
      · rw [indicator_of_mem (s := Ioc (0 : ℝ) s) hy,indicator_of_mem (s := Ioc (0 : ℝ) s) hy,Pi.one_apply,mul_one]
      · rw [indicator_of_notMem (s := Ioc (0 : ℝ) s) hy,indicator_of_notMem (s := Ioc (0 : ℝ) s) hy,mul_zero]
    simp only [e]
    rw [setIntegral_indicator measurableSet_Ioc,inter_eq_self_of_subset_right (Ioc_subset_Ioc_right s.2.2)]
  have i := integrableOn_bump K u (Ioc (0 : ℝ) 1) measure_Ioc_lt_top.ne
  have h₂ : ∫ y in Ioc (0 : ℝ) 1, bump K u y = 1 := by
    have h := integral_bump (g := fun _ => 1) hc fun _ _ _ => rfl
    simpa using h
  rw [← h₁,primitive_sum_eq (bump_isStep K u) i,h₂,one_mul]
  refine congrArg (_+·) (Finset.sum_congr rfl fun k hk => ?_)
  unfold tentLevel
  refine Finset.sum_congr rfl fun l hl => ?_
  have hk' : l.length+1 ≤ K := by
    rw [mem_binaryLevel_iff_length_eq.mp hl]
    exact Finset.mem_range.mp hk
  rw [haarMass_eq i,integral_bump hc ((haar_isStep l).mono hk')]

variable {n : ℕ} {ν : Measure ℝ} {d : Fin n → ℝ × Bool} {l₀ l : ℝ → ℝ}

/-- The centered coefficient is linear. -/
theorem coefficient_sum {ι : Type*} (S : Finset ι) (a : ι → ℝ) (ψ h : ι → ℝ → ℝ) (i₁ : ∀ i ∈ S, Integrable (fun x => (l x-l₀ x)*ψ i x) ν) (i₂ : ∀ i ∈ S, Integrable (fun x => l₀ x*h i x) ν) :
    coefficient ν d l₀ (fun x => ∑ i ∈ S, a i*ψ i x) (fun x => ∑ i ∈ S, a i*h i x) l = ∑ i ∈ S, a i*coefficient ν d l₀ (ψ i) (h i) l := by
  have e₁ : ∫ x, (l x-l₀ x)*∑ i ∈ S, a i*ψ i x ∂ν = ∑ i ∈ S, a i*∫ x, (l x-l₀ x)*ψ i x ∂ν := by
    have e : ∀ x, (l x-l₀ x)*∑ i ∈ S, a i*ψ i x = ∑ i ∈ S, a i*((l x-l₀ x)*ψ i x) := fun x => by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by ring
    simp only [e]
    rw [integral_finsetSum _ fun i hi => (i₁ i hi).const_mul (a i)]
    exact Finset.sum_congr rfl fun i _ => integral_const_mul _ _
  have e₂ (y : ℝ) : ∫ x in Iic y, l₀ x*∑ i ∈ S, a i*h i x ∂ν = ∑ i ∈ S, a i*∫ x in Iic y, l₀ x*h i x ∂ν := by
    have e : ∀ x, l₀ x*∑ i ∈ S, a i*h i x = ∑ i ∈ S, a i*(l₀ x*h i x) := fun x => by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by ring
    simp only [e]
    rw [integral_finsetSum _ fun i hi => ((i₂ i hi).integrableOn).const_mul (a i)]
    exact Finset.sum_congr rfl fun i _ => integral_const_mul _ _
  have e₃ : scoreAt ν l₀ d (fun x => ∑ i ∈ S, a i*h i x) = ∑ i ∈ S, a i*scoreAt ν l₀ d (h i) := by
    have e : ∀ j : Fin n, ((if (d j).2 = true then ∑ i ∈ S, a i*h i (d j).1 else 0)-∫ x in Iic (d j).1, l₀ x*∑ i ∈ S, a i*h i x ∂ν) = ∑ i ∈ S, a i*((if (d j).2 = true then h i (d j).1 else 0)-∫ x in Iic (d j).1, l₀ x*h i x ∂ν) := fun j => by
      rw [e₂]
      split_ifs
      · rw [← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun i _ => (mul_sub _ _ _).symm
      · rw [zero_sub,← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun i _ => by ring
    unfold scoreAt
    simp only [e]
    rw [Finset.sum_comm,Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.mul_sum,mul_div_assoc]
  rw [coefficient,e₁,e₃,Finset.mul_sum,← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [coefficient]
  ring

/-- The centered coefficient does not depend on the values of the functions at the times outside the unit interval, if these functions are zero there. -/
def value (l₀ m : ℝ → ℝ) (d : Fin n → ℝ × Bool) (ψ l : ℝ → ℝ) : ℝ := coefficient unit d l₀ ψ (fun x => ψ x/m x) l

variable {m : ℝ → ℝ} {K : ℕ}

theorem value_sum {ι : Type*} (S : Finset ι) (a : ι → ℝ) (ψ : ι → ℝ → ℝ) (i₁ : ∀ i ∈ S, Integrable (fun x => (l x-l₀ x)*ψ i x) unit) (i₂ : ∀ i ∈ S, Integrable (fun x => l₀ x*(ψ i x/m x)) unit) :
    value l₀ m d (fun x => ∑ i ∈ S, a i*ψ i x) l = ∑ i ∈ S, a i*value l₀ m d (ψ i) l := by
  have e : (fun x => (∑ i ∈ S, a i*ψ i x)/m x) = fun x => ∑ i ∈ S, a i*(ψ i x/m x) := by
    funext x
    rw [Finset.sum_div]
    exact Finset.sum_congr rfl fun i _ => mul_div_assoc _ _ _
  rw [value,e]
  exact coefficient_sum S a ψ (fun i x => ψ i x/m x) i₁ i₂

/-- The words with fewer than K letters. -/
def words (K : ℕ) : Finset (List Bool) := (Finset.range K).biUnion binaryLevel

theorem sum_words {M : Type*} [AddCommMonoid M] (K : ℕ) (f : List Bool → M) : ∑ l ∈ words K, f l = ∑ k ∈ Finset.range K, ∑ l ∈ binaryLevel k, f l := by
  refine Finset.sum_biUnion fun i _ j _ hij => Finset.disjoint_left.mpr fun l hi hj => hij ?_
  exact (mem_binaryLevel_iff_length_eq.mp hi).symm.trans (mem_binaryLevel_iff_length_eq.mp hj)

/-- The basis functions: none is the constant function, and some l is the Haar function of l. -/
def basis : Option (List Bool) → ℝ → ℝ := fun o => o.elim base haar

/-- The value of the path at a dyadic time. -/
theorem path_eq_value (hn : 0 < n) (hl' : IsStep K l) (hl : Integrable l unit)
    (hl₀ : Integrable l₀ unit) {s : I} (hs : IsStep K (before s))
      (hd : ∀ (f : ℝ → ℝ) (o : Option (List Bool)), Integrable f unit →
        Integrable (fun x => f x*basis o x) unit)
          (hi : ∀ o, Integrable (fun x => l₀ x*(basis o x/m x)) unit) :
    path K l₀ m d l s = value l₀ m d (before s) l := by
  classical
  let a : Option (List Bool) → ℝ := fun o => o.elim (s : ℝ) fun w => dyadicTent w s/(2*(√2)^w.length)
  have e : before s = fun x => ∑ o ∈ Finset.insertNone (words K), a o*basis o x := by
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
    · have h₁ : before s x = 0 := indicator_of_notMem (s := Ioc (0 : ℝ) s) (fun h => hx ⟨h.1,h.2.trans s.2.2⟩) _
      have h₂ : basis none x = 0 := indicator_of_notMem (s := Ioc (0 : ℝ) 1) hx _
      have h₃ (w : List Bool) : basis (some w) x = 0 := by
        have h₄ := abs_haar_eq_sqrt w x
        rw [indicator_of_notMem (s := wordCell w) fun h => hx (wordCell_subset h),mul_zero] at h₄
        exact abs_eq_zero.mp h₄
      simp [h₁,h₂,h₃]
  rw [e,value_sum _ _ _ (fun o _ => hd _ o (hl.sub hl₀)) fun o _ => hi o,Finset.sum_insertNone,sum_words,path_eq hn hl' hl hl₀]
  congr 1
  · exact mul_comm _ _
  · refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun w hw => ?_
    change _ = dyadicTent w s/(2*(√2)^w.length)*coefficient unit d l₀ (haar w) (fun x => haar w x/m x) l
    rw [mem_binaryLevel_iff_length_eq.mp hw]
    ring

end NonparametricBayes.HazardFunctional
end
