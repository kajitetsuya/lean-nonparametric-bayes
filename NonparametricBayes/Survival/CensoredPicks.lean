/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Survival.CensoredData

/-! # Censored observations from a Poisson process
GV (2017), Section 13.4, pp. 409–412. Given a random measure on pairs of a time and a mark, every observation is either censored or a failure at the time of a point, with a weight that depends on the point. If the random measure is the sum of fixed points and a Poisson process, then the joint law of the observations and of the random measure has a density with respect to the reference measure of the data. Given the data, a point with a random mark is added at every fresh failure time.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology
namespace NonparametricBayes.CensoredPicks
open FinitePoisson WeightedKernels MarkedProducts PoissonPicks CensoredData

universe u v

variable {S : Type u} {Y : Type v} [MeasurableSpace S] [MeasurableSpace Y]

/-- The unnormalized law of one observation without the survival factor. -/
def bare {b : S × Y → ℝ≥0} (hb : Measurable b) (C : S) : Kernel (Measure (S × Y)) (S × Bool) := Kernel.const _ (Measure.dirac (C,false))+(sized hb).map fun z => (z.1,true)

theorem measurable_failure : Measurable fun z : S × Y => (z.1,true) := measurable_fst.prodMk measurable_const

instance {b : S × Y → ℝ≥0} (hb : Measurable b) (C : S) : IsSFiniteKernel (bare hb C) := by unfold bare; infer_instance

theorem isFiniteMeasure_sized {b : S × Y → ℝ≥0} (hb : Measurable b) (N : Measure (S × Y)) :
    IsFiniteMeasure (sized hb N) := by
  have h : sized hb N = selfKernel (N.withDensity fun z => (b z : ℝ≥0∞)) := rfl
  rw [h]
  by_cases hN : (N.withDensity fun z => (b z : ℝ≥0∞)) univ < ⊤
  · rw [selfKernel_apply hN]
    exact ⟨hN⟩
  · have h₁ : selfKernel (N.withDensity fun z => (b z : ℝ≥0∞)) = 0 := by
      rw [selfKernel,Kernel.sum_apply]
      refine Measure.ext fun A hA => ?_
      rw [Measure.sum_apply _ hA,FunLike.coe_zero,Pi.zero_apply]
      refine tsum_eq_zero_iff.mpr fun k => ?_
      have h₂ : massKernel k (N.withDensity fun z => (b z : ℝ≥0∞)) = 0 := indicator_of_notMem (s := {N : Measure (S × Y) | (k : ℝ≥0∞) ≤ N univ ∧ N univ < k+1}) (fun h => hN (h.2.trans (by finiteness))) _
      rw [h₂,FunLike.coe_zero,Pi.zero_apply]
    rw [h₁]
    infer_instance

instance {b : S × Y → ℝ≥0} (hb : Measurable b) (C : S) (N : Measure (S × Y)) : IsFiniteMeasure (bare hb C N) := by
  have := isFiniteMeasure_sized hb N
  have h : bare hb C N = Measure.dirac (C,false)+(sized hb N).map fun z => (z.1,true) := by
    rw [bare,add_apply,Kernel.const_apply,Kernel.map_apply _ measurable_failure]
  rw [h]
  infer_instance

theorem lintegral_bare {b : S × Y → ℝ≥0} (hb : Measurable b) (C : S) (N : Measure (S × Y)) {f : S × Bool → ℝ≥0∞} (hf : Measurable f) : ∫⁻ x, f x ∂bare hb C N = f (C,false)+∫⁻ z, f (z.1,true) ∂sized hb N := by
  rw [bare,add_apply,lintegral_add_measure,Kernel.const_apply,lintegral_dirac' _ hf,Kernel.lintegral_map _ measurable_failure _ hf]

variable [MeasurableEq S] (ρ : Kernel S Y) (y₀ : Y)

/-- The law of the mark at an observation, which is trivial if the observation is not a fresh failure. -/
def markLaw {K n : ℕ} (i : Fin n) : Kernel ((Fin K → S) × (Fin n → S × Bool)) Y := by
  classical exact Kernel.piecewise (s := {p : (Fin K → S) × (Fin n → S × Bool) | Fresh p.1 p.2 i}) (measurableSet_fresh i) (ρ.comap (fun p => (p.2 i).1) ((measurable_pi_apply i).comp measurable_snd).fst) (Kernel.const _ (Measure.dirac y₀))

instance [IsSFiniteKernel ρ] {K n : ℕ} (i : Fin n) : IsSFiniteKernel (markLaw (K := K) ρ y₀ i) := by unfold markLaw; infer_instance

theorem markLaw_eq_fst {K n : ℕ} {i : Fin n} {τ : Fin K → S} {d : Fin n → S × Bool}
    (h : Fresh τ d i) : markLaw ρ y₀ i (τ,d) = ρ (d i).1 := by
  classical
  rw [markLaw,Kernel.piecewise_apply]
  exact ite_eq_left (c := Fresh τ d i) h

theorem markLaw_of_not {K n : ℕ} {i : Fin n} {τ : Fin K → S} {d : Fin n → S × Bool} (h : ¬Fresh τ d i) : markLaw ρ y₀ i (τ,d) = Measure.dirac y₀ := by
  classical
  rw [markLaw,Kernel.piecewise_apply]
  exact ite_eq_right (c := Fresh τ d i) h

instance [∀ x, SigmaFinite (ρ x)] {K n : ℕ} (i : Fin n) (p : (Fin K → S) × (Fin n → S × Bool)) : SigmaFinite (markLaw ρ y₀ i p) := by
  by_cases h : Fresh p.1 p.2 i
  · rw [show markLaw ρ y₀ i p = ρ (p.2 i).1 from markLaw_eq_fst ρ y₀ h]
    infer_instance
  · rw [show markLaw ρ y₀ i p = Measure.dirac y₀ from markLaw_of_not ρ y₀ h]
    infer_instance

variable {ρ y₀}

open Classical in
/-- The points that are added at the fresh failure times. -/
def added {J : Type*} {n : ℕ} (τ : J → S) (d : Fin n → S × Bool) (s : Fin n → Y) : Measure (S × Y) := ∑ i, if Fresh τ d i then Measure.dirac ((d i).1,s i) else 0

open Classical in
/-- The product of the weights of all failures. -/
def weight {K n : ℕ} (b : Fin n → S × Y → ℝ≥0∞) (y : Fin K → S × Y) (d : Fin n → S × Bool) (s : Fin n → Y) : ℝ≥0∞ :=
  (∏ k, hit b d (y k))*∏ i, if Fresh (fun k => (y k).1) d i then hit b d ((d i).1,s i) else 1

theorem measurable_added (K n : ℕ) : Measurable fun p : ((Fin K → S) × (Fin n → S × Bool)) × (Fin n → Y) => added p.1.1 p.1.2 p.2 := by
  classical
  unfold added
  refine Finset.measurable_fun_sum _ fun i _ => Measurable.ite (measurable_fst (measurableSet_fresh i)) (Measure.measurable_dirac.comp ?_) measurable_const
  exact ((measurable_pi_apply i).comp measurable_fst.snd).fst.prodMk ((measurable_pi_apply i).comp measurable_snd)

omit [MeasurableEq S] in
theorem measurable_times (K : ℕ) : Measurable fun y : Fin K → S × Y => fun k => (y k).1 := Measurable.of_eval fun k => (measurable_pi_apply k).fst

theorem measurable_weight {K n : ℕ} {b : Fin n → S × Y → ℝ≥0∞} (hb : ∀ i, Measurable (b i)) : Measurable fun p : ((Fin K → S × Y) × (Fin n → S × Bool)) × (Fin n → Y) => weight b p.1.1 p.1.2 p.2 := by
  classical
  unfold weight
  refine Measurable.mul (Finset.measurable_fun_prod _ fun k _ => ?_) (Finset.measurable_fun_prod _ fun i _ => Measurable.ite ?_ ?_ measurable_const)
  · exact (measurable_hit hb).comp (measurable_fst.snd.prodMk ((measurable_pi_apply k).comp measurable_fst.fst))
  · exact (((measurable_times K).comp measurable_fst.fst).prodMk measurable_fst.snd) (measurableSet_fresh i)
  · exact (measurable_hit hb).comp (measurable_fst.snd.prodMk (((measurable_pi_apply i).comp measurable_fst.snd).fst.prodMk ((measurable_pi_apply i).comp measurable_snd)))

variable (ρ y₀) in
/-- The mean over the marks and over the Poisson process given the data. -/
def cell (ν : Measure (S × Y)) [SFinite ν] {K n : ℕ} (b : Fin n → S × Y → ℝ≥0∞) (F : (Fin n → S × Bool) × Measure (S × Y) → ℝ≥0∞) (y : Fin K → S × Y) (d : Fin n → S × Bool) : ℝ≥0∞ :=
  ∫⁻ s, weight b y d s*∫⁻ N, F (d,points y+added (fun k => (y k).1) d s+N) ∂PoissonProcess.law ν ∂(Measure.pi fun i => markLaw ρ y₀ i (fun k => (y k).1,d))

theorem measurable_mean (ν : Measure (S × Y)) [SFinite ν] {K n : ℕ} {F : (Fin n → S × Bool) × Measure (S × Y) → ℝ≥0∞} (hF : Measurable F) :
    Measurable fun p : ((Fin K → S × Y) × (Fin n → S × Bool)) × (Fin n → Y) => ∫⁻ N, F (p.1.2,points p.1.1+added (fun k => (p.1.1 k).1) p.1.2 p.2+N) ∂PoissonProcess.law ν := by
  have h₁ : Measurable fun p : ((Fin K → S × Y) × (Fin n → S × Bool)) × (Fin n → Y) => added (fun k => (p.1.1 k).1) p.1.2 p.2 := (measurable_added K n).comp ((((measurable_times K).comp measurable_fst.fst).prodMk measurable_fst.snd).prodMk measurable_snd)
  have h₂ : Measurable fun q : (((Fin K → S × Y) × (Fin n → S × Bool)) × (Fin n → Y)) × Measure (S × Y) => F (q.1.1.2,points q.1.1.1+added (fun k => (q.1.1.1 k).1) q.1.1.2 q.1.2+q.2) :=
    hF.comp (measurable_fst.fst.snd.prodMk ((((measurable_points K).comp measurable_fst.fst.fst).add (h₁.comp measurable_fst)).add measurable_snd))
  exact h₂.lintegral_prod_right'

theorem measurable_cell [IsSFiniteKernel ρ] [∀ x, SigmaFinite (ρ x)] (ν : Measure (S × Y)) [SFinite ν] {K n : ℕ} {b : Fin n → S × Y → ℝ≥0∞} (hb : ∀ i, Measurable (b i)) {F : (Fin n → S × Bool) × Measure (S × Y) → ℝ≥0∞} (hF : Measurable F) :
    Measurable fun p : (Fin K → S × Y) × (Fin n → S × Bool) => cell ρ y₀ ν b F p.1 p.2 := by
  have hm : Measurable fun p : (Fin K → S × Y) × (Fin n → S × Bool) => ((fun k => (p.1 k).1,p.2) : (Fin K → S) × (Fin n → S × Bool)) := ((measurable_times K).comp measurable_fst).prodMk measurable_snd
  have h₀ (i : Fin n) (p : (Fin K → S × Y) × (Fin n → S × Bool)) : SigmaFinite ((markLaw ρ y₀ i).comap (fun p : (Fin K → S × Y) × (Fin n → S × Bool) => ((fun k => (p.1 k).1,p.2) : (Fin K → S) × (Fin n → S × Bool))) hm p) := by
    change SigmaFinite (markLaw ρ y₀ i (fun k => (p.1 k).1,p.2))
    infer_instance
  exact measurable_pi_kernel (fun i => (markLaw ρ y₀ i).comap _ hm) ((measurable_weight hb).mul (measurable_mean ν hF))

/-- The data and the random measure after the first observation. -/
def after {n : ℕ} (F : (Fin (n+1) → S × Bool) × Measure (S × Y) → ℝ≥0∞) (x : S × Bool) (p : (Fin n → S × Bool) × Measure (S × Y)) : ℝ≥0∞ := F (Fin.cons (α := fun _ => S × Bool) x p.1,p.2)

omit [MeasurableEq S] in
theorem measurable_after {n : ℕ} {F : (Fin (n+1) → S × Bool) × Measure (S × Y) → ℝ≥0∞} (hF : Measurable F) : Measurable fun q : (S × Bool) × (Fin n → S × Bool) × Measure (S × Y) => after F q.1 q.2 :=
  hF.comp (((measurable_cons (S × Bool) n).comp (measurable_fst.prodMk measurable_snd.fst)).prodMk measurable_snd.snd)

section Cells
variable [∀ x, SigmaFinite (ρ x)] (ν : Measure (S × Y)) [SFinite ν] {K n : ℕ} {b : Fin (n+1) → S × Y → ℝ≥0∞} (hb : ∀ i, Measurable (b i)) {F : (Fin (n+1) → S × Bool) × Measure (S × Y) → ℝ≥0∞} (hF : Measurable F) (y : Fin K → S × Y)
include hb hF

theorem cell_cons (x : S × Bool) (d : Fin n → S × Bool) :
    cell ρ y₀ ν b F y (Fin.cons (α := fun _ => S × Bool) x d) = ∫⁻ a, ∫⁻ s, weight b y (Fin.cons (α := fun _ => S × Bool) x d) (Fin.cons (α := fun _ => Y) a s)*
      ∫⁻ N, F (Fin.cons (α := fun _ => S × Bool) x d,points y+added (fun k => (y k).1) (Fin.cons (α := fun _ => S × Bool) x d) (Fin.cons (α := fun _ => Y) a s)+N) ∂PoissonProcess.law ν
        ∂(Measure.pi fun i : Fin n => markLaw ρ y₀ i.succ (fun k => (y k).1,Fin.cons (α := fun _ => S × Bool) x d)) ∂markLaw ρ y₀ 0 (fun k => (y k).1,Fin.cons (α := fun _ => S × Bool) x d) := by
  have h₁ : Measurable fun s : Fin (n+1) → Y => ((y,Fin.cons (α := fun _ => S × Bool) x d),s) := measurable_const.prodMk measurable_id
  exact lintegral_cons (fun i => markLaw ρ y₀ i (fun k => (y k).1,Fin.cons (α := fun _ => S × Bool) x d)) (((measurable_weight hb).comp h₁).mul ((measurable_mean ν hF).comp h₁))

/-- A censored observation does not change the points. -/
theorem cell_censored_eq (C : S) (d : Fin n → S × Bool) :
    cell ρ y₀ ν b F y (Fin.cons (α := fun _ => S × Bool) (C,false) d) =
      cell ρ y₀ ν (fun i => b i.succ) (after F (C,false)) y d := by
  classical
  have h₀ : ¬Fresh (fun k => (y k).1) (Fin.cons (α := fun _ => S × Bool) (C,false) d : Fin (n+1) → S × Bool) 0 := by
    rw [fresh_zero_iff]
    simp
  have h₁ (i : Fin n) := fresh_cons_false_iff_fresh (fun k => (y k).1) C d i
  have h₂ (i : Fin n) : markLaw ρ y₀ i.succ (fun k => (y k).1,(Fin.cons (α := fun _ => S × Bool) (C,false) d : Fin (n+1) → S × Bool)) = markLaw ρ y₀ i (fun k => (y k).1,d) := by
    by_cases h : Fresh (fun k => (y k).1) d i
    · rw [markLaw_eq_fst ρ y₀ h,markLaw_eq_fst ρ y₀ ((h₁ i).mpr h),Fin.cons_succ]
    · rw [markLaw_of_not ρ y₀ h,markLaw_of_not ρ y₀ fun h' => h ((h₁ i).mp h')]
  have h₃ (z : S × Y) : hit b (Fin.cons (α := fun _ => S × Bool) (C,false) d) z =
      hit (fun i => b i.succ) d z := hit_other_eq b _ d z (by simp)
  rw [cell_cons ν hb hF y,markLaw_of_not ρ y₀ h₀,cell]
  simp_rw [h₂]
  have h₄ (a : Y) (s : Fin n → Y) : added (fun k => (y k).1) (Fin.cons (α := fun _ => S × Bool) (C,false) d) (Fin.cons (α := fun _ => Y) a s) = added (fun k => (y k).1) d s := by
    simp only [added]
    rw [Fin.sum_univ_succ,ite_eq_right h₀,zero_add]
    simp only [h₁,Fin.cons_succ]
  have h₅ (a : Y) (s : Fin n → Y) : weight b y (Fin.cons (α := fun _ => S × Bool) (C,false) d) (Fin.cons (α := fun _ => Y) a s) = weight (fun i => b i.succ) y d s := by
    simp only [weight,h₃]
    rw [Fin.prod_univ_succ (fun i : Fin (n+1) => _),ite_eq_right h₀,one_mul]
    simp only [h₁,Fin.cons_succ]
  simp_rw [h₄,h₅]
  rw [lintegral_const,measure_univ,mul_one]
  rfl

/-- A failure at a known time multiplies the weight of its point. -/
theorem cell_known_eq (hy : Function.Injective fun k => (y k).1) (k₀ : Fin K) (d : Fin n → S × Bool)
    : cell ρ y₀ ν b F y (Fin.cons (α := fun _ => S × Bool) ((y k₀).1,true) d) =
      b 0 (y k₀)*cell ρ y₀ ν (fun i => b i.succ) (after F ((y k₀).1,true)) y d := by
  classical
  have h₀ : ¬Fresh (fun k => (y k).1) (Fin.cons (α := fun _ => S × Bool) ((y k₀).1,true) d : Fin (n+1) → S × Bool) 0 := by
    rw [fresh_zero_iff]
    exact fun h => h.2 k₀ rfl
  have h₁ (i : Fin n) := fresh_cons_true_iff_fresh (fun k => (y k).1) k₀ d i
  have h₂ (i : Fin n) : markLaw ρ y₀ i.succ (fun k => (y k).1,(Fin.cons (α := fun _ => S × Bool) ((y k₀).1,true) d : Fin (n+1) → S × Bool)) = markLaw ρ y₀ i (fun k => (y k).1,d) := by
    by_cases h : Fresh (fun k => (y k).1) d i
    · rw [markLaw_eq_fst ρ y₀ h,markLaw_eq_fst ρ y₀ ((h₁ i).mpr h),Fin.cons_succ]
    · rw [markLaw_of_not ρ y₀ h,markLaw_of_not ρ y₀ fun h' => h ((h₁ i).mp h')]
  rw [cell_cons ν hb hF y,markLaw_of_not ρ y₀ h₀,cell]
  simp_rw [h₂]
  have h₄ (a : Y) (s : Fin n → Y) : added (fun k => (y k).1) (Fin.cons (α := fun _ => S × Bool) ((y k₀).1,true) d) (Fin.cons (α := fun _ => Y) a s) = added (fun k => (y k).1) d s := by
    simp only [added]
    rw [Fin.sum_univ_succ,ite_eq_right h₀,zero_add]
    simp only [h₁,Fin.cons_succ]
  have h₅ (a : Y) (s : Fin n → Y) : weight b y (Fin.cons (α := fun _ => S × Bool) ((y k₀).1,true) d) (Fin.cons (α := fun _ => Y) a s) = b 0 (y k₀)*weight (fun i => b i.succ) y d s := by
    have h₆ : ∏ k, hit b (Fin.cons (α := fun _ => S × Bool) ((y k₀).1,true) d) (y k) = b 0 (y k₀)*∏ k, hit (fun i => b i.succ) d (y k) := by
      simp_rw [hit_cons]
      rw [Finset.prod_mul_distrib]
      congr 1
      refine (Finset.prod_eq_single k₀ (fun k _ hk => ite_eq_right fun h => hk (hy h.2.symm)) fun h => (h (Finset.mem_univ _)).elim).trans ?_
      exact ite_eq_left (by simp)
    simp only [weight]
    rw [h₆,Fin.prod_univ_succ (fun i : Fin (n+1) => _),ite_eq_right h₀,one_mul,mul_assoc]
    congr 2
    refine Finset.prod_congr rfl fun i _ => ?_
    simp only [h₁,Fin.cons_succ]
    by_cases h : Fresh (fun k => (y k).1) d i
    · rw [ite_eq_left h,ite_eq_left h]
      exact hit_other_eq b _ d _ fun h' => h.2.1 k₀ h'.2
    · rw [ite_eq_right h,ite_eq_right h]
  simp_rw [h₄,h₅]
  rw [lintegral_const,measure_univ,mul_one]
  simp_rw [mul_assoc]
  have h₆ : Measurable fun s : Fin n → Y => ((y,d),s) := measurable_const.prodMk measurable_id
  exact lintegral_const_mul _ (((measurable_weight fun i => hb i.succ).comp h₆).mul ((measurable_mean ν ((measurable_after hF).comp measurable_prodMk_left)).comp h₆))

omit [MeasurableEq S] hb hF in
theorem points_snoc_eq (z : S × Y) :
    points (Fin.snoc (α := fun _ => S × Y) y z : Fin (K+1) → S × Y) = points y+Measure.dirac z := by
  simp only [points,Fin.sum_univ_castSucc,Fin.snoc_castSucc,Fin.snoc_last]

omit [MeasurableSpace S] [MeasurableSpace Y] [MeasurableEq S] hb hF in
theorem fst_snoc_eq_snoc_fst (z : S × Y) :
    (fun k => ((Fin.snoc (α := fun _ => S × Y) y z : Fin (K+1) → S × Y) k).1) =
      Fin.snoc (α := fun _ => S) (fun k => (y k).1) z.1 := by
  funext k
  refine Fin.lastCases ?_ (fun k => ?_) k
  · simp only [Fin.snoc_last]
  · simp only [Fin.snoc_castSucc]

/-- A failure at a new time adds a point with a random mark. -/
theorem cell_new_eq {x : S} (hx : ∀ k, (y k).1 ≠ x) (d : Fin n → S × Bool) :
    cell ρ y₀ ν b F y (Fin.cons (α := fun _ => S × Bool) (x,true) d) = ∫⁻ a, b 0 (x,a)*cell ρ y₀ ν (fun i => b i.succ) (after F (x,true)) (Fin.snoc (α := fun _ => S × Y) y (x,a) : Fin (K+1) → S × Y) d ∂ρ x := by
  classical
  have h₀ : Fresh (fun k => (y k).1) (Fin.cons (α := fun _ => S × Bool) (x,true) d : Fin (n+1) → S × Bool) 0 := by
    rw [fresh_zero_iff]
    exact ⟨rfl,hx⟩
  have h₁ (i : Fin n) := fresh_cons_true_iff_fresh_snoc (fun k => (y k).1) x d i
  have h₂ (i : Fin n) : markLaw ρ y₀ i.succ (fun k => (y k).1,(Fin.cons (α := fun _ => S × Bool) (x,true) d : Fin (n+1) → S × Bool)) = markLaw ρ y₀ i (Fin.snoc (α := fun _ => S) (fun k => (y k).1) x,d) := by
    by_cases h : Fresh (Fin.snoc (α := fun _ => S) (fun k => (y k).1) x : Fin (K+1) → S) d i
    · rw [markLaw_eq_fst ρ y₀ h,markLaw_eq_fst ρ y₀ ((h₁ i).mpr h),Fin.cons_succ]
    · rw [markLaw_of_not ρ y₀ h,markLaw_of_not ρ y₀ fun h' => h ((h₁ i).mp h')]
  rw [cell_cons ν hb hF y,markLaw_eq_fst ρ y₀ h₀]
  simp_rw [h₂,Fin.cons_zero]
  refine lintegral_congr fun a => ?_
  have h₄ (s : Fin n → Y) (N : Measure (S × Y)) : points y+added (fun k => (y k).1) (Fin.cons (α := fun _ => S × Bool) (x,true) d) (Fin.cons (α := fun _ => Y) a s)+N = points (Fin.snoc (α := fun _ => S × Y) y (x,a) : Fin (K+1) → S × Y)+added (Fin.snoc (α := fun _ => S) (fun k => (y k).1) x : Fin (K+1) → S) d s+N := by
    simp only [added]
    rw [Fin.sum_univ_succ,ite_eq_left h₀,points_snoc_eq,add_assoc (points y)]
    simp only [h₁,Fin.cons_succ,Fin.cons_zero,add_assoc]
  have h₅ (s : Fin n → Y) : weight b y (Fin.cons (α := fun _ => S × Bool) (x,true) d) (Fin.cons (α := fun _ => Y) a s) = b 0 (x,a)*weight (fun i => b i.succ) (Fin.snoc (α := fun _ => S × Y) y (x,a) : Fin (K+1) → S × Y) d s := by
    have h₆ (k : Fin K) : hit b (Fin.cons (α := fun _ => S × Bool) (x,true) d) (y k) =
        hit (fun i => b i.succ) d (y k) := hit_other_eq b _ d _ fun h => hx k h.2.symm
    simp only [weight,h₆,fst_snoc_eq_snoc_fst]
    rw [Fin.prod_univ_succ (fun i : Fin (n+1) => _),ite_eq_left h₀,Fin.prod_univ_castSucc (fun k : Fin (K+1) => _)]
    simp only [Fin.cons_zero,Fin.snoc_castSucc,Fin.snoc_last]
    rw [hit_same_eq b d (x,a)]
    have h₇ : (∏ i : Fin n, if Fresh (fun k => (y k).1) (Fin.cons (α := fun _ => S × Bool) (x,true) d : Fin (n+1) → S × Bool) i.succ then hit b (Fin.cons (α := fun _ => S × Bool) (x,true) d) (((Fin.cons (α := fun _ => S × Bool) (x,true) d : Fin (n+1) → S × Bool) i.succ).1,(Fin.cons (α := fun _ => Y) a s : Fin (n+1) → Y) i.succ) else 1) =
        ∏ i : Fin n, if Fresh (Fin.snoc (α := fun _ => S) (fun k => (y k).1) x : Fin (K+1) → S) d i then hit (fun i => b i.succ) d ((d i).1,s i) else 1 := by
      refine Finset.prod_congr rfl fun i _ => ?_
      simp only [h₁,Fin.cons_succ]
      by_cases h : Fresh (Fin.snoc (α := fun _ => S) (fun k => (y k).1) x : Fin (K+1) → S) d i
      · rw [ite_eq_left h,ite_eq_left h]
        refine hit_other_eq b _ d _ fun h' => h.2.1 (Fin.last K) ?_
        rw [Fin.snoc_last]
        exact h'.2
      · rw [ite_eq_right h,ite_eq_right h]
    rw [h₇]
    ring
  simp_rw [h₄,h₅,mul_assoc]
  rw [cell,fst_snoc_eq_snoc_fst]
  have h₆ : Measurable fun s : Fin n → Y => (((Fin.snoc (α := fun _ => S × Y) y (x,a) : Fin (K+1) → S × Y),d),s) := measurable_const.prodMk measurable_id
  have h₇ := ((measurable_weight fun i => hb i.succ).comp h₆).mul ((measurable_mean ν ((measurable_after hF).comp (measurable_prodMk_left (x := (x,true))))).comp h₆)
  simp only [Function.comp_def,fst_snoc_eq_snoc_fst] at h₇
  exact lintegral_const_mul _ h₇

end Cells

/-- The joint mean over the data and the Poisson process. -/
def jointMean (ν : Measure (S × Y)) [SFinite ν] {K n : ℕ} {b : Fin n → S × Y → ℝ≥0} (hb : ∀ i, Measurable (b i)) (C : Fin n → S) (F : (Fin n → S × Bool) × Measure (S × Y) → ℝ≥0∞) (y : Fin K → S × Y) : ℝ≥0∞ :=
  ∫⁻ N, ∫⁻ d, F (d,points y+N) ∂(Measure.pi fun i => bare (hb i) (C i) (points y+N)) ∂PoissonProcess.law ν

omit [MeasurableEq S] in
theorem measurable_product {n : ℕ} {b : Fin n → S × Y → ℝ≥0} (hb : ∀ i, Measurable (b i)) (C : Fin n → S) {T : Type*} [MeasurableSpace T] {G : (T × Measure (S × Y)) × (Fin n → S × Bool) → ℝ≥0∞} (hG : Measurable G) :
    Measurable fun p : T × Measure (S × Y) => ∫⁻ d, G (p,d) ∂(Measure.pi fun i => bare (hb i) (C i) p.2) := by
  let κ (i : Fin n) : Kernel (T × Measure (S × Y)) (S × Bool) := (bare (hb i) (C i)).comap Prod.snd measurable_snd
  have h₀ (i : Fin n) (p : T × Measure (S × Y)) : SigmaFinite (κ i p) := by
    change SigmaFinite (bare (hb i) (C i) p.2)
    infer_instance
  exact measurable_pi_kernel κ hG

omit [MeasurableEq S] in
/-- One pick is a fixed point or a point of the Poisson process. -/
theorem one_pick_eq {u : S × Y → ℝ≥0} (hu : Measurable u) {ν : Measure (S × Y)} [SigmaFinite ν]
    (hs : ∀ᵐ N ∂PoissonProcess.law ν, size u N < ⊤) {R : (S × Y) × Measure (S × Y) → ℝ≥0∞}
      (hR : Measurable R) {K : ℕ} (y : Fin K → S × Y) :
    ∫⁻ N, ∫⁻ z, R (z,points y+N) ∂sized hu (points y+N) ∂PoissonProcess.law ν = ∑ k, u (y k)*∫⁻ N, R (y k,points y+N) ∂PoissonProcess.law ν+∫⁻ z, u z*∫⁻ N, R (z,points y+(Measure.dirac z+N)) ∂PoissonProcess.law ν ∂ν := by
  have hG : Measurable fun p : (Fin 1 → S × Y) × Measure (S × Y) => R (p.1 (Fin.last 0),p.2) := hR.comp (((measurable_pi_apply _).comp measurable_fst).prodMk measurable_snd)
  have h := step_inner_eq hu hs (n := 0) hG y Fin.elim0
  simp only [Fin.snoc_last] at h
  exact h

/-- The mean over the other observations, given the first observation and the random measure. -/
def rest {n : ℕ} {b : Fin (n+1) → S × Y → ℝ≥0} (hb : ∀ i, Measurable (b i)) (C : Fin (n+1) → S) (F : (Fin (n+1) → S × Bool) × Measure (S × Y) → ℝ≥0∞) (p : (S × Bool) × Measure (S × Y)) : ℝ≥0∞ :=
  ∫⁻ d, after F p.1 (d,p.2) ∂(Measure.pi fun i : Fin n => bare (hb i.succ) (C i.succ) p.2)

section First
variable {n : ℕ} {b : Fin (n+1) → S × Y → ℝ≥0} (hb : ∀ i, Measurable (b i)) (C : Fin (n+1) → S) {F : (Fin (n+1) → S × Bool) × Measure (S × Y) → ℝ≥0∞} (hF : Measurable F)
include hF

omit [MeasurableEq S] in
theorem measurable_rest : Measurable (rest hb C F) := by
  have h : Measurable fun q : ((S × Bool) × Measure (S × Y)) × (Fin n → S × Bool) => after F q.1.1 (q.2,q.1.2) := (measurable_after hF).comp (measurable_fst.fst.prodMk (measurable_snd.prodMk measurable_fst.snd))
  exact measurable_product (fun i : Fin n => hb i.succ) (fun i => C i.succ) h

omit [MeasurableEq S] in
theorem lintegral_first (N : Measure (S × Y)) : ∫⁻ d, F (d,N) ∂(Measure.pi fun i => bare (hb i) (C i) N) = rest hb C F ((C 0,false),N)+∫⁻ z, rest hb C F ((z.1,true),N) ∂sized (hb 0) N := by
  have h₁ : Measurable fun d => F (d,N) := hF.comp measurable_prodMk_right
  have h₂ : Measurable fun x => rest hb C F (x,N) := (measurable_rest hb C hF).comp measurable_prodMk_right
  rw [← lintegral_bare (hb 0) (C 0) N h₂]
  exact lintegral_cons (fun i => bare (hb i) (C i) N) h₁

omit [MeasurableEq S] in
theorem measurable_restPoint : Measurable fun p : (S × Y) × Measure (S × Y) => rest hb C F ((p.1.1,true),p.2) :=
  (measurable_rest hb C hF).comp ((measurable_fst.fst.prodMk measurable_const).prodMk measurable_snd)

omit [MeasurableEq S] in
theorem rest_picks_eq {ν : Measure (S × Y)} [SigmaFinite ν]
    (hs : ∀ᵐ N ∂PoissonProcess.law ν, size (b 0) N < ⊤) {K : ℕ} (y : Fin K → S × Y) :
    ∫⁻ N, ∫⁻ z, rest hb C F ((z.1,true),points y+N) ∂sized (hb 0) (points y+N) ∂PoissonProcess.law ν =
      ∑ k, b 0 (y k)*∫⁻ N, rest hb C F (((y k).1,true),points y+N) ∂PoissonProcess.law ν+∫⁻ z, b 0 z*∫⁻ N, rest hb C F ((z.1,true),points y+(Measure.dirac z+N)) ∂PoissonProcess.law ν ∂ν :=
  one_pick_eq (hb 0) hs (measurable_restPoint hb C hF) y

omit [MeasurableEq S] in
/-- The first observation is censored, is a failure at a known time, or is a failure at a point of the Poisson process. -/
theorem jointMean_succ {ν : Measure (S × Y)} [SigmaFinite ν] (hs : ∀ᵐ N ∂PoissonProcess.law ν, size (b 0) N < ⊤) {K : ℕ} (y : Fin K → S × Y) :
    jointMean ν hb C F y = jointMean ν (fun i : Fin n => hb i.succ) (fun i => C i.succ) (after F (C 0,false)) y+
      ∑ k, b 0 (y k)*jointMean ν (fun i : Fin n => hb i.succ) (fun i => C i.succ) (after F ((y k).1,true)) y+
      ∫⁻ z, b 0 z*jointMean ν (fun i : Fin n => hb i.succ) (fun i => C i.succ) (after F (z.1,true)) (Fin.snoc (α := fun _ => S × Y) y z : Fin (K+1) → S × Y) ∂ν := by
  have m₂ : Measurable fun N : Measure (S × Y) => rest hb C F ((C 0,false),points y+N) := (measurable_rest hb C hF).comp (measurable_const.prodMk (measurable_const.add measurable_id))
  have h₁ : jointMean ν hb C F y = ∫⁻ N, rest hb C F ((C 0,false),points y+N)+∫⁻ z, rest hb C F ((z.1,true),points y+N) ∂sized (hb 0) (points y+N) ∂PoissonProcess.law ν :=
    lintegral_congr fun N => lintegral_first hb C hF (points y+N)
  have h₂ (z : S × Y) : jointMean ν (fun i : Fin n => hb i.succ) (fun i => C i.succ) (after F (z.1,true)) (Fin.snoc (α := fun _ => S × Y) y z : Fin (K+1) → S × Y) = ∫⁻ N, rest hb C F ((z.1,true),points y+(Measure.dirac z+N)) ∂PoissonProcess.law ν := by
    refine lintegral_congr fun N => ?_
    rw [points_snoc_eq,add_assoc]
    rfl
  rw [h₁,lintegral_add_left m₂,rest_picks_eq hb C hF hs y,add_assoc]
  simp_rw [h₂]
  rfl

omit [MeasurableEq S] in
theorem measurable_newMean {ν : Measure (S × Y)} [SFinite ν] {K : ℕ} (y : Fin K → S × Y) : Measurable fun z : S × Y => jointMean ν (fun i : Fin n => hb i.succ) (fun i => C i.succ) (after F (z.1,true)) (Fin.snoc (α := fun _ => S × Y) y z : Fin (K+1) → S × Y) := by
  have h₁ : Measurable fun q : (S × Y) × Measure (S × Y) => rest hb C F ((q.1.1,true),points (Fin.snoc (α := fun _ => S × Y) y q.1 : Fin (K+1) → S × Y)+q.2) :=
    (measurable_restPoint hb C hF).comp (measurable_fst.prodMk (((measurable_points (K+1)).comp ((measurable_snoc K).comp (measurable_const.prodMk measurable_fst))).add measurable_snd))
  exact h₁.lintegral_prod_right'

end First

variable {α : Measure S} [SigmaFinite α] [IsSFiniteKernel ρ] [∀ x, SigmaFinite (ρ x)] [SigmaFinite (α ⊗ₘ ρ)]

omit [MeasurableEq S] [IsSFiniteKernel ρ] [∀ x, SigmaFinite (ρ x)] [SigmaFinite (α ⊗ₘ ρ)] [SigmaFinite α] in
theorem ae_avoid_ne [NullSingletonClass α] {K : ℕ} (τ : Fin K → S) : ∀ᵐ x ∂α, ∀ k, τ k ≠ x := by
  refine ae_all_iff.mpr fun k => ?_
  exact (measure_eq_zero_iff_ae_notMem.mp (measure_singleton (μ := α) (τ k))).mono fun x hx h => hx h.symm

omit [MeasurableSpace S] [MeasurableSpace Y] [MeasurableEq S] in
theorem snoc_injective {K : ℕ} {y : Fin K → S × Y} (hy : Function.Injective fun k => (y k).1) {z : S × Y} (hz : ∀ k, (y k).1 ≠ z.1) : Function.Injective fun k => ((Fin.snoc (α := fun _ => S × Y) y z : Fin (K+1) → S × Y) k).1 := by
  rw [fst_snoc_eq_snoc_fst]
  intro i j
  refine Fin.lastCases ?_ (fun i => ?_) i <;> refine Fin.lastCases ?_ (fun j => ?_) j
  · exact fun _ => rfl
  · simp only [Fin.snoc_castSucc,Fin.snoc_last]
    exact fun h => (hz j h.symm).elim
  · simp only [Fin.snoc_castSucc,Fin.snoc_last]
    exact fun h => (hz i h).elim
  · simp only [Fin.snoc_castSucc]
    exact fun h => congrArg _ (hy h)

/-- The joint law of censored observations and of the random measure. -/
theorem jointMean_eq [NullSingletonClass α] {K n : ℕ} {b : Fin n → S × Y → ℝ≥0}
    (hb : ∀ i, Measurable (b i)) (hs : ∀ i, ∀ᵐ N ∂PoissonProcess.law (α ⊗ₘ ρ), size (b i) N < ⊤)
      (C : Fin n → S)
    {F : (Fin n → S × Bool) × Measure (S × Y) → ℝ≥0∞} (hF : Measurable F) (y : Fin K → S × Y) (hy : Function.Injective fun k => (y k).1) :
    jointMean (α ⊗ₘ ρ) hb C F y = ∫⁻ d, cell ρ y₀ (α ⊗ₘ ρ) (fun i z => (b i z : ℝ≥0∞)) F y d ∂reference α C K fun k => (y k).1 := by
  induction n generalizing K with
  | zero =>
    rw [lintegral_reference_zero,jointMean,cell,Measure.pi_of_empty _ Fin.elim0,lintegral_dirac]
    have h₁ : weight (fun i z => (b i z : ℝ≥0∞)) y (Fin.elim0 : Fin 0 → S × Bool) (Fin.elim0 : Fin 0 → Y) = 1 := by simp [weight,hit]
    have h₂ : added (fun k => (y k).1) (Fin.elim0 : Fin 0 → S × Bool) (Fin.elim0 : Fin 0 → Y) = 0 := by simp [added]
    rw [h₁,h₂,one_mul,add_zero]
    refine lintegral_congr fun N => ?_
    rw [Measure.pi_of_empty _ Fin.elim0,lintegral_dirac]
  | succ n ih =>
    have hb' : ∀ i, Measurable fun z => (b i z : ℝ≥0∞) := fun i => (hb i).coe_nnreal_ennreal
    have hA (x : S × Bool) : Measurable (after F x) := (measurable_after hF).comp measurable_prodMk_left
    have m₁ : Measurable fun d => cell ρ y₀ (α ⊗ₘ ρ) (fun i z => (b i z : ℝ≥0∞)) F y d := (measurable_cell (α ⊗ₘ ρ) hb' hF).comp measurable_prodMk_left
    have m₂ (x : S × Bool) : Measurable fun p : (Fin (K+1) → S × Y) × (Fin n → S × Bool) => cell ρ y₀ (α ⊗ₘ ρ) (fun i z => (b (Fin.succ i) z : ℝ≥0∞)) (after F x) p.1 p.2 := measurable_cell (α ⊗ₘ ρ) (fun i => hb' i.succ) (hA x)
    rw [jointMean_succ hb C hF (hs 0) y,lintegral_reference_succ α C _ m₁]
    congr 1
    · congr 1
      · rw [ih (fun i => hb i.succ) (fun i => hs i.succ) _ (hA _) y hy]
        exact lintegral_congr fun d => (cell_censored_eq (α ⊗ₘ ρ) hb' hF y (C 0) d).symm
      · refine Finset.sum_congr rfl fun k _ => ?_
        rw [ih (fun i => hb i.succ) (fun i => hs i.succ) _ (hA _) y hy]
        refine Eq.trans ?_ (lintegral_congr fun d => (cell_known_eq (α ⊗ₘ ρ) hb' hF y hy k d).symm)
        exact (lintegral_const_mul _ ((measurable_cell (α ⊗ₘ ρ) (fun i => hb' i.succ) (hA _)).comp measurable_prodMk_left)).symm
    · have m₃ : Measurable fun z : S × Y => (b 0 z : ℝ≥0∞)*jointMean (α ⊗ₘ ρ) (fun i : Fin n => hb i.succ) (fun i => C i.succ) (after F (z.1,true)) (Fin.snoc (α := fun _ => S × Y) y z : Fin (K+1) → S × Y) := (hb' 0).mul (measurable_newMean hb C hF y)
      rw [Measure.lintegral_compProd m₃]
      refine lintegral_congr_ae ((ae_avoid_ne (α := α) fun k => (y k).1).mono fun x hx => ?_)
      beta_reduce
      have m₄ : Measurable fun q : (Fin n → S × Bool) × Y => (b 0 (x,q.2) : ℝ≥0∞)*cell ρ y₀ (α ⊗ₘ ρ) (fun i z => (b (Fin.succ i) z : ℝ≥0∞)) (after F (x,true)) (Fin.snoc (α := fun _ => S × Y) y (x,q.2) : Fin (K+1) → S × Y) q.1 :=
        ((hb' 0).comp (measurable_const.prodMk measurable_snd)).mul ((m₂ (x,true)).comp (((measurable_snoc K).comp (measurable_const.prodMk (measurable_const.prodMk measurable_snd))).prodMk measurable_fst))
      rw [lintegral_congr fun d => cell_new_eq (α ⊗ₘ ρ) hb' hF y hx d,
          lintegral_lintegral_swap m₄.aemeasurable]
      refine lintegral_congr fun a => ?_
      rw [ih (fun i => hb i.succ) (fun i => hs i.succ) _ (hA _) _
          (snoc_injective hy (z := (x,a)) hx),fst_snoc_eq_snoc_fst]
      exact (lintegral_const_mul _ ((m₂ (x,true)).comp measurable_prodMk_left)).symm


end NonparametricBayes.CensoredPicks
