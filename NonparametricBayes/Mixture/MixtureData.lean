/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Mixture.AllocationLimit
public import Mathlib.Analysis.Complex.ExponentialBounds

/-! # Consistency for the number of clusters
Ascolani, Lijoi, Rebaudo, and Zanella, arXiv:2205.12924v1, Theorem 1, the case of a random concentration parameter. The data are independent draws from a finite mixture with completely separated components. The law of the data is the average over the groups of the observations, and every group is large with a probability that tends to one.
-/
@[expose] public section
noncomputable section
open MeasureTheory Finset Filter
open scoped ENNReal Nat Classical Topology
namespace NonparametricBayes.MixtureData
open GroupBounds BlockMeans ShiftKernel GroupEvidence ClusterPosterior ConcentrationRatio ClusterOdds AllocationLimit

/-- Positive weights with the sum one. -/
structure Weights {κ : Type*} [Fintype κ] (w : κ → ℝ) : Prop where
  pos : ∀ j, 0 < w j
  total : ∑ j, w j = 1

section mixture
variable {κ X : Type*} [Fintype κ] [MeasurableSpace X] {w : κ → ℝ}

/-- The mixture of the laws P j with the weights w j. -/
def mixture (w : κ → ℝ) (P : κ → Measure X) : Measure X := ∑ j, ENNReal.ofReal (w j) • P j

theorem Weights.isProbabilityMeasure_mixture (hw : Weights w) (P : κ → Measure X)
    [∀ j, IsProbabilityMeasure (P j)] : IsProbabilityMeasure (mixture w P) := by
  constructor
  rw [mixture,sum_apply]
  simp only [smul_apply,measure_univ,smul_eq_mul,mul_one]
  rw [← ENNReal.ofReal_sum_of_nonneg fun j _ => (hw.pos j).le,hw.total,ENNReal.ofReal_one]

/-- The law of independent draws from a mixture is a mixture over the groups. -/
theorem Weights.pi_mixture_eq_sum (hw : Weights w) {N : ℕ} (P : κ → Measure X)
    [∀ j, IsProbabilityMeasure (P j)] :
    Measure.pi (fun _ : Fin N => mixture w P) = ∑ J : Fin N → κ, (∏ i, ENNReal.ofReal (w (J i))) • Measure.pi fun i => P (J i) := by
  have := hw.isProbabilityMeasure_mixture P
  refine Measure.pi_eq fun s _ => ?_
  rw [sum_apply]
  simp only [smul_apply,Measure.pi_pi,smul_eq_mul,mixture,sum_apply]
  rw [Finset.prod_univ_sum,Fintype.piFinset_univ]
  exact sum_congr rfl fun J _ => prod_mul_distrib.symm

/-- The probability that one group is small. -/
theorem Weights.small_le (hw : Weights w) (j : κ) (c : ℝ) (N : ℕ) :
    ∑ J : Fin N → κ with (count J univ j : ℝ) < c*N, ∏ i, w (J i) ≤ Real.exp ((c-w j*(1-Real.exp (-1)))*N) := by
  have hprod (J : Fin N → κ) : 0 ≤ ∏ i, w (J i) := prod_nonneg fun i _ => (hw.pos _).le
  let f (k : κ) : ℝ := if k = j then Real.exp (-1) else 1
  have hf (J : Fin N → κ) : ∏ i, f (J i) = Real.exp (-(count J univ j : ℝ)) := by
    simp only [f]
    rw [prod_ite,prod_const,prod_const_one,mul_one,← Real.exp_natCast_mul]
    congr 1
    unfold count
    ring
  have hf₀ (k : κ) : 0 < f k := by
    simp only [f]
    split_ifs
    · exact Real.exp_pos _
    · exact one_pos
  have hsum : ∑ k, w k*f k = 1-w j*(1-Real.exp (-1)) := by
    have : ∀ k, w k*f k = w k-(if k = j then w k*(1-Real.exp (-1)) else 0) := by
      intro k
      simp only [f]
      split_ifs <;> ring
    rw [sum_congr rfl fun k _ => this k,sum_sub_distrib,hw.total,sum_ite_eq' univ j]
    simp
  calc ∑ J : Fin N → κ with (count J univ j : ℝ) < c*N, ∏ i, w (J i)
      ≤ ∑ J : Fin N → κ with (count J univ j : ℝ) < c*N, Real.exp (c*N)*∏ i, (w (J i)*f (J i)) := by
        refine sum_le_sum fun J hJ => ?_
        have hJ' := (mem_filter.mp hJ).2
        rw [prod_mul_distrib,hf,mul_left_comm,← Real.exp_add]
        exact le_mul_of_one_le_right (hprod J) (Real.one_le_exp (by linarith))
    _ ≤ ∑ J : Fin N → κ, Real.exp (c*N)*∏ i, (w (J i)*f (J i)) := sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun J _ _ => mul_nonneg (Real.exp_pos _).le (prod_nonneg fun i _ => mul_nonneg (hw.pos _).le (hf₀ _).le)
    _ = Real.exp (c*N)*(∑ k, w k*f k)^N := by
        rw [← mul_sum]
        congr 1
        have := Finset.prod_univ_sum (fun _ : Fin N => (univ : Finset κ)) fun _ k => w k*f k
        rw [Fintype.piFinset_univ,prod_const,card_univ,Fintype.card_fin] at this
        exact this.symm
    _ ≤ Real.exp (c*N)*Real.exp (-(w j*(1-Real.exp (-1))))^N := by
        refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (sum_nonneg fun k _ => mul_nonneg (hw.pos _).le (hf₀ _).le) ?_ _) (Real.exp_pos _).le
        rw [hsum]
        linarith [Real.add_one_le_exp (-(w j*(1-Real.exp (-1))))]
    _ = _ := by
        rw [← Real.exp_natCast_mul,← Real.exp_add]
        congr 1
        ring

theorem exp_neg_one_lt : Real.exp (-1) < 1/2 := by
  rw [Real.exp_neg]
  have := Real.exp_one_gt_d9
  rw [inv_lt_comm₀ (Real.exp_pos _) (by norm_num)]
  norm_num
  linarith

/-- A property that holds uniformly over the groupings with large groups holds for the mixture. -/
theorem Weights.eventually_measure_pi_mixture_le_add (hw : Weights w) {c : ℝ} (hc : 0 < c)
    (hcw : ∀ j, 2*c ≤ w j) (P : κ → Measure X) [∀ j, IsProbabilityMeasure (P j)]
    {A : ∀ n : ℕ, Set (Fin (n+1) → X)} {ζ : ℝ≥0∞} (hζ : ζ ≠ 0)
    (hA : ∀ᶠ n : ℕ in atTop, ∀ J : Fin (n+1) → κ, (∀ j, c*(n+1) ≤ count J univ j) → Measure.pi (fun i => P (J i)) (A n) ≤ ζ) :
    ∀ᶠ n : ℕ in atTop, Measure.pi (fun _ : Fin (n+1) => mixture w P) (A n) ≤ ζ+ζ := by
  set s := 2*c*(1/2-Real.exp (-1))
  have hs : 0 < s := mul_pos (by positivity) (by linarith [exp_neg_one_lt])
  have hN : Tendsto (fun n : ℕ => (n : ℝ)+1) atTop atTop := tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  have h₁ : Tendsto (fun n : ℕ => (Fintype.card κ : ℝ)*Real.exp (-(s*((n : ℝ)+1)))) atTop (𝓝 0) := by
    simpa using (Real.tendsto_exp_neg_atTop_nhds_zero.comp (hN.const_mul_atTop hs)).const_mul (Fintype.card κ : ℝ)
  have h₂ := ENNReal.tendsto_ofReal h₁
  rw [ENNReal.ofReal_zero] at h₂
  filter_upwards [hA,h₂.eventually (ge_mem_nhds (pos_iff_ne_zero.mpr hζ))] with n h₃ h₄
  let good (J : Fin (n+1) → κ) : Prop := ∀ j, c*(n+1) ≤ count J univ j
  have hW (J : Fin (n+1) → κ) : ∏ i, ENNReal.ofReal (w (J i)) = ENNReal.ofReal (∏ i, w (J i)) := (ENNReal.ofReal_prod_of_nonneg fun i _ => (hw.pos _).le).symm
  have hprod (J : Fin (n+1) → κ) : 0 ≤ ∏ i, w (J i) := prod_nonneg fun i _ => (hw.pos _).le
  have htotal : ∑ J : Fin (n+1) → κ, ∏ i, w (J i) = 1 := by
    have := Finset.prod_univ_sum (fun _ : Fin (n+1) => (univ : Finset κ)) fun _ k => w k
    rw [Fintype.piFinset_univ,hw.total,prod_const_one] at this
    exact this.symm
  have hbad : ∑ J : Fin (n+1) → κ with ¬ good J, ∏ i, w (J i) ≤ (Fintype.card κ : ℝ)*Real.exp (-(s*((n : ℝ)+1))) := by
    have e₁ : (univ.filter fun J : Fin (n+1) → κ => ¬ good J) ⊆ univ.biUnion fun j => univ.filter fun J : Fin (n+1) → κ => (count J univ j : ℝ) < c*((n+1 : ℕ) : ℝ) := by
      intro J hJ
      obtain ⟨j,hj⟩ := not_forall.mp (mem_filter.mp hJ).2
      refine mem_biUnion.mpr ⟨j,Finset.mem_univ _,mem_filter.mpr ⟨Finset.mem_univ _,?_⟩⟩
      push_cast
      exact lt_of_not_ge hj
    calc _ ≤ ∑ J ∈ univ.biUnion fun j => univ.filter fun J : Fin (n+1) → κ => (count J univ j : ℝ) < c*((n+1 : ℕ) : ℝ), ∏ i, w (J i) := sum_le_sum_of_subset_of_nonneg e₁ fun J _ _ => hprod J
      _ ≤ ∑ j, ∑ J : Fin (n+1) → κ with (count J univ j : ℝ) < c*((n+1 : ℕ) : ℝ), ∏ i, w (J i) := by
          have key (T : Finset κ) : ∑ J ∈ T.biUnion fun j => univ.filter fun J : Fin (n+1) → κ => (count J univ j : ℝ) < c*((n+1 : ℕ) : ℝ), ∏ i, w (J i) ≤ ∑ j ∈ T, ∑ J : Fin (n+1) → κ with (count J univ j : ℝ) < c*((n+1 : ℕ) : ℝ), ∏ i, w (J i) := by
            induction T using Finset.induction_on with
            | empty => simp
            | insert j T hj ih =>
              rw [biUnion_insert,sum_insert hj]
              have := sum_union_inter (s₁ := univ.filter fun J : Fin (n+1) → κ => (count J univ j : ℝ) < c*((n+1 : ℕ) : ℝ)) (s₂ := T.biUnion fun j => univ.filter fun J : Fin (n+1) → κ => (count J univ j : ℝ) < c*((n+1 : ℕ) : ℝ)) (f := fun J => ∏ i, w (J i))
              have h₅ : 0 ≤ ∑ J ∈ (univ.filter fun J : Fin (n+1) → κ => (count J univ j : ℝ) < c*((n+1 : ℕ) : ℝ)) ∩ (T.biUnion fun j => univ.filter fun J : Fin (n+1) → κ => (count J univ j : ℝ) < c*((n+1 : ℕ) : ℝ)), ∏ i, w (J i) := sum_nonneg fun J _ => hprod J
              linarith
          exact key univ
      _ ≤ ∑ _j : κ, Real.exp (-(s*((n : ℝ)+1))) := by
          refine sum_le_sum fun j _ => (hw.small_le j c (n+1)).trans (Real.exp_le_exp.mpr ?_)
          push_cast
          have h₅ : s ≤ w j*(1/2-Real.exp (-1)) := mul_le_mul_of_nonneg_right (hcw j) (by linarith [exp_neg_one_lt])
          have h₆ : c-w j*(1-Real.exp (-1)) ≤ -s := by linarith [hcw j]
          calc _ ≤ -s*((n : ℝ)+1) := mul_le_mul_of_nonneg_right h₆ (by positivity)
            _ = _ := by ring
      _ = _ := by rw [sum_const,card_univ,nsmul_eq_mul]
  rw [hw.pi_mixture_eq_sum P,sum_apply]
  refine (sum_filter_add_sum_filter_not univ good _).symm.le.trans (add_le_add ?_ ?_)
  · calc _ ≤ ∑ J : Fin (n+1) → κ with good J, ENNReal.ofReal (∏ i, w (J i))*ζ := by
          refine sum_le_sum fun J hJ => ?_
          rw [smul_apply,smul_eq_mul,hW]
          exact mul_le_mul' le_rfl (h₃ J (mem_filter.mp hJ).2)
      _ ≤ ∑ J : Fin (n+1) → κ, ENNReal.ofReal (∏ i, w (J i))*ζ := sum_le_sum_of_subset (filter_subset _ _)
      _ = ζ := by rw [← sum_mul,← ENNReal.ofReal_sum_of_nonneg fun J _ => hprod J,htotal,ENNReal.ofReal_one,one_mul]
  · calc _ ≤ ∑ J : Fin (n+1) → κ with ¬ good J, ENNReal.ofReal (∏ i, w (J i)) := by
          refine sum_le_sum fun J _ => ?_
          rw [smul_apply,smul_eq_mul,hW]
          exact mul_le_of_le_one_right' prob_le_one
      _ = ENNReal.ofReal (∑ J : Fin (n+1) → κ with ¬ good J, ∏ i, w (J i)) := (ENNReal.ofReal_sum_of_nonneg fun J _ => hprod J).symm
      _ ≤ ζ := (ENNReal.ofReal_le_ofReal hbad).trans h₄

end mixture

variable {κ : Type*} [Fintype κ] {g : ℝ → ℝ} {a b m M H : ℝ} {τ : κ → ℝ} {Q : Measure ℝ} {w : κ → ℝ}

/-- The posterior probability of the true number of components tends to one in probability. There
are four main departures from the statement in the paper. The condition `Thick` replaces the
condition that the locations are in the interior of the support of the base law, which is not
sufficient. The order C of the exponential moment depends on the number of groups, the gap η, the
lower bound m of the kernel, and the upper bound U of the base density. The kernel is bounded away
from zero and infinity on the closed interval. The exponential moment condition in `Prior` replaces
the assumption A3, and `ClusterStudy.integrableOn_pow_mul_exp_mul_of_subfactorial` derives it from
A3 with a large rate. -/
theorem consistency [IsProbabilityMeasure Q] [Nonempty κ] (hw : Weights w) (h : Kernel g a b m M H) {η U L r C β ε δ : ℝ} {p : ℝ → ℝ} (hη : 0 < η) (hs : Separated a b η τ) (hU : 0 ≤ U) (hQU : Q ≤ ENNReal.ofReal U • volume)
    (hQ : ∀ j, Thick Q L r (τ j)) (hL : 0 < L) (hr : 0 < r) (hp : Prior p β ε δ C) (hC : constant κ (max (1-m*η) 0) (2*U/m) ≤ C) {ζ : ℝ≥0∞} (hζ : ζ ≠ 0) :
    Tendsto (fun n : ℕ => Measure.pi (fun _ : Fin (n+1) => mixture w fun j => law g (τ j)) {x | posterior (priorLaw p) (likelihood g x) Q (Fintype.card κ)+ζ < 1}) atTop (𝓝 0) := by
  have hl (j : κ) : IsProbabilityMeasure (law g (τ j)) := h.isProbabilityMeasure_law _
  obtain ⟨j₀,hj₀⟩ := Finite.exists_min w
  have hc : 0 < w j₀/2 := half_pos (hw.pos _)
  refine ENNReal.tendsto_nhds_zero.mpr fun ξ hξ => ?_
  set z := min ζ (ξ/2)
  have hz : z ≠ 0 := (lt_min (pos_iff_ne_zero.mpr hζ) (ENNReal.half_pos hξ.ne')).ne'
  have h₁ := eventually_measure_groupLaw_le h hη hs hU hQU hQ hL hr hc hp hC hz
  filter_upwards
      [hw.eventually_measure_pi_mixture_le_add hc (fun j => by linarith [hj₀ j])
        (fun j => law g (τ j)) hz h₁] with n hn
  refine (measure_mono fun x hx => ?_).trans (hn.trans ?_)
  · have hx' : posterior (priorLaw p) (likelihood g x) Q (Fintype.card κ)+ζ < 1 := hx
    exact lt_of_le_of_lt (add_le_add le_rfl (min_le_left _ _)) hx'
  · exact (add_le_add (min_le_right _ _) (min_le_right _ _)).trans (ENNReal.add_halves ξ).le

end NonparametricBayes.MixtureData
end
