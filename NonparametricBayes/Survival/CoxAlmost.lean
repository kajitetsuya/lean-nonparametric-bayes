/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import NonparametricBayes.Survival.CoxTypical

/-! # Almost every data sequence satisfies the conditions in the Cox model
GV (2017), Theorem 13.36, p. 427. The strong law of large numbers and the uniform law for the risk means give the conditions `CoxRatio.Regular` and `CoxDrift.Sums` for almost every data sequence. All directions of the regression coefficient are treated at once by means of an orthonormal basis.
-/
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology
noncomputable section
namespace NonparametricBayes.CoxAlmost
open RiskAverages PartialLikelihood CoxRatio CoxDrift CoxData CoxTypical PartialMaximum

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
variable {R : Measure (Obs E)} [IsProbabilityMeasure R] {β₀ : E} {a b K : ℝ}

/-- The covariance of ⟨u,Z⟩ and ⟨v,Z⟩ over the observations at risk, with the weights exp⟨β₀,Z⟩. -/
def riskCross (R : Measure (Obs E)) (β₀ u v : E) (x : ℝ) : ℝ := riskLimit R β₀ (fun z => inner ℝ u z*inner ℝ v z) x/riskLimit R β₀ (fun _ => 1) x-riskLimit R β₀ (fun z => inner ℝ u z) x/riskLimit R β₀ (fun _ => 1) x*(riskLimit R β₀ (fun z => inner ℝ v z) x/riskLimit R β₀ (fun _ => 1) x)

variable (E) in
/-- The orthonormal basis for the directions. -/
abbrev basis := stdOrthonormalBasis ℝ E

omit [MeasurableSpace E] [BorelSpace E] in
theorem weighted_expand_eq (v : E) : weighted β₀ (fun z => inner ℝ v z) = ∑ i,
    (inner ℝ v (basis E i) : ℝ) • weighted β₀ fun z => inner ℝ (basis E i) z := by
  funext z
  simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,weighted]
  rw [← (basis E).sum_inner_mul_inner v z.2,Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

omit [MeasurableSpace E] [BorelSpace E] in
theorem product_expand_eq (v : E) : weighted β₀ (fun z => inner ℝ v z*inner ℝ v z) = ∑ i, ∑ j,
    ((inner ℝ v (basis E i) : ℝ)*inner ℝ v (basis E j)) • weighted β₀ fun z => inner ℝ (basis E i)
      z*inner ℝ (basis E j) z := by
  funext z
  simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,weighted]
  rw [← (basis E).sum_inner_mul_inner v z.2,Finset.sum_mul_sum,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by ring

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] in
theorem product_le (u v : E) (z : E) (hz : ‖z‖ ≤ K) : |(inner ℝ u z : ℝ)*inner ℝ v z| ≤
    ‖u‖*K*(‖v‖*K) := by
  rw [abs_mul]
  exact mul_le_mul (inner_le u hz) (inner_le v hz) (abs_nonneg _)
      ((abs_nonneg _).trans (inner_le u hz))

omit [FiniteDimensional ℝ E] in
theorem measurable_product (u v : E) : Measurable fun z : E => (inner ℝ u z : ℝ)*inner ℝ v z := (measurable_inner u).mul (measurable_inner v)

theorem expand_eq (h : Model R β₀ a b K) (v : E) (x : ℝ) : riskLimit R β₀ (fun z => inner ℝ v z) x =
    ∑ i, inner ℝ v (basis E i)*riskLimit R β₀ (fun z => inner ℝ (basis E i) z) x := by
  simp only [← inner_eq_riskLimit h]
  exact ((basis E).sum_inner_mul_inner _ _).symm

theorem square_expand_eq (h : Model R β₀ a b K) (v : E) (x : ℝ) :
    riskLimit R β₀ (fun z => inner ℝ v z*inner ℝ v z) x = ∑ i, ∑ j,
      inner ℝ v (basis E i)*inner ℝ v (basis E j)*riskLimit R β₀
        (fun z => inner ℝ (basis E i) z*inner ℝ (basis E j) z) x := by
  have m₁ : MeasurableSet {z : Obs E | x ≤ z.1.1} := measurable_time measurableSet_Ici
  have hi (u v : E) : Integrable ({z : Obs E | x ≤ z.1.1}.indicator (weighted β₀ fun z => inner ℝ u z*inner ℝ v z)) R :=
    (Integrable.of_bound (measurable_weighted (measurable_product u v)).aestronglyMeasurable _
      (ae_abs_weighted_le_exp h (product_le u v))).indicator m₁
  have e₁ (z : Obs E) : {z : Obs E | x ≤ z.1.1}.indicator (weighted β₀ fun z => inner ℝ v z*inner ℝ v z) z = ∑ i, ∑ j, inner ℝ v (basis E i)*inner ℝ v (basis E j)*{z : Obs E | x ≤ z.1.1}.indicator (weighted β₀ fun z => inner ℝ (basis E i) z*inner ℝ (basis E j) z) z := by
    by_cases hz : z ∈ {z : Obs E | x ≤ z.1.1}
    · simp only [indicator_of_mem hz]
      rw [product_expand_eq]
      simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
    · simp only [indicator_of_notMem hz,mul_zero,Finset.sum_const_zero]
  rw [riskLimit]
  simp only [e₁]
  rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => (hi _ _).const_mul _]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ fun j _ => (hi _ _).const_mul _]
  exact Finset.sum_congr rfl fun j _ => integral_const_mul _ _

theorem riskVariance_eq_sum (h : Model R β₀ a b K) (v : E) (x : ℝ) : riskVariance R β₀ v x = ∑ i,
    ∑ j, inner ℝ v (basis E i)*inner ℝ v (basis E j)*riskCross R β₀ (basis E i) (basis E j) x := by
  rw [riskVariance,square_expand_eq h,expand_eq h v,Finset.sum_div,Finset.sum_div,pow_two,
      Finset.sum_mul_sum,← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_div,← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [riskCross]
  ring

/-- The laws of large numbers that are needed for one data sequence. -/
structure Good (R : Measure (Obs E)) (β₀ : E) (a b K : ℝ) (ω : ℕ → Obs E) : Prop where
  times : ∀ i, (ω i).1.1 ∈ Icc a b
  bounded : ∀ i, ‖(ω i).2‖ ≤ K
  distinct : ∀ i j, (ω i).1.2 = true → (ω j).1.2 = true → (ω i).1.1 = (ω j).1.1 → i = j
  count : (fun _ => (1 : ℝ)) ∈ space R (T := fun z : Obs E => z.1.1) measurable_time ω
  mass : weighted β₀ (fun _ => 1) ∈ space R (T := fun z : Obs E => z.1.1) measurable_time ω
  first : ∀ i, weighted β₀ (fun z => inner ℝ (basis E i) z) ∈ space R (T := fun z : Obs E => z.1.1) measurable_time ω
  second : ∀ i j, weighted β₀ (fun z => inner ℝ (basis E i) z*inner ℝ (basis E j) z) ∈ space R (T := fun z : Obs E => z.1.1) measurable_time ω
  failed : ∀ i, {z : Obs E | z.1.2 = true}.indicator (fun z => (inner ℝ (basis E i) z.2 : ℝ)) ∈ space R (T := fun z : Obs E => -z.1.1) measurable_reverse ω
  inverse : ∀ k ∈ ({1,2} : Finset ℕ), atFailure (fun x => (riskLimit R β₀ (fun _ => 1) x^k)⁻¹) ∈ space R (T := fun z : Obs E => -z.1.1) measurable_reverse ω
  mean : ∀ k ∈ ({1,2} : Finset ℕ), ∀ i, atFailure (fun x => riskLimit R β₀ (fun z => inner ℝ (basis E i) z) x/riskLimit R β₀ (fun _ => 1) x^k) ∈ space R (T := fun z : Obs E => -z.1.1) measurable_reverse ω
  cross : ∀ i j, atFailure (riskCross R β₀ (basis E i) (basis E j)) ∈ space R (T := fun z : Obs E => -z.1.1) measurable_reverse ω

/-- Failures of independent observations are almost surely at distinct times. -/
theorem ae_failures_distinct_eq (h : ∀ x, R {z | z.1.2 = true ∧ z.1.1 = x} = 0) :
    ∀ᵐ ω ∂Measure.infinitePi fun _ : ℕ => R, ∀ i j : ℕ, (ω i).1.2 = true → (ω j).1.2 = true →
      (ω i).1.1 = (ω j).1.1 → i = j := by
  refine ae_all_iff.mpr fun i => ae_all_iff.mpr fun j => ?_
  by_cases hij : i = j
  · exact ae_of_all _ fun _ _ _ _ => hij
  have hind := (iIndepFun_infinitePi (P := fun _ : ℕ => R) (X := fun _ x => x) fun _ => measurable_id).indepFun hij
  have hm (i : ℕ) := measurePreserving_eval_infinitePi (fun _ : ℕ => R) i
  have h₁ := (indepFun_iff_map_prod_eq_prod_map_map (measurable_pi_apply i).aemeasurable (measurable_pi_apply j).aemeasurable).mp hind
  have h₂ : (Measure.infinitePi fun _ : ℕ => R).map (fun ω : ℕ → Obs E => (ω i,ω j)) = R.prod R := h₁.trans (congrArg₂ Measure.prod (hm i).map_eq (hm j).map_eq)
  have hs : MeasurableSet {p : Obs E × Obs E | ¬(p.1.1.2 = true ∧ p.2.1.2 = true ∧ p.1.1.1 = p.2.1.1)} :=
    MeasurableSet.compl ((measurable_fst measurableSet_failed).inter ((measurable_snd measurableSet_failed).inter (measurableSet_eq_fun (measurable_time.comp measurable_fst) (measurable_time.comp measurable_snd))))
  have h₃ : ∀ᵐ p ∂R.prod R, ¬(p.1.1.2 = true ∧ p.2.1.2 = true ∧ p.1.1.1 = p.2.1.1) := by
    refine (Measure.ae_prod_iff_ae_ae hs).mpr (ae_of_all _ fun z => ?_)
    filter_upwards [measure_eq_zero_iff_ae_notMem.mp (h z.1.1)] with w hw hw'
    exact hw ⟨hw'.2.1,hw'.2.2.symm⟩
  rw [← h₂] at h₃
  filter_upwards [ae_of_ae_map ((measurable_pi_apply i).prodMk (measurable_pi_apply j)).aemeasurable h₃] with ω hω h₄ h₅ h₆
  exact absurd ⟨h₄,h₅,h₆⟩ hω

theorem ae_good (h : Model R β₀ a b K) : ∀ᵐ ω ∂Measure.infinitePi fun _ : ℕ => R, Good R β₀ a b K ω := by
  obtain ⟨c,M,hc,hM,h₁,h₂⟩ := exists_limit_bounds h
  have hm (i : ℕ) := (measurePreserving_eval_infinitePi (fun _ : ℕ => R) i).quasiMeasurePreserving
  have m₀ : Measurable (riskLimit R β₀ fun _ => 1) := measurable_riskLimit measurable_const
  have m₁ (v : E) : Measurable (riskLimit R β₀ fun z => inner ℝ v z) := measurable_riskLimit (measurable_inner v)
  have b₁ (v : E) (x : ℝ) := abs_riskLimit_le_exp h (fun z hz => inner_le v hz) x
  have q₁ (v : E) (k : ℕ) (x : ℝ) (hx : x ≤ b) := quotient_le hc (h₁ x hx) (b₁ v x) k
  have a₁ : ∀ᵐ ω ∂Measure.infinitePi fun _ : ℕ => R, ∀ i, (ω i).1.1 ∈ Icc a b := ae_all_iff.mpr fun i => (hm i).ae h.times
  have a₂ : ∀ᵐ ω ∂Measure.infinitePi fun _ : ℕ => R, ∀ i, ‖(ω i).2‖ ≤ K := ae_all_iff.mpr fun i => (hm i).ae h.bounded
  have a₃ := ae_mem_space (R := R) (T := fun z : Obs E => z.1.1) (g := fun _ => (1 : ℝ)) (M := 1) measurable_time measurable_const (ae_of_all _ fun _ => by rw [abs_one])
  have a₄ :=
      ae_mem_space (R := R) (T := fun z : Obs E => z.1.1) measurable_time
        (measurable_weighted (β₀ := β₀) (measurable_const (a := (1 : ℝ))))
          (ae_abs_weighted_le_exp h (M := 1) fun _ _ => by rw [abs_one])
  have a₅ :=
      ae_all_iff.mpr fun i => ae_mem_space (R := R) (T := fun z : Obs E => z.1.1) measurable_time
        (measurable_weighted (β₀ := β₀) (measurable_inner (basis E i)))
          (ae_abs_weighted_le_exp h fun z hz => inner_le _ hz)
  have a₆ :=
      ae_all_iff.mpr fun i => ae_all_iff.mpr fun j => ae_mem_space (R := R)
        (T := fun z : Obs E => z.1.1) measurable_time
          (measurable_weighted (β₀ := β₀) (measurable_product (basis E i) (basis E j)))
            (ae_abs_weighted_le_exp h (product_le _ _))
  have a₇ : ∀ᵐ ω ∂Measure.infinitePi fun _ : ℕ => R, ∀ i, {z : Obs E | z.1.2 = true}.indicator (fun z => (inner ℝ (basis E i) z.2 : ℝ)) ∈ space R (T := fun z : Obs E => -z.1.1) measurable_reverse ω :=
    ae_all_iff.mpr fun i => ae_mem_space (M := ‖basis E i‖*K) measurable_reverse
      (((measurable_inner _).comp measurable_snd).indicator measurableSet_failed)
        (h.bounded.mono fun z hz =>
          (norm_indicator_le_norm_self (s := {z : Obs E | z.1.2 = true})
            (fun z => (inner ℝ (basis E i) z.2 : ℝ)) z).trans (inner_le _ hz))
  have a₈ : ∀ᵐ ω ∂Measure.infinitePi fun _ : ℕ => R, ∀ k ∈ ({1,2} : Finset ℕ), atFailure (fun x => (riskLimit R β₀ (fun _ => 1) x^k)⁻¹) ∈ space R (T := fun z : Obs E => -z.1.1) measurable_reverse ω :=
    (Finset.eventually_all _).mpr fun k _ => ae_mem_space (M := 1/c^k) measurable_reverse
      (measurable_atFailure (m₀.pow_const k).inv) (ae_abs_atFailure_le h fun x hx => by
      have := quotient_le hc (h₁ x hx) (y := 1) (M := 1) (by rw [abs_one]) k
      rwa [one_div] at this)
  have a₉ : ∀ᵐ ω ∂Measure.infinitePi fun _ : ℕ => R, ∀ k ∈ ({1,2} : Finset ℕ), ∀ i, atFailure (fun x => riskLimit R β₀ (fun z => inner ℝ (basis E i) z) x/riskLimit R β₀ (fun _ => 1) x^k) ∈ space R (T := fun z : Obs E => -z.1.1) measurable_reverse ω :=
    (Finset.eventually_all _).mpr fun k _ => ae_all_iff.mpr fun i => ae_mem_space measurable_reverse
      (measurable_atFailure ((m₁ _).div (m₀.pow_const k))) (ae_abs_atFailure_le h (q₁ _ k))
  have a₀ : ∀ᵐ ω ∂Measure.infinitePi fun _ : ℕ => R, ∀ i j, atFailure (riskCross R β₀ (basis E i) (basis E j)) ∈ space R (T := fun z : Obs E => -z.1.1) measurable_reverse ω := by
    refine ae_all_iff.mpr fun i => ae_all_iff.mpr fun j => ae_mem_space measurable_reverse
        (measurable_atFailure
          (((measurable_riskLimit (measurable_product _ _)).div m₀).sub
            (((m₁ _).div m₀).mul ((m₁ _).div m₀))))
              (ae_abs_atFailure_le h
                (M := Real.exp (‖β₀‖*K)*(‖basis E i‖*K*(‖basis E j‖*K))/c^1+Real.exp
                  (‖β₀‖*K)*(‖basis E i‖*K)/c^1*(Real.exp (‖β₀‖*K)*(‖basis E j‖*K)/c^1)) fun x hx =>
                    ?_)
    have k₁ :=
        quotient_le hc (h₁ x hx) (abs_riskLimit_le_exp h (product_le (basis E i) (basis E j)) x) 1
    have k₂ := q₁ (basis E i) 1 x hx
    have k₃ := q₁ (basis E j) 1 x hx
    rw [pow_one (riskLimit R β₀ (fun _ => 1) x)] at k₁ k₂ k₃
    refine (abs_sub _ _).trans (add_le_add k₁ ?_)
    rw [abs_mul]
    exact mul_le_mul k₂ k₃ (abs_nonneg _) ((abs_nonneg _).trans k₂)
  filter_upwards [a₁,a₂,a₃,a₄,a₅,a₆,a₇,a₈,a₉,a₀,ae_failures_distinct_eq h.continuous] with ω a₁ a₂
      a₃ a₄ a₅ a₆ a₇ a₈ a₉ a₀ a₁₀
  exact ⟨a₁,a₂,a₁₀,a₃,a₄,a₅,a₆,a₇,a₈,a₉,a₀⟩

variable {ω : ℕ → Obs E}

omit [BorelSpace E] [IsProbabilityMeasure R] [FiniteDimensional ℝ E] [InnerProductSpace ℝ E] [NormedAddCommGroup E] in
theorem tendsto_failMean {φ : ℝ → ℝ}
    (h : atFailure φ ∈ space R (T := fun z : Obs E => -z.1.1) measurable_reverse ω) (t : ℝ) :
      Tendsto (fun n => failMean φ n ω t) atTop (𝓝 (failLimit R φ t)) := by
  simp only [failMean_eq]
  exact h.2.tendsto_at (-t)

theorem Good.mean_mem (hω : Good R β₀ a b K ω) (h : Model R β₀ a b K) (v : E) {k : ℕ} (hk : k ∈ ({1,2} : Finset ℕ)) : atFailure (fun x => riskLimit R β₀ (fun z => inner ℝ v z) x/riskLimit R β₀ (fun _ => 1) x^k) ∈ space R (T := fun z : Obs E => -z.1.1) measurable_reverse ω := by
  have e : atFailure (fun x => riskLimit R β₀ (fun z => inner ℝ v z) x/riskLimit R β₀ (fun _ => 1) x^k) = ∑ i, (inner ℝ v (basis E i) : ℝ) • atFailure (E := E) fun x => riskLimit R β₀ (fun z => inner ℝ (basis E i) z) x/riskLimit R β₀ (fun _ => 1) x^k := by
    funext z
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
    by_cases hz : z ∈ {z : Obs E | z.1.2 = true}
    · simp only [atFailure,indicator_of_mem hz]
      rw [expand_eq h v,Finset.sum_div]
      exact Finset.sum_congr rfl fun i _ => mul_div_assoc _ _ _
    · simp only [atFailure,indicator_of_notMem hz,mul_zero,Finset.sum_const_zero]
  rw [e]
  exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (hω.mean k hk i)

theorem Good.variance_mem (hω : Good R β₀ a b K ω) (h : Model R β₀ a b K) (v : E) : atFailure (riskVariance R β₀ v) ∈ space R (T := fun z : Obs E => -z.1.1) measurable_reverse ω := by
  have e : atFailure (riskVariance R β₀ v) = ∑ i, ∑ j, ((inner ℝ v (basis E i) : ℝ)*inner ℝ v (basis E j)) • atFailure (E := E) (riskCross R β₀ (basis E i) (basis E j)) := by
    funext z
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
    by_cases hz : z ∈ {z : Obs E | z.1.2 = true}
    · simp only [atFailure,indicator_of_mem hz]
      exact riskVariance_eq_sum h v _
    · simp only [atFailure,indicator_of_notMem hz,mul_zero,Finset.sum_const_zero]
  rw [e]
  exact Submodule.sum_mem _ fun i _ => Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (hω.cross i j)

omit [BorelSpace E] [IsProbabilityMeasure R] in
theorem Good.first_mem (hω : Good R β₀ a b K ω) (v : E) : weighted β₀ (fun z => inner ℝ v z) ∈ space R (T := fun z : Obs E => z.1.1) measurable_time ω := by
  rw [weighted_expand_eq]
  exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (hω.first i)

omit [BorelSpace E] [IsProbabilityMeasure R] in
theorem Good.second_mem (hω : Good R β₀ a b K ω) (v : E) : weighted β₀ (fun z => inner ℝ v z*inner ℝ v z) ∈ space R (T := fun z : Obs E => z.1.1) measurable_time ω := by
  rw [product_expand_eq]
  exact Submodule.sum_mem _ fun i _ => Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (hω.second i j)

omit [BorelSpace E] [IsProbabilityMeasure R] in
theorem Good.failed_mem (hω : Good R β₀ a b K ω) (v : E) : {z : Obs E | z.1.2 = true}.indicator (fun z => (inner ℝ v z.2 : ℝ)) ∈ space R (T := fun z : Obs E => -z.1.1) measurable_reverse ω := by
  have e : {z : Obs E | z.1.2 = true}.indicator (fun z => (inner ℝ v z.2 : ℝ)) = ∑ i, (inner ℝ v (basis E i) : ℝ) • {z : Obs E | z.1.2 = true}.indicator fun z => (inner ℝ (basis E i) z.2 : ℝ) := by
    funext z
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
    by_cases hz : z ∈ {z : Obs E | z.1.2 = true}
    · simp only [indicator_of_mem hz]
      exact ((basis E).sum_inner_mul_inner _ _).symm
    · simp only [indicator_of_notMem hz,mul_zero,Finset.sum_const_zero]
  rw [e]
  exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (hω.failed i)

/-- Continuous functions of the risk means converge in the sums over the failures. -/
theorem Good.tendsto_failMean (hω : Good R β₀ a b K ω) (h : Model R β₀ a b K) (v : E)
    {G : ℝ × ℝ × ℝ → ℝ} (hG : ContinuousOn G {p | 0 < p.1}) {t L : ℝ}
    (hL : Tendsto (fun n => failMean (fun x => G (riskLimit R β₀ (fun _ => 1) x,riskLimit R β₀ (fun z => inner ℝ v z) x,riskLimit R β₀ (fun z => inner ℝ v z*inner ℝ v z) x)) n ω t) atTop (𝓝 L)) :
    Tendsto (fun n => failMean (fun x => G (riskMean β₀ (fun _ => 1) n ω x,riskMean β₀ (fun z => inner ℝ v z) n ω x,riskMean β₀ (fun z => inner ℝ v z*inner ℝ v z) n ω x)) n ω t) atTop (𝓝 L) := by
  obtain ⟨c,M,hc,hM,h₁,h₂⟩ := exists_limit_bounds h
  have b₁ (x : ℝ) := abs_riskLimit_le_exp h (fun z hz => inner_le v hz) x
  have b₂ (x : ℝ) := abs_riskLimit_le_exp h (product_le v v) x
  have p₁ := (abs_nonneg _).trans (b₁ 0)
  have p₂ := (abs_nonneg _).trans (b₂ 0)
  refine CoxData.tendsto_failMean (fun i => (hω.times i).2)
      (tendstoUniformlyOn_plug_in
        (M := M+Real.exp (‖β₀‖*K)*(‖v‖*K)+Real.exp (‖β₀‖*K)*(‖v‖*K*(‖v‖*K))) hG hc hω.mass.2
          (hω.first_mem v).2 (hω.second_mem v).2 h₁ fun x => ⟨?_,?_,?_⟩) hL
  · exact (h₂ x).trans (by linarith)
  · exact (b₁ x).trans (by linarith)
  · exact (b₂ x).trans (by linarith)

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] in
theorem fail_sum {n : ℕ} {f : Fin n → ℝ} {φ : ℝ → ℝ} (hf : ∀ i : Fin n, f i = φ (ω i).1.1/n) (t : ℝ) : (∑ i ∈ fails fun i : Fin n => (ω i).1, if (ω i).1.1 ≤ t then f i else 0) = failMean φ n ω t := by
  rw [failMean,Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ => ?_
  split_ifs
  · exact hf i
  · exact (zero_div _).symm

/-- The conditions of the theorem for a fixed data sequence hold along every data sequence with the laws of large numbers. -/
theorem Good.conditions (hω : Good R β₀ a b K ω) (h : Model R β₀ a b K) :
    Regular (fun n (i : Fin n) => (ω i).1) (fun n (i : Fin n) => (ω i).2) β₀ (fun n => estimator (fun i : Fin n => (ω i).1) fun i : Fin n => (ω i).2) (informationLimit R β₀) a b (R.real {z | b ≤ z.1.1}/2) K ∧
    Sums (fun n (i : Fin n) => (ω i).1) (fun n (i : Fin n) => (ω i).2) β₀ a b (varianceLimit R β₀) (hazardLimit R β₀) (driftLimit R β₀) ∧
    ∀ᶠ n : ℕ in atTop, ∀ β, IsMaximum (fun i : Fin n => (ω i).1) (fun i : Fin n => (ω i).2) β ↔ β = estimator (fun i : Fin n => (ω i).1) fun i : Fin n => (ω i).2 := by
  obtain ⟨c,M,hc,hM,h₁,h₂⟩ := exists_limit_bounds h
  have c₀: ContinuousOn (fun p : ℝ × ℝ × ℝ => p.1) {p | 0 < p.1} := continuous_fst.continuousOn
  have c₁ : ContinuousOn (fun p : ℝ × ℝ × ℝ => p.2.1) {p | 0 < p.1} := (continuous_fst.comp continuous_snd).continuousOn
  have c₂ : ContinuousOn (fun p : ℝ × ℝ × ℝ => p.2.2) {p | 0 < p.1} := (continuous_snd.comp continuous_snd).continuousOn
  have c₃ (p : ℝ × ℝ × ℝ) (hp : p ∈ {p : ℝ × ℝ × ℝ | 0 < p.1}) : p.1 ≠ 0 := (show 0 < p.1 from hp).ne'
  have k₁ : 1 ∈ ({1,2} : Finset ℕ) := by decide
  have k₂ : 2 ∈ ({1,2} : Finset ℕ) := by decide
  /- The limits of the sums over the failures. -/
  have g₁ : ContinuousOn (fun p : ℝ × ℝ × ℝ => (p.1^2)⁻¹) {p | 0 < p.1} :=
    ContinuousOn.inv₀ (f := fun p : ℝ × ℝ × ℝ => p.1^2) (continuous_fst.pow 2).continuousOn fun p hp => pow_ne_zero 2 (c₃ p hp)
  have l₁ (t : ℝ) :=
      hω.tendsto_failMean h 0 (G := fun p => (p.1^2)⁻¹) g₁
        (CoxAlmost.tendsto_failMean (hω.inverse 2 k₂) t)
  have l₂ (t : ℝ) :=
      hω.tendsto_failMean h 0 (G := fun p => p.1⁻¹) (t := t) (L := hazardLimit R β₀ t) (c₀.inv₀ c₃)
        (by simpa only [pow_one,hazardLimit] using CoxAlmost.tendsto_failMean (hω.inverse 1 k₁) t)
  have l₃ (v : E) (t : ℝ) :=
      hω.tendsto_failMean h v (G := fun p => p.2.1/p.1^2)
        (c₁.div (c₀.pow 2) fun p hp => pow_ne_zero 2 (c₃ p hp))
          (CoxAlmost.tendsto_failMean (hω.mean_mem h v k₂) t)
  have l₄ (v : E) :=
      hω.tendsto_failMean h v (G := fun p => p.2.2/p.1-(p.2.1/p.1)^2)
        ((c₂.div c₀ c₃).sub ((c₁.div c₀ c₃).pow 2))
          (CoxAlmost.tendsto_failMean (hω.variance_mem h v) b)
  have l₅ (v : E) :=
      hω.tendsto_failMean h v (G := fun p => p.2.1/p.1) (t := b)
        (L := failLimit R
          (fun x => riskLimit R β₀ (fun z => inner ℝ v z) x/riskLimit R β₀ (fun _ => 1) x) b)
            (c₁.div c₀ c₃)
              (by simpa only [pow_one] using CoxAlmost.tendsto_failMean (hω.mean_mem h v k₁) b)
  /- All times are at most b. -/
  have hall (f : Obs E → ℝ) : ∫ z, {z : Obs E | -b ≤ -z.1.1}.indicator f z ∂R = ∫ z, f z ∂R :=
    integral_congr_ae (h.times.mono fun z hz => indicator_of_mem (s := {z : Obs E | -b ≤ -z.1.1}) (neg_le_neg hz.2) f)
  have hinfo (v : E) : Tendsto (fun n : ℕ => info (fun i : Fin n => (ω i).1) (fun i : Fin n => (ω i).2) β₀ v/n) atTop (𝓝 (informationLimit R β₀ v)) := by
    have h₃ := l₄ v
    rw [failLimit,hall] at h₃
    refine h₃.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    have n₁ : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
    rw [failMean,info]
    refine congrArg (· / (n : ℝ)) (Finset.sum_congr rfl fun i _ => ?_)
    rw [ite_eq_left (hω.times i).2,wvar_eq (total_pos (fun i : Fin n => (ω i).1) (fun i : Fin n => (ω i).2) β₀ i),wmean]
    have e₁ := total_eq_riskMean β₀ hn ω (ω i).1.1
    have e₂ := risk_sum β₀ (fun z => inner ℝ v z) hn ω (ω i).1.1
    have e₃ := risk_sum β₀ (fun z => inner ℝ v z*inner ℝ v z) hn ω (ω i).1.1
    rw [total] at e₁
    simp only [pow_two (inner ℝ v (ω _).2 : ℝ)]
    rw [e₁,e₂,e₃,mul_div_mul_left _ _ n₁,mul_div_mul_left _ _ n₁]
  have hscore (v : E) : Tendsto (fun n : ℕ => score (fun i : Fin n => (ω i).1) (fun i : Fin n => (ω i).2) β₀ v/n) atTop (𝓝 0) := by
    have h₃ := (hω.failed_mem v).2.tendsto_at (-b)
    have h₄ := h₃.sub (l₅ v)
    rw [hall,failLimit,hall,h.centered v,sub_self] at h₄
    refine h₄.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    have n₁ : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
    rw [failMean,RiskAverages.average,score,← sub_div]
    refine congrArg (· / (n : ℝ)) ?_
    rw [Finset.sum_sub_distrib]
    congr 1
    · rw [fails,Finset.sum_filter]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [indicator_of_mem (s := {z : Obs E | -b ≤ -z.1.1}) (neg_le_neg (hω.times i).2)]
      by_cases hi : (ω i).1.2 = true
      · rw [ite_eq_left hi,indicator_of_mem (s := {z : Obs E | z.1.2 = true}) hi]
      · rw [ite_eq_right hi,indicator_of_notMem (s := {z : Obs E | z.1.2 = true}) hi]
    · refine Finset.sum_congr rfl fun i _ => ?_
      rw [ite_eq_left (hω.times i).2,wmean]
      have e₁ := total_eq_riskMean β₀ hn ω (ω i).1.1
      have e₂ := risk_sum β₀ (fun z => inner ℝ v z) hn ω (ω i).1.1
      rw [total] at e₁
      rw [e₁,e₂,mul_div_mul_left _ _ n₁]
  have hest := estimator_limit (d := fun n (i : Fin n) => (ω i).1) (Z := fun n (i : Fin n) => (ω i).2) h.bound_nonneg (fun n i => hω.bounded i) hinfo (fun v hv => information_pos h hv) hscore
  have hp : 0 < R.real {z : Obs E | b ≤ z.1.1} := ENNReal.toReal_pos h.at_risk (measure_ne_top _ _)
  refine ⟨⟨half_pos hp,fun n i => hω.times i,fun n i j hi hj hij => Fin.ext (hω.distinct i j hi hj hij),fun n i => hω.bounded i,h.bound_nonneg,?_,hest.1,?_,hinfo,fun v hv => information_pos h hv⟩,⟨fun t ht => ?_,fun t ht => ?_,fun v t ht => ?_,?_,?_,(continuous_driftLimit h).continuousOn⟩,hest.2⟩
  · have h₃ := hω.count.2.tendsto_at b
    have h₄ : ∫ z, {z : Obs E | b ≤ z.1.1}.indicator (fun _ => (1 : ℝ)) z ∂R = R.real {z : Obs E | b ≤ z.1.1} := by
      exact (integral_indicator_const (1 : ℝ) (measurable_time measurableSet_Ici)).trans (by rw [smul_eq_mul,mul_one]; rfl)
    simp only [h₄] at h₃
    filter_upwards [h₃.eventually (lt_mem_nhds (half_lt_self hp)),eventually_gt_atTop 0] with n hn hn₀
    have n₁ : (0 : ℝ) < n := by exact_mod_cast hn₀
    rw [RiskAverages.average,lt_div_iff₀ n₁] at hn
    refine hn.le.trans (le_of_eq ?_)
    classical
    rw [risk,Finset.card_filter]
    push_cast
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hi : b ≤ (ω i).1.1
    · rw [ite_eq_left hi,indicator_of_mem (s := {z : Obs E | b ≤ z.1.1}) hi]
    · rw [ite_eq_right hi,indicator_of_notMem (s := {z : Obs E | b ≤ z.1.1}) hi]
  · filter_upwards [hest.2] with n hn v
    exact ((hn _).mpr rfl).score_eq_zero v
  · refine (l₁ t).congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    have n₁ : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
    refine (fail_sum (fun i => ?_) t).symm
    rw [total_eq_riskMean β₀ hn]
    field_simp
  · refine (l₂ t).congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    refine (fail_sum (fun i => ?_) t).symm
    rw [total_eq_riskMean β₀ hn,mul_inv,inv_mul_eq_div]
  · rw [inner_eq_failLimit h]
    refine (l₃ v t).congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    have n₁ : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
    refine (fail_sum (fun i => ?_) t).symm
    rw [total_eq_riskMean β₀ hn,slope_eq_riskMean β₀ v hn]
    field_simp
  · refine (continuous_failLimit h ((measurable_riskLimit measurable_const).pow_const 2).inv (M := 1/c^2) fun x hx => ?_).continuousOn
    have := quotient_le hc (h₁ x hx) (y := 1) (M := 1) (by rw [abs_one]) 2
    rwa [one_div] at this
  · refine (continuous_failLimit h (measurable_riskLimit measurable_const).inv (M := 1/c^1) fun x hx => ?_).continuousOn
    have := quotient_le hc (h₁ x hx) (y := 1) (M := 1) (by rw [abs_one]) 1
    rwa [one_div,pow_one (riskLimit R β₀ (fun _ => 1) x)] at this

/-- The conditions of the theorem for a fixed data sequence hold almost surely. -/
theorem typical (h : Model R β₀ a b K) : ∀ᵐ ω ∂Measure.infinitePi fun _ : ℕ => R,
    Regular (fun n (i : Fin n) => (ω i).1) (fun n (i : Fin n) => (ω i).2) β₀ (fun n => estimator (fun i : Fin n => (ω i).1) fun i : Fin n => (ω i).2) (informationLimit R β₀) a b (R.real {z | b ≤ z.1.1}/2) K ∧
    Sums (fun n (i : Fin n) => (ω i).1) (fun n (i : Fin n) => (ω i).2) β₀ a b (varianceLimit R β₀) (hazardLimit R β₀) (driftLimit R β₀) ∧
    ∀ᶠ n : ℕ in atTop, ∀ β, IsMaximum (fun i : Fin n => (ω i).1) (fun i : Fin n => (ω i).2) β ↔ β = estimator (fun i : Fin n => (ω i).1) fun i : Fin n => (ω i).2 :=
  (ae_good h).mono fun _ hω => hω.conditions h

end NonparametricBayes.CoxAlmost
end
