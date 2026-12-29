/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Mixture.SamplePartition
public import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup

/-! # The number of clusters in a Dirichlet mixture model
Ascolani, Lijoi, Rebaudo, and Zanella, arXiv:2205.12924v1, Theorem 1 (printed p. 6), for the Dirichlet mixture model itself. With a random concentration parameter, the posterior probability of the true number of components tends to one. With a fixed concentration parameter, it stays below a constant less than one. The assumption A3 of the paper implies the moment condition, and a lower bound on the base density implies the condition on the base law.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Finset Filter
open scoped ENNReal NNReal Nat Classical Topology
namespace NonparametricBayes.ClusterStudy
open GroupEvidence ConcentrationRatio ClusterPosterior ClusterOdds SamplePartition MixtureData BlockMeans ShiftKernel

/-- A density of at least L on the left of τ is sufficient for the condition on the base law. -/
theorem thick_of_density {Q : Measure ℝ} {L r τ : ℝ} (h : ENNReal.ofReal L • volume.restrict (Set.Ioo (τ-r) τ) ≤ Q) : Thick Q L r τ := by
  intro u hu hr
  refine le_trans (le_of_eq ?_) (h (Set.Ioo (τ-u) τ))
  rw [smul_apply,smul_eq_mul,Measure.restrict_apply measurableSet_Ioo,Set.inter_eq_left.mpr (Set.Ioo_subset_Ioo_left (by linarith)),Real.volume_Ioo,sub_sub_cancel,ENNReal.ofReal_mul' hu.le]

/-- The moments of the assumption A3 in the paper, with a weak inequality. -/
def Subfactorial (p : ℝ → ℝ) (D ν ρ : ℝ) : Prop := ∀ s : ℕ, 1 ≤ s → ∫⁻ α in Set.Ioi 0, ENNReal.ofReal (α^s*p α) ≤ ENNReal.ofReal (D*(ρ^s)⁻¹*Real.Gamma (ν+s+1))

theorem summable_moments {C D ν ρ : ℝ} (hC : 0 ≤ C) (hρ : C < ρ) (hD : 0 ≤ D) (hν : 0 < ν) {t : ℕ} (ht : 1 ≤ t) :
    Summable fun k : ℕ => C^k/k !*(D*(ρ^(k+t))⁻¹*Real.Gamma (ν+(k+t : ℕ)+1)) := by
  have hρ₀ : 0 < ρ := hC.trans_lt hρ
  obtain ⟨N,hN⟩ := exists_nat_ge ν
  have h₁ : Summable fun k : ℕ => ((k+(t+N)).choose (t+N) : ℝ)*(C/ρ)^k := by
    refine summable_choose_mul_geometric_of_norm_lt_one (t+N) ?_
    rw [Real.norm_of_nonneg (by positivity)]
    exact (div_lt_one hρ₀).mpr hρ
  have t₁ : (1:ℝ) ≤ t := by exact_mod_cast ht
  refine Summable.of_nonneg_of_le (fun k => ?_) (fun k => ?_) (h₁.mul_left (D*(ρ^t)⁻¹*(t+N)!))
  · have := Real.Gamma_pos_of_pos (show 0 < ν+(k+t : ℕ)+1 by positivity)
    positivity
  · have h₂ : Real.Gamma (ν+(k+t : ℕ)+1) ≤ (k+(t+N))! := by
      rw [← Real.Gamma_nat_eq_factorial]
      have k₀ : (0:ℝ) ≤ k := Nat.cast_nonneg k
      have N₀ : (0:ℝ) ≤ N := Nat.cast_nonneg N
      refine Real.Gamma_strictMonoOn_Ici.monotoneOn ?_ ?_ ?_
      · change (2:ℝ) ≤ _
        push_cast
        linarith
      · change (2:ℝ) ≤ _
        push_cast
        linarith
      · push_cast
        linarith
    have h₃ : (((k+(t+N))! : ℕ) : ℝ) = (k+(t+N)).choose (t+N)*(k ! : ℝ)*((t+N)! : ℝ) := by
      rw [← Nat.add_choose_mul_factorial_mul_factorial k (t+N)]
      push_cast
      ring
    have k₁ : (0:ℝ) < k ! := by positivity
    calc C^k/k !*(D*(ρ^(k+t))⁻¹*Real.Gamma (ν+(k+t : ℕ)+1)) ≤ C^k/k !*(D*(ρ^(k+t))⁻¹*((k+(t+N))! : ℕ)) := by gcongr
      _ = _ := by
        rw [h₃,div_pow,pow_add]
        field_simp

/-- The assumption A3 with a rate larger than C implies the moment condition. -/
theorem integrableOn_pow_mul_exp_mul_of_subfactorial {p : ℝ → ℝ} (hm : Measurable p)
    (hp : ∀ α, 0 ≤ p α) (hi : IntegrableOn p (Set.Ioi 0)) {C D ν ρ : ℝ} (hC : 0 ≤ C) (hρ : C < ρ)
      (hD : 0 ≤ D) (hν : 0 < ν) (h : Subfactorial p D ν ρ) (t : ℕ) :
    IntegrableOn (fun α => α^t*Real.exp (C*α)*p α) (Set.Ioi 0) := by
  have me : Measurable fun α : ℝ => Real.exp (C*α) := Real.measurable_exp.comp (measurable_const.mul measurable_id)
  have mt (t : ℕ) : Measurable fun α : ℝ => α^t*Real.exp (C*α)*p α := ((measurable_id.pow_const t).mul me).mul hm
  have key (t : ℕ) (ht : 1 ≤ t) : IntegrableOn (fun α => α^t*Real.exp (C*α)*p α) (Set.Ioi 0) := by
    refine ⟨(mt t).aestronglyMeasurable,?_⟩
    have n₀ : ∀ α ∈ Set.Ioi (0:ℝ), 0 ≤ α^t*Real.exp (C*α)*p α := fun α hα => mul_nonneg (mul_nonneg (pow_nonneg (le_of_lt hα) _) (Real.exp_pos _).le) (hp α)
    rw [hasFiniteIntegral_iff_ofReal ((ae_restrict_iff' measurableSet_Ioi).mpr (ae_of_all _ n₀))]
    have e : ∫⁻ α in Set.Ioi 0, ENNReal.ofReal (α^t*Real.exp (C*α)*p α) = ∫⁻ α in Set.Ioi 0, ∑' k : ℕ, ENNReal.ofReal (C^k/k !)*ENNReal.ofReal (α^(k+t)*p α) := by
      refine setLIntegral_congr_fun measurableSet_Ioi fun α hα => ?_
      have hα₀ : 0 < α := hα
      have h₁ : HasSum (fun k : ℕ => (C*α)^k/k !) (Real.exp (C*α)) := by
        rw [Real.exp_eq_exp_ℝ]
        exact NormedSpace.expSeries_div_hasSum_exp (C*α)
      have h₂ := h₁.mul_left (α^t*p α)
      change ENNReal.ofReal (α^t*Real.exp (C*α)*p α) = _
      rw [show α^t*Real.exp (C*α)*p α = α^t*p α*Real.exp (C*α) by ring,← h₂.tsum_eq,ENNReal.ofReal_tsum_of_nonneg (fun k => mul_nonneg (mul_nonneg (pow_nonneg hα₀.le _) (hp α)) (by positivity)) h₂.summable]
      refine tsum_congr fun k => ?_
      rw [← ENNReal.ofReal_mul (by positivity)]
      congr 1
      rw [mul_pow,pow_add]
      ring
    have mk (k : ℕ) : Measurable fun α : ℝ => ENNReal.ofReal (α^(k+t)*p α) := ((measurable_id.pow_const (k+t)).mul hm).ennreal_ofReal
    rw [e,lintegral_tsum fun k => ((mk k).const_mul _).aemeasurable]
    have b (k : ℕ) : 0 ≤ C^k/k !*(D*(ρ^(k+t))⁻¹*Real.Gamma (ν+(k+t : ℕ)+1)) := by
      have := Real.Gamma_pos_of_pos (show 0 < ν+(k+t : ℕ)+1 by positivity)
      have := hC.trans_lt hρ
      positivity
    calc _ ≤ ∑' k : ℕ, ENNReal.ofReal (C^k/k !*(D*(ρ^(k+t))⁻¹*Real.Gamma (ν+(k+t : ℕ)+1))) := by
          refine tsum_le_tsum fun k => ?_
          rw [lintegral_const_mul _ (mk k),ENNReal.ofReal_mul (by positivity)]
          exact mul_le_mul_right (h (k+t) (by omega)) _
      _ = ENNReal.ofReal (∑' k : ℕ, C^k/k !*(D*(ρ^(k+t))⁻¹*Real.Gamma (ν+(k+t : ℕ)+1))) := (ENNReal.ofReal_tsum_of_nonneg b (summable_moments hC hρ hD hν ht)).symm
      _ < ⊤ := ENNReal.ofReal_lt_top
  rcases Nat.eq_zero_or_pos t with rfl | ht
  · refine ((hi.const_mul (Real.exp C)).add (key 1 le_rfl)).mono' (mt 0).aestronglyMeasurable ((ae_restrict_iff' measurableSet_Ioi).mpr (ae_of_all _ fun α hα => ?_))
    have hα₀ : 0 < α := hα
    have e₀ := Real.exp_pos (C*α)
    rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg (pow_nonneg hα₀.le _) e₀.le) (hp α))]
    change α^0*Real.exp (C*α)*p α ≤ Real.exp C*p α+α^1*Real.exp (C*α)*p α
    rw [pow_zero,one_mul,pow_one,← add_mul]
    refine mul_le_mul_of_nonneg_right ?_ (hp α)
    rcases le_total α 1 with h₁ | h₁
    · exact (Real.exp_le_exp.mpr (mul_le_of_le_one_right hC h₁)).trans (le_add_of_nonneg_right (by positivity))
    · exact (le_mul_of_one_le_left e₀.le h₁).trans (le_add_of_nonneg_left (Real.exp_pos C).le)
  · exact key t ht

/-- The posterior probability of s clusters in the Dirichlet mixture model with the kernel g. It is the ratio of two integrals over the law of the parameters of the observations. Here D α is the law of the random mixing distribution for the concentration α. -/
def modelPosterior (π₀ : Measure ℝ) (D : ℝ → Measure (ProbabilityMeasure ℝ)) (g : ℝ → ℝ) {n : ℕ} (x : Fin n → ℝ) (s : ℕ) : ℝ≥0∞ :=
  (∫⁻ α, ∫⁻ θ, (if clusters θ = s then ∏ i, likelihood g x i (θ i) else 0) ∂sampled (D α) n ∂π₀)/∫⁻ α, ∫⁻ θ, ∏ i, likelihood g x i (θ i) ∂sampled (D α) n ∂π₀

theorem modelPosterior_eq {π₀ : Measure ℝ} {Q : Measure ℝ} [IsProbabilityMeasure Q] [NullSingletonClass Q] {D : ℝ → Measure (ProbabilityMeasure ℝ)} [∀ α, IsProbabilityMeasure (D α)]
    (hD : ∀ᵐ α ∂π₀, 0 < α ∧ IsDirichletProcess (α.toNNReal • Q) (D α)) {g : ℝ → ℝ} (hg : Measurable g) {n : ℕ} (x : Fin n → ℝ) (s : ℕ) : modelPosterior π₀ D g x s = posterior π₀ (likelihood g x) Q s :=
  (posterior_model_eq π₀ Q D hD
      (fun _ => (hg.comp (measurable_const.sub measurable_id)).ennreal_ofReal) s).symm

variable {κ : Type*} [Fintype κ] {g : ℝ → ℝ} {a b m M H : ℝ} {τ : κ → ℝ} {Q : Measure ℝ} {w : κ → ℝ} {D : ℝ → Measure (ProbabilityMeasure ℝ)}

/-- Consistency for the number of clusters in the Dirichlet mixture model with a random concentration parameter. -/
theorem tendsto_modelPosterior_clusterCount [IsProbabilityMeasure Q] [Nonempty κ] (hw : Weights w)
    (h : ShiftKernel.Kernel g a b m M H) {η U L r C β ε δ : ℝ} {p : ℝ → ℝ} (hη : 0 < η)
      (hs : Separated a b η τ) (hU : 0 ≤ U) (hQU : Q ≤ ENNReal.ofReal U • volume)
    (hQ : ∀ j, Thick Q L r (τ j)) (hL : 0 < L) (hr : 0 < r) (hp : Prior p β ε δ C) (hC : constant κ (max (1-m*η) 0) (2*U/m) ≤ C)
    [∀ α, IsProbabilityMeasure (D α)] (hD : ∀ α, 0 < α → IsDirichletProcess (α.toNNReal • Q) (D α)) {ζ : ℝ≥0∞} (hζ : ζ ≠ 0) :
    Tendsto (fun n : ℕ => Measure.pi (fun _ : Fin (n+1) => mixture w fun j => law g (τ j)) {x | modelPosterior (priorLaw p) D g x (Fintype.card κ)+ζ < 1}) atTop (𝓝 0) := by
  have hQ₀ : NullSingletonClass Q := ⟨fun x => le_antisymm ((hQU {x}).trans_eq (by rw [smul_apply,Real.volume_singleton,smul_zero])) zero_le⟩
  have hD' : ∀ᵐ α ∂priorLaw p, 0 < α ∧ IsDirichletProcess (α.toNNReal • Q) (D α) :=
    (withDensity_absolutelyContinuous _ _).ae_le ((ae_restrict_mem measurableSet_Ioi).mono fun α hα => ⟨hα,hD α hα⟩)
  simp only [modelPosterior_eq hD' h.measurable]
  exact MixtureData.consistency hw h hη hs hU hQU hQ hL hr hp hC hζ

/-- Inconsistency for the number of clusters in the Dirichlet mixture model with a fixed concentration parameter. -/
theorem exists_lt_one_modelPosterior_clusterCount_le [IsProbabilityMeasure Q] [NullSingletonClass Q]
    [Nonempty κ] (hw : Weights w) (h : ShiftKernel.Kernel g a b m M H)
      (hQ : ∀ j, τ j ∈ interior Q.support) {α : ℝ} (hα : 0 < α)
    [∀ α, IsProbabilityMeasure (D α)] (hD : IsDirichletProcess (α.toNNReal • Q) (D α)) {s : ℕ} (hs : 0 < s) :
    ∃ q : ℝ≥0∞, q < 1 ∧ ∀ n : ℕ, s ≤ n → ∀ᵐ x ∂Measure.pi (fun _ : Fin (n+1) => mixture w fun j => law g (τ j)), modelPosterior (Measure.dirac α) D g x s ≤ q := by
  have hD' : ∀ᵐ y ∂Measure.dirac α, 0 < y ∧ IsDirichletProcess (y.toNNReal • Q) (D y) := by
    rw [ae_dirac_eq]
    exact ⟨hα,hD⟩
  simp only [modelPosterior_eq hD' h.measurable]
  exact FixedConcentration.inconsistency hw h hQ hα hs

end NonparametricBayes.ClusterStudy
end
