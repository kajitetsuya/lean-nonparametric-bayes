/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import NonparametricBayes.Survival.HazardDonsker

/-! # From limits for data sequences to limits in probability
A general form of the last step in the proofs of Bernstein–von Mises theorems. If the random laws converge weakly to a Gaussian law for every data sequence with countably many typical properties, and these properties hold in probability, then the bounded-Lipschitz distance to the Gaussian law tends to zero in probability.
-/
open MeasureTheory ProbabilityTheory EmpiricalProcess Set Filter
open scoped ENNReal Topology
noncomputable section
namespace NonparametricBayes.LimitTransfer
open HazardDonsker

/-- A tight centered Gaussian law on the bounded functions with the covariance V. -/
structure GaussianLimit {T : Type*} (V : T → T → ℝ) (L : Measure (LInf T)) : Prop where
  probability : IsProbabilityMeasure L
  tight : ∀ ε : ℝ, 0 < ε → ∃ K : Set (LInf T), IsCompact K ∧ ENNReal.ofReal (1-ε) ≤ L K
  marginals : ∀ k (s : Fin k → T), L.map (coordVec s) = multivariateGaussian 0 (Matrix.of fun i j => V (s i) (s j))

theorem GaussianLimit.unique {T : Type*} {V : T → T → ℝ} {L L' : Measure (LInf T)} (h : GaussianLimit V L) (h' : GaussianLimit V L') : L = L' := by
  have := h.probability
  have := h'.probability
  exact measure_eq_of_map_coordVec_eq_of_isTight h.tight h'.tight fun k s => (h.marginals k s).trans (h'.marginals k s).symm

variable {S : Type*} [MeasurableSpace S] {P : Measure S} [IsProbabilityMeasure P] {κ : Type*} [Countable κ] [Nonempty κ] {C : κ → ∀ n, Set (Fin n → S)} {U : ℕ → ∀ n, Set (Fin n → S)}

omit [IsProbabilityMeasure P] in
/-- Bad sets have probabilities that tend to zero if no typical sequence stays in them. The sets U have a tolerance that does not depend on n. -/
theorem tendsto_transfer
    (hC : ∀ k, Tendsto (fun n => (Measure.pi fun _ : Fin n => P) (C k n)ᶜ) atTop (𝓝 0)) (hU : ∀ ρ : ℝ≥0∞, 0 < ρ → ∃ r : ℕ, ∀ᶠ n in atTop, (Measure.pi fun _ : Fin n => P) (U r n)ᶜ ≤ ρ)
    {B : ∀ n, Set (Fin n → S)} (hB : ∀ (r : ℕ) (N : ℕ → ℕ), StrictMono N → ∀ d : ∀ j, Fin (N j) → S, (∀ k, ∀ᶠ j in atTop, d j ∈ C k (N j)) → (∀ j, d j ∈ U r (N j)) → ∃ j, d j ∉ B (N j)) :
    Tendsto (fun n => (Measure.pi fun _ : Fin n => P) (B n)) atTop (𝓝 0) := by
  obtain ⟨f,hf⟩ := exists_surjective_nat κ
  have key (r : ℕ) : Tendsto (fun n => (Measure.pi fun _ : Fin n => P) (B n ∩ U r n)) atTop (𝓝 0) := by
    refine ProbabilityTransfer.tendsto_zero (C := fun n k => C (f k) n) (fun k => hC (f k)) fun N hN d hd => ?_
    by_contra hn
    push Not at hn
    obtain ⟨j,hj⟩ := hB r N hN d (fun k => by
      obtain ⟨i,rfl⟩ := hf k
      exact hd i) fun j => (hn j).2
    exact hj (hn j).1
  refine ENNReal.tendsto_nhds_zero.mpr fun ρ hρ => ?_
  obtain ⟨r,hr⟩ := hU (ρ/2) (ENNReal.half_pos hρ.ne')
  filter_upwards [(key r).eventually (ge_mem_nhds (ENNReal.half_pos hρ.ne')),hr] with n h₁ h₂
  have h₃ : B n ⊆ (B n ∩ U r n) ∪ (U r n)ᶜ := fun d hd => by
    by_cases hu : d ∈ U r n
    · exact Or.inl ⟨hd,hu⟩
    · exact Or.inr hu
  exact (measure_mono h₃).trans ((measure_union_le _ _).trans ((add_le_add h₁ h₂).trans_eq (ENNReal.add_halves ρ)))

/-- A typical sequence exists. -/
theorem exists_typical (hC : ∀ k, Tendsto (fun n => (Measure.pi fun _ : Fin n => P) (C k n)ᶜ) atTop (𝓝 0)) (hU : ∀ ρ : ℝ≥0∞, 0 < ρ → ∃ r : ℕ, ∀ᶠ n in atTop, (Measure.pi fun _ : Fin n => P) (U r n)ᶜ ≤ ρ) :
    ∃ (r : ℕ) (N : ℕ → ℕ) (d : ∀ j, Fin (N j) → S), StrictMono N ∧ (∀ k, ∀ᶠ j in atTop, d j ∈ C k (N j)) ∧ ∀ j, d j ∈ U r (N j) := by
  by_contra hn
  push Not at hn
  have h₁ := tendsto_transfer (B := fun _ => univ) hC hU fun r N hN d hd hu => by
    obtain ⟨j,hj⟩ := hn r N d hN hd
    exact absurd (hu j) hj
  simp only [measure_univ] at h₁
  exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds h₁)

/-- Weak limits for typical data sequences give convergence in probability of the bounded-Lipschitz distance. -/
theorem exists_in {T : Type*} {Θ : ℕ → Type*} [∀ n, MeasurableSpace (Θ n)]
    {μ : ∀ n, (Fin n → S) → Measure (Θ n)} {X : ∀ n, (Fin n → S) → Θ n → LInf T} {V : T → T → ℝ}
    (hC : ∀ k, Tendsto (fun n => (Measure.pi fun _ : Fin n => P) (C k n)ᶜ) atTop (𝓝 0)) (hU : ∀ ρ : ℝ≥0∞, 0 < ρ → ∃ r : ℕ, ∀ᶠ n in atTop, (Measure.pi fun _ : Fin n => P) (U r n)ᶜ ≤ ρ)
    (h : ∀ (r : ℕ) (N : ℕ → ℕ), StrictMono N → ∀ d : ∀ j, Fin (N j) → S, (∀ k, ∀ᶠ j in atTop, d j ∈ C k (N j)) → (∀ j, d j ∈ U r (N j)) →
      ∃ (a : ℕ) (L : Measure (LInf T)), GaussianLimit V L ∧ (∀ j, IsProbabilityMeasure (μ (N (j+a)) (d (j+a)))) ∧ WeakConv (fun j => μ (N (j+a)) (d (j+a))) (fun j => X (N (j+a)) (d (j+a))) atTop L) :
    ∃ L : Measure (LInf T), GaussianLimit V L ∧ ∀ η : ℝ, 0 < η → Tendsto (fun n => (Measure.pi fun _ : Fin n => P) {d | η < distance (μ n d) (X n d) L}) atTop (𝓝 0) := by
  obtain ⟨r,N,d,hN,hd,hu⟩ := exists_typical hC hU
  obtain ⟨-,L,hL,-,-⟩ := h r N hN d hd hu
  refine ⟨L,hL,fun η hη => tendsto_transfer hC hU fun r N hN d hd hu => ?_⟩
  obtain ⟨a,L',hL',hp,hw⟩ := h r N hN d hd hu
  rw [hL'.unique hL] at hw
  have := hL.probability
  obtain ⟨j,hj⟩ := ((distance_tendsto hw hL.tight).eventually (gt_mem_nhds hη)).exists
  exact ⟨j+a,not_lt.mpr hj.le⟩

end NonparametricBayes.LimitTransfer
