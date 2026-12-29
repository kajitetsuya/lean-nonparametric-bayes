/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Mixture.OccupiedClusters
public import NonparametricBayes.Mixture.LogSmoothKernel
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-! # The conditions of the paper
Used for Ascolani (2026), arXiv:2606.29109v1, Conditions (A1), (A2), (A3), (B1), and (B2), PDF p. 5. The center of the Dirichlet process has a bounded density on a compact set, and the density is continuous and positive at the true atoms, which lie in the interior. The kernel has a log density of polynomial growth. These conditions give the general setting for the posterior results.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Module
open scoped ENNReal NNReal Topology
namespace NonparametricBayes.DensityCenter
open StickMixture ProcessEvidence PosteriorWeight LogSmoothKernel

universe v
variable {E : Type v} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {ρ : Measure E} [ρ.IsAddHaarMeasure]

/-- The distribution on `Θ` with the density `p`. -/
def center (ρ : Measure E) (Θ : Set E) (p : E → ℝ) : Measure E := (ρ.restrict Θ).withDensity fun x => ENNReal.ofReal (p x)

theorem ball_mass_eq (u : E) {r : ℝ} (hr : 0 < r) : ρ (Metric.closedBall u r) =
    ENNReal.ofReal (r^finrank ℝ E*ρ.real (Metric.ball 0 1)) := by
  rw [Measure.addHaar_closedBall _ _ hr.le,ENNReal.ofReal_mul (by positivity),measureReal_def,ENNReal.ofReal_toReal measure_ball_lt_top.ne]

omit [BorelSpace E] in
theorem unit_pos : 0 < ρ.real (Metric.ball (0 : E) 1) := ENNReal.toReal_pos (Metric.measure_ball_pos _ _ one_pos).ne' measure_ball_lt_top.ne

/-- A bounded density gives small probabilities of small balls. -/
theorem measure_center_closedBall_le {Θ : Set E} (hΘ : MeasurableSet Θ) {p : E → ℝ} {M : ℝ}
    (hM : 0 < M) (hp : ∀ x ∈ Θ, p x ≤ M) (u : E) {r : ℝ} (hr : 0 < r) :
    center ρ Θ p (Metric.closedBall u r) ≤ ENNReal.ofReal (M*ρ.real (Metric.ball 0 1)*r^finrank ℝ E) := by
  rw [center,withDensity_apply _ Metric.isClosed_closedBall.measurableSet]
  have h₁ : ∫⁻ x in Metric.closedBall u r, ENNReal.ofReal (p x) ∂ρ.restrict Θ ≤ ∫⁻ _ in Metric.closedBall u r, ENNReal.ofReal M ∂ρ.restrict Θ := by
    refine lintegral_mono_ae (ae_restrict_of_ae ?_)
    filter_upwards [ae_restrict_mem hΘ] with x hx
    exact ENNReal.ofReal_le_ofReal (hp x hx)
  refine h₁.trans ?_
  rw [setLIntegral_const]
  refine (mul_le_mul_right (Measure.restrict_apply_le _ _) _).trans (le_of_eq ?_)
  rw [ball_mass_eq u hr,← ENNReal.ofReal_mul hM.le]
  congr 1
  ring

/-- A density that is continuous and positive at an interior point gives a lower bound for small balls. -/
theorem exists_center {Θ : Set E} {p : E → ℝ} {u : E} (hu : u ∈ interior Θ) (hc : ContinuousAt p u)
    (hp : 0 < p u) :
    ∃ c > 0, ∃ s₀ > 0, ∀ s ∈ Ioc 0 s₀, ENNReal.ofReal (c*s^finrank ℝ E) ≤ center ρ Θ p (Metric.closedBall u s) := by
  have h₁ : ∀ᶠ x in 𝓝 u, p u/2 < p x ∧ x ∈ Θ := (hc.eventually_const_lt (by linarith)).and (mem_interior_iff_mem_nhds.mp hu)
  obtain ⟨s₀,hs₀,h₂⟩ := Metric.nhds_basis_closedBall.eventually_iff.mp h₁
  have hV := unit_pos (ρ := ρ)
  refine ⟨p u/2*ρ.real (Metric.ball 0 1),by positivity,s₀,hs₀,fun s hs => ?_⟩
  have h₃ : Metric.closedBall u s ⊆ Metric.closedBall u s₀ := Metric.closedBall_subset_closedBall hs.2
  have mB : MeasurableSet (Metric.closedBall u s) := Metric.isClosed_closedBall.measurableSet
  rw [center,withDensity_apply _ mB,Measure.restrict_restrict mB,inter_eq_left.mpr fun x hx => (h₂ (h₃ hx)).2]
  have h₄ : ∫⁻ _ in Metric.closedBall u s, ENNReal.ofReal (p u/2) ∂ρ ≤ ∫⁻ x in Metric.closedBall u s, ENNReal.ofReal (p x) ∂ρ :=
    setLIntegral_mono_ae' mB (ae_of_all _ fun x hx => ENNReal.ofReal_le_ofReal (h₂ (h₃ hx)).1.le)
  refine le_trans (le_of_eq ?_) h₄
  rw [setLIntegral_const,ball_mass_eq u hs.1,← ENNReal.ofReal_mul (by positivity)]
  congr 1
  ring

/-- **The conditions of the paper give the general setting,** if the true atoms are distinct interior points of `Θ` with positive weights. Some condition of this kind is needed: if an atom is an isolated point of `Θ`, then the prior has no mass near it. -/
theorem setting [Nontrivial E] {f : E → ℝ} {R β : ℝ} (hf : LogSmooth ρ f R β) (hR : 0 ≤ R) (hβ : 0 ≤ β) {Θ : Set E} (hΘ : IsCompact Θ) {Q : Measure E} {K : ℕ} {w : ℕ → ℝ} {a : ℕ → E} (hQ : Truth Q K w a)
    (ha : ∀ k ≤ K, a k ∈ interior Θ) (hd : ∀ j ≤ K, ∀ k ≤ K, j ≠ k → a j ≠ a k) {m : ℝ≥0} (hm : 0 < m) {p : E → ℝ} (hc : ContinuousOn p Θ) (hp : ∀ k ≤ K, 0 < p (a k)) :
    Setting ρ f (DensityRatio.law ρ f) Θ Q K w a m (center ρ Θ p) (finrank ℝ E) := by
  obtain ⟨b,hb⟩ := hΘ.isBounded.exists_norm_le
  obtain ⟨M,hM⟩ := hΘ.exists_bound_of_continuousOn hc
  have hV := unit_pos (ρ := ρ)
  refine ⟨⟨_,_,_,envelope hf hR hβ (le_max_right b 0) fun θ hθ => (hb θ hθ).trans (le_max_left _ _)⟩,rfl,hΘ,hQ,fun k hk => interior_subset (ha k hk),hd,hm,?_,?_,?_,Module.finrank_pos⟩
  · exact (withDensity_absolutelyContinuous _ _).ae_le (ae_restrict_mem hΘ.measurableSet)
  · exact fun k hk => exists_center (ha k hk)
      (hc.continuousAt (mem_interior_iff_mem_nhds.mp (ha k hk))) (hp k hk)
  · exact ⟨max M 1*ρ.real (Metric.ball 0 1),by positivity,
                                                 fun u r hr => measure_center_closedBall_le
                                                   hΘ.measurableSet (by positivity)
                                                     (fun x hx =>
                                                       ((le_abs_self _).trans (hM x hx)).trans
                                                         (le_max_left _ _)) u hr⟩

/-- A posterior kernel exists for every sample size. -/
theorem exists_posterior {μ : Measure E} [IsProbabilityMeasure μ] {m : ℝ≥0} {G : Measure E} [IsProbabilityMeasure G] (hs : IsProbabilityMeasure (sticks m G)) (n : ℕ) :
    ∃ (R : Kernel (Fin n → E) (ℕ → ℝ × E)) (_ : IsMarkovKernel R), IsPosterior (sticks m G) (model μ n) R :=
  ⟨posterior (model μ n) (sticks m G),inferInstance,isPosterior_canonical⟩

/-- **Contraction under the conditions of the paper,** if the true atoms are distinct interior
points of `Θ` with positive weights. The hypotheses that the kernel, the center, and the prior are
probability measures follow from `noise_probability`, from the normalization of `p`, and from
`isProbabilityMeasure_sticks`. -/
theorem mixingMeasure_contraction [Nontrivial E] {f : E → ℝ} {R₀ β : ℝ} (hf : LogSmooth ρ f R₀ β) (hR₀ : 0 ≤ R₀) (hβ : 0 ≤ β) [IsProbabilityMeasure (DensityRatio.law ρ f)] {Θ : Set E} (hΘ : IsCompact Θ) {Q : Measure E} [IsProbabilityMeasure Q] {K : ℕ} {w : ℕ → ℝ} {a : ℕ → E} (hQ : Truth Q K w a)
    (ha : ∀ k ≤ K, a k ∈ interior Θ) (hd : ∀ j ≤ K, ∀ k ≤ K, j ≠ k → a j ≠ a k) {m : ℝ≥0} (hm : 0 < m) {p : E → ℝ} (hc : ContinuousOn p Θ) (hp : ∀ k ≤ K, 0 < p (a k)) [IsProbabilityMeasure (center ρ Θ p)]
    (hs : IsProbabilityMeasure (sticks m (center ρ Θ p))) {R : ∀ n, Kernel (Fin n → E) (ℕ → ℝ × E)} [∀ n, IsMarkovKernel (R n)] (hR : ∀ n, IsPosterior (sticks m (center ρ Θ p)) (model (DensityRatio.law ρ f) n) (R n)) {γ : ℝ} (hγ : 0 < γ) :
    Tendsto (fun n => ∫⁻ x, R n x {z | (n : ℝ)^(-(1/2-γ)) < remainder z (K+1)} ∂data Q (DensityRatio.law ρ f) n) atTop (𝓝 0) ∧
      Tendsto (fun n => ∫⁻ x, R n x {z | (∃ σ : Equiv.Perm (Fin (K+1)), ∀ k : Fin (K+1), ‖(z (σ k)).2-a k‖ ≤ (n : ℝ)^(-(1/2-γ)) ∧ abs (weight z (σ k)-w k) ≤ (n : ℝ)^(-(1/2-γ))) ∧
        TransportDistance.wasserstein 1 (mixing z : Measure E) Q ≤ ENNReal.ofReal ((n : ℝ)^(-(1/2-γ)))}ᶜ ∂data Q (DensityRatio.law ρ f) n) atTop (𝓝 0) :=
  have h := setting hf hR₀ hβ hΘ hQ ha hd hm hc hp
  ⟨tendsto_posterior_extraWeight h hs hR hγ,AtomMatching.exists_perm_atoms_close h hs hR hγ⟩

end NonparametricBayes.DensityCenter
end
