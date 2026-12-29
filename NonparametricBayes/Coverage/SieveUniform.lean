/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Coverage.SieveFormulations

/-! # Uniform honesty and size of sieve credible balls in dominated experiments
Rousseau and Szabó, arXiv:1609.05067v4, Theorems 1 and 2 and Corollary 1, PDF pp. 11–14. The densities, the priors, the sieves, the center, the loss, and the hyperprior are fixed across truths at each sample size. So is the empirical search. For the hierarchical posterior the label cutoff can depend on the truth, since it enters only the proof. The posteriors and the maximizers are those of the densities.

These are corrected statements, and they differ from the printed ones as follows. The empirical results require the leakage exponent `D` to exceed `H+c₃+c₄+1` for a search over at most `n^H` labels. At the printed `D = c₂+c₃+c₄+2` this means `H < c₂+1`. The hierarchical results assume a tail bound at exponent `D` beyond the cutoff, in place of the printed cutoff. `Regular` is stronger than A4, as `SieveRow.Near` explains. The labels are the positive integers. The diameter bounds are over `Θ₀` and are uniform in the limit inferior. A center need not be measurable, and then the law of a coverage event is its outer measure. SieveLimit bounds the outer measure of the failure event, which is stronger.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Classical Topology
namespace NonparametricBayes.SieveCoverage

universe u₁ u₂

/-- A dominated experiment with a sieve prior, a center, and a loss. -/
structure Experiment where
  Param : Type u₁
  Data : Type u₂
  [paramSpace : MeasurableSpace Param]
  [dataSpace : MeasurableSpace Data]
  μ : Measure Data
  p : Data → Param → ℝ≥0∞
  density : Measurable (Function.uncurry p)
  mass : ∀ θ, ∫⁻ y, p y θ ∂μ = 1
  ρ : ℕ → Measure Param
  [prior : ∀ i, IsProbabilityMeasure (ρ i)]
  S : ℕ → Set Param
  d : Param → Param → ℝ
  c : Data → Param

attribute [instance] Experiment.paramSpace Experiment.dataSpace Experiment.prior

section Laws
variable (m : Experiment.{u₁,u₂})

/-- The law of the data at a parameter. -/
def Experiment.law (θ : m.Param) : Measure m.Data := m.μ.withDensity fun y => m.p y θ

theorem Experiment.isProbabilityMeasure_law (θ : m.Param) : IsProbabilityMeasure (m.law θ) :=
  ⟨by rw [law,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,m.mass]⟩
attribute [instance] Experiment.isProbabilityMeasure_law

/-- The posterior of a prior on the parameters. The prior is the fallback at null evidence. -/
def Experiment.posterior (π₀ : Measure m.Param) (y : m.Data) := weightedUpdate π₀ (m.p y) π₀

/-- The row of a truth, with its label set, bias bound, and oracle label. -/
def Experiment.row (n : ℕ) (θ : m.Param) (I : Finset ℕ) (b : ℕ → ℝ) (K : ℕ) : SieveRow.{u₁,u₂} where
  Param := m.Param
  Data := m.Data
  P := m.law θ
  ρ := m.ρ
  w := fun _ => truthRatio m.p θ
  S := m.S
  I := I
  b := b
  d := m.d
  x := θ
  c := m.c
  n := n
  e := √(b K+K*(log n/n))
  K := K

/-- The ball of a posterior label contains the truth after inflation by `L√(log n)`. -/
def Experiment.covers (n : ℕ) (L p : ℝ) (π₀ : Measure m.Param) (θ : m.Param) (y : m.Data) :=
  θ ∈ region (m.posterior π₀ y) m.d (m.c y) p (L*√(log n))

/-- The uninflated ball has diameter at most `t`. -/
def Experiment.tight (t p : ℝ) (π₀ : Measure m.Param) (y : m.Data) :=
  ∀ z₁ ∈ region (m.posterior π₀ y) m.d (m.c y) p 1,
    ∀ z₂ ∈ region (m.posterior π₀ y) m.d (m.c y) p 1, m.d z₁ z₂ ≤ t

theorem Experiment.same_posterior (θ : m.Param) :
    ∀ᵐ y ∂m.law θ, (∀ π₀, m.posterior π₀ y = weightedUpdate π₀ (truthRatio m.p θ y) π₀) ∧
      ∀ I k, best m.ρ (fun _ => m.p) I y k ↔ best m.ρ (fun _ => truthRatio m.p θ) I y k := by
  filter_upwards [ratio_posterior m.density (by rw [m.mass];exact ENNReal.one_ne_top) m.ρ] with y hy
  exact ⟨fun π₀ => hy.1 π₀ π₀,hy.2⟩

end Laws

section Uniform
variable {m : ℕ → Experiment.{u₁,u₂}} {Θ₀ : ∀ n, Set (m n).Param}
    {I : ∀ n, (m n).Param → Finset ℕ} {b : ∀ n, (m n).Param → ℕ → ℝ} {K : ∀ n, (m n).Param → ℕ}
    {c c₂ c₃ c₄ c₅ c₆ J₀ J₁ B D H τ : ℝ} {R k₀ J : ℕ}

/-- The rows of a sequence of experiments, indexed by sample sizes and truths. -/
def experimentRows (m : ℕ → Experiment.{u₁,u₂}) (I : ∀ n, (m n).Param → Finset ℕ)
    (b : ∀ n, (m n).Param → ℕ → ℝ) (K : ∀ n, (m n).Param → ℕ) (q : Σ n, (m n).Param) :=
  (m q.1).row q.1 q.2 (I q.1 q.2) (b q.1 q.2) (K q.1 q.2)

theorem ofReal_one_sub_lt_liminf {A : ∀ n, (m n).Param → Set (m n).Data} {ε : ℝ}
    (hε : ε ∈ Ioo (0:ℝ) 1)
    (h : ∀ᶠ q in uniformly Θ₀, (m q.1).law q.2 (A q.1 q.2)ᶜ ≤ ENNReal.ofReal (ε/2)) :
    ENNReal.ofReal (1-ε) < liminf (fun n => ⨅ θ ∈ Θ₀ n, (m n).law θ (A n θ)) atTop := by
  refine lt_of_lt_of_le ?_ (uniform_coverage (P := fun q : Σ n, (m n).Param => (m q.1).law q.2)
    (A := fun q => A q.1 q.2) h)
  rw [← ENNReal.ofReal_one,← ENNReal.ofReal_sub _ (half_pos hε.1).le]
  exact (ENNReal.ofReal_lt_ofReal_iff (by linarith [hε.2,hε.1])).mpr (by linarith [hε.1])

/-- Corrected form of Theorem 2, coverage, for a search `T` fixed across truths: every maximizer has an honest
inflated ball. -/
theorem uniform_empirical_coverage {T : ℕ → Finset ℕ}
    (h : Family (uniformly Θ₀) (experimentRows m (fun n _ => T n) b K) c c₃ c₄ c₅ c₆ J₀ J₁ B D H)
    (h' : Polished (uniformly Θ₀) (experimentRows m (fun n _ => T n) b K) τ R k₀ J)
    (hr : Regular (uniformly Θ₀) (experimentRows m (fun n _ => T n) b K)) (hH : H < D)
    (hD : H+(c₃+c₄+1) < D) {p : ℝ} (hp : p ∈ Ioo (0:ℝ) 1) {ε : ℝ} (hε : ε ∈ Ioo (0:ℝ) 1) :
    ∃ L : ℝ, 0 ≤ L ∧ ENNReal.ofReal (1-ε) < liminf (fun n => ⨅ θ ∈ Θ₀ n, (m n).law θ
      {y | ∀ k, best (m n).ρ (fun _ => (m n).p) (T n) y k → (m n).covers n L p ((m n).ρ k) θ y})
        atTop := by
  obtain ⟨L,hL,hh⟩ := empirical_coverage h h' hr hH hD hp (half_pos hε.1)
  refine ⟨L,hL,ofReal_one_sub_lt_liminf hε (hh.mono fun q hq => le_trans (measure_mono_ae ?_) hq)⟩
  filter_upwards [(m q.1).same_posterior q.2] with y hy hn
  obtain ⟨k,hk,hc⟩ : ∃ k, best (m q.1).ρ (fun _ => (m q.1).p) (T q.1) y k ∧
      ¬(m q.1).covers q.1 L p ((m q.1).ρ k) q.2 y := by
    simpa only [mem_compl_iff,mem_ofPred_eq,not_forall,exists_prop] using hn
  refine ⟨k,(hy.2 _ k).mp hk,fun hx => hc ?_⟩
  unfold Experiment.covers
  rw [hy.1]
  exact hx

/-- Corrected form of Theorem 2, diameter, for a search `T` fixed across truths. -/
theorem exists_uniform_empirical_size {T : ℕ → Finset ℕ}
    (h : Family (uniformly Θ₀) (experimentRows m (fun n _ => T n) b K) c c₃ c₄ c₅ c₆ J₀ J₁ B D H)
    (hH : H < D) (hD : H+(c₃+c₄+1) < D) {p : ℝ} (hp : p ∈ Ioo (0:ℝ) 1) {ε : ℝ}
    (hε : ε ∈ Ioo (0:ℝ) 1) :
    ∃ L : ℝ, 0 ≤ L ∧ ENNReal.ofReal (1-ε) < liminf (fun n => ⨅ θ ∈ Θ₀ n, (m n).law θ
      {y | ∀ k, best (m n).ρ (fun _ => (m n).p) (T n) y k →
        (m n).tight (L*√(b n θ (K n θ)+K n θ*(log n/n))) p ((m n).ρ k) y}) atTop := by
  obtain ⟨L,hL,hh⟩ := exists_empirical_size h hH hD hp (half_pos hε.1)
  refine ⟨L,hL,
      ofReal_one_sub_lt_liminf
        (A := fun n θ => {y | ∀ k, best (m n).ρ (fun _ => (m n).p) (T n) y k →
    (m n).tight (L*√(b n θ (K n θ)+K n θ*(log n/n))) p ((m n).ρ k) y}) hε
      (hh.mono fun q hq => le_trans (measure_mono_ae ?_) hq)⟩
  filter_upwards [(m q.1).same_posterior q.2] with y hy hn
  simp only [Experiment.tight,mem_compl_iff,mem_ofPred_eq,not_forall,exists_prop,not_le,hy.1,hy.2] at hn
  exact hn

/-- Corrected form of Theorem 1, for a hyperprior `ω` fixed across truths and a cutoff with a small tail. -/
theorem uniform_hierarchical_coverage {ω : ℕ → ℕ → ℝ≥0∞} (hω : ∀ n, ∑' k, ω n k = 1)
    (h : Family (uniformly Θ₀) (experimentRows m I b K) c c₃ c₄ c₅ c₆ J₀ J₁ B D H)
    (h' : Polished (uniformly Θ₀) (experimentRows m I b K) τ R k₀ J)
    (hr : Regular (uniformly Θ₀) (experimentRows m I b K)) (hH : H < D)
    (hK : ∀ᶠ q in uniformly Θ₀,
      ENNReal.ofReal (exp (-(c₂*(experimentRows m I b K q).scale))) ≤ ω q.1 (K q.1 q.2))
    (hI : ∀ᶠ q in uniformly Θ₀, (∑' k, if k ∈ I q.1 q.2 then 0 else ω q.1 k) ≤
      ENNReal.ofReal (exp (-(D*(experimentRows m I b K q).scale))))
    (hD : c₂+(c₃+c₄+1) < D) {p : ℝ} (hp : p ∈ Ioo (0:ℝ) 1) {ε : ℝ} (hε : ε ∈ Ioo (0:ℝ) 1) :
    ∃ L : ℝ, 0 ≤ L ∧ ENNReal.ofReal (1-ε) < liminf (fun n => ⨅ θ ∈ Θ₀ n, (m n).law θ
      {y | (m n).covers n L p (mix (ω n) (m n).ρ) θ y}) atTop := by
  let F (q) (_ : (experimentRows m I b K q).Data) : Measure (experimentRows m I b K q).Param :=
    mix (ω q.1) (m q.1).ρ
  have hF (q y) : IsProbabilityMeasure (F q y) :=
      isProbabilityMeasure_mix_weights (Q := (m q.1).ρ) (hω q.1)
  obtain ⟨L,hL,hh⟩ := hierarchical_coverage_limit (r := experimentRows m I b K)
    (f := fun q => truthRatio (m q.1).p q.2) (ω := fun q => ω q.1) h h' hr hH (fun _ _ => rfl)
    (Eventually.of_forall fun q => hω q.1) hK hI
    F hF hD hp (half_pos hε.1)
  refine ⟨L,hL,ofReal_one_sub_lt_liminf hε (hh.mono fun q hq => le_trans (measure_mono_ae ?_) hq)⟩
  filter_upwards [(m q.1).same_posterior q.2] with y hy hn hx
  refine hn ?_
  change (m q.1).covers q.1 L p _ q.2 y
  unfold Experiment.covers
  rw [hy.1]
  exact hx

/-- Corrected form of Corollary 1, for a hyperprior `ω` fixed across truths and a cutoff with a small tail. -/
theorem exists_uniform_hierarchical_size {ω : ℕ → ℕ → ℝ≥0∞} (hω : ∀ n, ∑' k, ω n k = 1)
    (h : Family (uniformly Θ₀) (experimentRows m I b K) c c₃ c₄ c₅ c₆ J₀ J₁ B D H) (hH : H < D)
    (hK : ∀ᶠ q in uniformly Θ₀,
      ENNReal.ofReal (exp (-(c₂*(experimentRows m I b K q).scale))) ≤ ω q.1 (K q.1 q.2))
    (hI : ∀ᶠ q in uniformly Θ₀, (∑' k, if k ∈ I q.1 q.2 then 0 else ω q.1 k) ≤
      ENNReal.ofReal (exp (-(D*(experimentRows m I b K q).scale))))
    (hD : c₂+(c₃+c₄+1) < D) {p : ℝ} (hp : p ∈ Ioo (0:ℝ) 1) {ε : ℝ} (hε : ε ∈ Ioo (0:ℝ) 1) :
    ∃ L : ℝ, 0 ≤ L ∧ ENNReal.ofReal (1-ε) < liminf (fun n => ⨅ θ ∈ Θ₀ n, (m n).law θ
      {y | (m n).tight (L*√(b n θ (K n θ)+K n θ*(log n/n))) p (mix (ω n) (m n).ρ) y}) atTop := by
  let F (q) (_ : (experimentRows m I b K q).Data) : Measure (experimentRows m I b K q).Param :=
    mix (ω q.1) (m q.1).ρ
  have hF (q y) : IsProbabilityMeasure (F q y) :=
      isProbabilityMeasure_mix_weights (Q := (m q.1).ρ) (hω q.1)
  obtain ⟨L,hL,hh⟩ := exists_hierarchical_size (r := experimentRows m I b K)
    (f := fun q => truthRatio (m q.1).p q.2) (ω := fun q => ω q.1) h hH (fun _ _ => rfl)
    (Eventually.of_forall fun q => hω q.1) hK hI
    F hF hD hp (half_pos hε.1)
  refine ⟨L,hL,ofReal_one_sub_lt_liminf (A := fun n θ =>
    {y | (m n).tight (L*√(b n θ (K n θ)+K n θ*(log n/n))) p (mix (ω n) (m n).ρ) y}) hε
      (hh.mono fun q hq => le_trans (measure_mono_ae ?_) hq)⟩
  filter_upwards [(m q.1).same_posterior q.2] with y hy hn
  simp only [Experiment.tight,mem_compl_iff,mem_ofPred_eq,not_forall,exists_prop,not_le,hy.1] at hn
  exact hn

end Uniform

end NonparametricBayes.SieveCoverage
