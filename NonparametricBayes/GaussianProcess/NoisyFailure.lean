/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.GaussianProcess.NoisyBinary
public import NonparametricBayes.GaussianProcess.DesignDistance
public import NonparametricBayes.Contraction.LocalBands

/-! # The unscaled fixed-design regression theorem fails
GV (2017), Theorem 8.26, p. 212. The rate tends to zero and the
sieve is the entire model. The residual is empty. Every posterior
version becomes inconsistent under a fixed noise variance of 256.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology
namespace NonparametricBayes.LargeNoiseCounterexample

/-- The empirical distance between the two regression functions at sample size `n`. -/
def distAt (n : ℕ) (a b : Bool) := designDistance (mean n a) (mean n b) 1

theorem distAt_eq {n : ℕ} (hn : 0 < n) (a b : Bool) :
    distAt n a b = if a = b then 0 else 1 := by
  have hn' : (n:ℝ) ≠ 0 := by positivity
  cases a <;> cases b <;> simp [distAt,designDistance,designSum,mean,div_self hn']

/-- The radius `1 / √n`. -/
def radius (n : ℕ) := (Real.sqrt n)⁻¹

theorem sq_radius_eq_one {n : ℕ} (hn : 0 < n) : (n:ℝ)*(radius n)^2 = 1 := by
  rw [radius,inv_pow, Real.sq_sqrt (Nat.cast_nonneg _),mul_inv_cancel₀ (by positivity)]

theorem measure_prior_band_le {n : ℕ} (hn : 0 < n) (j : ℕ) :
    prior n (band univ (distAt n false) (j*radius n)) ≤
      prior n {b | distAt n false b < radius n} *
        ENNReal.ofReal (Real.exp (n*(radius n)^2*j^2/16)) := by
  have hr : 0 < radius n := by unfold radius; positivity
  have hi := sq_radius_eq_one hn
  rw [hi,one_mul]
  have hm : ENNReal.ofReal (share n) ≤ prior n {b | distAt n false b < radius n} := by
    rw [← measure_prior_singleton_eq_ofReal_share]
    exact measure_mono (singleton_subset_iff.mpr (by simp [distAt_eq hn,hr]))
  rcases (band univ (distAt n false) (j*radius n)).eq_empty_or_nonempty with he|⟨θ,hθ⟩
  · rw [he,measure_empty]; exact zero_le
  have hh : 1 ≤ 2*((j:ℝ)*radius n) := by
    cases θ
    · have h := hθ.2.1
      simp [distAt_eq hn] at h
      exact (not_lt_of_ge (by positivity : 0 ≤ (j:ℝ)*radius n) h).elim
    simpa [distAt_eq hn] using hθ.2.2
  have hu := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ zero_le_one hh 2)
    (Nat.cast_nonneg (α := ℝ) n)
  have hl : (n:ℝ)/64 ≤ (j:ℝ)^2/16 := by
    linarith [congrArg (fun z => z*(j:ℝ)^2) hi]
  refine prob_le_one.trans (le_trans ?_ (mul_le_mul' hm le_rfl))
  rw [share,← ENNReal.ofReal_mul (Real.exp_pos _).le,← Real.exp_add,← ENNReal.ofReal_one]
  exact ENNReal.ofReal_le_ofReal (Real.one_le_exp_iff.mpr (by linarith))

theorem exists_local_entropy {n : ℕ} (hn : 0 < n) (s : ℝ) (hs : radius n < s) :
    ∃ F : Finset Bool, (F.card:ℝ) ≤ Real.exp (n*(radius n)^2) ∧
      (∀ θ ∈ F, distAt n false θ < 2*s) ∧
      StrictNet {θ | distAt n false θ < 2*s} (distAt n) (s/2) F := by
  classical
  let F := Finset.univ.filter (fun θ => distAt n false θ < 2*s)
  have hp : 0 < s := lt_trans (by unfold radius; positivity) hs
  refine ⟨F,?_,fun _ h => (Finset.mem_filter.mp h).2,?_⟩
  · have he : F.card ≤ 2 := (Finset.card_filter_le _ _).trans (by simp)
    rw [sq_radius_eq_one hn]
    exact (show (F.card:ℝ) ≤ 2 by exact_mod_cast he).trans (by linarith [Real.add_one_le_exp 1])
  intro θ hθ
  exact ⟨θ,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hθ⟩,by simp [distAt_eq hn,half_pos hp]⟩

theorem fixedDesign_contraction_counterexample {R : ∀ n : ℕ, Kernel (Fin n → ℝ) Bool}
    [∀ n, IsMarkovKernel (R n)] (hr : ∀ n, IsPosterior (prior n) (model n) (R n)) :
    Tendsto radius atTop (𝓝 0) ∧
    ¬ Contracts atTop (fun n => data n false) R
      (fun n θ => ENNReal.ofReal (distAt n false θ)) (fun n => ENNReal.ofReal (radius n)) := by
  have ht : Tendsto (fun n : ℕ => Real.sqrt n) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  refine ⟨tendsto_inv_atTop_zero.comp ht,?_⟩
  intro h
  have ha := h _ ht
  have hb := (rejects_truth hr).union ha
  have hu : Rejects atTop (fun n => data n false) R (fun _ => univ) := by
    apply hb.mono
    filter_upwards [eventually_gt_atTop 0] with n hn
    intro θ _
    cases θ
    · exact Or.inl rfl
    right
    have hp := Real.sqrt_pos.mpr (show 0 < (n:ℝ) by positivity)
    simp only [mem_ofPred_eq,distAt_eq hn,Bool.false_eq_true,ite_false,radius,
      ← ENNReal.ofReal_mul hp.le,mul_inv_cancel₀ hp.ne',le_refl]
  have hz := hu 1 zero_lt_one ENNReal.one_lt_top
  simp only [measure_univ,le_refl,ofPred_true] at hz
  exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds hz)

end NonparametricBayes.LargeNoiseCounterexample
