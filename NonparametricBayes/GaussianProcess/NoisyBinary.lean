/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.GaussianProcess.NormalProduct
public import NonparametricBayes.Contraction.RemainingMass
public import NonparametricBayes.Contraction.LayerContraction

/-! # A two-function prior under large known noise
GV (2017), Theorem 8.26, p. 212. The true function is constantly
zero and the other function is constantly one. The truth loses prior
mass faster than the experiment supplies information for distinguishing
the two laws.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology
namespace NonparametricBayes.LargeNoiseCounterexample
open NonparametricBayes.Hellinger

def share (n : ℕ) : ℝ := Real.exp (-((n:ℝ)/64))

/-- The prior that gives the zero function mass `share n` and the unit function the remaining
mass. -/
def prior (n : ℕ) : Measure Bool :=
  ENNReal.ofReal (share n) • Measure.dirac false +
    ENNReal.ofReal (1-share n) • Measure.dirac true

theorem share_pos (n : ℕ) : 0 < share n := Real.exp_pos _
theorem share_le (n : ℕ) : share n ≤ 1 :=
  Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))

instance isProbabilityMeasure_prior (n : ℕ) : IsProbabilityMeasure (prior n) := by
  constructor
  simp only [prior,add_apply,smul_apply,smul_eq_mul,measure_univ,mul_one]
  rw [← ENNReal.ofReal_add (share_pos n).le (sub_nonneg.mpr (share_le n)),
    add_sub_cancel,ENNReal.ofReal_one]

theorem measure_prior_singleton_eq_ofReal_share (n : ℕ) : prior n {false} =
    ENNReal.ofReal (share n) := by
  simp [prior]

theorem measure_prior_singleton_eq (n : ℕ) : prior n {true} = ENNReal.ofReal (1-share n) := by
  simp [prior]

def mean (n : ℕ) (b : Bool) : Fin n → ℝ := fun _ => if b then 1 else 0

/-- The law of `n` independent normal observations with variance `256` and mean function `b`. -/
def data (n : ℕ) (b : Bool) := normalProduct (mean n b) (fun _ => 256)

instance isProbabilityMeasure_data (n : ℕ) (b : Bool) : IsProbabilityMeasure (data n b) := by
  unfold data
  infer_instance

/-- The sampling kernel over the two regression functions. -/
def model (n : ℕ) : Kernel Bool (Fin n → ℝ) where
  toFun := data n
  measurable' := measurable_of_countable _

instance isMarkovKernel_model (n : ℕ) : IsMarkovKernel (model n) := ⟨isProbabilityMeasure_data n⟩

theorem exists_toReal_kl_eq_and_centeredLogMoment_eq (n : ℕ) :
    ∃ h : FiniteKL (data n false) (model n true),
      (kl (data n false) (model n true)).toReal = n/512 ∧
      centeredLogMoment (data n false) (model n true) 2 h = ENNReal.ofReal (n/256) := by
  obtain ⟨h,hk,hv⟩ :=
      NonparametricBayes.exists_toReal_kl_eq_and_centeredLogMoment_eq (mean n false) (mean n true)
    (by norm_num : (256 : ℝ≥0) ≠ 0)
  have he : ∑ i, (mean n false i - mean n true i)^2 = (n:ℝ) := by simp [mean]
  rw [he] at hk hv
  norm_num at hk hv
  exact ⟨h,hk,hv⟩

theorem share_tendsto : Tendsto share atTop (𝓝 0) :=
  Real.tendsto_exp_neg_atTop_nhds_zero.comp
    (tendsto_natCast_atTop_atTop.atTop_div_const (by norm_num : (0:ℝ)<64))

theorem rejects_truth {R : ∀ n : ℕ, Kernel (Fin n → ℝ) Bool} [∀ n, IsMarkovKernel (R n)]
    (hr : ∀ n, IsPosterior (prior n) (model n) (R n)) :
    Rejects atTop (fun n => data n false) R (fun _ => {false}) := by
  let δ := fun n : ℕ => ENNReal.ofReal (2 * Real.exp (-((n:ℝ)/128)))
  have hδ : Tendsto δ atTop (𝓝 0) := by
    have hh := Real.tendsto_exp_neg_atTop_nhds_zero.comp
      (tendsto_natCast_atTop_atTop.atTop_div_const (by norm_num : (0:ℝ)<128))
    simpa [δ,Function.comp_def] using ENNReal.tendsto_ofReal (hh.const_mul 2)
  refine rejects_of_moment_ratio hr hδ (k := fun _ => 2)
    (t := fun n => (n:ℝ)/256) (W := fun _ => {true}) ?_
  filter_upwards [share_tendsto.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1/2))] with n hn
  have hp : 0 < 1-share n := by linarith
  rw [measure_prior_singleton_eq,measure_prior_singleton_eq_ofReal_share]
  refine ⟨by positivity,by norm_num,measurableSet_singleton _,ENNReal.ofReal_pos.mpr hp,?_,?_⟩
  · intro θ hθ
    rw [mem_singleton_iff.mp hθ]
    obtain ⟨hf,hk,hv⟩ := exists_toReal_kl_eq_and_centeredLogMoment_eq n
    rw [Real.rpow_two,Real.sq_sqrt (by positivity)]
    exact ⟨hf,by linarith [Nat.cast_nonneg (α := ℝ) n],hv.le⟩
  unfold δ
  rw [← ENNReal.ofReal_mul (Real.exp_pos _).le,← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  have he : share n = Real.exp (-(2*(n/256))) * Real.exp (-((n:ℝ)/128)) := by
    rw [← Real.exp_add,share]
    congr 1
    ring
  linarith [mul_le_mul_of_nonneg_left (show 1/2 ≤ 1-share n by linarith)
    (show 0 ≤ Real.exp (-(2*(n/256))) * Real.exp (-((n:ℝ)/128)) by positivity)]

end NonparametricBayes.LargeNoiseCounterexample
