/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Variational.GridLogScore

/-! # Exact ELBO selection in the missed-cell grid
Nieman and Szabó, arXiv:2504.03321v1, (5)–(7), PDF pp. 4–5.
Fix one Gaussian proposal per label before observing the sample.
All common coordinates have variance 1/(n+1)^2. One label
shrinks its spike as well. Every other label leaves the spike
unchanged. A missed spike then saves a strictly positive KL cost.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory InformationTheory Real Set
open scoped NNReal ENNReal Classical
namespace NonparametricBayes.SpikeSlabGrid

variable {m n : ℕ}

def shrink (n : ℕ) : ℝ≥0 := ⟨((n:ℝ)+1)⁻¹^2,by positivity⟩

theorem shrink_pos (n : ℕ) : 0 < (shrink n:ℝ) := by
  change 0 < ((n:ℝ)+1)⁻¹^2
  positivity

theorem shrink_lt {n : ℕ} (hn : 0 < n) : (shrink n:ℝ) < 1 := by
  change ((n:ℝ)+1)⁻¹^2 < 1
  exact pow_lt_one₀ (by positivity) (inv_lt_one_of_one_lt₀ (by simp [hn])) two_ne_zero

theorem varianceCharge_one : varianceCharge 1 = 0 := by simp [varianceCharge,normalKL]

theorem varianceCharge_eq_neg (n : ℕ) :
    varianceCharge (shrink n) = (-log (shrink n : ℝ)+(shrink n:ℝ)-1)/2 := by
  simp [varianceCharge,normalKL,one_div,log_inv]

theorem shrink_charge_pos (hn : 0 < n) : 0 < varianceCharge (shrink n) := by
  rw [varianceCharge_eq_neg]
  linarith [log_lt_sub_one_of_pos (shrink_pos n) (shrink_lt hn).ne]

def proposalVariance (n : ℕ) (S : Label m) : Axis m → ℝ≥0
  | some _ => shrink n
  | none => if S = special m then shrink n else 1

theorem proposalVariance_ne (n : ℕ) (S : Label m) (i : Axis m) :
    proposalVariance n S i ≠ 0 := by
  have hs : shrink n ≠ 0 := NNReal.coe_ne_zero.mp (shrink_pos n).ne'
  cases i with
  | some j => exact hs
  | none => simp only [proposalVariance]; split <;> simp [hs]

theorem proposalVariance_eq_shrink (n m : ℕ) :
    proposalVariance n (special m) = fun _ => shrink n := by
  funext i
  cases i <;> simp [proposalVariance]

theorem proposal_charge_eq (n : ℕ) (S : Label m) :
    (∑ i, varianceCharge (proposalVariance n S i)) =
      (if S = special m then varianceCharge (shrink n) else 0) +
        m*varianceCharge (shrink n) := by
  rw [Fintype.sum_option]
  simp [proposalVariance,varianceCharge_one,apply_ite]

/-- The variational normal law for the label `S`, as a law on paths. -/
def proposal (n : ℕ) (S : Label m) := pathComponent S (proposalVariance n S)

def score (d : Data n) (S : Label m) := gridValue d S (proposalVariance n S)

theorem score_eq_neg_dataCost (d : Data n) (S : Label m) :
    score d S = (↑(-dataCost d S (proposalVariance n S) -
      ((if S = special m then varianceCharge (shrink n) else 0)
      + m*varianceCharge (shrink n) + log (Fintype.card (Label m)))) : EReal) := by
  rw [score,gridValue_eq d S (proposalVariance_ne n S),proposal_charge_eq]

theorem prediction_missed_le (x : Point) {T : Label m} (h : x ∉ spikeSet T)
    (n : ℕ) (S : Label m) :
    predictionVariance T (proposalVariance n T) x ≤
      predictionVariance S (proposalVariance n S) x := by
  refine Finset.sum_le_sum fun i _ => ?_
  cases i with
  | some i => exact le_rfl
  | none =>
    rw [show site T none = spikeSet T from rfl,indicator_of_notMem h]
    exact indicator_nonneg (fun _ _ => div_nonneg (NNReal.coe_nonneg _) (weight_pos _).le) _

theorem missed_maximizes_le (d : Data n) (hn : 0 < n) {T : Label m}
    (ht : T ≠ special m) (hm : ∀ i, d.1 i ∉ spikeSet T) :
    (∀ S : Label m, score d S ≤ score d T) ∧ score d (special m) < score d T := by
  have hd (S : Label m) :
      dataCost d T (proposalVariance n T) ≤ dataCost d S (proposalVariance n S) :=
    Finset.sum_le_sum fun i _ => div_le_div_of_nonneg_right
      (prediction_missed_le _ (hm i) _ S) zero_le_two
  have hp := shrink_charge_pos hn
  constructor
  · intro S
    rw [score_eq_neg_dataCost,score_eq_neg_dataCost,ite_eq_right ht,EReal.coe_le_coe_iff]
    split <;> linarith [hd S]
  rw [score_eq_neg_dataCost,score_eq_neg_dataCost,ite_eq_left rfl,ite_eq_right ht,
      EReal.coe_lt_coe_iff]
  linarith [hd (special m)]

theorem proposalVariance_eq_one (d : Data n) (hn : 0 < n) (hm : 1 ≤ m)
    (hle : n ≤ (m+1)^10) (S : Label m) (h : ∀ T : Label m, score d T ≤ score d S) :
    proposalVariance n S none = 1 := by
  obtain ⟨T,ht,hu⟩ := exists_forall_notMem_spikeSet hle hm d.1 (special m)
  have hs : S ≠ special m := by
    intro he
    exact (missed_maximizes_le d hn ht hu).2.not_ge ((h T).trans_eq (congrArg (score d) he))
  exact ite_eq_right hs

/-- A measurable maximizer chosen from the design alone. -/
theorem measurable_maximizer (hn : 0 < n) (hm : 1 ≤ m) (hle : n ≤ (m+1)^10) :
    ∃ L : Data n → Label m, Measurable L ∧ ∀ d, ∀ S : Label m, score d S ≤ score d (L d) := by
  choose f hf hu using fun x : Fin n → Point => exists_forall_notMem_spikeSet hle hm x (special m)
  exact ⟨fun d => f d.1,(measurable_of_countable f).comp measurable_fst,
    fun d => (missed_maximizes_le d hn (hf d.1) (hu d.1)).1⟩

end NonparametricBayes.SpikeSlabGrid
