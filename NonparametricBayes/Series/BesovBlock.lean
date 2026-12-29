/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import Mathlib.Analysis.MeanInequalities
public import NonparametricBayes.Mixture.PowerLogRate

/-! # Finite coefficient inequalities for arbitrary real losses
Agapiou, Castillo, and Egels, arXiv:2505.15543v2, Equations (12)–(14), PDF p. 9, Theorem 3, p. 11.
Use powered sums so the finite exponent can vary independently
of the ambient loss space.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Classical
namespace NonparametricBayes.BesovSeries

variable {I : Type*} [Fintype I] {p P M U K w : ℝ} {f g : I → ℝ}

def BlockBound (p : ℝ) (f : I → ℝ) (M : ℝ) := (∑ i, |f i|^p) ≤ M^p

theorem BlockBound.point_le (h : BlockBound p f M) (hm : 0 ≤ M) (hp : 0 < p) (i) :
    |f i| ≤ M :=
  (rpow_le_rpow_iff (abs_nonneg _) hm hp).mp
    ((Finset.single_le_sum (f := fun j => |f j|^p) (fun _ _ => by positivity)
      (Finset.mem_univ i)).trans h)

theorem blockBound_card_rpow_mul (hp : 0 < p) (hm : 0 ≤ M) (h : ∀ i, |f i| ≤ M) :
    BlockBound p f ((Fintype.card I:ℝ)^(1/p)*M) := by
  unfold BlockBound
  rw [mul_rpow (by positivity) hm]
  have he : ((Fintype.card I:ℝ)^(1/p))^p = Fintype.card I := by
    rw [← rpow_mul (by positivity),one_div_mul_cancel hp.ne',rpow_one]
  rw [he]
  simpa [nsmul_eq_mul] using (Finset.sum_le_sum (s := Finset.univ) (fun i _ =>
    rpow_le_rpow (abs_nonneg _) (h i) hp.le))

theorem BlockBound.interpolate (h : BlockBound p f M) (hm : 0 ≤ M)
    (hp : 0 < p) (hh : p ≤ P) (hu : 0 ≤ U) (hf : ∀ i, |f i| ≤ U) :
    BlockBound P f (U^(1-p/P)*M^(p/P)) := by
  have hP := hp.trans_le hh
  unfold BlockBound
  rw [mul_rpow (by positivity) (by positivity),← rpow_mul hu,← rpow_mul hm,
    div_mul_cancel₀ _ hP.ne',sub_mul,one_mul,div_mul_cancel₀ _ hP.ne']
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ U^(P-p)))
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_right
    (rpow_le_rpow (abs_nonneg _) (hf i) (sub_nonneg.mpr hh)) (by positivity))
  rw [← rpow_add' (abs_nonneg _) (by linarith : P-p+p ≠ 0),sub_add_cancel]

theorem BlockBound.stronger (h : BlockBound p f M) (hm : 0 ≤ M)
    (hp : 0 < p) (hh : p ≤ P) : BlockBound P f M := by
  have he := h.interpolate hm hp hh hm (h.point_le hm hp)
  rwa [← rpow_add' hm (by rw [sub_add_cancel];norm_num : 1-p/P+p/P ≠ 0),sub_add_cancel,rpow_one] at he

theorem BlockBound.weaker (h : BlockBound p f M) (hm : 0 ≤ M)
    (hp : 0 < P) (hh : P ≤ p) (hk : 0 < (Fintype.card I:ℝ)) :
    BlockBound P f ((Fintype.card I:ℝ)^(1/P-1/p)*M) := by
  have hq := hp.trans_le hh
  have he := Real.rpow_sum_le_const_mul_sum_rpow Finset.univ (fun i => |f i|^P)
    ((one_le_div hp).mpr hh)
  have ha (i) : abs (|f i|^P) = |f i|^P := abs_of_nonneg (by positivity)
  have hb (i) : (|f i|^P)^(p/P) = |f i|^p := by
    rw [← rpow_mul (abs_nonneg _),mul_div_cancel₀ _ hp.ne']
  simp only [ha,hb,Finset.card_univ] at he
  unfold BlockBound
  apply (rpow_le_rpow_iff (by positivity) (by positivity) (by positivity : 0 < p/P)).mp
  refine he.trans ((mul_le_mul_of_nonneg_left h (by positivity)).trans_eq ?_)
  rw [← rpow_mul (by positivity),mul_div_cancel₀ _ hp.ne',mul_rpow (by positivity) hm,
    ← rpow_mul hk.le]
  congr 2
  field_simp

theorem BlockBound.perturb (h : BlockBound p g M) (hm : 0 ≤ M) (hp : 1 ≤ p)
    (hk : 0 ≤ K) (hw : 0 ≤ w) (hu : (Fintype.card I:ℝ)^(1/p)*w ≤ U)
    (hf : ∀ i, |f i| ≤ K*|g i|+w) : BlockBound p f (K*M+U) := by
  have hp' : 0 < p := by linarith
  have hh := Real.Lp_add_le Finset.univ (fun i => K*|g i|) (fun _ => w) hp
  have ha : (∑ i, abs (K * |g i|)^p) ≤ (K*M)^p := by
    simp_rw [abs_mul,abs_abs,abs_of_nonneg hk,mul_rpow hk (abs_nonneg _)]
    rw [← Finset.mul_sum,mul_rpow hk hm]
    exact mul_le_mul_of_nonneg_left h (by positivity)
  have hb :=
      blockBound_card_rpow_mul (f := fun _ : I => w) hp' hw (fun _ => le_of_eq (abs_of_nonneg hw))
  have aux {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a ≤ b^p) :
      a^(1/p) ≤ b := by
    refine (rpow_le_rpow ha h (by positivity : 0 ≤ 1/p)).trans_eq ?_
    rw [← rpow_mul hb,mul_one_div_cancel hp'.ne',rpow_one]
  have h₀ : 0 ≤ (Fintype.card I:ℝ)^(1/p)*w := by positivity
  have h₁ := hh.trans (add_le_add (aux (by positivity) (by positivity) ha)
    ((aux (by positivity) h₀ hb).trans hu))
  have h₂ : 0 ≤ U := h₀.trans hu
  unfold BlockBound
  refine (Finset.sum_le_sum fun i _ => rpow_le_rpow (abs_nonneg _)
    ((hf i).trans (le_abs_self _)) hp'.le).trans ?_
  have he := rpow_le_rpow (by positivity) h₁ hp'.le
  rwa [← rpow_mul (by positivity),one_div_mul_cancel hp'.ne',rpow_one] at he

end NonparametricBayes.BesovSeries
