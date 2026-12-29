/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.DirichletLimit.MeanFromTail

/-! # Control an extended expectation by clipped variances
GV (2017), Theorem 12.2, pp. 364–365, All truncations use the same upper tail event.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Classical
namespace NonparametricBayes.OuterTest

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

def clipped (M : ℕ) (x : ℝ≥0∞) := (min x (M:ℝ≥0∞)).toReal

theorem clipped_nonneg (M : ℕ) (x : ℝ≥0∞) : 0 ≤ clipped M x := ENNReal.toReal_nonneg

theorem clipped_le (M : ℕ) (x : ℝ≥0∞) : clipped M x ≤ M := by
  simpa only [clipped,ENNReal.toReal_natCast] using
    ENNReal.toReal_mono (ENNReal.natCast_ne_top M) (min_le_right x (M:ℝ≥0∞))

theorem clipped_eq (M : ℕ) (x : ℝ≥0∞) :
    ENNReal.ofReal (clipped M x) = min x M :=
  ENNReal.ofReal_toReal (ne_top_of_le_ne_top (ENNReal.natCast_ne_top _) (min_le_right _ _))

theorem clipped_measurable (M : ℕ) : Measurable (clipped M) :=
  (measurable_id'.min measurable_const).ennreal_toReal

theorem clipped_memLp {X : Ω → ℝ≥0∞} (hm : Measurable X) (M : ℕ) :
    MemLp (fun ω => clipped M (X ω)) 2 P :=
  MemLp.of_bound ((clipped_measurable M).comp hm).aestronglyMeasurable M
    (ae_of_all _ fun ω => by
      rw [Real.norm_of_nonneg (clipped_nonneg _ _)]
      exact clipped_le _ _)

theorem clipped_add_le {x y : ℝ≥0∞} {c : ℝ} (hc : 0 ≤ c)
    (h : x ≤ y + ENNReal.ofReal c) (M : ℕ) : clipped M x ≤ clipped M y+c := by
  rw [← ENNReal.ofReal_le_ofReal_iff (add_nonneg (clipped_nonneg M y) hc),
    ENNReal.ofReal_add (clipped_nonneg _ _) hc,clipped_eq,clipped_eq]
  rcases le_total y (M:ℝ≥0∞) with hy|hy
  · rw [min_eq_left hy]
    exact (min_le_left _ _).trans h
  rw [min_eq_right hy]
  exact (min_le_right _ _).trans le_self_add

theorem clipped_control_le {X : Ω → ℝ≥0∞} (hm : Measurable X)
    {v ε : ℝ} (hv : 0 ≤ v) (he : 0 < ε)
    (hvar : ∀ M, variance (fun ω => clipped M (X ω)) P ≤ v)
    (hp : P {ω | ENNReal.ofReal (ε/8) < X ω} ≤
      ENNReal.ofReal (min (1/2) (ε*(ε/(8*(v+1)))/8))) :
    (∫⁻ ω, X ω ∂P) ≤ ENNReal.ofReal ε := by
  have hM (M : ℕ) : (∫⁻ ω, min (X ω) (M:ℝ≥0∞) ∂P) ≤ ENNReal.ofReal ε := by
    let f := fun ω => clipped M (X ω)
    have hf : Measurable f := (clipped_measurable M).comp hm
    have hi := clipped_memLp (P := P) hm M
    have hn : ∀ ω, 0 ≤ f ω := fun ω => clipped_nonneg _ _
    have hh : P.real {ω | ε/8 < f ω} ≤ min (1/2) (ε*(ε/(8*(v+1)))/8) := by
      apply ENNReal.toReal_le_of_le_ofReal (by positivity)
      refine (measure_mono ?_).trans hp
      intro ω hw
      have h' := (ENNReal.ofReal_lt_ofReal_iff
        (show 0 < f ω from lt_trans (by positivity : 0 < ε/8) hw)).mpr hw
      exact h'.trans_le ((clipped_eq M (X ω)).trans_le (min_le_left _ _))
    have ht : 0 < ε/(8*(v+1)) := by positivity
    have ha := mean_one_tail_le hf hi hn (by positivity : 0 ≤ ε/8) ht
    have hl := mean_small_le he hv (integral_nonneg (μ := P) (f := f) hn)
      (hh.trans (min_le_left _ _)) (hh.trans (min_le_right _ _))
      (ha.trans (add_le_add (add_le_add le_rfl
        (mul_le_mul_of_nonneg_left (hvar M) ht.le)) le_rfl))
    refine le_trans ?_ (ENNReal.ofReal_le_ofReal hl)
    rw [ofReal_integral_eq_lintegral_ofReal (hi.integrable (by norm_num))
      (ae_of_all _ hn)]
    exact le_of_eq (lintegral_congr fun ω => (clipped_eq _ _).symm)
  have hu (ω : Ω) : (⨆ M : ℕ, min (X ω) (M:ℝ≥0∞)) = X ω := by
    refine le_antisymm (iSup_le fun _ => min_le_left _ _) ?_
    refine ENNReal.le_of_forall_nnreal_lt fun r hr => ?_
    obtain ⟨k,hk⟩ := exists_nat_gt r
    refine le_iSup_of_le k (le_min hr.le ?_)
    exact_mod_cast hk.le
  refine (lintegral_mono fun ω => (hu ω).symm.le).trans ?_
  rw [lintegral_iSup (fun M => hm.min measurable_const)
    (fun i j hij _ => min_le_min le_rfl (Nat.cast_le.mpr hij))]
  exact iSup_le hM

end NonparametricBayes.OuterTest
