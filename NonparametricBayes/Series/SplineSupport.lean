/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Series.SplineDual

/-! # A common interval for each primal and dual spline
GV (2017), Appendix E.2, properties (iii) and (v), pp. 551–553.
The support length suffices for an upper integral estimate.
It also controls the diameter in the projection argument.
-/
@[expose] public section
noncomputable section
open MeasureTheory Set
namespace NonparametricBayes

variable {K r : ℕ} [NeZero K] {i : Fin (K+r)} {x : ℝ}

def knotWindow (K r : ℕ) (i : Fin (K+r)) :=
  Ico (((i.val:ℝ)-r)/K) (((i.val:ℝ)+1)/K)

theorem val_add_one_eq (K r : ℕ) (i : Fin (K+r)) :
    ((i.val:ℝ)+1)/K-(i.val-r:ℝ)/K = (r+1:ℝ)/K := by ring

theorem knotWindow_budget_le (K r : ℕ) [NeZero K] :
    (r+1:ℝ)/K ≤ (r+1:ℝ)^2/Fintype.card (Fin (K+r)) := by
  have hk : (1:ℝ) ≤ K := by exact_mod_cast (show 1 ≤ K from NeZero.pos K)
  have hp : 0 < (K:ℝ) := zero_lt_one.trans_le hk
  rw [Fintype.card_fin,Nat.cast_add,div_le_div_iff₀ hp (by positivity)]
  have he : (K:ℝ)+r ≤ (r+1:ℝ)*K := by
    linarith [mul_le_mul_of_nonneg_left hk (Nat.cast_nonneg r : (0:ℝ) ≤ r)]
  rw [pow_two,mul_assoc]
  exact mul_le_mul_of_nonneg_left he (by positivity)

theorem splineBasis_window_mem_knotWindow (hx : x ∈ Ico (0:ℝ) 1) (h : splineBasis K r i x ≠ 0) :
    x ∈ knotWindow K r i := by
  have hk : 0 < (K:ℝ) := by exact_mod_cast NeZero.pos K
  have ht := knot_units_mem_Ico (K := K) hx
  obtain ⟨ha,hb⟩ := knotBasis_support ht h
  have ha' : (⌊x*K⌋₊:ℝ) ≤ i.val := by exact_mod_cast ha
  have hb' : (i.val:ℝ) ≤ ⌊x*K⌋₊+r := by exact_mod_cast hb
  rw [knotWindow,mem_Ico,div_le_iff₀ hk,lt_div_iff₀ hk]
  exact ⟨by linarith [Nat.floor_le ht.1],by linarith [Nat.lt_floor_add_one (x*K)]⟩

theorem splineDual_window_mem_knotWindow {g : (Fin r → Fin (2*r+1)) → ℝ → ℝ}
    (h : splineDual K r g i x ≠ 0) : x ∈ knotWindow K r i := by
  have hk : 0 < (K:ℝ) := by exact_mod_cast NeZero.pos K
  have hx := cellLift_mem h
  rw [gridBin,mem_Ico,div_le_iff₀ hk,lt_div_iff₀ hk] at hx
  have hi : (i.val:ℝ) = (selectedCell K r i).val + ((selectedOffset K r i).val:ℝ) := by
    exact_mod_cast (congrArg Fin.val (activeIndex_eq K r i)).symm
  have ho : ((selectedOffset K r i).val:ℝ) ≤ r := by
    exact_mod_cast Nat.le_of_lt_succ (selectedOffset K r i).isLt
  rw [knotWindow,mem_Ico,div_le_iff₀ hk,lt_div_iff₀ hk]
  exact ⟨by linarith [hx.1],by linarith [hx.2,Nat.cast_nonneg (α := ℝ) (selectedOffset K r i).val]⟩

theorem knotWindow_diameter_le {y : ℝ} (hx : x ∈ knotWindow K r i)
    (hy : y ∈ knotWindow K r i) :
    |y-x| ≤ (r+1:ℝ)^2/Fintype.card (Fin (K+r)) := by
  refine le_trans ?_ (knotWindow_budget_le K r)
  rw [abs_le]
  constructor <;> linarith [hx.1,hx.2,hy.1,hy.2,val_add_one_eq K r i]

theorem integral_unitBase_le (i : Fin (K+r)) :
    (∫ x, |splineBasis K r i x| ∂unitBase) ≤ (r+1:ℝ)^2/Fintype.card (Fin (K+r)) := by
  have hμ := isProbabilityMeasure_unitBase
  have hw : MeasurableSet (knotWindow K r i) := measurableSet_Ico
  have hb := unityBasis_unitBase K r
  have he : (fun x => |splineBasis K r i x|) ≤ᵐ[unitBase]
      (knotWindow K r i).indicator (fun _ => (1:ℝ)) := by
    filter_upwards [hb.2,show ∀ᵐ x ∂unitBase, x ∈ Ico (0:ℝ) 1 from
      ae_restrict_mem measurableSet_Ico] with x hx hx'
    by_cases hv : splineBasis K r i x = 0
    · rw [hv,abs_zero]
      exact indicator_nonneg (fun _ _ => zero_le_one) _
    rw [indicator_of_mem (splineBasis_window_mem_knotWindow hx' hv),abs_of_nonneg (hx.1 i)]
    exact (Finset.single_le_sum (f := fun j => splineBasis K r j x)
      (fun j _ => hx.1 j) (Finset.mem_univ i)).trans_eq hx.2
  have ht := (integrable_const (μ := unitBase) (1:ℝ)).indicator hw
  have hi : Integrable (splineBasis K r i) unitBase := by
    apply ht.mono' (hb.1 i).aestronglyMeasurable
    filter_upwards [he] with x hx
    rwa [Real.norm_eq_abs]
  refine (integral_mono_ae hi.abs ht he).trans ?_
  change (∫ x, (knotWindow K r i).indicator (1 : ℝ → ℝ) x ∂unitBase) ≤ _
  rw [integral_indicator_one hw,unitBase,measureReal_restrict_apply hw]
  refine (measureReal_mono inter_subset_left (by rw [knotWindow,Real.volume_Ico];exact ENNReal.ofReal_ne_top)).trans ?_
  rw [knotWindow,Real.volume_real_Ico,val_add_one_eq,max_eq_left (by positivity)]
  exact knotWindow_budget_le K r

end NonparametricBayes
