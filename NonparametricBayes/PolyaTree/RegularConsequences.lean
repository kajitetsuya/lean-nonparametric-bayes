/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.PolyaTree.CoupledMultiscale
public import NonparametricBayes.PolyaTree.PathAC

/-! # Consequences of process regularity
Castillo (2017), Theorem 3, pp. 2080–2081. The transition
condition already bounds the scaled cell masses, giving absolute
continuity by the cell energy criterion. No density is required
as input. The shape condition implies reciprocal summability.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set Real
open scoped ENNReal NNReal
namespace NonparametricBayes

variable {P : Measure (ℕ → Bool)} {a : ℕ → ℝ≥0} {b d c C : ℝ}

theorem ProcessRegular.positive_mass (h : ProcessRegular P a b d c C) (hc : 0 < c)
    (l : List Bool) : 0 < binaryMass P l :=
  pos_of_mul_pos_left (hc.trans_le (h l).1) (by positivity)

theorem ProcessRegular.le_level (h : ProcessRegular P a b d c C) (j : ℕ) :
    c ≤ 2*(a j:ℝ)*(d^j)^2 := by
  simpa only [List.length_replicate] using (h (List.replicate j false)).2.2

theorem ProcessRegular.positive_shape (h : ProcessRegular P a b d c C) (hc : 0 < c)
    (j : ℕ) : 0 < a j := by
  have hp := pos_of_mul_pos_left (hc.trans_le (h.le_level j)) (sq_nonneg _)
  exact_mod_cast (pos_of_mul_pos_right hp (by norm_num))

theorem ProcessRegular.summable (h : ProcessRegular P a b d c C)
    (hd : d ∈ Ioo (0:ℝ) 1) (hc : 0 < c) : Summable (fun j => (a j:ℝ)⁻¹) := by
  have hd' : d^2 < 1 := by nlinarith [hd.1,hd.2]
  refine Summable.of_nonneg_of_le (fun j => by positivity) ?_
    ((summable_geometric_of_lt_one (sq_nonneg d) hd').mul_left (2/c))
  intro j
  have hp : 0 < (a j:ℝ) := by exact_mod_cast h.positive_shape hc j
  rw [← pow_mul,mul_comm 2 j,pow_mul]
  field_simp
  linarith [h.le_level j]

variable [IsProbabilityMeasure P]

theorem ProcessRegular.cell_le (h : ProcessRegular P a b d c C)
    (hb : b ∈ Ioo (0:ℝ) 1) (hC : 0 ≤ C) (l : List Bool) :
    2^l.length*binaryMass P l ≤ exp (2*(∑' j : ℕ, C*b^j)) := by
  have hn (j : ℕ) : 0 ≤ C*b^j := mul_nonneg hC (pow_nonneg hb.1.le _)
  refine ((binaryFlow_binaryMass P).scaled_mass_le hn (fun l => (h l).2.1) l).trans
      (exp_le_exp.mpr ?_)
  rw [← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left
    (((summable_geometric_of_lt_one hb.1.le hb.2).mul_left C).sum_le_tsum _ fun j _ => hn j)
    zero_le_two

theorem ProcessRegular.absolutelyContinuous_uniformPaths (h : ProcessRegular P a b d c C)
    (hb : b ∈ Ioo (0:ℝ) 1) (hC : 0 ≤ C) : P ≪ uniformPaths Bool := by
  let M := exp (2*(∑' j : ℕ, C*b^j))
  have he (k : ℕ) : cellEnergy P (uniformPaths Bool) (pathScale Bool) k ≤
      (ENNReal.ofReal M)^2 := by
    have hm (x : ℕ → Bool) : pathScale Bool k*P (pathCell x k) ≤ ENNReal.ofReal M := by
      have ht : pathScale Bool k*P (pathCell x k) ≠ ∞ :=
        ENNReal.mul_ne_top (pathScale_mem_Ioo_zero Bool k).2.ne (measure_ne_top _ _)
      rw [← ENNReal.ofReal_toReal ht]
      apply ENNReal.ofReal_le_ofReal
      simpa only [length_pathNode_eq,binaryMass,measureReal_def,binaryCell_eq_pathCell,pathScale,
        ENNReal.toReal_mul,ENNReal.toReal_pow,show (2:ℝ≥0∞).toReal = 2 by norm_num,
        Fintype.card_bool,Nat.cast_ofNat] using h.cell_le hb hC (pathNode x k)
    refine (lintegral_mono (g := fun _ => (ENNReal.ofReal M)^2)
      (fun x => pow_le_pow_left (hm x) _)).trans ?_
    simp
  refine absolutelyContinuous_path_of_energy (fun n => (pathScale_mem_Ioo_zero Bool n).2.ne)
      uniformPaths_cell_eq_one ?_
  exact (liminf_le_of_frequently_le' (Frequently.of_forall he)).trans_lt (by finiteness)

end NonparametricBayes
