/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Variational.UnseenCells
public import NonparametricBayes.Dirichlet.AtomicSeries

/-! # One fixed countable design for every grid
Nieman and Szabó, arXiv:2504.03321v1, conditions (10)–(13),
PDF p. 6. Block m has total mass 1/((m+1)(m+2)) spread
uniformly over 2(m+1)^10 points. A label selects (m+1)^4
of these atoms. The design does not change with sample size.
-/
@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped Topology ENNReal Classical
namespace NonparametricBayes.SpikeSlabGrid

def blockMass (m : ℕ) := 1/(((m:ℝ)+1)*(m+2))

def atomMass (m : ℕ) := blockMass m / blockSize m

def spikeMass (m : ℕ) := cellSize m * atomMass m

def block (m : ℕ) := {x : Point | x.1 = m}

def rowLaw (m : ℕ) : Measure Point :=
  ∑ i ∈ Finset.range (blockSize m), ENNReal.ofReal (atomMass m) • Measure.dirac (m,i)

def design : Measure Point := Measure.sum rowLaw

theorem blockMass_pos (m : ℕ) : 0 < blockMass m := by unfold blockMass;positivity

theorem blockSize_pos (m : ℕ) : 0 < blockSize m := by unfold blockSize;positivity

theorem atomMass_pos (m : ℕ) : 0 < atomMass m :=
  div_pos (blockMass_pos _) (by exact_mod_cast blockSize_pos m)

theorem spikeMass_pos (m : ℕ) : 0 < spikeMass m :=
  mul_pos (by exact_mod_cast cellSize_pos m) (atomMass_pos _)

theorem spikeMass_eq (m : ℕ) : spikeMass m = 1/(2*((m:ℝ)+1)^7*(m+2)) := by
  unfold spikeMass atomMass blockMass blockSize cellSize
  push_cast
  field_simp

theorem blockMass_sum : HasSum blockMass 1 := by
  have he (n : ℕ) : (∑ i ∈ Finset.range n, blockMass i) = 1-1/((n:ℝ)+1) := by
    induction n with
    | zero => norm_num
    | succ n ih =>
      rw [Finset.sum_range_succ,ih,blockMass,Nat.cast_succ,
        show (n:ℝ)+1+1 = n+2 by ring]
      field_simp
      ring
  rw [hasSum_iff_tendsto_nat_of_nonneg (fun m => (blockMass_pos m).le)]
  simp_rw [he]
  simpa using (tendsto_const_nhds (x := (1:ℝ))).sub tendsto_one_div_add_atTop_nhds_zero_nat

theorem rowLaw_eval (m : ℕ) (S : Set Point) :
    rowLaw m S = ∑ i ∈ Finset.range (blockSize m),
      if (m,i) ∈ S then ENNReal.ofReal (atomMass m) else 0 := by
  classical
  have hs := (Set.to_countable S).measurableSet
  simp only [rowLaw,sum_apply,smul_apply,smul_eq_mul,
    Measure.dirac_apply' _ hs,indicator,Pi.one_apply,mul_ite,mul_one,mul_zero]

theorem rowLaw_mass (m : ℕ) : rowLaw m univ = ENNReal.ofReal (blockMass m) := by
  have hp : 0 < (blockSize m:ℝ) := by exact_mod_cast blockSize_pos m
  simp only [rowLaw_eval,mem_univ,ite_true,Finset.sum_const,Finset.card_range,nsmul_eq_mul]
  rw [← ENNReal.ofReal_natCast,← ENNReal.ofReal_mul hp.le,atomMass,mul_div_cancel₀ _ hp.ne']

theorem design_probability : IsProbabilityMeasure design := by
  constructor
  rw [design,Measure.sum_apply _ MeasurableSet.univ]
  simp_rw [rowLaw_mass]
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun i => (blockMass_pos i).le) blockMass_sum.summable,
    blockMass_sum.tsum_eq,ENNReal.ofReal_one]

theorem design_restrict_block {S : Set Point} {m : ℕ} (h : S ⊆ block m) :
    design S = rowLaw m S := by
  rw [design,Measure.sum_apply _ (Set.to_countable S).measurableSet]
  refine tsum_eq_single m fun j hj => ?_
  rw [rowLaw_eval]
  exact Finset.sum_eq_zero fun i _ => ite_eq_right (fun hx => hj (h hx))

theorem design_block (m : ℕ) : design (block m) = ENNReal.ofReal (blockMass m) := by
  rw [design_restrict_block (Subset.refl (block m)),← rowLaw_mass,rowLaw_eval,rowLaw_eval]
  simp [block]

theorem design_spike {m : ℕ} (S : Label m) :
    design (spikeSet S) = ENNReal.ofReal (spikeMass m) := by
  rw [design_restrict_block (m := m) (fun _ hx => by exact hx.1),rowLaw_eval]
  simp only [spikeSet,mem_ofPred_eq,true_and]
  rw [← Finset.sum_filter]
  have he : (Finset.range (blockSize m)).filter (fun i => i ∈ S.val) = S.val := by
    ext i
    exact Finset.mem_filter.trans ⟨And.right,fun h => ⟨label_blocks S h,h⟩⟩
  rw [he,Finset.sum_const,nsmul_eq_mul,label_card,spikeMass,
    ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_natCast]

end NonparametricBayes.SpikeSlabGrid
