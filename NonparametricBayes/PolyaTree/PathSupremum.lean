/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.PolyaTree.FlowUniform
public import NonparametricBayes.PolyaTree.TreeLawConsistency

/-! # Uniform density error from prefix masses
Castillo (2017), Theorem 1, p. 2078. The event uses an
almost-everywhere inequality under the reference measure.
Joint measurability is obtained from the kernel derivative.
-/
@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter Real
open scoped ENNReal Topology
namespace NonparametricBayes
open Hellinger

def DensityClose {X : Type*} [MeasurableSpace X] (M P Q : Measure X) (δ : ℝ) : Prop :=
  ∀ᵐ x ∂M, |(Q.rnDeriv M x).toReal-(P.rnDeriv M x).toReal| ≤ δ

theorem measurableSet_densityClose {X Θ : Type*} [MeasurableSpace X] [MeasurableSpace Θ]
    [MeasurableSpace.CountableOrCountablyGenerated Θ X] (M : Measure X) [IsFiniteMeasure M]
    (P : Measure X) (K : Kernel Θ X) [IsMarkovKernel K] (δ : ℝ) :
    MeasurableSet {θ | DensityClose M P (K θ) δ} := by
  let R := Kernel.const Θ M
  let S := {z : Θ × X | δ < |(K.rnDeriv R z.1 z.2).toReal-(P.rnDeriv M z.2).toReal|}
  have hm : Measurable (fun z : Θ × X => K.rnDeriv R z.1 z.2) := K.measurable_rnDeriv R
  have hs : MeasurableSet S := measurableSet_lt measurable_const
    (continuous_abs.measurable.comp (hm.ennreal_toReal.sub
      ((Measure.measurable_rnDeriv P M).comp measurable_snd).ennreal_toReal))
  have he (θ : Θ) : DensityClose M P (K θ) δ ↔ M (Prod.mk θ ⁻¹' S) = 0 := by
    have hh : K.rnDeriv R θ =ᵐ[M] (K θ).rnDeriv M :=
      Kernel.rnDeriv_eq_rnDeriv_measure (κ := K) (η := R) (a := θ)
    rw [DensityClose,ae_iff]
    apply iff_of_eq
    congr 1
    apply measure_congr
    filter_upwards [hh] with x hx
    simp only [S,mem_preimage,mem_ofPred_eq,hx,not_le]
  simp_rw [he]
  exact measurableSet_eq_fun (measurable_measure_prodMk_left hs) measurable_const

variable {P Q : Measure (ℕ → Bool)} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]

theorem ae_tendsto_two_pow_mul_binaryMass (hp : P ≪ uniformPaths Bool) :
    ∀ᵐ x ∂uniformPaths Bool, Tendsto
      (fun n => 2^n*binaryMass P (pathNode x n)) atTop
      (𝓝 (P.rnDeriv (uniformPaths Bool) x).toReal) := by
  filter_upwards [tendsto_path_density hp (c := pathScale Bool)
    (fun n => (pathScale_mem_Ioo_zero Bool n).2.ne) uniformPaths_cell_eq_one,
    Measure.rnDeriv_ne_top P (uniformPaths Bool)] with x hx ht
  have hh := (ENNReal.tendsto_toReal ht).comp hx
  simpa only [Function.comp_def,pathScale,binaryMass,measureReal_def,binaryCell_eq_pathCell,
    ENNReal.toReal_mul,ENNReal.toReal_pow,show (2:ℝ≥0∞).toReal = 2 by norm_num,Fintype.card_bool,
    Nat.cast_ofNat] using hh

theorem densityClose_of_prefix (hp : P ≪ uniformPaths Bool) (hq : Q ≪ uniformPaths Bool)
    {δ : ℝ} (h : ∀ l : List Bool, |2^l.length*binaryMass Q l-2^l.length*binaryMass P l| ≤ δ) :
    DensityClose (uniformPaths Bool) P Q δ := by
  filter_upwards [ae_tendsto_two_pow_mul_binaryMass hp,ae_tendsto_two_pow_mul_binaryMass hq] with x
      hx hy
  refine le_of_tendsto (hy.sub hx).abs (Eventually.of_forall fun n => ?_)
  simpa only [length_pathNode_eq] using h (pathNode x n)

end NonparametricBayes
