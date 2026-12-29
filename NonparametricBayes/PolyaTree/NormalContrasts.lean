/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.PolyaTree.SplitCoupling
public import Mathlib.Probability.Independence.CharacteristicFunction

/-! # Finite linear contrasts of independent pairs of normals
Castillo (2017), Theorem 3, pp. 2080–2081. The characteristic
function is calculated for arbitrary finite sets of rows and
coefficients, including vanishing rows.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory
namespace NonparametricBayes

def normalPair := Measure.pi (fun _ : Bool => gaussianReal 0 1)

theorem isProbabilityMeasure_normalPair : IsProbabilityMeasure normalPair := by
  unfold normalPair
  infer_instance

attribute [local instance] isProbabilityMeasure_normalPair

/-- Independent pairs of independent standard normal variables, indexed by `ι`. -/
def normalRows (ι : Type*) := Measure.infinitePi (fun _ : ι => normalPair)

def pairContrast (v z : Bool → ℝ) := ∑ i, v i*z i

theorem measurable_pairContrast (v : Bool → ℝ) : Measurable (pairContrast v) := by
  unfold pairContrast
  fun_prop

theorem charFun_map_pairContrast_eq_exp (v : Bool → ℝ) (t : ℝ) :
    charFun (normalPair.map (pairContrast v)) t =
      Complex.exp (-((↑(∑ i, (v i)^2) : ℂ) * t^2 / 2)) := by
  let X : Bool → (Bool → ℝ) → ℝ := fun i z => v i*z i
  have hi : iIndepFun X normalPair :=
    iIndepFun_pi (μ := fun _ : Bool => gaussianReal 0 1) (X := fun i x => v i*x)
      (by fun_prop)
  have hm (i) : Measurable (X i) := measurable_const.mul (measurable_pi_apply i)
  change charFun (normalPair.map (fun z => ∑ i, X i z)) t = _
  rw [hi.charFun_map_fun_sum_eq_prod (fun i => (hm i).aemeasurable),Finset.prod_apply]
  have hc (i : Bool) : charFun (normalPair.map (X i)) t =
      Complex.exp (-((↑((v i)^2) : ℂ)*t^2 / 2)) := by
    rw [show X i = (fun z => v i*z i) from rfl,
      charFun_map_mul_comp (measurable_pi_apply i).aemeasurable,normalPair,
      (measurePreserving_eval _ i).map_eq,charFun_gaussianReal]
    push_cast
    congr 1
    ring
  simp_rw [hc]
  rw [← Complex.exp_sum]
  push_cast
  simp only [Finset.sum_neg_distrib,← Finset.sum_div,← Finset.sum_mul]

theorem normalRows_charFun_eq {ι : Type*} (s : Finset ι) (v : ι → Bool → ℝ) (t : ℝ) :
    charFun ((normalRows ι).map (fun z => ∑ i ∈ s, pairContrast (v i) (z i))) t =
      Complex.exp (-((↑(∑ i ∈ s, ∑ b, (v i b)^2) : ℂ) * t^2 / 2)) := by
  let X : ι → (ι → Bool → ℝ) → ℝ := fun i z => pairContrast (v i) (z i)
  have hi : iIndepFun X (normalRows ι) :=
    iIndepFun_infinitePi (P := fun _ : ι => normalPair) (X := fun i => pairContrast (v i))
      (fun _ => measurable_pairContrast _)
  have hm (i) : Measurable (X i) := (measurable_pairContrast _).comp (measurable_pi_apply i)
  change charFun ((normalRows ι).map (fun z => ∑ i ∈ s, X i z)) t = _
  rw [(hi.restrict s).charFun_map_fun_finsetSum_eq_prod
    (fun i _ => (hm i).aemeasurable),Finset.prod_apply]
  have hc (i : ι) : (normalRows ι).map (X i) = normalPair.map (pairContrast (v i)) := by
    change (normalRows ι).map (pairContrast (v i) ∘ Function.eval i) = _
    rw [← Measure.map_map (measurable_pairContrast _) (measurable_pi_apply i),normalRows,
      Measure.infinitePi_map_eval]
  simp_rw [hc,charFun_map_pairContrast_eq_exp]
  rw [← Complex.exp_sum]
  push_cast
  simp only [Finset.sum_neg_distrib,← Finset.sum_div,← Finset.sum_mul]

end NonparametricBayes
