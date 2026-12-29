/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.GaussianProcess.FiniteAnderson
public import Mathlib.Analysis.Normed.Module.HahnBanach

/-! # Finite strips and countable norming probes
GV (2017), Lemma K.12. A finite family of functionals
pushes the law to a Euclidean Gaussian. Intersect closed
strips along an increasing sequence of finite families.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set Metric TopologicalSpace Filter
open scoped ENNReal Topology
namespace NonparametricBayes

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def strips (L : ℕ → StrongDual ℝ E) (n : ℕ) (r : ℝ) :=
  {x : E | ∀ i : Fin n, |L i.val x| ≤ r}

theorem strips_antitone (L : ℕ → StrongDual ℝ E) (r : ℝ) : Antitone (fun n => strips L n r) :=
  fun _ _ h _ hx i => hx (Fin.castLE h i)

theorem strips_closed (L : ℕ → StrongDual ℝ E) (n : ℕ) (r : ℝ) :
    IsClosed (strips L n r) := by
  rw [strips,ofPred_forall]
  exact isClosed_iInter fun i => isClosed_le (L i.val).continuous.abs continuous_const

theorem exists_norming_probes [SecondCountableTopology E] :
    ∃ L : ℕ → StrongDual ℝ E, (∀ i, ‖L i‖ ≤ 1) ∧
      ∀ r, (⋂ n, strips L n r) = closedBall 0 r := by
  let a := denseSeq E
  choose L hn he using fun i => exists_dual_vector'' ℝ (a i)
  have hb (i : ℕ) (x : E) : |L i x| ≤ ‖x‖ := by
    rw [← Real.norm_eq_abs]
    exact ((L i).le_opNorm x).trans (mul_le_of_le_one_left (norm_nonneg _) (hn i))
  refine ⟨L,hn,?_⟩
  intro r
  ext x
  rw [mem_iInter,mem_closedBall,dist_zero_right]
  constructor
  · intro hx
    by_contra! hh
    obtain ⟨i,hi⟩ := (denseRange_denseSeq E).exists_dist_lt x (half_pos (sub_pos.mpr hh))
    have hu : |L i x| ≤ r := hx (i+1) ⟨i,Nat.lt_succ_self i⟩
    have hv := hb i (x-a i)
    rw [map_sub,he, RCLike.ofReal_real_eq_id,id_eq] at hv
    have ht := norm_sub_norm_le x (a i)
    change dist x (a i) < _ at hi
    rw [dist_eq_norm] at hi
    linarith [(abs_le.mp hv).1,(abs_le.mp hu).2]
  exact fun hx _ i => (hb i.val x).trans hx

def probeMap (L : ℕ → StrongDual ℝ E) (n : ℕ) : E →L[ℝ] EuclideanSpace ℝ (Fin n) :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n => ℝ)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun i : Fin n => L i.val)

def probeBox (n : ℕ) (r : ℝ) := {y : EuclideanSpace ℝ (Fin n) | ∀ i, |y i| ≤ r}

theorem probeBox_closed (n : ℕ) (r : ℝ) : IsClosed (probeBox n r) := by
  rw [probeBox,ofPred_forall]
  exact isClosed_iInter fun _ => isClosed_le (by fun_prop) continuous_const

theorem negStable_probeBox (n : ℕ) (r : ℝ) : NegStable (probeBox n r) := by
  intro x hx i
  simpa using hx i

theorem probeBox_convex (n : ℕ) (r : ℝ) : Convex ℝ (probeBox n r) := by
  intro x hx y hy a b ha hb hab i
  change |a*x i+b*y i| ≤ r
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul,abs_of_nonneg ha,abs_of_nonneg hb]
  exact (add_le_add (mul_le_mul_of_nonneg_left (hx i) ha)
    (mul_le_mul_of_nonneg_left (hy i) hb)).trans_eq (by rw [← add_mul,hab,one_mul])

variable [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] [CompleteSpace E]
    {μ : Measure E} [IsGaussian μ]

theorem measure_shiftPreimage_le_measure_strips (hc : (∫ x, x ∂μ) = 0)
    (L : ℕ → StrongDual ℝ E) (w : E) (r : ℝ) (n : ℕ) :
    μ (shiftPreimage (strips L n r) w) ≤ μ (strips L n r) := by
  let T := probeMap L n
  have ht : (∫ y, y ∂μ.map T) = 0 := by
    rw [integral_map T.measurable.aemeasurable (by fun_prop)]
    exact (T.integral_comp_id_comm IsGaussian.integrable_id).trans (by rw [hc,map_zero])
  have hs := probeBox_closed n r
  have h₀ : MeasurableSet (shiftPreimage (probeBox n r) (T w)) :=
    (measurable_id.sub measurable_const) hs.measurableSet
  have hi := shiftComparison_anderson ht _ hs (probeBox_convex n r) (negStable_probeBox n r) (T w)
  rw [Measure.map_apply T.measurable h₀,Measure.map_apply T.measurable hs.measurableSet,
    Real.exp_zero,ENNReal.ofReal_one,one_mul] at hi
  have he : T ⁻¹' shiftPreimage (probeBox n r) (T w) = shiftPreimage (strips L n r) w := by
    ext x
    change T x - T w ∈ probeBox n r ↔ x-w ∈ strips L n r
    rw [← map_sub]
    rfl
  rw [he] at hi
  exact hi

end NonparametricBayes
