/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.DirichletLimit.SortedData
public import NonparametricBayes.DirichletLimit.PrefixLaw
public import NonparametricBayes.Dirichlet.BayesianBootstrap

/-! # Realize the Bayesian bootstrap jointly in data and weights
Ray and van der Vaart, EJS 15 (2021), Theorem 2, p. 2228. Sorting does not change the canonical law.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Classical
namespace NonparametricBayes.KieferCoupling

variable {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]

def sortedDraw (i : Fin n) (x : Fin n → ℝ) :=
  atomicDraw (ordered x) (fun _ => 1) (ordered x i)

theorem sorted_measurable {x p : Ω → Fin n → ℝ} (hx : Measurable x) (hp : Measurable p)
    (i : Fin n) : Measurable (fun ω => sortedDraw i (x ω) (p ω)) := by
  have hy := (ordered_measurable n).comp hx
  have hd (j : Fin n) : Measurable (fun ω => Measure.dirac (ordered (x ω) j)) :=
    Measure.measurable_dirac.comp ((measurable_pi_apply j).comp hy)
  have hm : Measurable (fun ω => atomicMass (ordered (x ω)) (p ω)) := by
    apply Measure.measurable_of_measurable_coe
    intro s hs
    simp only [atomicMass,sum_apply,smul_apply,smul_eq_mul]
    exact Finset.measurable_sum _ fun j _ =>
      ((measurable_pi_apply j).comp hp).ennreal_ofReal.mul
        ((Measure.measurable_coe hs).comp (hd j))
  refine Measurable.subtype_mk
    (f := fun ω => (sortedDraw i (x ω) (p ω) : Measure ℝ))
    (h := fun ω => (sortedDraw i (x ω) (p ω)).property) ?_
  have he : (fun ω => (sortedDraw i (x ω) (p ω) : Measure ℝ)) =
      {ω | OnFace (fun _ => 1) (p ω)}.piecewise
        (fun ω => atomicMass (ordered (x ω)) (p ω)) (fun ω => Measure.dirac (ordered (x ω) i)) := by
    funext ω
    by_cases h : OnFace (fun _ => 1) (p ω) <;> simp [sortedDraw,atomicDraw,h]
  rw [he]
  exact Measurable.piecewise (hp (measurableSet_onFace _)) hm (hd i)

theorem measurePreserving_sortedDraw (i : Fin n) (x : Fin n → ℝ) :
    MeasurePreserving (sortedDraw i x) (uniformLaw n) (bayesianBootstrap x i) := by
  have he : ∑ j, Measure.dirac (ordered x j) = ∑ j, Measure.dirac (x j) :=
    Equiv.sum_comp (Tuple.sort x) (fun j => Measure.dirac (x j))
  have hl := isDirichletProcess_bootstrap (ordered x) i
  have hl' : IsDirichletProcess (∑ j, Measure.dirac (x j)) (bayesianBootstrap (ordered x) i) := by
    simpa only [he] using hl
  refine ⟨measurable_atomicDraw _ _ _,?_⟩
  rw [← hl'.unique (isDirichletProcess_bootstrap x i),bayesianBootstrap_eq]
  rfl

def cdf (p : ProbabilityMeasure ℝ) (t : ℝ) := (p : Measure ℝ).real (Iic t)

theorem cdf_eq_massTo (i : Fin n) (x : Fin n → ℝ) {p : Fin n → ℝ}
    (hp : OnFace (fun _ => 1) p) (t : ℝ) :
    cdf (sortedDraw i x p) t = massTo p (rankAt x t).val := by
  rw [cdf,sortedDraw,atomicDraw_coe _ _ _ hp,measureReal_def]
  simp only [atomicMass,sum_apply,smul_apply,smul_eq_mul,
    Measure.dirac_apply' _ measurableSet_Iic,indicator_apply,Pi.one_apply,mem_Iic,
    ordered_le_iff_val_lt_val_rankAt,mul_ite,mul_one,mul_zero]
  have h (j : Fin n) : 0 ≤ if j.val < (rankAt x t).val then p j else 0 := by
    split_ifs <;> first | exact (hp.2 j).1 | exact le_rfl
  have hs := ENNReal.ofReal_sum_of_nonneg (s := Finset.univ) (fun j _ => h j)
  unfold massTo
  conv_rhs => rw [← ENNReal.toReal_ofReal (Finset.sum_nonneg (fun j _ => h j)),hs]
  simp only [apply_ite ENNReal.ofReal,ENNReal.ofReal_zero]

end NonparametricBayes.KieferCoupling
