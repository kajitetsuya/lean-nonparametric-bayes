/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import NonparametricBayes.DirichletLimit.JointWeights

/-! # Uniform joint test bounds from an arbitrary finite net
GV (2017), Theorem 12.2, pp. 364–365. The finite net need only
approximate in the sampling L² metric.
-/
open MeasureTheory ProbabilityTheory EmpiricalProcess Real Set Filter
open scoped Topology ENNReal NNReal Classical BoundedContinuousFunction
noncomputable section
namespace NonparametricBayes.OuterTest
open BridgeLimit
attribute [local instance] isProbabilityMeasure_exponentials isProbabilityMeasure_innovation

variable {X : Type*} [MeasurableSpace X] {P : Measure X} [IsProbabilityMeasure P]
    {F : Set (X → ℝ)} {n m : ℕ} {d : ℝ} {a : Fin m → F} {j : F → Fin m}

theorem abs_sub_le_budgetError (hf : ∀ f ∈ F, Measurable f) (hd : IsDonskerL2 P F)
    (hd₀ : 0 < d) (ha : ∀ t, l2Dist P F t (a (j t)) < d)
    {D : (ℕ → X) → ℝ≥0∞} {ω : ℕ → X} (hD : ∀ f ∈ F,
      ENNReal.ofReal |empDev P canonSample n f ω| ≤ D ω) (i : Fin n)
    {y : Fin n → ℝ} (hy : OnFace (fun _ => 1) (proportions y))
    (φ : (F → ℝ) → ℝ) (hφ : LipschitzTest φ) :
    |φ (bootstrap (row canonSample n ω) i (evals F) y) -
      φ (projected j (table (evals F) a (row canonSample n ω)) y)| ≤
      budgetError P (centeredPairs P F d) D n (ω,y) := by
  let U := bootstrap (row canonSample n ω) i (evals F) y
  let V := projected j (table (evals F) a (row canonSample n ω)) y
  have h₂ : |φ U - φ V| ≤ 2 :=
    (abs_sub _ _).trans (by linarith [hφ.1 U,hφ.1 V])
  unfold budgetError
  split
  · exact h₂
  rename_i h
  have h₀ : |sampleMean (noise y)| ≤ 1/2 := le_of_not_gt h
  have hn := Nat.zero_lt_of_lt i.isLt
  have hs := supAbs_pairDiff_le innovation (fun f hf => (hd.1 f hf).integrable one_le_two)
    ω (noise y) hn d hD
  let c := 2*weightedCost P (centeredPairs P F d) D n (ω,y)
  change |φ U-φ V| ≤ clipped 2 c
  unfold clipped
  rcases le_total (↑(2:ℕ):ℝ≥0∞) c with hc|hc
  · rw [min_eq_right hc,ENNReal.toReal_natCast];norm_num;exact h₂
  rw [min_eq_left hc]
  refine hφ.2 _ _ _ ENNReal.toReal_nonneg ?_
  intro t
  let s := a (j t)
  have ht : eLpNorm ((t:X → ℝ)-(s:X → ℝ)) 2 P < ENNReal.ofReal d := by
    rw [← ENNReal.ofReal_toReal ((hd.1 t t.2).sub (hd.1 s s.2)).eLpNorm_ne_top]
    exact (ENNReal.ofReal_lt_ofReal_iff hd₀).mpr (ha t)
  have hu : (t:X → ℝ)-(s:X → ℝ) ∈ pairDiff F P d :=
    ⟨t,t.2,s,s.2,ht,rfl⟩
  have hraw : U t-V t =
      raw (row canonSample n ω) y ((t:X → ℝ)-(s:X → ℝ)) := by
    unfold U
    rw [bootstrap_eq (f := evals F) (fun j : F => hf _ j.2) i hy,← raw_sub]
    rfl
  rw [hraw]
  apply (ENNReal.ofReal_le_iff_le_toReal (ne_top_of_le_ne_top (by simp) hc)).mp
  refine (ENNReal.ofReal_le_ofReal (abs_raw_le hn (row canonSample n ω) y h₀ _)).trans ?_
  rw [ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 2),ENNReal.ofReal_ofNat]
  apply mul_le_mul_right
  refine le_trans ?_ hs
  exact le_iSup₂_of_le _ hu le_rfl

end NonparametricBayes.OuterTest
end
