/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.GaussianProcess.ScaleWitness
public import NonparametricBayes.Series.CoefficientCells
public import NonparametricBayes.Testing.Recenter

/-! # Joint regression sieves under unknown scale
GV (2017), Theorem 11.23, p. 323. Combine a net on fitted
values with scale bins. A test center is chosen in the bad
part of each occupied cell, so no test is needed at a net point.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal
namespace NonparametricBayes

theorem hasCells_Icc {a b r h : ℝ} (ha : 0 < a) (hr : 0 < r)
    (hh : (binCount b r:ℝ) ≤ exp h) : HasCells (Icc a b) dist r h := by
  have hu (x) (hx : x ∈ Icc a b) : |x| ≤ b :=
    (abs_of_pos (ha.trans_le hx.1)).le.trans hx.2
  refine ⟨binCount b r,fun i => {x | coordBin b r x = i.val},hh,?_,?_⟩
  · exact fun x hx => ⟨⟨_,coordBin_lt hr (hu x hx)⟩,rfl⟩
  intro i x hx y hy
  have hi := coordBin_mul_le_add_and_add_lt_coordBin hr (hu _ hx.1)
  have hj := coordBin_mul_le_add_and_add_lt_coordBin hr (hu _ hy.1)
  rw [show coordBin b r x = i.val from hx.2] at hi
  rw [show coordBin b r y = i.val from hy.2] at hj
  rw [Real.dist_eq]
  exact abs_le.mpr ⟨by linarith,by linarith⟩

theorem HasCells.pair {X Y : Type*} {S : Set X} {U : Set Y}
    {d : X → X → ℝ} {e : Y → Y → ℝ} {f : X × Y → X × Y → ℝ} {r s t u v : ℝ}
    (h : HasCells S d r u) (g : HasCells U e s v)
    (hb : ∀ x ∈ S ×ˢ U, ∀ y ∈ S ×ˢ U, d x.1 y.1 ≤ r → e x.2 y.2 ≤ s → f x y ≤ t) :
    HasCells (S ×ˢ U) f t (u+v) := by
  obtain ⟨N,A,hN,hA,ha⟩ := h
  obtain ⟨M,B,hM,hB,hb'⟩ := g
  apply hasCells_cells_of_finite_index (fun i : Fin N × Fin M => (S ∩ A i.1) ×ˢ (U ∩ B i.2))
  · rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_fin,Nat.cast_mul,exp_add]
    exact mul_le_mul hN hM (Nat.cast_nonneg _) (exp_pos _).le
  · intro x hx
    obtain ⟨i,hi⟩ := hA _ hx.1
    obtain ⟨j,hj⟩ := hB _ hx.2
    exact ⟨(i,j),⟨hx.1,hi⟩,hx.2,hj⟩
  intro i x hx y hy
  exact hb x ⟨hx.1.1,hx.2.1⟩ y ⟨hy.1.1,hy.2.1⟩
    (ha i.1 _ hx.1 _ hy.1) (hb' i.2 _ hx.2 _ hy.2)

variable {E : Type*} [PseudoMetricSpace E] {n : ℕ} {q : E → Fin n → ℝ}
    {a b T r : ℝ} {S : Set E}

def regressionCellDistance (q : E → Fin n → ℝ) (x y : E × ℝ) :=
  designSum (q x.1) (q y.1) + 4*(n:ℝ)*(x.2-y.2)^2

theorem hasCells_prod_Icc (ha : 0 < a) (hr : 0 < r)
    (hq : ∀ x y, designSum (q x) (q y) = n*(dist x y)^2)
    {F : Finset E} (hf : StrictNet S dist (3*r) F) (he : (F.card:ℝ) ≤ exp (24*T))
    (hb : (binCount b r:ℝ) ≤ exp T) (hu : 40*(n*r^2) ≤ a^2*T) :
    HasCells (S ×ˢ Icc a b) (regressionCellDistance q) (a^2*T) (25*T) := by
  have hh := hf.hasCells he (d := dist)
    (fun y _ x _ z _ => by rw [dist_comm y x];exact dist_triangle _ _ _)
  rw [show 25*T = 24*T+T by ring]
  refine hh.pair (hasCells_Icc ha hr hb) ?_
  intro x _ y _ hd hs
  rw [regressionCellDistance,hq]
  rw [Real.dist_eq] at hs
  have h₁ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ dist_nonneg hd 2) (Nat.cast_nonneg n)
  have h₂ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) hs 2) (Nat.cast_nonneg n)
  rw [sq_abs] at h₂
  linarith

omit [PseudoMetricSpace E] in
theorem hasTestCover_fixedRegressionLaw {w : E} {s : ℝ}
    (ha : 0 < a) (hs : s ∈ Icc a b) (hT : 0 ≤ T)
    {K : E × ℝ → Measure (Fin n → ℝ)}
    (hK : ∀ x : E × ℝ, x.2 ∈ Icc a b → K x = fixedRegressionLaw (q x.1) x.2)
    (h : HasCells (S ×ˢ Icc a b) (regressionCellDistance q) (a^2*T) (25*T))
    {A : Set (E × ℝ)} (hsep : ∀ x ∈ A, 1024*b^2*T ≤ designSum (q w) (q x.1) ∨
      1024*b^2*T ≤ n*(s-x.2)^2) :
    HasTestCover (fixedRegressionLaw (q w) s) K (A ∩ (S ×ˢ Icc a b)) (25*T) (32*T) := by
  apply h.hasTestCover_min
  intro x hx
  refine testable_regression_cell_test (q w) (q x.1) (fun z : E × ℝ => q z.1) Prod.snd
    ha hs hx.2.2 hT ?_ (fun z hz => hK z hz.1.2.2) (fun z hz => hz.1.2.2) ?_
  · rw [Fintype.card_fin];exact hsep x hx.1
  intro z hz
  rw [Fintype.card_fin]
  exact hz.2

end NonparametricBayes
