/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.DirichletLimit.RareEvents
public import NonparametricBayes.DirichletLimit.BridgeIncrement

/-! # A simultaneous mesh event for every normalized bridge slice
GV (2017), Theorem 12.5, pp. 366–367, Union over all rows up to the denominator as well as all pairs of grid points.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Classical
namespace NonparametricBayes.KieferCoupling

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {K : UnitTime × ℝ≥0 → Ω → ℝ}

def badGrid (K : UnitTime × ℝ≥0 → Ω → ℝ) (m : ℕ) (u : Rank m × Rank m × Rank m) :=
  {ω | 0 < u.1.val ∧
    4*√(log m)*√|(atRank m u.2.1:ℝ) - (atRank m u.2.2:ℝ)| <
      |bridge K u.1.val (atRank m u.2.1) ω - bridge K u.1.val (atRank m u.2.2) ω|}

theorem grid_failure_le (h : ContinuousKiefer P K) {m : ℕ} (hm : 2 ≤ m) :
    P {ω | ∃ u, ω ∈ badGrid K m u} ≤ ENNReal.ofReal (16*((m:ℝ)^2)⁻¹) := by
  have hh (u : Rank m × Rank m × Rank m) :
      P (badGrid K m u) ≤ ENNReal.ofReal (2*((m:ℝ)^8)⁻¹) := by
    by_cases hu : 0 < u.1.val
    · exact (measure_mono fun _ hx => by exact hx.2).trans
        ((h.brownianBridge_bridge hu).increments_le (atRank m u.2.1) (atRank m u.2.2) hm)
    simp [badGrid,hu]
  refine (family_le _ hh).trans (ENNReal.ofReal_le_ofReal ?_)
  simp only [Rank,Fintype.card_prod,Fintype.card_fin,Nat.cast_mul,Nat.cast_add,Nat.cast_one]
  have h₁ : 1 ≤ (m:ℝ) := by exact_mod_cast (by omega : 1 ≤ m)
  have h₂ := pow_le_pow_left₀ (by positivity : 0 ≤ (m:ℝ)+1)
    (show (m:ℝ)+1 ≤ 2*m by linarith) 3
  have h₃ := pow_le_pow_right₀ h₁ (by decide : 3 ≤ 6)
  have hp : 0 < (m:ℝ) := by linarith
  field_simp
  linarith

theorem grid_control (h : ContinuousKiefer P K) :
    ∀ᵐ ω ∂P, ∀ᶠ n : ℕ in atTop, GridControl (fun t => bridge K n t ω) n := by
  have hh :=
      ae_eventually_notMem_of_rare_outside (P := P) (A := fun m => {ω | ∃ u, ω ∈ badGrid K m u})
    (C := 16) ((eventually_ge_atTop 2).mono fun _ hm => grid_failure_le h hm)
  filter_upwards [hh] with ω hω
  obtain ⟨N,hN⟩ := eventually_atTop.1 hω
  filter_upwards [eventually_ge_atTop N,eventually_gt_atTop 0] with n hn hp
  intro m hm i j
  exact le_of_not_gt fun he => hN m (hn.trans hm) ⟨(⟨n,Nat.lt_succ_of_le hm⟩,i,j),hp,he⟩

theorem ae_eventually_abs_bridge_le_sqrt (h : ContinuousKiefer P K) :
    ∀ᵐ ω ∂P, ∀ᶠ n : ℕ in atTop, ∀ s t : UnitTime, ∀ δ : ℝ, |(s:ℝ)-t| ≤ δ →
      |bridge K n s ω - bridge K n t ω| ≤ 68*√(log n)*√(δ+2/n) := by
  filter_upwards [grid_control h] with ω hω
  filter_upwards [hω,eventually_ge_atTop 256] with n hn hm
  intro s t _ hd
  exact hn.modulus_le hm ((h.brownianBridge_bridge (by omega : 0 < n)).2.1 ω) s t hd

end NonparametricBayes.KieferCoupling
