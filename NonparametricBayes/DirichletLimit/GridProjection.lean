/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.DirichletLimit.GridCovariance

/-! # Truncating a bridge and changing the endpoint
Ray and van der Vaart, EJS 15 (2021), Theorems 2–3, pp. 2228–2229. The pinned contrast agrees in joint law with a slice of a single continuous Kiefer process.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Classical
namespace NonparametricBayes.KieferCoupling

variable {n N : ℕ}

def atRank (n : ℕ) (k : Rank n) : UnitTime :=
  ⟨(k.val:ℝ)/n,div_nonneg (by positivity) (by positivity),by
    rcases Nat.eq_zero_or_pos n with rfl|hn
    · simp
    exact (div_le_one (by positivity)).mpr (by exact_mod_cast Nat.le_of_lt_succ k.isLt)⟩

def embedded (h : n ≤ N) (k : Rank n) : Rank N := ⟨k.val,by omega⟩
def endpoint (h : n ≤ N) : Rank N := ⟨n,by omega⟩
def fraction (i : Rank n) := (i.val:ℝ)/n
def project (h : n ≤ N) (z : Rank N → ℝ) (i : Rank n) :=
  z (embedded h i)-fraction i*z (endpoint h)

theorem grid_sub_fraction_eq_grid (hn : 0 < n) (h : n ≤ N) (i j : Rank n) :
    grid N (embedded h i) (embedded h j) - fraction i*grid N (endpoint h) (embedded h j)
      - fraction j*grid N (embedded h i) (endpoint h) +
      fraction i*fraction j*grid N (endpoint h) (endpoint h) = grid n i j := by
  have hN := hn.trans_le h
  simp only [grid,embedded,endpoint,fraction,min_eq_right (Nat.le_of_lt_succ j.isLt),
    min_eq_left (Nat.le_of_lt_succ i.isLt),min_self]
  field_simp
  ring

theorem kernel_mul_eq_grid (hn : 0 < n) (i j : Rank n) :
    kernel (atRank n i) (atRank n j) * (n:ℝ) = grid n i j := by
  simp only [kernel,atRank,grid,Nat.cast_min]
  rw [min_div_div_right (show (0:ℝ) ≤ n by positivity)]
  field_simp

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {K : UnitTime × ℝ≥0 → Ω → ℝ}

def slice (K : UnitTime × ℝ≥0 → Ω → ℝ) (n : ℕ) (ω : Ω) (k : Rank n) :=
  K (atRank n k,n) ω

theorem centered_project {X : Ω → Rank N → ℝ} (hX : Centered P X (grid N))
    (hn : 0 < n) (h : n ≤ N) :
    Centered P (fun ω => project h (X ω)) (grid n) :=
  (hX.subtract (embedded h) (endpoint h) fraction).congr (fun _ _ => rfl)
      (grid_sub_fraction_eq_grid hn h)

theorem centered_slice [IsProbabilityMeasure P] (hk : ContinuousKiefer P K) (hn : 0 < n) :
    Centered P (slice K n) (grid n) := by
  obtain ⟨hm,_,_,_,hg,h₀,hc⟩ := hk
  have h := (centered_of_process hm hg h₀).reindex (fun i : Rank n => (atRank n i,(n:ℝ≥0)))
  refine h.congr (fun _ _ => rfl) ?_
  intro i j
  rw [hc,min_self,NNReal.coe_natCast]
  exact kernel_mul_eq_grid hn i j

end NonparametricBayes.KieferCoupling
