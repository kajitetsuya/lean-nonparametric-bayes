/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Testing.Packing

/-! # Two metrics with a cheap cover and many separated alternatives
GV (2017), Theorem 8.19, p. 207, and the external-center problem
in D.5. The parameter type has a truth, an auxiliary center, and leaves.
-/
@[expose] public section
noncomputable section
open Set
open scoped Classical
namespace NonparametricBayes.TwoMetricCounterexample
variable {X : Type*}

/-- The parameter that gives the true law. -/
def origin : Bool ⊕ X := .inl true
def hub : Bool ⊕ X := .inl false

def lossMetric (x y : Bool ⊕ X) : ℝ :=
  if x = y then 0 else if x.isLeft ∧ y.isLeft then 1/2 else 1

/-- The metric used for covers. The auxiliary center `hub` is at distance `1/4` from every leaf,
and all other distinct points are at distance `1/2`. -/
def coverMetric (x y : Bool ⊕ X) : ℝ :=
  if x = y then 0 else if (x = hub ∨ y = hub) ∧ x ≠ origin ∧ y ≠ origin then 1/4 else 1/2

/-- The distance to the truth `origin` in the loss metric. -/
def distance (x : Bool ⊕ X) := lossMetric x origin

def MetricLaws {T : Type*} (d : T → T → ℝ) : Prop :=
  (∀ x y, 0 ≤ d x y) ∧ (∀ x y, d x y = 0 ↔ x = y) ∧
    (∀ x y, d x y = d y x) ∧ ∀ x y z, d x z ≤ d x y + d y z

theorem metricLaws_metric_of_range {T : Type*} {d : T → T → ℝ} {a : ℝ} (ha : 0 < a)
    (hz : ∀ x, d x x = 0) (hs : ∀ x y, d x y = d y x)
    (hb : ∀ x y, x ≠ y → d x y ∈ Icc a (2*a)) : MetricLaws d := by
  have hn (x y : T) : 0 ≤ d x y := by
    by_cases he : x = y
    · rw [he,hz]
    exact ha.le.trans (hb x y he).1
  refine ⟨hn,?_,hs,?_⟩
  · intro x y
    exact ⟨fun h => by
      by_contra he
      exact (ha.trans_le (hb x y he).1).ne' h,fun h => by rw [h,hz]⟩
  intro x y z
  by_cases hx : x = y
  · rw [hx,hz,zero_add]
  by_cases hy : y = z
  · rw [hy,hz,add_zero]
  by_cases he : x = z
  · rw [he,hz]; exact add_nonneg (hn _ _) (hn _ _)
  linarith [(hb x z he).2,(hb x y hx).1,(hb y z hy).1]

theorem metricLaws_lossMetric : MetricLaws (lossMetric (X := X)) := by
  refine metricLaws_metric_of_range (by norm_num : (0:ℝ)<1/2) (by simp [lossMetric]) ?_ ?_
  · intro x y
    simp only [lossMetric,eq_comm (a := x) (b := y),and_comm]
  intro x y h
  rw [lossMetric,ite_eq_right h]
  split <;> constructor <;> norm_num

theorem metricLaws_coverMetric : MetricLaws (coverMetric (X := X)) := by
  refine metricLaws_metric_of_range (by norm_num : (0:ℝ)<1/4) (by simp [coverMetric]) ?_ ?_
  · intro x y
    unfold coverMetric
    split_ifs <;> first | rfl | tauto
  intro x y h
  rw [coverMetric,ite_eq_right h]
  split <;> constructor <;> norm_num

@[simp] theorem distance_eq_zero : distance (origin : Bool ⊕ X) = 0 := by
  simp [distance,lossMetric]

@[simp] theorem distance_eq : distance (hub : Bool ⊕ X) = 1/2 := by
  simp [distance,lossMetric,hub,origin]

@[simp] theorem distance_eq_one (x : X) : distance (.inr x) = 1 := by
  simp [distance,lossMetric,origin]

/-- Even the internal covering number is at most two at every scale. -/
theorem exists_cheap_net {r : ℝ} (hr : 0 < r) :
    ∃ F : Finset (Bool ⊕ X), F.card ≤ 2 ∧
      (∀ x ∈ F, distance x < 2*r) ∧
      StrictNet {x | distance x < 2*r} coverMetric (r/2) F := by
  let F : Finset (Bool ⊕ X) := {origin,hub}
  refine ⟨F.filter (fun x => distance x < 2*r),
    (Finset.card_filter_le _ _).trans (by simp [F,origin,hub]),?_,?_⟩
  · exact fun _ hx => (Finset.mem_filter.mp hx).2
  intro x hx
  change distance x < 2*r at hx
  rcases x with b|i
  · refine ⟨.inl b,Finset.mem_filter.mpr ⟨?_,hx⟩,?_⟩
    · cases b <;> simp [F,origin,hub]
    · simpa [coverMetric] using half_pos hr
  rw [distance_eq_one] at hx
  refine ⟨hub,Finset.mem_filter.mpr ⟨by simp [F],?_⟩,?_⟩
  · rw [distance_eq]; linarith
  · simp [coverMetric,hub,origin];linarith

end NonparametricBayes.TwoMetricCounterexample
