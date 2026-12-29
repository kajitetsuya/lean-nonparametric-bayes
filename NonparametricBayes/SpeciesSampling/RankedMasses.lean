/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Data.Fintype.Order
public import Mathlib.Order.ConditionallyCompleteLattice.Finset
public import Mathlib.Topology.MetricSpace.Pseudo.Defs
public import Mathlib.Data.Finset.Preimage

/-! # Ranked masses
The masses of the points of a set, in decreasing order. The mass with index `j` is larger than a nonnegative number `t` if and only if more than `j` points have a mass larger than `t`. This order is stable under uniform perturbations, and ignores points without mass. It describes the block sizes in Ghosal and van der Vaart (2017), Theorem 14.7, p. 440.
-/
@[expose] public section
noncomputable section
open Set Filter
open scoped Topology
namespace NonparametricBayes.RankedMasses

variable {ι κ : Type*}

/-- The mass with index `j` in decreasing order, starting from index zero. The masses should be nonnegative and bounded. The value is zero if there are at most `j` points. -/
def ranked (w : ι → ℝ) (j : ℕ) : ℝ := ⨆ F : {F : Finset ι // F.card = j+1}, ⨅ i : F.1, w i

theorem nonempty_of_card {j : ℕ} (F : {F : Finset ι // F.card = j+1}) : Nonempty F.1 :=
  (Finset.card_pos.mp (by rw [F.2]; exact j.succ_pos)).to_subtype

variable {w : ι → ℝ} {C : ℝ}

theorem ranked_nonneg (h₀ : ∀ i, 0 ≤ w i) (j : ℕ) : 0 ≤ ranked w j := Real.iSup_nonneg fun _ => Real.iInf_nonneg fun i => h₀ i

theorem ranked_le (h₀ : ∀ i, 0 ≤ w i) (hC : ∀ i, w i ≤ C) (hC₀ : 0 ≤ C) (j : ℕ) : ranked w j ≤ C := by
  refine Real.iSup_le (fun F => ?_) hC₀
  obtain ⟨i⟩ := nonempty_of_card F
  exact (ciInf_le ⟨0,by rintro _ ⟨i,rfl⟩; exact h₀ i⟩ i).trans (hC i)

/-- The mass with index `j` exceeds a nonnegative number if and only if more than `j` points have a mass that exceeds this number. -/
theorem lt_ranked_iff (h₀ : ∀ i, 0 ≤ w i) (hC : ∀ i, w i ≤ C) {t : ℝ} (ht : 0 ≤ t) {j : ℕ} :
    t < ranked w j ↔ ∃ F : Finset ι, F.card = j+1 ∧ ∀ i ∈ F, t < w i := by
  constructor
  · intro h
    have hne : Nonempty {F : Finset ι // F.card = j+1} := by
      by_contra hn
      rw [not_nonempty_iff] at hn
      rw [ranked,Real.iSup_of_isEmpty] at h
      exact absurd h ht.not_gt
    obtain ⟨F,hF⟩ := exists_lt_of_lt_ciSup h
    exact ⟨F.1,F.2,fun i hi => hF.trans_le (ciInf_le ⟨0,by rintro _ ⟨i,rfl⟩; exact h₀ i⟩ (⟨i,hi⟩ : F.1))⟩
  · rintro ⟨F,hF,h⟩
    let F' : {F : Finset ι // F.card = j+1} := ⟨F,hF⟩
    have := nonempty_of_card F'
    obtain ⟨i,hi⟩ := exists_eq_ciInf_of_finite (f := fun i : F'.1 => w i)
    have hb : BddAbove (range fun F : {F : Finset ι // F.card = j+1} => ⨅ i : F.1, w i) := by
      refine ⟨C,?_⟩
      rintro _ ⟨G,rfl⟩
      obtain ⟨k⟩ := nonempty_of_card G
      exact (ciInf_le ⟨0,by rintro _ ⟨i,rfl⟩; exact h₀ i⟩ k).trans (hC k)
    exact ((h i i.2).trans_eq hi).trans_le (le_ciSup hb F')

theorem eq_of_thresholds {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : ∀ t, 0 ≤ t → (t < a ↔ t < b)) : a = b :=
  le_antisymm (le_of_not_gt fun k => lt_irrefl b ((h b hb).mp k)) (le_of_not_gt fun k => lt_irrefl a ((h a ha).mpr k))

/-- The ranked masses decrease. -/
theorem ranked_antitone (h₀ : ∀ i, 0 ≤ w i) (hC : ∀ i, w i ≤ C) : Antitone (ranked w) := by
  refine antitone_nat_of_succ_le fun j => le_of_not_gt fun h => ?_
  obtain ⟨F,hF,h'⟩ := (lt_ranked_iff h₀ hC (ranked_nonneg h₀ j)).mp h
  obtain ⟨G,hG,hc⟩ := Finset.exists_subset_card_eq (show j+1 ≤ F.card by omega)
  exact lt_irrefl _ ((lt_ranked_iff h₀ hC (ranked_nonneg h₀ j)).mpr ⟨G,hc,fun i hi => h' i (hG hi)⟩)

/-- A uniform bound on the change of the masses bounds the change of the ranked masses. -/
theorem abs_ranked_le {v : ι → ℝ} (hw₀ : ∀ i, 0 ≤ w i) (hw : ∀ i, w i ≤ C) (hv₀ : ∀ i, 0 ≤ v i)
    (hv : ∀ i, v i ≤ C) {ε : ℝ} (hε : 0 ≤ ε)
    (h : ∀ i, abs (w i-v i) ≤ ε) (j : ℕ) : abs (ranked w j-ranked v j) ≤ ε := by
  have key {a b : ι → ℝ} (ha₀ : ∀ i, 0 ≤ a i) (ha : ∀ i, a i ≤ C) (hb₀ : ∀ i, 0 ≤ b i) (hb : ∀ i, b i ≤ C) (h : ∀ i, a i-b i ≤ ε) :
      ranked a j-ranked b j ≤ ε := by
    refine le_of_not_gt fun hn => ?_
    have h₁ : ranked b j+ε < ranked a j := by linarith
    obtain ⟨F,hF,hF'⟩ := (lt_ranked_iff ha₀ ha (add_nonneg (ranked_nonneg hb₀ j) hε)).mp h₁
    refine lt_irrefl _ ((lt_ranked_iff hb₀ hb (ranked_nonneg hb₀ j)).mpr ⟨F,hF,fun i hi => ?_⟩)
    have h₂ := hF' i hi
    have h₃ := h i
    linarith
  exact abs_sub_le_iff.mpr ⟨key hw₀ hw hv₀ hv fun i => (le_abs_self _).trans (h i),
    key hv₀ hv hw₀ hw fun i => (le_abs_self _).trans ((abs_sub_comm _ _).trans_le (h i))⟩

/-- Points without mass do not change the ranked masses. -/
theorem ranked_embedding_eq {v : κ → ℝ} {e : ι → κ} (he : Function.Injective e) (hv₀ : ∀ k, 0 ≤ v k)
    (hv : ∀ k, v k ≤ C) (h₀ : ∀ k, k ∉ range e → v k = 0) (j : ℕ) :
    ranked (v ∘ e) j = ranked v j := by
  refine eq_of_thresholds (ranked_nonneg (fun i => hv₀ (e i)) j) (ranked_nonneg hv₀ j) fun t ht => ?_
  rw [lt_ranked_iff (w := v ∘ e) (fun i => hv₀ (e i)) (fun i => hv (e i)) ht,lt_ranked_iff hv₀ hv ht]
  constructor
  · rintro ⟨F,hF,h⟩
    refine ⟨F.map ⟨e,he⟩,by rw [Finset.card_map,hF],fun k hk => ?_⟩
    obtain ⟨i,hi,rfl⟩ := Finset.mem_map.mp hk
    exact h i hi
  · rintro ⟨F,hF,h⟩
    have hr (k : κ) (hk : k ∈ F) : k ∈ range e := by
      by_contra hn
      exact absurd (h k hk) (by rw [h₀ k hn]; exact ht.not_gt)
    refine ⟨F.preimage e he.injOn,?_,fun i hi => h (e i) (Finset.mem_preimage.mp hi)⟩
    classical
    rw [← hF,Finset.card_preimage]
    exact congrArg Finset.card (Finset.filter_true_of_mem hr)

theorem ranked_smul {c : ℝ} (hc : 0 < c) (h₀ : ∀ i, 0 ≤ w i) (hC : ∀ i, w i ≤ C) (j : ℕ) : ranked (fun i => c*w i) j = c*ranked w j := by
  have h₁ (i : ι) : 0 ≤ c*w i := mul_nonneg hc.le (h₀ i)
  refine eq_of_thresholds (ranked_nonneg h₁ j) (mul_nonneg hc.le (ranked_nonneg h₀ j)) fun t ht => ?_
  rw [lt_ranked_iff h₁ (fun i => mul_le_mul_of_nonneg_left (hC i) hc.le) ht,← div_lt_iff₀' hc,lt_ranked_iff h₀ hC (div_nonneg ht hc.le)]
  simp only [div_lt_iff₀' hc]

/-- Uniform convergence of masses gives convergence of the ranked masses. -/
theorem ranked_tendsto {β : Type*} {l : Filter β} {a : β → ι → ℝ} (ha₀ : ∀ n i, 0 ≤ a n i) (ha : ∀ n i, a n i ≤ C) (hw₀ : ∀ i, 0 ≤ w i) (hw : ∀ i, w i ≤ C)
    (h : ∀ ε, 0 < ε → ∀ᶠ n in l, ∀ i, abs (a n i-w i) ≤ ε) (j : ℕ) : Tendsto (fun n => ranked (a n) j) l (𝓝 (ranked w j)) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  filter_upwards [h (ε/2) (half_pos hε)] with n hn
  exact (abs_ranked_le (ha₀ n) (ha n) hw₀ hw (half_pos hε).le hn j).trans_lt (half_lt_self hε)

end NonparametricBayes.RankedMasses
