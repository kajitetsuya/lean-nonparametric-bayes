/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Selection.OracleResidual
public import NonparametricBayes.Selection.OddsLimits

/-! # Separating a wrong model from the oracle witness
GV (2017), Corollary 10.26, p. 302. Use the entropy of just
the wrong model. The witness prior mass, the overall weight
of the wrong model, and its mass near the truth enter separately.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set Real
open scoped ENNReal Topology
namespace NonparametricBayes

theorem weighted_model_ratio_le {a w u : ℝ≥0∞} {t v : ℝ} (ht : t ≤ v)
    (hw : a*layerDecay t ≤ w) (hu : u ≤ a*ENNReal.ofReal (exp v)) :
    u ≤ w * ENNReal.ofReal (exp (2*v)) := by
  refine hu.trans (le_trans ?_ (mul_le_mul' hw le_rfl))
  rw [mul_assoc,layerDecay,← ENNReal.ofReal_mul (exp_pos _).le,← exp_add]
  exact mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal (exp_le_exp.mpr (by linarith)))

theorem inv_witnessBudget_mul_le {a w u : ℝ≥0∞} {t : ℝ}
    (ha : 0 < a) (hf : a ≠ ∞) (hw : a*layerDecay t ≤ w) (ht : w ≠ ∞) :
    (witnessBudget t w)⁻¹*u ≤ 2*(ENNReal.ofReal (exp (3*t))*(u/a)) := by
  have hd : layerDecay t ≠ 0 := (ENNReal.ofReal_pos.mpr (exp_pos _)).ne'
  have hp : 0 < w := lt_of_lt_of_le (ENNReal.mul_pos ha.ne' hd) hw
  rw [inv_witnessBudget_mul_eq hp ht]
  apply mul_le_mul' le_rfl
  apply (mul_le_mul' le_rfl (ENNReal.div_le_div_left hw u)).trans
  rw [div_eq_mul_inv,ENNReal.mul_inv (.inl ha.ne') (.inl hf),layerDecay,
    ← ENNReal.ofReal_inv_of_pos (exp_pos _),exp_neg,inv_inv,div_eq_mul_inv]
  rw [show 3*t = 2*t+t by ring,exp_add,ENNReal.ofReal_mul (exp_pos _).le]
  exact le_of_eq (by ac_rfl)

variable {Θ X Y : Type*} [MeasurableSpace Θ] [MeasurableSpace X]
    {P : Measure X} {Q : Kernel Θ X} {prior : Measure Θ}

/-- The points of the model `S` within loss `w` of the truth. -/
def innerModel (S : Set Θ) (d : Θ → ℝ) (w : ℝ) := {z | z ∈ S ∧ d z ≤ w}

theorem wrong_model_covers {S W : Set Θ} (hs : MeasurableSet S)
    {d : Θ → ℝ} (hd : Measurable d) (e : Θ → Θ → ℝ) (u : Y → Θ → ℝ)
    {n : ℕ} {x t κ E M ξ : ℝ} (hx : 0 < x) (ht : 0 ≤ t) (hv : t ≤ n*x^2)
    (hm : 2 ≤ M) (hE : 0 ≤ E) (hk : E+9 ≤ κ*M^2)
    (hp : prior S ≤ prior W * ENNReal.ofReal (exp (2*(n*x^2))))
    (htri : ∀ y, ∀ a ∈ S, ∀ z ∈ S, e a z ≤ u y a + u y z)
    (hnet : ∀ v ≥ x, ∃ C : Finset Y, (C.card:ℝ) ≤ exp (E*(n*x^2)) ∧
      StrictNet {z | z ∈ S ∧ d z ≤ 2*v} u (min (v/3) (3*ξ*v/4)) C)
    (hT : ∀ v ≥ x, ∀ a ∈ S, v ≤ d a →
      Testable P Q {z | z ∈ S ∧ e a z < ξ*v}
        (layerDecay (n*κ*v^2)) (layerDecay (n*κ*v^2))) :
    ModelCovers P Q prior S W (fun _ : Unit => prior) (fun _ => innerModel S d (M*x))
      (fun _ => S) d e u (fun _ => M*x) (fun _ => 1) (fun _ => E*(n*x^2))
      (fun _ => n*κ) (fun _ => 2*n/M^2) (fun _ => ξ) t t := by
  have hm' : 0 < M := by linarith
  have hmv : 0 < M*x := by positivity
  have ht' := mul_le_mul_of_nonneg_right hk (show 0 ≤ (n:ℝ)*x^2 by positivity)
  refine ⟨?_,hd,fun _ => hs,fun _ => hs.inter (measurableSet_le hd measurable_const),
    ?_,fun _ => hmv,fun _ => zero_lt_one,?_,?_,?_,fun _ => htri,?_,?_⟩
  · ext s h
    simp
  · intro i θ hθ hh
    exact ⟨hθ,le_of_not_gt fun h => hh ⟨hθ,h.le⟩⟩
  · simpa using ENNReal.ofReal_le_ofReal (one_le_exp_iff.mpr ht)
  · intro i
    have he : 2*n/M^2*(M*x)^2 = 2*(n*x^2) := by field_simp
    refine ⟨by positivity,by positivity,?_,?_⟩
    · linarith
    change 3*t+2*t ≤ (n*κ-2*(2*n/M^2))*(M*x)^2
    rw [sub_mul,mul_assoc 2 (2*n/M^2),he]
    linarith [mul_nonneg hE (show 0 ≤ (n:ℝ)*x^2 by positivity)]
  · intro i v hh
    have he : 2*n/M^2*(M*x)^2 = 2*(n*x^2) := by field_simp
    refine (measure_mono (show {z | z ∈ S ∧ d z ≤ v} ⊆ S from fun _ h => h.1)).trans
      (hp.trans (mul_le_mul' le_rfl ?_))
    rw [one_pow,one_mul]
    exact ENNReal.ofReal_le_ofReal (exp_le_exp.mpr (he.symm.trans_le
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hmv.le hh 2) (by positivity))))
  · intro i v hh
    have hi : x ≤ (2/3)*v := by nlinarith
    obtain ⟨C,hN,hc⟩ := hnet _ hi
    refine ⟨C,hN,?_⟩
    intro θ hθ
    obtain ⟨z,hz,hz'⟩ := hc θ ⟨hθ.1,by linarith [hθ.2]⟩
    exact ⟨z,hz,by linarith [(lt_min_iff.mp hz').2]⟩
  intro i v hh a ha he
  have hi : x ≤ v := by nlinarith
  simpa only [inv_one,one_mul,layerDecay,neg_mul] using hT v hi a ha he

end NonparametricBayes
