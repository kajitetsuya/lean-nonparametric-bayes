/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.PolyaTree.BaseFlow
public import NonparametricBayes.PolyaTree.PathRisk
public import NonparametricBayes.PolyaTree.WindowLikelihood

/-! # Posterior risk of a split with unequal shapes
An extension of the setting of GV (2017), §3.7, pp. 49–50 and Theorem 7.16, pp. 175–176, which has equal shapes on each level. The two shapes at a node may differ from each other and between the nodes of one level. We assume a lower bound `r n` on their sum on level `n` with summable reciprocals, and shares of at least one `δ > 0`. These conditions are sufficient, and we do not claim that they are necessary.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology
namespace NonparametricBayes

/-- Shapes whose sum is at least `r n` on level `n`, where the reciprocals of `r` are summable, and whose shares are at least `δ`. -/
structure BalancedShapes (a : List Bool → Bool → ℝ≥0) (r : ℕ → ℝ≥0) (δ : ℝ≥0) : Prop where
  share_pos : 0 < δ
  floor_pos : ∀ n, 0 < r n
  summable : Summable (fun n => (r n:ℝ)⁻¹)
  floor : ∀ l, r l.length ≤ ∑ i, a l i
  share : ∀ l i, δ*∑ j, a l j ≤ a l i

variable {a : List Bool → Bool → ℝ≥0} {r : ℕ → ℝ≥0} {δ : ℝ≥0}

theorem BalancedShapes.pos (h : BalancedShapes a r δ) (l : List Bool) (i : Bool) : 0 < a l i :=
  lt_of_lt_of_le (mul_pos h.share_pos ((h.floor_pos _).trans_le (h.floor l))) (h.share l i)

def shapeSize (a : List Bool → Bool → ℝ≥0) (l : List Bool) : ℝ := ((∑ i, a l i : ℝ≥0):ℝ)

/-- The prior mean of the split at a node. -/
def shapeMean (a : List Bool → Bool → ℝ≥0) (l : List Bool) : ℝ := a l false/shapeSize a l

theorem shapeSize_eq (a : List Bool → Bool → ℝ≥0) (l : List Bool) : shapeSize a l = a l false+a l true := by
  simp [shapeSize,add_comm]

theorem BalancedShapes.size_pos (h : BalancedShapes a r δ) (l : List Bool) : 0 < shapeSize a l := by
  have h1 : 0 < (a l false:ℝ) := by exact_mod_cast h.pos l false
  have h2 : 0 < (a l true:ℝ) := by exact_mod_cast h.pos l true
  rw [shapeSize_eq]
  positivity

theorem BalancedShapes.mean_mem (h : BalancedShapes a r δ) (l : List Bool) : shapeMean a l ∈ Icc (δ:ℝ) (1-δ) := by
  have hs := h.size_pos l
  have h1 : (δ:ℝ)*shapeSize a l ≤ a l false := by exact_mod_cast h.share l false
  have h2 : (δ:ℝ)*shapeSize a l ≤ a l true := by exact_mod_cast h.share l true
  refine ⟨(le_div_iff₀ hs).mpr h1,(div_le_iff₀ hs).mpr ?_⟩
  linarith [shapeSize_eq a l]

variable {Ω : Type*} [MeasurableSpace Ω] {V : Measure Ω} {z : Ω → Bool → ℝ}

theorem sum_eq_shapeSize {n : ℕ} (a : List Bool → Bool → ℝ≥0) (y : TreeData n) (l : List Bool) :
    ((∑ i, updatedNodeShape a y l i : ℝ≥0):ℝ) = shapeSize a l+visits y l := by
  rw [Fintype.sum_bool,shapeSize_eq]
  simp only [updatedNodeShape,NNReal.coe_add,NNReal.coe_natCast,count_routedLabels_eq_visits]
  linarith [visits_add y l]

theorem unequal_risk_le {n : ℕ} {y : TreeData n} {l : List Bool} (h : BalancedShapes a r δ)
    (hz : Measurable z)
    (hV : V.map z = dirichletLaw (updatedNodeShape a y l)) (t : ℝ) :
    splitRisk V t (fun u => z u false) ≤
      (t-((a l false:ℝ)+visits y (false::l))/(shapeSize a l+visits y l))^2+1/(shapeSize a l+visits y l) := by
  have hu : 0 < updatedNodeShape a y l false := by
    have := h.pos l false
    unfold updatedNodeShape
    positivity
  have he := dirichlet_coordinate_risk_le (a := updatedNodeShape a y l) ⟨false,hu⟩ false t
  dsimp only at he
  rw [sum_eq_shapeSize,splitRisk,← hV,
      integral_map hz.aemeasurable (show Measurable (fun p : Bool → ℝ => (t-p false)^2) by
      fun_prop).aestronglyMeasurable] at he
  simpa only
      [splitRisk,updatedNodeShape,NNReal.coe_add,NNReal.coe_natCast,count_routedLabels_eq_visits]
        using he

variable {P : Measure (ℕ → Bool)} [IsProbabilityMeasure P]

def halfFloor (r : ℕ → ℝ≥0) (n : ℕ) : ℝ≥0 := r n/2

omit [IsProbabilityMeasure P] in
theorem unequal_le (P : Measure (ℕ → Bool)) {x : ℕ → ℕ → Bool} {n : ℕ} {l : List Bool}
    (h : BalancedShapes a r δ) (hz : Measurable z)
    (hV : V.map z = dirichletLaw (updatedNodeShape a (prefixSample n x) l)) :
    let w := splitInverseSize (halfFloor r) x n l
    let f := splitFluctuation P (halfFloor r) x n l
    let d := binaryTransition P l-shapeMean a l
    splitRisk V (binaryTransition P l) (fun u => z u false) ≤ 2*(shapeSize a l*d*w)^2+2*f^2+w ∧
      splitRisk V (binaryTransition P l) (fun u => z u false) ≤ 2*d^2+2*f^2+w := by
  intro w f d
  let S := shapeSize a l
  let N := visits (prefixSample n x) l
  let N₀ := visits (prefixSample n x) (false::l)
  let t := binaryTransition P l
  have hS : 0 < S := h.size_pos l
  have hN : 0 ≤ N := visits_nonneg _ _
  have hr : 0 < (r l.length:ℝ) := by exact_mod_cast h.floor_pos _
  have hrS : (r l.length:ℝ) ≤ S := by exact_mod_cast h.floor l
  have h2 : 2*((halfFloor r l.length:ℝ≥0):ℝ) = r l.length := by simp [halfFloor]; ring
  have hw : w = 1/(r l.length+N) := by unfold w splitInverseSize; rw [h2]
  have hf : f = (N₀-t*N)*w := by
    unfold f
    rw [splitFluctuation,regularized_split_eq,h2,hw,mul_one_div]
  have hv : 1/(S+N) ≤ w := by
    rw [hw]
    exact one_div_le_one_div_of_le (by positivity) (by linarith)
  have hv₀ : 0 ≤ 1/(S+N) := by positivity
  have he : t-((a l false:ℝ)+N₀)/(S+N) = S*d*(1/(S+N))-(N₀-t*N)*(1/(S+N)) := by
    have hm : S*shapeMean a l = a l false := mul_div_cancel₀ _ hS.ne'
    have : S+N ≠ 0 := by positivity
    rw [show S*d = S*t-a l false by unfold d; rw [mul_sub,hm]]
    field_simp
    ring
  have hb := unequal_risk_le h hz hV t
  change _ ≤ (t-((a l false:ℝ)+N₀)/(S+N))^2+1/(S+N) at hb
  rw [he] at hb
  have hq (c : ℝ) : (c*(1/(S+N)))^2 ≤ (c*w)^2 := by
    rw [mul_pow,mul_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hv₀ hv 2) (sq_nonneg _)
  have h3 := hq (S*d)
  have h4 := hq (N₀-t*N)
  rw [← hf] at h4
  have h5 := sq_nonneg (S*d*(1/(S+N))+(N₀-t*N)*(1/(S+N)))
  have h6 : (S*d*(1/(S+N)))^2 ≤ d^2 := by
    have hh : S*(1/(S+N)) ≤ 1 := by
      rw [mul_one_div,div_le_one (by positivity)]
      linarith
    rw [show S*d*(1/(S+N)) = S*(1/(S+N))*d by ring,mul_pow]
    exact mul_le_of_le_one_left (sq_nonneg _) (pow_le_one₀ (by positivity) hh)
  change _ ≤ 2*(S*d*w)^2+2*f^2+w ∧ _
  constructor <;> nlinarith

/-- Pathwise concentration in total variation from the marginal posterior laws of the splits. -/
theorem ae_tendsto_measure_setOf_le_tvDist_of_unequal_updates {B : Measure (ℕ → Bool)}
    [IsProbabilityMeasure B] (h : BalancedShapes a r δ)
    (hp : P ≪ B) (hB : BinaryFlow (binaryMass B) (shapeMean a))
    (Q : Ω → Measure (ℕ → Bool)) [∀ x, IsProbabilityMeasure (Q x)]
    {z : List Bool → Ω → Bool → ℝ} (hm : ∀ l, Measurable (z l))
    (V : ∀ n : ℕ, (Fin n → ℕ → Bool) → Measure Ω) [∀ n y, IsProbabilityMeasure (V n y)]
    (hu : ∀ n y, (∀ᵐ u ∂V n y, BinaryFlow (binaryMass (Q u)) (fun l => z l u false)) ∧
      ∀ l, (V n y).map (z l) = dirichletLaw (updatedNodeShape a y l)) :
    ∀ᵐ x ∂Measure.infinitePi (fun _ : ℕ => P), ∀ ε > 0,
      Tendsto (fun n => V n (prefixSample n x) {u | ε ≤ tvDist P (Q u)}) atTop (𝓝 0) := by
  let b := halfFloor r
  have hb (j) : 0 < (b j:ℝ) := by
    have : 0 < (r j:ℝ) := by exact_mod_cast h.floor_pos j
    simp only [b,halfFloor,NNReal.coe_div,NNReal.coe_ofNat]
    positivity
  have hs : Summable (fun j => (b j:ℝ)⁻¹) := by
    refine (h.summable.mul_left 2).congr fun j => ?_
    change _ = (((r j/2:ℝ≥0)):ℝ)⁻¹
    rw [NNReal.coe_div,NNReal.coe_ofNat,inv_div,div_eq_mul_inv]
  have ht : ∀ᵐ x ∂Measure.infinitePi (fun _ : ℕ => P), ∀ l, 0 < binaryMass P l →
      Tendsto (fun n => splitFluctuation P b x n l) atTop (𝓝 0) ∧
      Tendsto (fun n => splitInverseSize b x n l) atTop (𝓝 0) := by
    refine ae_all_iff.mpr fun l => ?_
    by_cases hl : 0 < binaryMass P l
    · exact (split_sampling_limit hl b).mono fun _ hx _ => hx
    exact ae_of_all _ fun _ hn => (hl hn).elim
  filter_upwards [ht,nodeEnvelope_summable P hb hs] with x ht' he
  let e := fun l => 2*nodeEnvelope P (fun j => b j) x l+(b l.length:ℝ)⁻¹
  have hen (l) : 0 ≤ e l :=
    add_nonneg (mul_nonneg (by norm_num) (nodeEnvelope_nonneg P hb x l)) (inv_nonneg.mpr (hb _).le)
  refine tv_consistency_base hp hB (δ := δ) (by exact_mod_cast h.share_pos) h.mean_mem Q
    (V := fun n => V n (prefixSample n x)) (u := fun y l => z l y false)
    (fun l => (measurable_pi_apply false).comp (hm l)) (fun n => (hu n _).1) ?_ (C := 2) ?_ hen
    (summable_levelCharge hs (binaryFlow_binaryMass P) he)
  · intro l hl
    obtain ⟨h1,h2⟩ := ht' l hl
    have hh := ((((h2.const_mul (shapeSize a l*(binaryTransition P l-shapeMean a l))).pow 2).const_mul 2).add
      ((h1.pow 2).const_mul 2)).add h2
    simp only [mul_zero,zero_pow (by decide : 2 ≠ 0),add_zero] at hh
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hh
      (fun _ => integral_nonneg fun _ => sq_nonneg _) (fun n =>
        (unequal_le P h (hm l) ((hu n _).2 l)).1)
  intro n l _
  refine (unequal_le P h (hm l) ((hu n _).2 l)).2.trans ?_
  have hf : splitFluctuation P b x n l^2 ≤ nodeEnvelope P (fun j => b j) x l :=
    (ratioEnvelope_bound (visitError_le (A := binaryCell l) (B := binaryCell (false::l))
      (by rw [binaryCell_cons];exact inter_subset_left) ((binaryFlow_binaryMass P).2 l).2.1) (hb _)
        x).2 n
  have hv := visits_nonneg (prefixSample n x) l
  have hi : splitInverseSize b x n l ≤ (b l.length:ℝ)⁻¹ := by
    rw [splitInverseSize,inv_eq_one_div]
    exact one_div_le_one_div_of_le (hb _) (by linarith [hb l.length])
  change _+2*splitFluctuation P b x n l^2+splitInverseSize b x n l ≤ _
  unfold e
  linarith

end NonparametricBayes
end
