/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.GaussianProcess.DepthMultiplier

/-! # Passing from finite codes to a common internal cover
Finocchio and Schmidt-Hieber, arXiv:2105.07410v3, Theorem 2, Lemma 17. A smoothness block can be open at an
integer endpoint. For a finite sample of labels use its own
lower corner. No common minimum of the entire block is needed.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Classical
namespace NonparametricBayes.DeepGaussianProcess

theorem exists_corner {Θ I : Type*} {F : Finset Θ} (hf : F.Nonempty)
    (β : Θ → I → ℝ) (l u : I → ℝ) {h : ℝ}
    (hb : ∀ θ ∈ F, ∀ i, β θ i ∈ Ioc (l i) (u i))
    (hw : ∀ i, u i - l i ≤ h) :
    ∃ x : I → ℝ, (∀ i, x i ∈ Ioc (l i) (u i)) ∧
    ∀ θ ∈ F, ∀ i, x i ≤ β θ i ∧ β θ i ≤ x i + h := by
  let x (i : I) := F.inf' hf fun θ => β θ i
  have hx (i) : x i ∈ Ioc (l i) (u i) := by
    obtain ⟨θ,hθ,he⟩ := Finset.exists_mem_eq_inf' hf (fun θ => β θ i)
    unfold x
    rw [he]
    exact hb θ hθ i
  refine ⟨x,hx,fun θ hθ i => ⟨?_,?_⟩⟩
  · exact Finset.inf'_le (fun θ => β θ i) hθ
  linarith [(hx i).1,(hb θ hθ i).2,hw i]

variable {Θ X : Type*} {q : Θ → X → ℝ} {S : Set Θ} {δ H : ℝ}

def nearby (q : Θ → X → ℝ) (δ : ℝ) (θ η : Θ) : ℝ :=
  if ∀ x, |q θ x-q η x| ≤ 2*δ then 0 else 1

theorem exists_internal_cover (hd : 0 ≤ δ)
    (hn : ∀ F : Finset Θ, (F : Set Θ) ⊆ S →
      ∃ C : Finset (X → ℝ), (C.card:ℝ) ≤ exp H ∧
      ∀ θ ∈ F, ∃ f ∈ C, ∀ x, |q θ x-f x| ≤ δ) :
    ∃ F : Finset Θ, (F : Set Θ) ⊆ S ∧ (F.card:ℝ) ≤ exp H ∧
      ∀ θ ∈ S, ∃ η ∈ F, ∀ x, |q θ x-q η x| ≤ 2*δ := by
  have hb (F : Finset Θ) (hp : IsPacking S (nearby q δ) 1 F) :
      F.card ≤ ⌊exp H⌋₊ := by
    obtain ⟨C,hc,he⟩ := hn F hp.1
    have h (i : ↥F) : ∃ f : ↥C, ∀ x, |q i.val x-f.val x| ≤ δ := by
      obtain ⟨f,hf,hx⟩ := he _ i.property
      exact ⟨⟨f,hf⟩,hx⟩
    choose g hg using h
    have hi : Function.Injective g := by
      intro i j hj
      apply Subtype.ext
      by_contra hn'
      have he' := hp.2 _ i.property _ j.property hn'
      have hf (x) : |q i.val x-q j.val x| ≤ 2*δ := by
        have h₁ := hg i x
        rw [hj] at h₁
        linarith [hg j x,abs_sub_le (q i.val x) ((g j).val x) (q j.val x),
          abs_sub_comm (q j.val x) ((g j).val x)]
      norm_num [nearby,hf] at he'
    exact (show F.card ≤ C.card by simpa using Fintype.card_le_of_injective g hi).trans
      (Nat.le_floor hc)
  obtain ⟨F,hp,hn',hF,_⟩ := exists_packing_net (d := nearby q δ) (r := 1) (S := S)
    (fun θ _ => by simp [nearby,hd]) (fun θ _ η _ => by
      simp only [nearby,abs_sub_comm (q θ _) (q η _)]) hb
  refine ⟨F,hp.1,(Nat.cast_le.mpr hF).trans (Nat.floor_le (exp_pos _).le),?_⟩
  intro θ hθ
  obtain ⟨η,hη,he⟩ := hn' θ hθ
  refine ⟨η,hη,?_⟩
  unfold nearby at he
  split at he
  · rename_i hh
    exact fun x => (abs_sub_comm _ _).trans_le (hh x)
  exact (lt_irrefl _ he).elim

end NonparametricBayes.DeepGaussianProcess
