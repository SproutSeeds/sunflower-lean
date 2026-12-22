module

public import Sunflower

@[expose] public section

/- Averaging a fixed subset under all permutations gives the uniform slice. -/
open Finset
noncomputable section
namespace Windows

private lemma perm_total {W α : Type*} [Fintype W] [DecidableEq W]
    (e : W ↪ α) (T : Finset W) (f : Finset α → ℕ) :
    (∑ σ : Equiv.Perm W, f ((T.map σ.toEmbedding).map e)) *
      (Fintype.card W).choose T.card =
    Fintype.card (Equiv.Perm W) * ∑ R ∈ powersetCard T.card (univ.map e), f R := by
  let g : Finset W → ℕ := fun U => f (U.map e)
  let P := powersetCard T.card (univ : Finset W)
  have orbit (U : Finset W) (hU : U ∈ P) :
      (∑ σ : Equiv.Perm W, g (U.map σ.toEmbedding)) =
      ∑ σ : Equiv.Perm W, g (T.map σ.toEmbedding) := by
    obtain ⟨τ, hτ⟩ := Equiv.Perm.exists_map_finset_eq T U (mem_powersetCard.mp hU).2.symm
    rw [← hτ]
    simp_rw [map_map]
    exact Equiv.sum_comp (Equiv.mulRight τ) (fun σ : Equiv.Perm W => g (T.map σ.toEmbedding))
  have slice (σ : Equiv.Perm W) :
      (∑ U ∈ P, g (U.map σ.toEmbedding)) = ∑ U ∈ P, g U := by
    have h := congrArg (fun C : Finset (Finset W) => ∑ U ∈ C, g U)
      (powersetCard_map σ.toEmbedding T.card (univ : Finset W))
    simp only [map_univ_equiv, sum_map] at h
    exact h.symm
  rw [powersetCard_map, sum_map]
  change (∑ σ : Equiv.Perm W, g (T.map σ.toEmbedding)) *
    (Fintype.card W).choose T.card = Fintype.card (Equiv.Perm W) * ∑ U ∈ P, g U
  calc
    _ = ∑ _U ∈ P, ∑ σ : Equiv.Perm W, g (T.map σ.toEmbedding) := by
      rw [sum_const, smul_eq_mul, mul_comm]
      simp only [P, card_powersetCard, card_univ]
    _ = ∑ U ∈ P, ∑ σ : Equiv.Perm W, g (U.map σ.toEmbedding) :=
      sum_congr rfl fun U hU => (orbit U hU).symm
    _ = _ := by
      rw [sum_comm]
      simp_rw [slice]
      rw [sum_const, smul_eq_mul, card_univ]

lemma perm_average {W α : Type*} [Fintype W] [DecidableEq W] [DecidableEq α]
    (e : W ↪ α) (T : Finset W) (f : Finset α → ℕ) :
    (∑ σ : Equiv.Perm W, (f ((T.map σ.toEmbedding).map e) : ℚ)) =
    (Fintype.card (Equiv.Perm W) : ℚ) *
      ((∑ R ∈ powersetCard T.card (univ.map e), f R : ℕ) : ℚ) /
      (Fintype.card W).choose T.card := by
  have h : (((Fintype.card W).choose T.card : ℕ) : ℚ) ≠ 0 := by
    exact_mod_cast (Nat.choose_pos (card_le_univ T)).ne'
  rw [eq_div_iff h]
  exact_mod_cast perm_total e T f

#print axioms Windows.perm_average
end Windows
