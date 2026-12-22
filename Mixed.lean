module

public import RankSum
public import Blocks

@[expose] public section

/- Integer bound on a mixed family, including a safe fallback for small
   layers. Every function choosing the parameters is admissible. -/
open Finset Sunflower
noncomputable section
namespace Windows

structure Plan where
  k : ℕ
  t : ℕ
  h : ℕ
  u : ℕ
  c : ℕ
  m : ℕ

def Plan.admissible (p : Plan) (n j : ℕ) : Prop :=
  3*p.k+p.t*p.h = n-j ∧ p.m ≤ j ∧ p.u+p.t*p.c ≤ p.m ∧ p.m ≤ 3*p.u+p.t*p.c+2

instance (p : Plan) (n j : ℕ) : Decidable (p.admissible n j) := by
  unfold Plan.admissible
  infer_instance

def blockLimit (n j : ℕ) (p : Plan) : ℕ :=
  if p.admissible n j then
    min (n.choose j) ⌊3 / ((p.t+1:ℕ) : ℚ) * n.choose j *
      ∑ l ∈ range (p.t+1), ratio p.m (p.k+l*p.h) (p.u+l*p.c)⌋₊
  else n.choose j

variable {α : Type*} [DecidableEq α] [Fintype α]

lemma block_single {F : Finset (Finset α)} (hf : SunflowerFree 3 F) (j : ℕ) (p : Plan) :
    (layer F j).card ≤ blockLimit (Fintype.card α) j p := by
  have hu : ∀ A ∈ layer F j, A.card = j := fun _ h => (mem_filter.mp h).2
  have hb : (layer F j).card ≤ (Fintype.card α).choose j := by
    have hs : layer F j ⊆ powersetCard j univ :=
      fun A h => mem_powersetCard.mpr ⟨subset_univ _, hu A h⟩
    simpa only [card_powersetCard, card_univ] using card_le_card hs
  unfold blockLimit
  split
  · rename_i h
    obtain ⟨hn, hm, hd, hc⟩ := h
    exact le_min hb (Nat.le_floor (block_layer hu (layer_sunflowerFree hf j) hn hm hd hc))
  · exact hb

theorem block_sum {F : Finset (Finset α)} {M : ℕ} (hf : SunflowerFree 3 F)
    (hm : ∀ A ∈ F, A.card ≤ M) (p : ℕ → Plan) :
    F.card ≤ ∑ j ∈ range (M+1), blockLimit (Fintype.card α) j (p j) := by
  rw [card_eq_sum_card_fiberwise (f := Finset.card) (t := range (M+1))
    (fun A h => mem_range.mpr (Nat.lt_succ_of_le (hm A h)))]
  exact sum_le_sum fun j _ => block_single hf j (p j)

/-- No restriction on the set sizes for the full n point problem. -/
theorem block_sp (n : ℕ) (p : ℕ → Plan) :
    sp 3 n ≤ ∑ j ∈ range (n+1), blockLimit n j (p j) := by
  obtain ⟨F,hF,hcard⟩ := exists_card_eq_sp (n := n) (by decide : 1 ≤ 3)
  rw [← hcard]
  simpa only [Fintype.card_fin] using block_sum hF (fun A _ => card_le_univ A) p

/-- Bound with padding, for example n = 3*M. -/
theorem block_padded {F : Finset (Finset α)} {M n : ℕ} (hf : SunflowerFree 3 F)
    (hm : ∀ A ∈ F, A.card ≤ M) (hn : Fintype.card α ≤ n) (p : ℕ → Plan) :
    F.card ≤ ∑ j ∈ range (M+1), blockLimit n j (p j) := by
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card α ≤ Fintype.card (Fin n) by simpa using hn)
  have hb : ∀ B ∈ F.map (mapEmbedding e).toEmbedding, B.card ≤ M := by
    intro B hB
    obtain ⟨A, ha, rfl⟩ := mem_map.mp hB
    change (A.map e).card ≤ M
    rw [card_map]
    exact hm A ha
  simpa only [card_map, Fintype.card_fin] using block_sum (transport hf e) hb p

#print axioms Windows.block_sp
#print axioms Windows.block_padded
end Windows
