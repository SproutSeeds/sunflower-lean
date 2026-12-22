module

public import Tails

@[expose] public section

/- An integer bound for a whole family, allowing distinct choices of
   parameters on different layers. Invalid parameters give the trivial
   bound on that layer, so the method needs no trusted optimizer. -/
open Finset Sunflower
noncomputable section
namespace Windows

structure Choice where
  m : ℕ
  r : ℕ
  s : ℕ
  t : ℕ
  a : ℕ
  b : ℕ
  c : ℕ

def valid (n j : ℕ) (p : Choice) : Prop :=
  p.m ≤ j ∧ p.r+p.s+p.t = n-j ∧ p.a ≤ p.m ∧ p.b ≤ p.m ∧ p.c ≤ p.m ∧
    p.m ≤ p.a+p.b+p.c+2

instance (n j : ℕ) (p : Choice) : Decidable (valid n j p) := by
  unfold valid
  infer_instance

def limit (n j : ℕ) (p : Choice) : ℕ :=
  if valid n j p then
    min (n.choose j) ⌊(n.choose j : ℚ) *
      (ratio p.m p.r p.a + ratio p.m p.s p.b + ratio p.m p.t p.c)⌋₊
  else n.choose j

variable {α : Type*} [DecidableEq α] [Fintype α]

lemma one_layer {F : Finset (Finset α)} (hf : SunflowerFree 3 F) (j : ℕ) (p : Choice) :
    (layer F j).card ≤ limit (Fintype.card α) j p := by
  have hu : ∀ A ∈ layer F j, A.card = j := fun _ h => (mem_filter.mp h).2
  have hb : (layer F j).card ≤ (Fintype.card α).choose j := by
    have hs : layer F j ⊆ powersetCard j univ :=
      fun A h => mem_powersetCard.mpr ⟨subset_univ _, hu A h⟩
    simpa only [card_powersetCard, card_univ] using card_le_card hs
  unfold limit
  split
  · rename_i h
    obtain ⟨hm, hs, ha, hb', hc, hcut⟩ := h
    exact le_min hb (Nat.le_floor (layer_bound hu (layer_sunflowerFree hf j)
      hm hs ha hb' hc hcut))
  · exact hb

theorem rank_sum {F : Finset (Finset α)} {M : ℕ} (hf : SunflowerFree 3 F)
    (hm : ∀ A ∈ F, A.card ≤ M) (p : ℕ → Choice) :
    F.card ≤ ∑ j ∈ range (M+1), limit (Fintype.card α) j (p j) := by
  rw [card_eq_sum_card_fiberwise (f := Finset.card) (t := range (M+1))
    (fun A h => mem_range.mpr (Nat.lt_succ_of_le (hm A h)))]
  exact sum_le_sum fun j _ => one_layer hf j (p j)

omit [Fintype α] in
lemma transport {β : Type*} [DecidableEq β] [Fintype β]
    {F : Finset (Finset α)} (hf : SunflowerFree 3 F) (e : α ↪ β) :
    SunflowerFree 3 (F.map (mapEmbedding e).toEmbedding) := by
  intro X hX hs
  choose Y hy he using fun i => mem_map.mp (hX i)
  have he' : ∀ i, (Y i).map e = X i := he
  obtain ⟨hi, C, hC⟩ := hs
  apply hf Y hy
  constructor
  · intro i j hij
    exact hi (by rw [← he' i, ← he' j, hij])
  · refine ⟨Y 0 ∩ Y 1, fun i j hij => ?_⟩
    apply Finset.map_injective e
    rw [Finset.map_inter, Finset.map_inter, he' i, he' j, he' 0, he' 1,
      hC i j hij, hC 0 1 (by decide)]

/-- Padding by unused points does not change the family. In particular n
    may be 3*M if the actual ground size is at most 3*M. -/
theorem padded_bound {F : Finset (Finset α)} {M n : ℕ} (hf : SunflowerFree 3 F)
    (hm : ∀ A ∈ F, A.card ≤ M) (hn : Fintype.card α ≤ n) (p : ℕ → Choice) :
    F.card ≤ ∑ j ∈ range (M+1), limit n j (p j) := by
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card α ≤ Fintype.card (Fin n) by simpa using hn)
  have hb : ∀ B ∈ F.map (mapEmbedding e).toEmbedding, B.card ≤ M := by
    intro B hB
    obtain ⟨A, ha, rfl⟩ := mem_map.mp hB
    change (A.map e).card ≤ M
    rw [card_map]
    exact hm A ha
  simpa only [card_map, Fintype.card_fin] using rank_sum (transport hf e) hb p

#print axioms Windows.padded_bound
end Windows
