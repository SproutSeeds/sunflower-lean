module

public import Tails
public import Lubell

@[expose] public section

/- Each color has k private positions, and each block has h positions.
   The cover below is pointwise in the member and the labeling. -/
open Finset Sunflower
noncomputable section
namespace Windows
abbrev Board (k t h : ℕ) := (Fin 3 × Fin k) ⊕ (Fin t × Fin h)
variable {α : Type*} [DecidableEq α] [Fintype α] {k t h : ℕ}

def cells (k h : ℕ) (i : Fin 3) (J : Finset (Fin t)) : Finset (Board k t h) :=
  (({i} : Finset (Fin 3)) ×ˢ (univ : Finset (Fin k))).disjSum
    (J ×ˢ (univ : Finset (Fin h)))

lemma cells_card (i : Fin 3) (J : Finset (Fin t)) :
    (cells k h i J).card = k + J.card*h := by
  simp [cells]

private lemma apart (paint : Fin t → Fin 3) {i j : Fin 3} (hn : i ≠ j) :
    Disjoint (cells k h i (univ.filter fun x => paint x = i))
      (cells k h j (univ.filter fun x => paint x = j)) := by
  rw [disjoint_left]
  rintro (⟨a,b⟩ | ⟨a,b⟩) hu hv <;> simp [cells] at hu hv <;> grind

def test (F : Finset (Finset α)) (A S : Finset α) (d : ℕ) (R : Finset α) : ℕ :=
  if sepDeg (interval F S (A ∪ R)) A ≤ d then 1 else 0

/-- No coloring can miss all three tests at the specified cutoffs. -/
lemma assignment {F : Finset (Finset α)} {j m u c : ℕ} (hu : ∀ A ∈ F, A.card = j)
    (hf : SunflowerFree 3 F) {A S : Finset α} (ha : A ∈ F)
    (hs : S ∈ powersetCard (j-m) A) (hcut : m ≤ 3*u+t*c+2)
    (e : Board k t h ↪ α) (he : univ.map e = univ \ A) (σ : Equiv.Perm (Board k t h)) :
    Hits univ (fun i (J : Finset (Fin t)) =>
       test F A S (u + J.card*c) (((cells k h i J).map σ.toEmbedding).map e)) := by
  intro paint
  let J := fun i => univ.filter fun x => paint x = i
  let R := fun i => ((cells k h i (J i)).map σ.toEmbedding).map e
  have sub (i) : R i ⊆ univ \ A := by
    rw [← he]
    exact map_subset_map.mpr (subset_univ _)
  have dis (i j) (hij : i ≠ j) : Disjoint (R i) (R j) :=
    (disjoint_map _).mpr ((disjoint_map _).mpr (apart paint hij))
  have hb := budget hu hf ha (mem_powersetCard.mp hs).1 (sub 0)
    (subset_sdiff.mpr ⟨sub 1, dis 1 0 (by decide)⟩)
    (subset_sdiff.mpr ⟨subset_sdiff.mpr ⟨sub 2, dis 2 0 (by decide)⟩, dis 2 1 (by decide)⟩)
  rw [hu A ha, (mem_powersetCard.mp hs).2] at hb
  have hj : ((J 0).card + (J 1).card + (J 2).card) * c = t*c := by
    have hsum := card_eq_sum_card_fiberwise (s := univ) (t := univ) (f := paint)
      (fun _ _ => mem_univ _)
    simp only [card_univ, Fintype.card_fin, Fin.sum_univ_succ] at hsum
    rw [add_assoc]
    exact congrArg (· * c) hsum.symm
  simp only [add_mul] at hj
  have hex : ∃ i, sepDeg (interval F S (A ∪ R i)) A ≤ u + (J i).card*c := by
    by_contra! hc
    have h0 := hc 0
    have h1 := hc 1
    have h2 := hc 2
    omega
  obtain ⟨i, hi⟩ := hex
  refine ⟨i, ?_⟩
  change 1 ≤ test F A S (u + (J i).card*c) (R i)
  simp [test, hi]

/-- Label the complement by the private positions and the blocks. -/
lemma board_equiv (A : Finset α) (hN : 3*k+t*h = Fintype.card α - A.card) :
    ∃ e : Board k t h ↪ α, univ.map e = univ \ A := by
  let B := univ \ A
  have hc : Fintype.card (Board k t h) = Fintype.card (↥B) := by
    simp only [Board, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin,
      Fintype.card_coe, B, card_sdiff_of_subset (subset_univ A), card_univ]
    exact hN
  let f := Fintype.equivOfCardEq hc
  let e := f.toEmbedding.trans (Function.Embedding.subtype (· ∈ B))
  refine ⟨e, eq_of_subset_of_card_le ?_ ?_⟩
  · intro a h
    obtain ⟨x, _, rfl⟩ := mem_map.mp h
    exact (f x).property
  · rw [card_map, card_univ, hc, Fintype.card_coe]
end Windows
