module

public import Parity

@[expose] public section

open Finset
namespace Growth.Parity

/-- Coordinates of a block, with the length and three counts specified. -/
structure Layout (L : List ℕ) (m : ℕ) (cost : Tag → ℕ) where
  Space : Type
  finite : Fintype Space
  inner : Block L Space
  length : @Fintype.card Space finite = m
  size : count inner = cost

attribute [instance] Layout.finite

variable {I T : Type} {L : List ℕ} [Fintype I] {m : I → ℕ} {cost : I → Tag → ℕ}

noncomputable section
open Classical

variable (u : ∀ i, Layout L (m i) (cost i))

abbrev domain := Σ i, (u i).Space

private def glue (w : ∀ i, (u i).Space → ℕ) (a : domain u) : ℕ := w a.1 a.2

omit [Fintype I] in
private lemma glue_inj : Function.Injective (glue u) := by
  intro v w h
  exact funext fun i => funext fun j => congrFun h ⟨i,j⟩

private def fillings (f : I → Tag) : Finset (domain u → ℕ) :=
  (Fintype.piFinset (fun i => (u i).inner.words (f i))).image (glue u)

private lemma mem_fill {f : I → Tag} {x} (h : x ∈ fillings u f) (i : I) :
    (fun j => x ⟨i,j⟩) ∈ (u i).inner.words (f i) := by
  obtain ⟨v,hv,rfl⟩ := mem_image.mp h
  exact Fintype.mem_piFinset.mp hv i

private lemma card_fill (f : I → Tag) :
    (fillings u f).card = ∏ i, cost i (f i) := by
  rw [fillings,card_image_of_injective _ (glue_inj u),Fintype.card_piFinset]
  exact prod_congr rfl fun i _ => congrFun (u i).size (f i)

theorem domain_size : Fintype.card (domain u) = ∑ i, m i := by
  unfold domain
  rw [Fintype.card_sigma]
  exact sum_congr rfl fun i _ => (u i).length

/-- Each symbol of an outer word is replaced by an independent inner block.
    All three symbols and different block lengths are permitted. -/
theorem expand (A : Finset T) (f : T → I → Tag)
    (hs : ∀ x ∈ A, ∀ y ∈ A, ∀ z ∈ A,
      (∀ i, ok (f x i) (f y i) (f z i)) → x = y ∧ y = z) :
    UnitPack (domain u) L (∑ a ∈ A, ∏ i, (cost i (f a i) : ℝ)) := by
  let F := fun a => fillings u (f a)
  have eq : ∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ A, ∀ x ∈ F a, ∀ y ∈ F b, ∀ z ∈ F c,
      (∀ i, sf (x i) (y i) (z i)) → (a = b ∧ b = c) ∧ (x = y ∧ y = z) := by
    intro a ha b hb c hc x hx y hy z hz hf
    have hg := fun i => (u i).inner.sync _ _ _ _ (mem_fill u hx i) _ (mem_fill u hy i) _
        (mem_fill u hz i) fun j => hf ⟨i,j⟩
    obtain ⟨rfl,rfl⟩ := hs a ha b hb c hc (fun i => (hg i).1)
    have he := fun i => (hg i).2 rfl rfl
    exact ⟨⟨rfl,rfl⟩,funext fun i => congrFun (he i.1).1 i.2,
      funext fun i => congrFun (he i.1).2 i.2⟩
  have hd : (↑A : Set T).PairwiseDisjoint F := by
    intro a ha b hb hn
    exact disjoint_left.mpr fun _ hx hy =>
      hn (eq a ha b hb b hb _ hx _ hy _ hy fun _ => sf_diag _).1.1
  refine ⟨A.biUnion F,?_,?_,?_⟩
  · intro x hx i
    obtain ⟨_,_,h⟩ := mem_biUnion.mp hx
    exact (u i.1).inner.allowed _ _ (mem_fill u h i.1) i.2
  · intro x hx y hy z hz h
    obtain ⟨a,ha,hx'⟩ := mem_biUnion.mp hx
    obtain ⟨b,hb,hy'⟩ := mem_biUnion.mp hy
    obtain ⟨c,hc,hz'⟩ := mem_biUnion.mp hz
    exact (eq a ha b hb c hc _ hx' _ hy' _ hz' h).2
  rw [card_biUnion hd,Nat.cast_sum]
  exact sum_le_sum fun a _ => by rw [show (F a).card = _ from card_fill u (f a),Nat.cast_prod]

end
end Growth.Parity
#print axioms Growth.Parity.expand
