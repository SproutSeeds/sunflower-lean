module

public import CapGeometry

@[expose] public section

/- A strong binary family lifts to a cap set by independent substitutions of
   possibly different ternary dimensions. Each 1 means marked. -/
open Finset Sunflower
namespace Growth.Cap
variable {I T : Type} [Fintype I] {n : ℕ}

theorem cap_image (A : Finset T) (p : T → Fin n → ZMod 3)
    (h : ∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ A, p a + p b + p c = 0 → a = b ∧ b = c) :
    A.card ≤ capNum n := by
  classical
  have hi : Set.InjOn p ↑A := by
    intro a ha b hb e
    refine (h a ha b hb b hb ?_).1
    rw [e]
    funext i
    exact (show ∀ v : ZMod 3, v+v+v=0 by decide) _
  have hc : IsCapSet (A.image p) := by
    intro x hx y hy z hz hs
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hx
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hy
    obtain ⟨c,hc,rfl⟩ := mem_image.mp hz
    obtain ⟨rfl,rfl⟩ := h a ha b hb c hc hs
    exact ⟨rfl,rfl⟩
  have hh := card_le_capNum hc
  rwa [card_image_of_injOn hi] at hh

def count (p : Pair) (b : Bool) := (p.labels b).toFinset.card

theorem lift (A : Finset T) (f : T → I → Bool) (p : I → Pair) (hd : (∑ i, (p i).dim) = n)
    (h : ∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ A,
      (∀ i, hit (f a i) (f b i) (f c i)) → a = b ∧ b = c) :
    (∑ a ∈ A, ∏ i, count (p i) (f a i)) ≤ capNum n := by
  classical
  let J := Σ i, Fin (p i).dim
  let e : J ≃ Fin n := Fintype.equivFinOfCardEq (by
    unfold J
    rw [Fintype.card_sigma]
    simpa only [Fintype.card_fin] using hd)
  let D (a : T) := Fintype.piFinset fun i => ((p i).labels (f a i)).toFinset
  let g (v : Σ _ : T, I → ℕ) (j : Fin n) := digit (v.2 (e.symm j).1) (e.symm j).2
  have eg (a : T) (v : I → ℕ) (i : I) (j : Fin (p i).dim) :
      g ⟨a,v⟩ (e ⟨i,j⟩) = digit (v i) j := by
    exact congrArg (fun t : J => digit (v t.1) t.2) (e.symm_apply_apply ⟨i,j⟩)
  have size : (A.sigma D).card = ∑ a ∈ A, ∏ i, count (p i) (f a i) := by
    simp only [card_sigma,D,Fintype.card_piFinset,count]
  rw [←size]
  refine cap_image _ g ?_
  rintro ⟨a,u⟩ ha ⟨b,v⟩ hb ⟨c,w⟩ hc hs
  simp only [mem_sigma,D,Fintype.mem_piFinset,List.mem_toFinset] at ha hb hc
  have hl (i : I) : line (p i).dim (u i) (v i) (w i) := by
    intro j
    simpa only [Pi.add_apply,Pi.zero_apply,eg] using congrFun hs (e ⟨i,j⟩)
  obtain ⟨rfl,rfl⟩ := h a ha.1 b hb.1 c hc.1 fun i =>
    (p i).hit_of (ha.2 i) (hb.2 i) (hc.2 i) (hl i)
  have he := fun i => (p i).unique (ha.2 i) (hb.2 i) (hc.2 i) (hl i)
  have eu : u = v := funext fun i => (he i).1
  have ev : v = w := funext fun i => (he i).2
  rw [eu,ev]
  exact ⟨rfl,rfl⟩

end Growth.Cap
#print axioms Growth.Cap.lift
