module

public import Join
public import Search

@[expose] public section

namespace Growth.Parity
open Tag Finset

structure Seed (A B C : List ℕ) : Prop where
  even : Alone A
  odd : Alone B
  mark : Alone C
  even_odd : apart A A B
  odd_even : apart B B A
  even_mark : apart A A C
  odd_mark : apart B B C

def box (A B C : List ℕ) : Tag → List ℕ
  | even => A
  | odd => B
  | mark => C

variable {A B C : List ℕ}

lemma Seed.flat (h : Seed A B C) (a : Tag) : Alone (box A B C a) := by
  cases a
  · exact h.even
  · exact h.odd
  · exact h.mark

lemma Seed.compat (h : Seed A B C) (a b c : Tag) (x y z : ℕ)
    (hx : x ∈ box A B C a) (hy : y ∈ box A B C b) (hz : z ∈ box A B C c)
    (hf : sf x y z) : ok a b c := by
  by_contra hn
  suffices apart (box A B C a) (box A B C b) (box A B C c) from this x hx y hy z hz hf
  cases a <;> cases b <;> cases c <;> try exact (hn (by decide)).elim
  all_goals first
    | exact h.even_odd
    | exact h.even_odd.cycle
    | exact h.even_odd.cycle.cycle
    | exact h.odd_even
    | exact h.odd_even.cycle
    | exact h.odd_even.cycle.cycle
    | exact h.even_mark
    | exact h.even_mark.cycle
    | exact h.even_mark.cycle.cycle
    | exact h.odd_mark
    | exact h.odd_mark.cycle
    | exact h.odd_mark.cycle.cycle

def single (h : Seed A B C) : Block (A ++ B ++ C) Unit where
  words a := (box A B C a).toFinset.image (fun n _ => n)
  allowed := by
    intro a x hx _
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hx
    cases a <;> simp only [box,List.mem_toFinset] at hu <;> simp [hu]
  sync := by
    intro a b c x hx y hy z hz hf
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hx
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hy
    obtain ⟨w,hw,rfl⟩ := mem_image.mp hz
    simp only [List.mem_toFinset] at hu hv hw
    refine ⟨h.compat a b c u v w hu hv hw (hf ()),?_⟩
    rintro rfl rfl
    obtain ⟨rfl,rfl⟩ := h.flat a u hu v hv w hw (hf ())
    exact ⟨rfl,rfl⟩

theorem count_single (h : Seed A B C) :
    count (single h) = tally A.toFinset.card B.toFinset.card C.toFinset.card := by
  have hi : Function.Injective (fun (u : ℕ) (_ : Unit) => u) := fun _ _ he => congrFun he ()
  funext a
  cases a <;> simp only [count,single,card_image_of_injective _ hi,box,tally]

end Growth.Parity
#print axioms Growth.Parity.single
#print axioms Growth.Parity.count_single
