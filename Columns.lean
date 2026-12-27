module

public import EraseTest

@[expose] public section

/- Replace consistency of equations by avoidance of one distinguished
   nonzero vector in a binary span. -/
open Finset
namespace Growth.Erase

abbrev V (n : ℕ) := Fin n → ZMod 2
abbrev Space (n : ℕ) := Submodule (ZMod 2) (V n)
variable {n : ℕ} {I : Type} [DecidableEq I]

def extend (H : Space n) (u : V n) : Space n :=
  H ⊔ Submodule.span (ZMod 2) {u}

def rows (f : I → V n) (S : Finset I) : Space n :=
  Submodule.span (ZMod 2) (f '' (S : Set I))

lemma twice (u : V n) : u + u = 0 := by
  funext j
  exact (show ∀ a : ZMod 2, a+a = 0 by decide) (u j)

lemma mem_extend {H : Space n} {u w : V n} :
    w ∈ extend H u ↔ w ∈ H ∨ w + u ∈ H := by
  rw [extend,Submodule.mem_sup]
  constructor
  · rintro ⟨x,hx,y,hy,rfl⟩
    obtain ⟨a,rfl⟩ := Submodule.mem_span_singleton.mp hy
    rcases (show ∀ a : ZMod 2, a = 0 ∨ a = 1 by decide) a with rfl|rfl
    · exact .inl (by simpa)
    · exact .inr (by simpa [add_assoc,twice])
  rintro (h|h)
  · exact ⟨w,h,0,Submodule.zero_mem _,add_zero _⟩
  exact ⟨_,h,u,Submodule.mem_span_singleton.mpr ⟨1,one_smul _ _⟩,by simp [add_assoc,twice]⟩

lemma rows_insert (f : I → V n) (i : I) (S : Finset I) :
    rows f (insert i S) = extend (rows f S) (f i) := by
  rw [rows,coe_insert,Set.image_insert_eq,Submodule.span_insert,sup_comm]
  rfl

def select (w : V n) (f : I → V n) (i : I) (S : Finset I) : Prop :=
  w ∉ rows f S ∧ w + f i ∈ rows f S

private lemma edge {w : V n} {f : I → V n} {i j k : I} {S : Finset I}
    (h : select w f i (insert j S)) (h' : select w f k (insert i S)) :
    w + f i + f j ∈ rows f S := by
  unfold select at *
  rw [rows_insert,mem_extend,mem_extend] at h h'
  exact h.2.resolve_left fun g => h'.1 (.inr g)

def test (w : V n) (f : I → V n) : Rule I where
  yes := select w f
  stop := by
    intro i j S T h g st hi
    have le : rows f S ≤ rows f T := Submodule.span_mono (Set.image_mono (coe_subset.mpr st))
    have hm : f i ∈ rows f T := Submodule.subset_span ⟨i,hi,rfl⟩
    exact g.1 (by simpa [add_assoc,twice] using (rows f T).add_mem (le h.2) hm)
  triangle := by
    intro i j k S a b c
    have h := (rows f S).add_mem ((rows f S).add_mem (edge a c) (edge b a)) (edge c b)
    have e : w + f i + f j + (w + f j + f k) + (w + f k + f i) = w := by
      calc
        _ = w + (w + w) + (f i + f i) + (f j + f j) + (f k + f k) := by abel
        _ = w := by simp [twice]
    rw [e] at h
    exact a.1 (by rw [rows_insert,mem_extend]; exact Or.inl h)

end Growth.Erase
#print axioms Growth.Erase.test
