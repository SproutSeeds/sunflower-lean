module

public import Parity
public import Walk

@[expose] public section

namespace Growth.Parity
open Walk Tag

/-- A packed ternary word uses two independent indicator masks. -/
def symbol (h : ℕ) (j : Fin 10) : Tag :=
  if h.testBit (j.val+1) then even else if h.testBit (j.val+11) then odd else mark

structure Good (book : List ℕ) : Prop where
  strong : Alone book
  bounded : ∀ h ∈ book, h < 2^22
  nodup : book.Nodup
  distinct : ∀ h ∈ book, ∀ j : Fin 10,
    h.testBit (j.val+1) = true → h.testBit (j.val+11) = false

abbrev slots (k : ℕ) := (Fin k × Fin 10) ⊕ Unit

def index {k : ℕ} : slots k → Fin 10
  | .inl (_,j) => j
  | .inr _ => 0

def showTags {k : ℕ} (x : Fin k → ℕ) : slots k → Tag
  | .inl (i,j) => symbol (x i) j
  | .inr _ => color (terminal k false x)

variable {book : List ℕ}

private lemma coded {u v w : ℕ} (h : Good book)
    (hu : u ∈ book) (hv : v ∈ book) (hw : w ∈ book)
    (ht : ∀ j, ok (symbol u j) (symbol v j) (symbol w j)) (i : Fin 20) :
    hit (inside 20 u i) (inside 20 v i) (inside 20 w i) := by
  have h₁ : ∀ a b c, ok a b c → hit (a == even) (b == even) (c == even) := by decide +kernel
  have h₂ : ∀ a b c, ok a b c → hit (a == odd) (b == odd) (c == odd) := by decide +kernel
  have low : ∀ x j, (symbol x j == even) = x.testBit (j.val+1) := by
    intro x j
    unfold symbol
    cases x.testBit (j.val+1) <;> cases x.testBit (j.val+11) <;> rfl
  have high : ∀ x ∈ book, ∀ j, (symbol x j == odd) = x.testBit (j.val+11) := by
    intro x hx j
    unfold symbol
    cases ha : x.testBit (j.val+1)
    · cases x.testBit (j.val+11) <;> rfl
    · rw [h.distinct x hx j ha]
      rfl
  by_cases hi : i.val < 10
  · have hh := h₁ _ _ _ (ht ⟨i,hi⟩)
    rw [low,low,low] at hh
    exact hh
  let j : Fin 10 := ⟨i.val-10,by omega⟩
  have hh := h₂ _ _ _ (ht j)
  rw [high u hu,high v hv,high w hw,show j.val+11 = i.val+1 by unfold j; simp; omega] at hh
  exact hh

lemma recover {k : ℕ} {x y z : Fin k → ℕ} (hg : Good book)
    (hx : x ∈ paths book 20 k false) (hy : y ∈ paths book 20 k false)
    (hz : z ∈ paths book 20 k false)
    (h : ∀ i, ok (showTags x i) (showTags y i) (showTags z i)) :
    x = y ∧ y = z := by
  exact (sync hg.bounded hx hy hz (hit_diag _) (fun i => coded hg (letters hx i)
    (letters hy i) (letters hz i) (fun j => h (.inl (i,j))))
    (compatible_bit _ _ _ (h (.inr ())))
    (fun i => hg.strong _ (letters hx i) _ (letters hy i) _ (letters hz i))).2.2

end Growth.Parity
#print axioms Growth.Parity.recover
