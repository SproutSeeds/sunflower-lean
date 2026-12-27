module

public import Parity

@[expose] public section

/- A one-erasure word is encoded by the erased coordinate and the set of
   its ones. A selected word is a failed extension of a consistent set. -/
open Finset
namespace Growth.Erase
open Parity Tag

abbrev Word (I : Type) := I × Finset I

variable {I : Type} [DecidableEq I]
def symbol (x : Word I) (j : I) : Tag :=
  if j = x.1 then mark else if j ∈ x.2 then odd else even

def contact (x y z : Word I) : Prop :=
  ∀ j, ok (symbol x j) (symbol y j) (symbol z j)

variable {x y z : Word I}

lemma contact.cycle (h : contact x y z) : contact y z x := fun i =>
  (show ∀ a b c, ok a b c → ok b c a by decide +kernel) _ _ _ (h i)

lemma contact.flip (h : contact x y z) : contact y x z := fun i =>
  (show ∀ a b c, ok a b c → ok b a c by decide +kernel) _ _ _ (h i)

lemma contact.away (h : contact x y z) {j : I} (ha : j ≠ x.1)
    (hb : j ≠ y.1) (hc : j ≠ z.1) : j ∈ x.2 ↔ j ∈ y.2 := by
  have e := h j
  simp only [symbol,ite_eq_right ha,ite_eq_right hb,ite_eq_right hc] at e
  split_ifs at e <;> simp_all [ok]

lemma contact.at_mark (h : contact x y z) (hab : x.1 ≠ y.1)
    (hac : x.1 ≠ z.1) : x.1 ∈ y.2 ↔ x.1 ∉ z.2 := by
  have e := h x.1
  simp only [symbol,ite_eq_right hab,ite_eq_right hac] at e
  split_ifs at e <;> simp_all [ok]

/-- Pair and cycle exclusions in one window of ranks. -/
structure Rule (I : Type) [DecidableEq I] where
  yes : I → Finset I → Prop
  stop : ∀ i j S T, yes i S → yes j T → S ⊆ T → i ∈ T → False
  triangle : ∀ i j k S, yes i (insert j S) → yes j (insert k S) →
    yes k (insert i S) → False

def near (d r : ℕ) := r ≤ d+1 ∧ d ≤ r+1

instance (d r : ℕ) : Decidable (near d r) := by unfold near; infer_instance

def accept (G : ℕ → Rule I) (s : ℕ) (x : Word I) :=
  x.1 ∉ x.2 ∧ ∃ d, d%4 = s ∧ near d x.2.card ∧ (G d).yes x.1 x.2

lemma same {d e s u v : ℕ} (hd : d%4=s) (he : e%4=s)
    (hu : near d u) (hv : near e v) (h : u ≤ v+1) (h' : v ≤ u+1) : d=e := by
  unfold near at *
  omega

lemma agree (hx : x.1 ∉ x.2) (hy : y.1 ∉ y.2)
    (ab : x.1 = y.1) (bc : y.1 = z.1) (h : contact x y z) : x = y := by
  refine Prod.ext ab ?_
  ext i
  by_cases a : i = x.1
  · rw [a]
    exact iff_of_false hx (ab.symm ▸ hy)
  exact h.away a (ab ▸ a) (ab.trans bc ▸ a)

private lemma within (A B : Finset I) (i : I) (h : A ⊆ insert i B) :
    A.card ≤ B.card + 1 := (card_le_card h).trans (card_insert_le _ _)

lemma two {G : ℕ → Rule I} {s : ℕ} (hx : accept G s x) (hy : accept G s y)
    (hz : accept G s z) (ab : x.1 = y.1) (ac : x.1 ≠ z.1) (h : contact x y z) : False := by
  obtain ⟨ha,d,hd,hd',h₁⟩ := hx
  obtain ⟨hb,e,he,he',h₂⟩ := hy
  obtain ⟨hc,f,hf,hf',h₃⟩ := hz
  have swap := h.cycle.cycle.at_mark (Ne.symm ac) (by grind)
  have off (i : I) (hi : i ≠ x.1) (hz : i ≠ z.1) :=
    And.intro (h.away hi (by grind) hz) (h.flip.cycle.away hi hz (by grind))
  have ex : x.2 ⊆ insert z.1 y.2 := by intro i; simp; grind
  have ey : y.2 ⊆ insert z.1 x.2 := by intro i; simp; grind
  have ez : z.2 ⊆ insert x.1 x.2 := by intro i; simp; grind
  have ew : x.2 ⊆ insert z.1 z.2 := by intro i; simp; grind
  obtain rfl := same hd he hd' he' (within _ _ _ ex) (within _ _ _ ey)
  obtain rfl := same hd hf hd' hf' (within _ _ _ ew) (within _ _ _ ez)
  by_cases h₄ : z.1 ∈ x.2
  · by_cases h₅ : x.1 ∈ z.2
    · exact (G d).stop _ _ _ _ h₂ h₃ (by intro i; grind) (by grind)
    exact (G d).stop _ _ _ _ h₃ h₁ (by intro i; grind) h₄
  by_cases h₅ : x.1 ∈ z.2
  · exact (G d).stop _ _ _ _ h₁ h₃ (by intro i; grind) h₅
  exact (G d).stop _ _ _ _ h₃ h₂ (by intro i; grind) (by grind)

end Growth.Erase
#print axioms Growth.Erase.two
