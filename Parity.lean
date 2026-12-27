module

public import Pack

@[expose] public section

/- The ternary parity construction uses only the indicated coarse collision
   relation. A collision with one marker switches parity. -/
namespace Growth.Parity

inductive Tag
  | even | odd | mark
  deriving DecidableEq, Fintype

open Tag
abbrev Shape := Tag × Tag × Tag

def ok (a b c : Tag) : Prop :=
  (a = b ∧ b = c) ∨ (a ≠ b ∧ a ≠ c ∧ b ≠ c) ∨
  (a = mark ∧ b = mark) ∨ (a = mark ∧ c = mark) ∨ (b = mark ∧ c = mark)

instance (a b c : Tag) : Decidable (ok a b c) := by unfold ok; infer_instance

def split : Tag → List Shape
  | even => [(even,even,even),(even,odd,odd),(odd,even,odd),(odd,odd,even)]
  | odd => [(even,even,odd),(even,odd,even),(odd,even,even),(odd,odd,odd)]
  | mark => [(mark,even,even),(mark,odd,odd),(even,mark,even),(odd,mark,odd),
             (even,even,mark),(odd,odd,mark)]

def align (x y z : Shape) : Prop :=
  ok x.1 y.1 z.1 ∧ ok x.2.1 y.2.1 z.2.1 ∧ ok x.2.2 y.2.2 z.2.2

instance (x y z : Shape) : Decidable (align x y z) := by unfold align; infer_instance

theorem compatible : ∀ a b c, ∀ x ∈ split a, ∀ y ∈ split b, ∀ z ∈ split c,
    align x y z → ok a b c ∧ (a = b → b = c → x = y ∧ y = z) := by
  decide +kernel

def color (a : Bool) := if a then even else mark

theorem compatible_bit : ∀ a b c, ok (color a) (color b) (color c) → hit a b c := by
  decide +kernel

def tally (e o m : ℕ) : Tag → ℕ
  | even => e
  | odd => o
  | mark => m

def step (x y z : Tag → ℕ) (t : Tag) : ℕ :=
  ((split t).map (fun s => x s.1 * (y s.2.1 * z s.2.2))).sum

structure Block (L : List ℕ) (I : Type) where
  words : Tag → Finset (I → ℕ)
  allowed : ∀ a, ∀ x ∈ words a, ∀ i, x i ∈ L
  sync : ∀ a b c, ∀ x ∈ words a, ∀ y ∈ words b, ∀ z ∈ words c,
    (∀ i, sf (x i) (y i) (z i)) → ok a b c ∧ (a = b → b = c → x = y ∧ y = z)

def count {L I} (u : Block L I) (a : Tag) : ℕ := (u.words a).card

end Growth.Parity

#print axioms Growth.Parity.compatible
