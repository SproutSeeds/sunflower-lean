module

public import Parity

@[expose] public section

/- The local alphabet of four adjacent slots. A marked pattern has
   a second letter in the same ternary alphabet. -/
namespace Growth.Four
open Parity Tag

abbrev Quad := Tag × Tag × Tag × Tag

def cells (x : Quad) : Fin 4 → Tag := ![x.1,x.2.1,x.2.2.1,x.2.2.2]

def fits (x y z : Quad) :=
  ok x.1 y.1 z.1 ∧ ok x.2.1 y.2.1 z.2.1 ∧
  ok x.2.2.1 y.2.2.1 z.2.2.1 ∧ ok x.2.2.2 y.2.2.2 z.2.2.2

instance (x y z : Quad) : Decidable (fits x y z) := by unfold fits; infer_instance

lemma fits_of {x y z : Quad}
    (h : ∀ j, ok (cells x j) (cells y j) (cells z j)) : fits x y z :=
  ⟨h 0,h 1,h 2,h 3⟩

def tile : Tag → List Quad
  | even => [
      (mark,even,even,even),
      (even,even,mark,even),
      (mark,odd,even,odd),
      (even,mark,odd,odd),
      (odd,odd,mark,even),
      (odd,odd,even,mark)]
  | odd => [
      (even,mark,even,even),
      (even,even,even,mark),
      (mark,even,odd,odd),
      (mark,odd,odd,even),
      (odd,mark,even,odd),
      (odd,mark,odd,even)]
  | mark => [
      (mark,even,even,odd),
      (odd,mark,even,even),
      (even,even,mark,odd),
      (even,odd,mark,even),
      (even,even,odd,mark),
      (odd,even,even,mark),
      (odd,even,odd,mark),
      (mark,odd,odd,odd),
      (odd,mark,odd,odd)]

def slab : Tag → List Quad
  | even => [
      (even,even,even,even),(even,even,odd,odd),(even,odd,even,odd),
      (even,odd,odd,even),(odd,even,even,odd),(odd,even,odd,even),
      (odd,odd,even,even),(odd,odd,odd,odd)]
  | odd => [
      (even,even,even,odd),(even,even,odd,even),(even,odd,even,even),
      (even,odd,odd,odd),(odd,even,even,even),(odd,even,odd,odd),
      (odd,odd,even,odd),(odd,odd,odd,even)]
  | mark => tile even ++ tile odd ++ tile mark

def clause (a b c : Tag) : Prop := ∀ x ∈ slab a, ∀ y ∈ slab b, ∀ z ∈ slab c,
    fits x y z → ok a b c ∧ (a ≠ mark → a = b → b = c → x = y ∧ y = z)

def clause' (a b c : Tag) : Prop := ∀ x ∈ tile a, ∀ y ∈ tile b, ∀ z ∈ tile c,
    fits x y z → ok a b c ∧ (a = b → b = c → x = y ∧ y = z)

instance (a b c : Tag) : Decidable (clause a b c) := by unfold clause; infer_instance
instance (a b c : Tag) : Decidable (clause' a b c) := by unfold clause'; infer_instance

set_option maxHeartbeats 1500000 in
theorem primary : ∀ a b c, clause a b c := by decide +kernel

set_option maxHeartbeats 1500000 in
theorem secondary : ∀ a b c, clause' a b c := by decide +kernel

theorem inside : ∀ a, ∀ x ∈ tile a, x ∈ slab mark := by decide +kernel

end Growth.Four
#print axioms Growth.Four.primary
#print axioms Growth.Four.secondary
