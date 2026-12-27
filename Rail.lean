module

public import AffineBound

@[expose] public section

/- A step carries four exposed bits and two ten-point slots. The classes
   of letters are chosen globally after the step sequence has been fixed. -/
open Finset
namespace Growth.Rail

inductive Pick
  | wide
  | fixed
  | small
  | hole
  deriving Fintype, DecidableEq

open Pick
def fill : Pick → List ℕ
  | wide => Four.pool
  | fixed => Qleaf
  | small => Y ++ D ++ Sleaf
  | hole => [0]

noncomputable def cost : Pick → ℝ
  | wide => 786578913489132/10000000000000
  | fixed => 46
  | small => 75
  | hole => 1

lemma cost_pos (p) : 0 < cost p := by cases p <;> norm_num [cost]

set_option maxRecDepth 3500
set_option maxHeartbeats 2500000 in
theorem funds : uniformCost fill cost := by
  refine bundle (fun p => (cost_pos p).le) ?_
  intro p
  cases p
  · exact Four.ordinary
  · have h : Qleaf.toFinset.card = 46 := by decide +kernel
    simpa [fill,cost,h] using Price.of_alone (diagonal (X := Qleaf) (d := 10) (by decide +kernel))
  · have h : (Y ++ D ++ Sleaf).toFinset.card = 75 := by decide +kernel
    simpa only [h,fill,cost,Nat.cast_ofNat] using
      Price.of_alone (diagonal (X := Y ++ D ++ Sleaf) (d := 10) (by decide +kernel))
  have h : Alone [0] := by simp [Alone]
  simpa [fill,cost] using Price.of_alone h

lemma bounded : ∀ p, ∀ x ∈ fill p, x < 2^10 := by decide +kernel

structure Tile where
  face : Fin 4 → Bool
  ports : Fin 2 → Pick

def matchSlot (p q r : Pick) : Prop :=
  ∃ x ∈ fill p, ∃ y ∈ fill q, ∃ z ∈ fill r, sf x y z

def contact (p q r : Tile) : Prop :=
  (∀ i, hit (p.face i) (q.face i) (r.face i)) ∧
  ∀ i, matchSlot (p.ports i) (q.ports i) (r.ports i)

lemma cycle_hit {a b c} (h : hit a b c) : hit b c a := by
  revert h
  cases a <;> cases b <;> cases c <;> decide

lemma contact.cycle {p q r} (h : contact p q r) : contact q r p := by
  refine ⟨fun i => cycle_hit (h.1 i),fun i => ?_⟩
  obtain ⟨x,hx,y,hy,z,hz,he⟩ := h.2 i
  exact ⟨y,hy,z,hz,x,hx,sf_cycle he⟩

structure Block (I : Type) where
  A : Type
  [finite : Fintype A]
  src : A → Bool
  dst : A → Bool
  emit : A → I → Tile

attribute [instance] Block.finite

namespace Block
variable {I J : Type} {P Q R : Block I}

def linked (P Q R : Block I) (x : P.A) (y : Q.A) (z : R.A) : Prop :=
  hit (P.src x) (Q.src y) (R.src z) ∧ hit (P.dst x) (Q.dst y) (R.dst z) ∧
    ∀ i, contact (P.emit x i) (Q.emit y i) (R.emit z i)

lemma linked.rotate {x : P.A} {y : Q.A} {z : R.A} (h : linked P Q R x y z) :
    linked Q R P y z x :=
  ⟨cycle_hit h.1,cycle_hit h.2.1,fun i => (h.2.2 i).cycle⟩

def synced (P Q R : Block I) :=
  ∀ x y z, linked P Q R x y z → P.src x = Q.src y ∧ Q.src y = R.src z ∧
    P.dst x = Q.dst y ∧ Q.dst y = R.dst z

def lock (P : Block I) := ∀ x y z, linked P P P x y z → x = y ∧ y = z

def apart (P Q R : Block I) := ∀ x y z, ¬linked P Q R x y z

lemma lock.sync (h : P.lock) : synced P P P := by
  intro x y z hl
  obtain ⟨rfl,rfl⟩ := h _ _ _ hl
  exact ⟨rfl,rfl,rfl,rfl⟩

lemma apart.sync (h : apart P Q R) : synced P Q R := fun x y z hl => (h x y z hl).elim

lemma apart.turn (h : apart P Q R) : apart Q R P :=
  fun _ _ _ hl => h _ _ _ hl.rotate.rotate

lemma synced.turn (h : synced P Q R) : synced Q R P := by
  intro y z x hl
  obtain ⟨a,b,c,d⟩ := h _ _ _ hl.rotate.rotate
  exact ⟨b,(a.trans b).symm,d,(c.trans d).symm⟩

end Block
end Growth.Rail
