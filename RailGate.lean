module

public import RailJoin

@[expose] public section

namespace Growth.Rail
open Block

/-- A true flag selects ordinary records. A false flag selects an exception.
    Two ordinary records and a single exception cannot be compatible.
    Every allowed triple aligns its two boundary bits. -/
structure Gate (I : Type) where
  on : Block I
  off : Block I
  hon : on.lock
  hoff : off.lock
  ban : Block.apart off on on
  agree : synced off off on

namespace Gate
variable {I J : Type}

def get (G : Gate I) (b : Bool) : Block I := if b then G.on else G.off

lemma same (G : Gate I) (b : Bool) : (G.get b).lock := by
  cases b
  · exact G.hoff
  exact G.hon

lemma align (G : Gate I) (a b c : Bool) : synced (G.get a) (G.get b) (G.get c) := by
  cases a <;> cases b <;> cases c
  · exact G.hoff.sync
  · exact G.agree
  · exact G.agree.turn
  · exact G.ban.sync
  · exact G.agree.turn.turn
  · exact G.ban.turn.turn.sync
  · exact G.ban.turn.sync
  exact G.hon.sync

lemma project (G : Gate I) (a b c : Bool) :
    ∀ x y z, linked (G.get a) (G.get b) (G.get c) x y z → hit a b c := by
  cases a <;> cases b <;> cases c <;> intro x y z h <;> try decide
  · exact (G.ban x y z h).elim
  · exact (G.ban.turn.turn x y z h).elim
  exact (G.ban.turn x y z h).elim

/-- A pair of gates is exceptional when exactly one component is. -/
def pair (G : Gate I) (H : Gate J) : Gate (I ⊕ J) where
  on := join G.on H.on
  off := alt (join G.on H.off) (join G.off H.on)
  hon := G.hon.join H.hon
  hoff := (G.hon.join H.hoff).alt (G.hoff.join H.hon)
    (G.ban.turn.left H.agree) (apart.right G.agree H.ban.turn)
  ban := (apart.right G.hon.sync H.ban).alt (G.ban.left H.hon.sync)
  agree := by
    rintro (x|x) (y|y) z h
    · exact (G.hon.sync.join H.agree) x y z h
    · exact (G.ban.turn.turn.sync.join H.ban.sync) x y z h
    · exact (G.ban.sync.join H.ban.turn.turn.sync) x y z h
    exact (G.agree.join H.hon.sync) x y z h

/-- Always start with an ordinary component, allowing a positive
    entry in either row of the exceptional transfer. -/
def guard (P : Block I) (h : P.lock) (G : Gate J) : Gate (I ⊕ J) where
  on := join P G.on
  off := join P G.off
  hon := h.join G.hon
  hoff := h.join G.hoff
  ban := apart.right h.sync G.ban
  agree := h.sync.join G.agree

def copies (I : Type) : ℕ → Type
  | 0 => I
  | n+1 => I ⊕ copies I n

def run (G : Gate I) : (n : ℕ) → Gate (copies I n)
  | 0 => G
  | n+1 => G.pair (G.run n)

end Gate
end Growth.Rail
#print axioms Growth.Rail.Gate.pair
