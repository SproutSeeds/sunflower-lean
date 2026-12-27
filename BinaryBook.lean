module

public import BinaryModes

@[expose] public section

namespace Growth.Binary
open Four

/- Cyclically permute the ports and slot bits in the 27-row construction.
   Large records are literal pairs in bits 8 to 27. -/
def usual : List ℕ := [163,114,170,99,58,248,185,233,241,121,228,53,108,210,
  180,45,75,147,202,217,197,6,27,141,85,92,156]

def left : List ℕ := [1005,1014,1018,999,983,958,957,907,881,863,831,763,751,
  732,639,509,507,479,366,183]

def right : List ℕ := [1013,1020,999,978,958,955,975,943,891,887,797,766,745,735,639]

def extra := left.map (· * 256) ++ right.map (· * 262144)
def book := usual ++ extra

def field (h : ℕ) (j : Fin 2) : Mode :=
  if h < 256 then .inl (h.testBit (j.val+1))
  else .inr ⟨(h >>> (8+10*j.val)) % 1024,Nat.mod_lt _ (by decide)⟩

def skeleton (h : ℕ) := h &&& 249
def plain (h : ℕ) (j : Fin 4) := h.testBit (j.val+3)

def admit (a b c : ℕ) :=
  maybe (field a 0) (field b 0) (field c 0) &&
  maybe (field a 1) (field b 1) (field c 1)

def check (A B C : List ℕ) :=
  A.all fun a => B.all fun b => C.all fun c =>
    (a == b && b == c) || !decide (sf (skeleton a) (skeleton b) (skeleton c)) ||
    !admit a b c

set_option maxRecDepth 3000
set_option maxHeartbeats 2500000

theorem all_usual : check usual usual usual = true := by decide +kernel
theorem one_extra : check extra usual usual = true := by decide +kernel
theorem two_extra : check extra extra usual = true := by decide +kernel
theorem all_extra : check extra extra extra = true := by decide +kernel

theorem bare {x y z : ℕ} (hi : hit (Walk.enter 6 x) (Walk.enter 6 y) (Walk.enter 6 z))
    (ho : hit (Walk.out x) (Walk.out y) (Walk.out z))
    (ha : ∀ j, hit (plain x j) (plain y j) (plain z j)) :
    sf (skeleton x) (skeleton y) (skeleton z) := by
  have hb : ∀ m, skeleton m < 2^8 := fun m =>
    lt_of_le_of_lt (show m &&& 249 ≤ 249 from Nat.and_le_right) (by decide)
  refine to_sf (hb x) (hb y) (hb z) fun i => ?_
  simp only [skeleton,Nat.testBit_and]
  fin_cases i
  · simpa [Walk.out] using ho
  · simp [hit,show Nat.testBit 249 1 = false by decide]
  · simp [hit,show Nat.testBit 249 2 = false by decide]
  · simpa [plain,show Nat.testBit 249 3 = true by decide] using ha 0
  · simpa [plain,show Nat.testBit 249 4 = true by decide] using ha 1
  · simpa [plain,show Nat.testBit 249 5 = true by decide] using ha 2
  · simpa [plain,show Nat.testBit 249 6 = true by decide] using ha 3
  · simpa [Walk.enter,show Nat.testBit 249 7 = true by decide] using hi

end Growth.Binary
#print axioms Growth.Binary.one_extra
#print axioms Growth.Binary.two_extra
