module

public import BinaryAlign
public import Decode
public import StepRate
public import Convention
public import Cosets
public import RailAlphabet
public import CapRate

@[expose] public section

-- Core
section
open Growth Finset
namespace Marked
noncomputable def z0 : ℝ := 0.6676911
noncomputable def v : Bool → ℝ := fun b => if b then 1 else 0.7314745060988046
lemma zpos : 0 < z0 := by norm_num [z0]
lemma cycle_hit {a b c} (h : hit a b c) : hit b c a := by
  revert h
  cases a <;> cases b <;> cases c <;> decide

structure Block (I : Type) where
  A : Type
  [finite : Fintype A]
  src : A → Bool
  dst : A → Bool
  emit : A → I → Bool

attribute [instance] Block.finite

namespace Block
variable {I J : Type} {P Q R : Block I}

def linked (P Q R : Block I) (x : P.A) (y : Q.A) (z : R.A) : Prop :=
  hit (P.src x) (Q.src y) (R.src z) ∧ hit (P.dst x) (Q.dst y) (R.dst z) ∧
    ∀ i, hit (P.emit x i) (Q.emit y i) (R.emit z i)

lemma linked.rotate {x : P.A} {y : Q.A} {z : R.A} (h : linked P Q R x y z) :
    linked Q R P y z x :=
  ⟨cycle_hit h.1,cycle_hit h.2.1,fun i => cycle_hit (h.2.2 i)⟩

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
end Marked



/- A join hides the raw exit of the left component by setting the
   next input to its complement. -/
namespace Marked.Block
variable {I J : Type} {P Q R : Block I} {U V W : Block J}

def join (P : Block I) (U : Block J) : Block (I ⊕ J) where
  A := {x : P.A × U.A // U.src x.2 = !P.dst x.1}
  src x := P.src x.val.1
  dst x := U.dst x.val.2
  emit x := Sum.elim (P.emit x.val.1) (U.emit x.val.2)

theorem cut (hp : synced P Q R) (hu : synced U V W)
    {x : (join P U).A} {y : (join Q V).A} {z : (join R W).A}
    (h : linked (join P U) (join Q V) (join R W) x y z) :
    linked P Q R x.val.1 y.val.1 z.val.1 ∧ linked U V W x.val.2 y.val.2 z.val.2 := by
  have l : hit (P.dst x.val.1) (Q.dst y.val.1) (R.dst z.val.1) →
      linked P Q R x.val.1 y.val.1 z.val.1 :=
    fun a => ⟨h.1,a,fun i => h.2.2 (.inl i)⟩
  have r : linked U V W x.val.2 y.val.2 z.val.2 := by
    refine ⟨?_,h.2.1,fun i => h.2.2 (.inr i)⟩
    rw [x.property,y.property,z.property]
    by_cases hr : hit (P.dst x.val.1) (Q.dst y.val.1) (R.dst z.val.1)
    · obtain ⟨_,_,a,b⟩ := hp _ _ _ (l hr)
      rw [a,b]
      exact hit_diag _
    exact hit_iff _ _ _ hr
  obtain ⟨a,b,_⟩ := hu _ _ _ r
  rw [x.property,y.property] at a
  rw [y.property,z.property] at b
  exact ⟨l (by rw [Bool.not_inj a,Bool.not_inj b]; exact hit_diag _),r⟩

lemma synced.join (hp : synced P Q R) (hu : synced U V W) :
    synced (join P U) (join Q V) (join R W) := by
  intro x y z h
  obtain ⟨l,r⟩ := cut hp hu h
  obtain ⟨a,b,_⟩ := hp _ _ _ l
  exact ⟨a,b,(hu _ _ _ r).2.2⟩

lemma lock.join (hp : P.lock) (hu : U.lock) : (join P U).lock := by
  intro x y z h
  obtain ⟨l,r⟩ := cut hp.sync hu.sync h
  obtain ⟨a,b⟩ := hp _ _ _ l
  obtain ⟨c,d⟩ := hu _ _ _ r
  exact ⟨Subtype.ext (Prod.ext a c),Subtype.ext (Prod.ext b d)⟩

end Marked.Block
namespace Marked.Gate
def copies (I : Type) : ℕ → Type
  | 0 => I
  | n+1 => I ⊕ copies I n

end Marked.Gate
namespace Marked
open Block

/-- The identity transfer emits no positions. -/
def neutral : Block Empty where
  A := Bool
  src a := a
  dst a := !a
  emit _ i := nomatch i

lemma idle : neutral.lock := by
  change ∀ x y z : Bool, linked neutral neutral neutral x y z → x = y ∧ y = z
  have h : ∀ a b c : Bool, hit a b c → hit (!a) (!b) (!c) → a = b ∧ b = c := by decide
  exact fun x y z e => h x y z e.1 e.2.1

def space (I : Type) : ℕ → Type
  | 0 => Empty
  | n+1 => I ⊕ space I n

instance spaceCount (I : Type) [Fintype I] : (n : ℕ) → Fintype (space I n)
  | 0 => (inferInstance : Fintype Empty)
  | n+1 => @instFintypeSum I (space I n) _ (spaceCount I n)

end Marked
end

-- TriPay
section
namespace Marked.Tri
structure Rate where
  znum : ℕ
  hz : 0 < znum
  wnum : ℕ
  hw : wnum ≤ 10^16
  gnum : ℕ
  b₁ : ℕ
  b₇ : ℕ
def Rate.digit (ρ : Rate) (b : Bool) : ℕ := if b then 460000000000000 else ρ.znum
end Marked.Tri
end

-- FlowPath
section
open Growth Marked Marked.Block
namespace Flow

def pulse (a b c : Bool) : Prop := ¬hit (!a) (!b) (!c)
lemma pulse.hit {a b c} (h : pulse a b c) : Growth.hit a b c := by
  simpa using hit_iff _ _ _ h
lemma pulse.not_all (a : Bool) : ¬pulse a a a := fun h => h (hit_diag _)

variable {I J : Type} {P : Block I} {x y z : P.A}

def visible (P : Block I) (x y z : P.A) : Prop :=
  ∀ i, hit (P.emit x i) (P.emit y i) (P.emit z i)

lemma push (hp : P.lock) (hv : visible P x y z) (h : pulse (P.src x) (P.src y) (P.src z)) :
    ¬hit (P.dst x) (P.dst y) (P.dst z) := by
  intro e
  obtain ⟨rfl,rfl⟩ := hp _ _ _ ⟨h.hit,e,hv⟩
  exact pulse.not_all _ h

lemma pull (hp : P.lock) (hv : visible P x y z) (h : pulse (P.dst x) (P.dst y) (P.dst z)) :
    ¬hit (P.src x) (P.src y) (P.src z) := by
  intro e
  obtain ⟨rfl,rfl⟩ := hp _ _ _ ⟨e,h.hit,hv⟩
  exact pulse.not_all _ h

/-- A potential interval may be accumulated in series. A pulse visible at
either end bounds a sum over the three words, with opposite signs. -/
structure Charge (P : Block I) (lo hi : P.A → ℤ) : Prop where
  safe : P.lock
  front : ∀ x y z, visible P x y z → pulse (P.src x) (P.src y) (P.src z) →
    hi x + hi y + hi z ≤ 0
  back : ∀ x y z, visible P x y z → pulse (P.dst x) (P.dst y) (P.dst z) →
    0 ≤ lo x + lo y + lo z

def path (P : Block I) : (n : ℕ) → Block (space I n)
  | 0 => neutral
  | n+1 => join P (path P n)

def bit (a : Bool) : ℕ := if a then 1 else 0

/-- Include the first and last wire. A path with n letters has n+1 wires. -/
def heads (P : Block I) : (n : ℕ) → (path P n).A → ℕ
  | 0, x => bit x
  | n+1, x => bit (P.src x.val.1) + heads P n x.val.2

lemma heads_le (P : Block I) (n : ℕ) (x : (path P n).A) : heads P n x ≤ n+1 := by
  induction n with
  | zero => simp [heads,bit]; split <;> omega
  | succ n ih =>
    rw [heads]
    have ht := ih x.val.2
    unfold bit
    split <;> omega

lemma safe_path (hp : P.lock) (n : ℕ) : (path P n).lock := by
  induction n with
  | zero => exact idle
  | succ n ih => exact hp.join ih
end Flow
end

-- FlowParallel
section
open Growth Marked Marked.Block
namespace Flow

structure Junction (B J : Type) where
  A : Type
  [finite : Fintype A]
  outer : A → Bool
  inner : A → J → Bool
  emit : A → B → Bool

attribute [instance] Junction.finite

variable {I B J : Type} {P : Block I} {H : Junction B J}

def Junction.safe (H : Junction B J) : Prop :=
  ∀ x y z, hit (H.outer x) (H.outer y) (H.outer z) →
    (∀ j,hit (H.inner x j) (H.inner y j) (H.inner z j)) →
    (∀ i,hit (H.emit x i) (H.emit y i) (H.emit z i)) → x = y ∧ y = z

variable [Fintype J]
def spread (P : Block I) (n : ℕ) (w : J → (path P n).A) :=
  ∀ j k, 3 * heads P n (w j) < 3 * heads P n (w k) + (n+1)

end Flow
end

-- FlowMoney
section
open Finset Marked Marked.Block Marked.Tri
namespace Flow

abbrev Matrix := Bool → Bool → ℕ
abbrev coin : ℕ := 460000000000000

variable {I B J : Type} [Fintype I] [Fintype B] [Fintype J]

def fare (r : Rate) (P : Block I) (x : P.A) : ℕ :=
  ∏ i, r.digit (P.emit x i)

def bill (r : Rate) (H : Junction B J) (x : H.A) : ℕ :=
  ∏ i, r.digit (H.emit x i)

end Flow
end

-- FlowBands
section
open Marked Marked.Tri Finset
namespace Flow

noncomputable section
open Classical

variable {I J : Type} [Fintype I] [Fintype J]

def bounds (P : Block I) (n l u : ℕ) (x : (path P n).A) : Prop :=
  l ≤ heads P n x ∧ heads P n x ≤ u

def box (P : Block I) (n l u : ℕ) (w : J → (path P n).A) :=
  ∀ j, bounds P n l u (w j)

/-- Expose the minimum of the path counts. Subtract the smaller box with
the same upper endpoint, so that ties in the minimum are counted once. -/
def strip (P : Block I) (n l : ℕ) (w : J → (path P n).A) :=
  box P n l (l+n/3) w ∧ ¬box P n (l+1) (l+n/3) w

omit [Fintype I] [Fintype J] in
lemma strip_iff (P : Block I) (n l : ℕ) (w : J → (path P n).A) :
    strip P n l w ↔ box P n l (l+n/3) w ∧ ∃ j,heads P n (w j) = l := by
  simp only [strip,box,bounds]
  constructor
  · rintro ⟨h,g⟩
    obtain ⟨j,hj⟩ := not_forall.mp g
    have e := h j
    exact ⟨h,j,by omega⟩
  · rintro ⟨h,j,hj⟩
    exact ⟨h,fun e => by have := e j; omega⟩

omit [Fintype I] in
lemma strip_sum [Nonempty J] (P : Block I) (n : ℕ) (w : J → (path P n).A) (v : ℕ) :
    (if spread P n w then v else 0) =
      ∑ l ∈ range (n+2), if strip P n l w then v else 0 := by
  obtain ⟨j,_,hj⟩ := exists_min_image univ (fun j => heads P n (w j)) univ_nonempty
  let k := heads P n (w j)
  have least (i : J) : k ≤ heads P n (w i) := hj i (mem_univ i)
  have eq (l : ℕ) : strip P n l w ↔ k = l ∧ spread P n w := by
    rw [strip_iff]
    constructor
    · rintro ⟨h,i,hi⟩
      have hl : k = l := le_antisymm ((least i).trans_eq hi) (h j).1
      refine ⟨hl,fun a b => ?_⟩
      have hu := (h a).2
      have hb := least b
      omega
    · rintro ⟨rfl,h⟩
      refine ⟨fun i => ⟨least i,?_⟩,j,rfl⟩
      have hi := h i j
      unfold k
      omega
  have hk : k ∈ range (n+2) := mem_range.mpr (Nat.lt_succ_of_le (heads_le P n _))
  simp only [eq]
  rw [sum_eq_single_of_mem k hk]
  · simp
  · intro i _ h
    simp [Ne.symm h]

def price (n : ℕ) (M : ℕ → ℕ → Matrix) (a b : J → Bool) : ℕ :=
  ∑ l ∈ range (n+2),
    ((∏ j, M l (l+n/3) (!a j) (b j)) - (∏ j, M (l+1) (l+n/3) (!a j) (b j)))

end
end Flow
end

-- FlowSteps
section
open Marked Marked.Block Marked.Tri Finset
namespace Flow

variable {I : Type} [Fintype I]

def level (M : Matrix) : ℕ → ℕ → Matrix
  | 0, k, a, b => if a = b ∧ bit a = k then 1 else 0
  | n+1, k, a, b =>
      if bit a ≤ k then
        M a false * level M n (k-bit a) false b + M a true * level M n (k-bit a) true b
      else 0

def windowSum (n l u : ℕ) (S : ℕ → Matrix) : Matrix :=
  fun a b => ((List.range (n+2)).map
    (fun k => if l ≤ k ∧ k ≤ u then S k a b else 0)).sum

def evaluate (M : Matrix) (n l u : ℕ) := windowSum n l u (level M n)

end Flow
end

-- FlowCost
section
open Finset Marked Marked.Tri
namespace Flow

variable {I B J : Type} [Fintype I] [Fintype B] [Fintype J]

noncomputable section
open Classical

def pins (r : Rate) (H : Junction B J) (a : Bool) (s : J → Bool) : ℕ :=
  ∑ x : H.A, if H.outer x = a ∧ H.inner x = s then bill r H x else 0

lemma gather (r : Rate) (H : Junction B J) (a : Bool) (f : (J → Bool) → ℕ) :
    (∑ x : H.A, if H.outer x = a then bill r H x * f (H.inner x) else 0) =
      ∑ s, pins r H a s * f s := by
  simp only [pins,sum_mul]
  rw [sum_comm (s := (univ : Finset (J → Bool)))]
  apply sum_congr rfl
  intro x _
  by_cases h : H.outer x = a <;> simp [h,ite_mul]

end
end Flow
end

-- FlowFast
section
open Marked Marked.Tri Finset
namespace Flow

/- Force a numeral before recursive calls. This is the identity combinator,
and avoids forming a different unreduced subtraction term for every walk. -/
def force (k : ℕ) (f : ℕ → ℕ) := match k with | 0 => f 0 | j+1 => f (j+1)
lemma force_eq (k : ℕ) (f : ℕ → ℕ) : force k f = f k := by cases k <;> rfl

def fast (M : Matrix) : ℕ → ℕ → Matrix
  | 0, k, a, b => if a = b ∧ bit a = k then 1 else 0
  | n+1, k, a, b =>
      if bit a ≤ k then force (k-bit a) (fun h =>
        M a false * fast M n h false b + M a true * fast M n h true b)
      else 0

lemma fast_eq (M : Matrix) (n : ℕ) : fast M n = level M n := by
  induction n with
  | zero => funext k a b; rfl
  | succ n ih =>
    funext k a b
    rw [fast,force_eq,level,ih]

def band (M : Matrix) (n l u : ℕ) := windowSum n l u (fast M n)

end Flow
end

-- FlowHat
section
open Marked Marked.Tri Growth Finset
namespace Flow
lemma path_card {I : Type} [Fintype I] (n : ℕ) :
    Fintype.card (space I n) = Fintype.card I * n := by
  induction n with
  | zero => simp [space]
  | succ n ih =>
    change Fintype.card (I ⊕ space I n) = _
    rw [Fintype.card_sum,ih,Nat.mul_succ,add_comm]

end Flow
end

-- RibbonView
section
/- A block can have both weighted slots and ordinary displayed bits.
Only the slots enter its transfer count. The ordinary bits still participate
in recovery, which is why they cannot just be discarded. -/
open Growth Marked Marked.Block Flow

namespace Ribbon
variable {I J R : Type} {P : Marked.Block I} {Q : Marked.Block J}

def augment (P : Marked.Block I) (f : P.A → R → Bool) : Marked.Block (I ⊕ R) where
  A := P.A
  src := P.src
  dst := P.dst
  emit x := Sum.elim (P.emit x) (f x)

def showPath (P : Marked.Block I) (f : P.A → R → Bool) :
    (n : ℕ) → (path P n).A → space R n → Bool
  | 0, _, i => nomatch i
  | n+1, x, i => Sum.elim (f x.val.1) (showPath P f n x.val.2) i

def shown (P : Marked.Block I) (f : P.A → R → Bool) (n : ℕ) :=
  augment (path P n) (showPath P f n)

variable {f : P.A → R → Bool} {n : ℕ}

private lemma split {x y z : (path P (n+1)).A}
    (hl : visible (shown P f (n+1)) x y z) :
    visible (augment P f) x.val.1 y.val.1 z.val.1 ∧
      visible (shown P f n) x.val.2 y.val.2 z.val.2 := by
  constructor
  · rintro (i|i)
    · exact hl (.inl (.inl i))
    · exact hl (.inr (.inl i))
  rintro (i|i)
  · exact hl (.inl (.inr i))
  · exact hl (.inr (.inr i))

lemma shown_lock (hp : (augment P f).lock) (n : ℕ) : (shown P f n).lock := by
  induction n with
  | zero =>
    intro x y z h
    exact idle x y z ⟨h.1,h.2.1,fun i => nomatch i⟩
  | succ n ih =>
    intro x y z h
    obtain ⟨a,b⟩ := split (P:=P) (f:=f) (n:=n) (x:=x) (y:=y) (z:=z) h.2.2
    exact hp.join ih x y z ⟨h.1,h.2.1,fun i => Sum.casesOn i a b⟩

private lemma front_bit (a b c : Bool) (h : pulse a b c) :
    bit a + bit b + bit c = 1 := by
  cases a <;> cases b <;> cases c <;> simp [pulse,hit,bit] at *

lemma front (hp : (augment P f).lock) (n : ℕ) (x y z : (path P n).A)
    (hv : visible (shown P f n) x y z)
    (h : pulse ((path P n).src x) ((path P n).src y) ((path P n).src z)) :
    heads P n x + heads P n y + heads P n z = n+1 := by
  induction n with
  | zero => exact front_bit x y z h
  | succ n ih =>
    obtain ⟨a,b⟩ := split (P:=P) (f:=f) (n:=n) (x:=x) (y:=y) (z:=z) hv
    let V := path P n
    change (join P V).A at x y z
    have h' : pulse (P.src x.val.1) (P.src y.val.1) (P.src z.val.1) := h
    have next : pulse (V.src x.val.2) (V.src y.val.2) (V.src z.val.2) := by
      rw [x.property,y.property,z.property]
      simp only [pulse,Bool.not_not]
      exact push (P:=augment P f) hp a h'
    have hr := ih x.val.2 y.val.2 z.val.2 b next
    have hl := front_bit _ _ _ h'
    change (bit (P.src x.val.1) + heads P n x.val.2) +
      (bit (P.src y.val.1) + heads P n y.val.2) +
      (bit (P.src z.val.1) + heads P n z.val.2) = n+1+1
    omega

lemma back (hp : (augment P f).lock) (n : ℕ) (x y z : (path P n).A)
    (hv : visible (shown P f n) x y z)
    (h : pulse ((path P n).dst x) ((path P n).dst y) ((path P n).dst z)) :
    heads P n x + heads P n y + heads P n z = 2*(n+1) := by
  have two : ∀ a b c : Bool, ¬hit a b c → bit a + bit b + bit c = 2 := by decide
  induction n with
  | zero =>
    change Bool at x y z
    apply two
    change pulse (!x) (!y) (!z) at h
    simpa only [pulse,Bool.not_not] using h
  | succ n ih =>
    obtain ⟨a,b⟩ := split (P:=P) (f:=f) (n:=n) (x:=x) (y:=y) (z:=z) hv
    let V := path P n
    change (join P V).A at x y z
    have h' : pulse (V.dst x.val.2) (V.dst y.val.2) (V.dst z.val.2) := h
    have prev : pulse (P.dst x.val.1) (P.dst y.val.1) (P.dst z.val.1) := by
      have e := pull (shown_lock hp n) b h'
      change ¬hit (V.src x.val.2) (V.src y.val.2) (V.src z.val.2) at e
      rw [x.property,y.property,z.property] at e
      exact e
    have hr := ih x.val.2 y.val.2 z.val.2 b h'
    have hl : bit (P.src x.val.1) + bit (P.src y.val.1) + bit (P.src z.val.1) = 2 :=
      two _ _ _ (pull (P:=augment P f) hp a prev)
    change (bit (P.src x.val.1) + heads P n x.val.2) +
      (bit (P.src y.val.1) + heads P n y.val.2) +
      (bit (P.src z.val.1) + heads P n z.val.2) = 2*(n+1+1)
    omega

theorem charge (hp : (augment P f).lock) (n : ℕ) :
    Charge (shown P f n) (fun x => 3*(heads P n x : ℤ) - 2*(n+1 : ℕ))
      (fun x => 3*(heads P n x : ℤ) - (n+1 : ℕ)) where
  safe := shown_lock hp n
  front x y z hv h := by have := front hp n x y z hv h; omega
  back x y z hv h := by have := back hp n x y z hv h; omega

end Ribbon
end

-- TwinPath
section
/- Two independent junctions, so the right pins may be permuted. -/
open Growth Marked Marked.Block Flow
namespace Twin
variable {I B J : Type} {P : Block I} {H K : Junction B J}
variable [Fintype J]

abbrev Row (H K : Junction B J) (P : Block I) := H.A × K.A × (J → P.A)

def fits (H K : Junction B J) (P : Block I) (accept : (J → P.A) → Prop) (x : Row H K P) : Prop :=
  accept x.2.2 ∧ (∀ j, H.inner x.1 j = !P.src (x.2.2 j)) ∧
    (∀ j, K.inner x.2.1 j = !P.dst (x.2.2 j))

noncomputable section
open Classical

def parallel (H K : Junction B J) (P : Block I) (accept : (J → P.A) → Prop) :
    Block (B ⊕ B ⊕ J × I) where
  A := {x : Row H K P // fits H K P accept x}
  src x := H.outer x.val.1
  dst x := K.outer x.val.2.1
  emit x := Sum.elim (H.emit x.val.1) (Sum.elim (K.emit x.val.2.1)
    (fun i => P.emit (x.val.2.2 i.1) i.2))

variable {lo hi : P.A → ℤ} {accept : (J → P.A) → Prop}
  {x y z : (parallel H K P accept).A}

lemma left_in (x y z : (parallel H K P accept).A) (j : J) :
    hit (H.inner x.val.1 j) (H.inner y.val.1 j) (H.inner z.val.1 j) ↔
      hit (!P.src (x.val.2.2 j)) (!P.src (y.val.2.2 j)) (!P.src (z.val.2.2 j)) := by
  rw [x.property.2.1,y.property.2.1,z.property.2.1]

lemma right_in (x y z : (parallel H K P accept).A) (j : J) :
    hit (K.inner x.val.2.1 j) (K.inner y.val.2.1 j) (K.inner z.val.2.1 j) ↔
      hit (!P.dst (x.val.2.2 j)) (!P.dst (y.val.2.2 j)) (!P.dst (z.val.2.2 j)) := by
  rw [x.property.2.2,y.property.2.2,z.property.2.2]

lemma strand (h : visible (parallel H K P accept) x y z) (j : J) :
    visible P (x.val.2.2 j) (y.val.2.2 j) (z.val.2.2 j) :=
  fun i => h (.inr (.inr (j,i)))

lemma alternatives (hc : Charge P lo hi)
    (hg : ∀ u, accept u → ∀ j k, lo (u j) < hi (u k))
    (h : visible (parallel H K P accept) x y z) :
    (∀ j,hit (H.inner x.val.1 j) (H.inner y.val.1 j) (H.inner z.val.1 j)) ∨
    (∀ j,hit (K.inner x.val.2.1 j) (K.inner y.val.2.1 j) (K.inner z.val.2.1 j)) := by
  by_contra! bad
  obtain ⟨⟨j,hj⟩,⟨k,hk⟩⟩ := bad
  rw [left_in x y z j] at hj
  rw [right_in x y z k] at hk
  have l := hc.front _ _ _ (strand h j) hj
  have r := hc.back _ _ _ (strand h k) hk
  have hx := hg _ x.property.1 k j
  have hy := hg _ y.property.1 k j
  have hz := hg _ z.property.1 k j
  omega

/-- Once the junction on one side agrees, each ordinary path transmits
compatibility to the opposite junction. -/
theorem parallel_lock (hc : Charge P lo hi) (hH : H.safe) (hK : K.safe)
    (hg : ∀ u, accept u → ∀ j k, lo (u j) < hi (u k)) :
    (parallel H K P accept).lock := by
  intro x y z h
  have v : visible (parallel H K P accept) x y z := h.2.2
  have leq := hH x.val.1 y.val.1 z.val.1 h.1
  have req := hK x.val.2.1 y.val.2.1 z.val.2.1 h.2.1
  have lvis : ∀ i, hit (H.emit x.val.1 i) (H.emit y.val.1 i) (H.emit z.val.1 i) :=
    fun i => v (.inl i)
  have rvis : ∀ i, hit (K.emit x.val.2.1 i) (K.emit y.val.2.1 i) (K.emit z.val.2.1 i) :=
    fun i => v (.inr (.inl i))
  have input (hl : x.val.1 = y.val.1 ∧ y.val.1 = z.val.1) (j : J) :
      hit (P.src (x.val.2.2 j)) (P.src (y.val.2.2 j)) (P.src (z.val.2.2 j)) := by
    have a := x.property.2.1 j
    have b := y.property.2.1 j
    rw [hl.1,hl.2,z.property.2.1] at a
    rw [hl.2,z.property.2.1] at b
    rw [← Bool.not_inj a,← Bool.not_inj b]
    exact hit_diag _
  have output (hr : x.val.2.1 = y.val.2.1 ∧ y.val.2.1 = z.val.2.1) (j : J) :
      hit (P.dst (x.val.2.2 j)) (P.dst (y.val.2.2 j)) (P.dst (z.val.2.2 j)) := by
    have a := x.property.2.2 j
    have b := y.property.2.2 j
    rw [hr.1,hr.2,z.property.2.2] at a
    rw [hr.2,z.property.2.2] at b
    rw [← Bool.not_inj a,← Bool.not_inj b]
    exact hit_diag _
  have both : (x.val.1 = y.val.1 ∧ y.val.1 = z.val.1) ∧
      (x.val.2.1 = y.val.2.1 ∧ y.val.2.1 = z.val.2.1) := by
    rcases alternatives hc hg v with lh|rh
    · have ll := leq lh lvis
      refine ⟨ll,req ?_ rvis⟩
      intro j
      rw [right_in x y z j]
      exact byContradiction fun hh => pull hc.safe (strand v j) hh (input ll j)
    · have rr := req rh rvis
      refine ⟨leq ?_ lvis,rr⟩
      intro j
      rw [left_in x y z j]
      exact byContradiction fun hh => push hc.safe (strand v j) hh (output rr j)
  have sync (j : J) := hc.safe _ _ _
    ⟨input both.1 j,output both.2 j,strand v j⟩
  exact ⟨Subtype.ext (Prod.ext both.1.1 (Prod.ext both.2.1 (funext fun j => (sync j).1))),
    Subtype.ext (Prod.ext both.1.2 (Prod.ext both.2.2 (funext fun j => (sync j).2)))⟩

def theta (H K : Junction B J) (P : Block I) (n : ℕ) :=
  parallel H K (path P n) (spread P n)

end
end Twin

namespace Twin
open Ribbon
variable {I B J R : Type} [Fintype J] {P : Marked.Block I}
    {H K : Junction B J} {f : P.A → R → Bool}

def showTheta (H K : Junction B J) (P : Marked.Block I) (f : P.A → R → Bool)
    (n : ℕ) (x : (theta H K P n).A) (i : J × space R n) :=
  showPath P f n (x.val.2.2 i.1) i.2

theorem recover (hh : H.safe) (hk : K.safe) (hp : (augment P f).lock) (n : ℕ) :
    (augment (theta H K P n) (showTheta H K P f n)).lock := by
  have a : (parallel H K (shown P f n) (spread P n)).lock := by
    apply parallel_lock (charge hp n) hh hk
    intro w h j k
    have e := h j k
    omega
  intro x y z h
  refine a x y z ⟨h.1,h.2.1,?_⟩
  rintro (i|i|⟨j,i|i⟩)
  · exact h.2.2 (.inl (.inl i))
  · exact h.2.2 (.inl (.inr (.inl i)))
  · exact h.2.2 (.inl (.inr (.inr (j,i))))
  · exact h.2.2 (.inr (j,i))

end Twin
end

-- RibbonCost
section
open Growth Growth.Binary Marked Marked.Tri Flow Finset

namespace Ribbon
set_option maxHeartbeats 3000000
set_option maxRecDepth 7000
lemma simple : usual.Nodup := by decide

end Ribbon
end

-- RibbonFast
section
open Growth Marked Marked.Tri Flow
namespace Ribbon

/- The same hidden costs occur for many pairs of hubs. Count the four
   kinds of endpoint pairs first, and evaluate the window once per
   histogram. All equalities here hold for every rate and length. -/

abbrev Kind := Bool × Bool
def times (k : Kind) : List Kind → ℕ
  | [] => 0
  | t::xs => (if k = t then 1 else 0) + times k xs

def cost4 (M : Matrix) (p q r s : ℕ) :=
  M false false ^ p * M false true ^ q * M true false ^ r * M true true ^ s

lemma price4 (M : Matrix) (w : List Kind) :
    cost4 M (times (false,false) w) (times (false,true) w) (times (true,false) w)
      (times (true,true) w) = (w.map fun k => M k.1 k.2).prod := by
  induction w with
  | nil => simp [cost4,times]
  | cons k w ih =>
    rw [List.map_cons,List.prod_cons,← ih]
    rcases k with ⟨a,b⟩
    cases a <;> cases b <;> simp [cost4,times,pow_add] <;> ring

end Ribbon
end

-- TwinCost
section
open Finset Marked Marked.Tri Flow
namespace Twin
variable {I B J : Type} [Fintype I] [Fintype B] [Fintype J]
noncomputable section
open Classical
def close (m q : Bool → (J → Bool) → ℕ) (L : (J → Bool) → (J → Bool) → ℕ) : Matrix :=
  fun a b => ∑ s, m a s * ∑ t, q (!b) t * L s t

lemma at_rows {J B : Type} [Fintype J] [Fintype B] (H K : Junction B J) (r : Rate)
    (L : (J → Bool) → (J → Bool) → ℕ) (a b : Bool) :
    close (pins r H) (pins r K) L a b =
      ∑ x : H.A, if H.outer x = a then bill r H x *
        (∑ y : K.A, if K.outer y = (!b) then bill r K y * L (H.inner x) (K.inner y) else 0)
        else 0 := by
  unfold close
  rw [←gather]
  simp only [gather]

end
end Twin
end

-- Spokes
section
open Growth Marked Flow Ribbon
namespace Spokes

def pin (i : Fin 7) := if i.val = 0 then 0 else i.val + 1

def hub : Junction Empty (Fin 7) where
  A := Growth.Rail.Row
  outer x := x.val.testBit 1
  inner x i := x.val.testBit (pin i)
  emit _ e := nomatch e

theorem safe : hub.safe := by
  intro x y z h g _
  refine Rail.to_flag (g 6) (g 0) ?_ ?_
  · intro i
    fin_cases i
    · exact g 2
    · exact g 3
    · exact g 4
    · exact g 5
  intro i
  fin_cases i
  · exact h
  · exact g 1

end Spokes
end

-- SpokeCount
section
open Growth Growth.Binary Marked Marked.Tri Flow Finset
namespace Spokes
set_option maxHeartbeats 3600000
set_option maxRecDepth 7500

def points (a : Bool) (v : ℕ → ℕ) :=
  (usual.map fun x => if x.testBit 1 = a then v x else 0).sum

def mask (x : ℕ) (i : Fin 7) := x.testBit (pin i)

lemma collapse (r : Rate) (a : Bool) (f : (Fin 7 → Bool) → ℕ) :
    (∑ x : hub.A, if hub.outer x = a then bill r hub x * f (hub.inner x) else 0) =
      points a (fun x => f (mask x)) := by
  let g := fun x : ℕ => if x.testBit 1 = a then f (mask x) else 0
  trans ∑ x ∈ usual.toFinset, g x
  · rw [← sum_attach usual.toFinset g]
    apply sum_congr rfl
    intro x _
    simp only [bill,Fintype.prod_empty,one_mul]
    rfl
  exact List.sum_toFinset g Ribbon.simple

end Spokes
end

-- SecondCount
section
open Growth Growth.Binary Marked Marked.Tri Flow Finset
namespace SecondPort
set_option maxHeartbeats 3600000
set_option maxRecDepth 7500

def points (a : Bool) (v : ℕ → ℕ) :=
  (usual.map fun x => if x.testBit 7 = a then v x else 0).sum

end SecondPort
end

-- NestedBounds
section
open Flow Finset
namespace Stack49

def scaled (k : ℕ) (M : Matrix) : Matrix := fun a b => k * M a b

lemma level_scale (k : ℕ) (M : Matrix) (n j : ℕ) (a b : Bool) :
    level (scaled k M) n j a b = k^n * level M n j a b := by
  induction n generalizing j a with
  | zero => simp [level]
  | succ n ih =>
    rw [level,level]
    split
    · rw [ih,ih,pow_succ]
      unfold scaled
      ring
    simp

lemma level_le {M N : Matrix} (h : ∀ a b,M a b ≤ N a b) (n j : ℕ) (a b : Bool) :
    level M n j a b ≤ level N n j a b := by
  induction n generalizing j a with
  | zero => simp [level]
  | succ n ih =>
    rw [level,level]
    split
    · exact Nat.add_le_add (Nat.mul_le_mul (h _ _) (ih _ _)) (Nat.mul_le_mul (h _ _) (ih _ _))
    exact le_rfl

lemma eval_scale (k : ℕ) (M : Matrix) (n l u : ℕ) (a b : Bool) :
    Flow.evaluate (scaled k M) n l u a b = k^n * Flow.evaluate M n l u a b := by
  unfold Flow.evaluate windowSum
  generalize List.range (n+2) = w
  induction w with
  | nil => simp
  | cons j w ih =>
    simp only [List.map_cons,List.sum_cons,ih,Nat.mul_add]
    split <;> simp [level_scale]

lemma eval_le {M N : Matrix} (h : ∀ a b,M a b ≤ N a b) (n l u : ℕ) (a b : Bool) :
    Flow.evaluate M n l u a b ≤ Flow.evaluate N n l u a b := by
  unfold Flow.evaluate windowSum
  generalize List.range (n+2) = w
  induction w with
  | nil => simp
  | cons j w ih =>
    simp only [List.map_cons,List.sum_cons]
    refine Nat.add_le_add ?_ ih
    split
    · exact level_le h _ _ _ _
    exact le_rfl

abbrev Pins := Fin 7 → Bool
def group (M : Matrix) (x y : Pins) : ℕ := ∏ j, M (!(x j)) (y j)
def lowerPrice (n : ℕ) (L U : Matrix) (x y : Pins) : ℕ :=
  ∑ l ∈ range (n+2), (group (Flow.evaluate L n l (l+n/3)) x y -
    group (Flow.evaluate U n (l+1) (l+n/3)) x y)

lemma group_scale (s : ℕ) (M : Matrix) (n l u : ℕ) (x y : Pins) :
    group (Flow.evaluate (scaled s M) n l u) x y =
      s^(n*7) * group (Flow.evaluate M n l u) x y := by
  simp only [group,eval_scale,prod_mul_distrib,prod_const,card_univ,Fintype.card_fin,pow_mul]

lemma group_le {M N : Matrix} (h : ∀ a b,M a b ≤ N a b) (n l u : ℕ) (x y : Pins) :
    group (Flow.evaluate M n l u) x y ≤ group (Flow.evaluate N n l u) x y := by
  exact Finset.prod_le_prod (fun _ _ => eval_le h n l u _ _)

/-- The subtracted window is bounded from above. -/
lemma price_le {L M U : Matrix} {s : ℕ}
    (hl : ∀ a b, scaled s L a b ≤ M a b)
    (hu : ∀ a b, M a b ≤ scaled s U a b)
    (n : ℕ) (x y : Pins) :
    s^(n*7) * lowerPrice n L U x y ≤ price n (Flow.evaluate M n) x y := by
  unfold lowerPrice price
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro l _
  rw [Nat.mul_sub,← group_scale,← group_scale]
  exact tsub_le_tsub (group_le hl n l (l+n/3) x y)
                       (group_le hu n (l+1) (l+n/3) x y)

theorem close_le (A B : Bool → Pins → ℕ) {g f : Pins → Pins → ℕ} {k : ℕ}
    (h : ∀ x y, k * f x y ≤ g x y) (a b : Bool) :
    k * Twin.close A B f a b ≤ Twin.close A B g a b := by
  unfold Twin.close
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro s _
  rw [Nat.mul_left_comm,Finset.mul_sum]
  apply Nat.mul_le_mul_left
  apply Finset.sum_le_sum
  intro t _
  rw [Nat.mul_left_comm]
  exact Nat.mul_le_mul_left _ (h _ _)

end Stack49
end

-- NestedBase
section
open Growth Marked Marked.Tri Flow

namespace Stack49
def rate : Rate := ⟨786753307739904,by decide,8812529487520102,by decide,0,0,0⟩
end Stack49
end

-- NestedOuter
section
open Growth Growth.Binary Marked Marked.Tri Flow Finset

namespace Stack49
open SecondPort

/-- Right pins in path order. Positions are numbered from zero. -/
def wire : Fin 7 → ℕ := ![0, 1, 2, 4, 6, 5, 3]

def other : Junction Empty (Fin 7) where
  A := Rail.Row
  outer x := x.val.testBit 7
  inner x i := x.val.testBit (wire i)
  emit _ e := nomatch e

lemma safe_other : other.safe := by
  intro x y z h g _
  refine Rail.to_flag (h) (g 0) ?_ ?_
  · intro i
    fin_cases i
    · exact g 6
    · exact g 3
    · exact g 5
    · exact g 4
  intro i
  fin_cases i
  · exact g 1
  · exact g 2


def endBits (x : ℕ) (i : Fin 7) := x.testBit (wire i)

lemma lastRow (r : Rate) (a : Bool) (f : (Fin 7 → Bool) → ℕ) :
    (∑ x : other.A, if other.outer x = a then bill r other x * f (other.inner x) else 0) =
      points a (fun x => f (endBits x)) := by
  let g := fun x : ℕ => if x.testBit 7 = a then f (endBits x) else 0
  trans ∑ x ∈ usual.toFinset, g x
  · rw [← sum_attach usual.toFinset g]
    apply sum_congr rfl
    intro x _
    simp only [bill,Fintype.prod_empty,one_mul]
    rfl
  exact List.sum_toFinset g Ribbon.simple

def kindList (x y : ℕ) : List Ribbon.Kind :=
  [(!x.testBit 0,y.testBit 0),
   (!x.testBit 2,y.testBit 1),
   (!x.testBit 3,y.testBit 2),
   (!x.testBit 4,y.testBit 4),
   (!x.testBit 5,y.testBit 6),
   (!x.testBit 6,y.testBit 5),
   (!x.testBit 7,y.testBit 3)]

lemma factorize (M : Matrix) (x y : ℕ) :
    (∏ j, M (!(Spokes.mask x j)) (endBits y j)) =
      ((kindList x y).map fun k => M k.1 k.2).prod := by
  simp only [Fin.prod_univ_succ, Fin.prod_univ_zero, kindList, List.map_cons, List.map_nil,
    List.prod_cons, List.prod_nil]
  rfl


end Stack49
end
