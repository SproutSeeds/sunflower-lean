module

public import BinaryAlign
public import Decode
public import StepRate
public import Convention
public import Cosets
public import RailAlphabet
public import CapRate

@[expose] public section

-- PairJoin
section
/- Three simultaneous tilings after local mask tests.
   The scores count oriented wires, including the initial and final wires.
   A missing internal wire of an inserted pair contributes 2 to its own path.
   The two Boolean indices record absence of pairs and equality of labels. -/
namespace PairJoin

def Uniform (a : Nat) : Prop := a = 0 ∨ a = 3

inductive Path : Nat → Nat → Nat → Nat → Bool → Bool → Prop where
  | nil (a : Nat) (bound : a ≤ 3) : Path 0 a a a true true
  | ordinary {a b c n s : Nat} {e p r : Bool}
      (localRule : a ≠ 2 → b ≠ 1 → Uniform a ∧ Uniform b ∧ e = true)
      (tail : Path n b c s p r) :
      Path (n+1) a c (a+s) p (e && r)
  | allPairs {b c n s : Nat} {e p r : Bool}
      (localRule : b ≠ 1 → Uniform b ∧ e = true)
      (tail : Path n b c s p r) :
      Path (n+2) 0 c (6+s) false (e && r)
  | onePair {b c n s : Nat} {p r : Bool}
      (tail : Path n b c s p r) :
      Path (n+2) 2 c (2+2+s) false false

variable {n a b s : Nat} {p r : Bool}

theorem forward (w : Path n a b s p r) (h : a = 1) :
    b = 1 ∧ s = n+1 ∧ p = true := by
  induction w with
  | nil => simp [h]
  | ordinary rule _ ih =>
    have step := rule (by omega)
    unfold Uniform at step
    have next := ih (by omega)
    exact ⟨next.1, by omega, next.2.2⟩
  | allPairs | onePair => contradiction

theorem backward (w : Path n a b s p r) (h : b = 2) :
    a = 2 ∧ s = 2*(n+1) := by
  induction w with
  | nil => omega
  | ordinary rule _ ih =>
    obtain ⟨hb, hs⟩ := ih h
    unfold Uniform at rule
    omega
  | allPairs rule _ ih =>
    obtain ⟨hb, hs⟩ := ih h
    unfold Uniform at rule
    omega
  | onePair _ ih =>
    obtain ⟨hb, hs⟩ := ih h
    omega

theorem recover (w : Path n a b s p r) (hl : a ≠ 2) (hr : b ≠ 1) :
    Uniform a ∧ Uniform b ∧ r = true := by
  induction w with
  | nil => exact ⟨by unfold Uniform; omega, by unfold Uniform; omega, rfl⟩
  | ordinary rule tail ih =>
    have hb := fun h => hr (forward tail h).1
    obtain ⟨ha, hu, he⟩ := rule hl hb
    obtain ⟨_, hc, ht⟩ := ih (by unfold Uniform at hu; omega) hr
    exact ⟨ha, hc, by simp [he, ht]⟩
  | allPairs rule tail ih =>
    have hb := fun h => hr (forward tail h).1
    obtain ⟨hu, he⟩ := rule hb
    obtain ⟨_, hc, ht⟩ := ih (by unfold Uniform at hu; omega) hr
    exact ⟨Or.inl rfl, hc, by simp [he, ht]⟩
  | onePair => contradiction

/-- A left and a right violation cannot coexist. The spread premise is
    needed only when every member of the first path is ordinary. -/
theorem separate {t : Nat} {q z : Bool}
    (x : Path n 1 b s p r) (y : Path n a 2 t q z)
    (spread : p = true → t ≤ s + 3 * (n / 3)) : False := by
  obtain ⟨_, hx, clean⟩ := forward x rfl
  obtain ⟨_, hy⟩ := backward y rfl
  have := spread clean
  omega

end PairJoin
end

-- PairCells
section
open Growth Growth.Binary
namespace PairJoin
set_option maxRecDepth 5000
set_option maxHeartbeats 7000000
def X : ℕ := 473 * 262144
def Y : List ℕ := [47,62,79,94,103,118]

def enter (u : ℕ) := Walk.enter 6 u
def leave (u : ℕ) := !(Walk.out u)
def bareMask (u : ℕ) := u &&& 120
def slots (a : ℕ) (j : Fin 2) := letters (field a j)
def See (a b c : ℕ) : Prop :=
  sf (bareMask a) (bareMask b) (bareMask c) ∧
  ∀ j, ∃ u ∈ slots a j, ∃ v ∈ slots b j, ∃ w ∈ slots c j, sf u v w

lemma See.rotate {a b c : ℕ} (h : See a b c) : See b c a := by
  refine ⟨sf_cycle h.1, fun j => ?_⟩
  obtain ⟨u,hu,v,hv,w,hw,f⟩ := h.2 j
  exact ⟨v,hv,w,hw,u,hu,sf_cycle f⟩

lemma See.flip {a b c : ℕ} (h : See a b c) : See b a c := by
  refine ⟨sf_flip h.1, fun j => ?_⟩
  obtain ⟨u,hu,v,hv,w,hw,f⟩ := h.2 j
  exact ⟨v,hv,u,hu,w,hw,sf_flip f⟩

def possible (a b c : ℕ) : Bool :=
  decide (sf (bareMask a) (bareMask b) (bareMask c)) &&
  maybe (field a 0) (field b 0) (field c 0) &&
  maybe (field a 1) (field b 1) (field c 1) &&
  !(screen 10 (slots a 0) (slots b 0) (slots c 0) false) &&
  !(screen 10 (slots a 1) (slots b 1) (slots c 1) false)

lemma See.pass {a b c : ℕ} (h : See a b c) : possible a b c = true := by
  have H (j : Fin 2) : screen 10 (slots a j) (slots b j) (slots c j) false ≠ true := by
    obtain ⟨u,hu,v,hv,w,hw,f⟩ := h.2 j
    exact fun bad => Growth.separate bad u hu v hv w hw f
  have m (j : Fin 2) : maybe (field a j) (field b j) (field c j) = true := by
    obtain ⟨u,hu,v,hv,w,hw,f⟩ := h.2 j
    exact Growth.Binary.sound hu hv hw f
  simp [possible,h.1,m, Bool.eq_false_iff.mpr (H 0), Bool.eq_false_iff.mpr (H 1)]

lemma guardCheck : ∀ a ∈ book, ∀ b ∈ book, possible X a b = true →
    enter a = true ∧ enter b = true ∧ leave a = false ∧ leave b = false := by
  decide +kernel

lemma crossCheck : ∀ y ∈ Y, ∀ a ∈ book, possible X y a = false := by
  decide +kernel

lemma twoCheck : ∀ u ∈ X :: book, ∀ a ∈ Y, ∀ b ∈ Y, possible u a b = false := by
  decide +kernel

lemma tailCheck : ∀ a ∈ Y, ∀ b ∈ Y, ∀ c ∈ Y,
    sf (bareMask a) (bareMask b) (bareMask c) →
    hit (Walk.out a) (Walk.out b) (Walk.out c) → a = b ∧ b = c := by
  decide +kernel
end PairJoin
end

-- PairLogic
section
open Growth Growth.Binary
namespace PairJoin

def cnt (x y z : Bool) : ℕ := x.toNat + y.toNat + z.toNat
lemma ok (x y z : Bool) : cnt x y z ≠ 2 → hit x y z := by
  cases x <;> cases y <;> cases z <;> decide
lemma rev (x y z : Bool) : cnt (!x) (!y) (!z) ≠ 1 → hit x y z := by
  cases x <;> cases y <;> cases z <;> decide
lemma uniform (x : Bool) : Uniform (cnt x x x) := by
  cases x <;> simp [Uniform,cnt]

lemma See.visible {a b c : ℕ} (h : See a b c) :
    ∀ j, hit (plain a j) (plain b j) (plain c j) := by
  intro j
  have h₁ := congrArg (fun k : ℕ => k.testBit (j.val+3)) h.1.1
  have h₂ := congrArg (fun k : ℕ => k.testBit (j.val+3)) h.1.2
  have t : (120 : ℕ).testBit (j.val+3) = true := by fin_cases j <;> decide
  simp only [bareMask,Nat.testBit_and,t,Bool.and_true] at h₁ h₂
  exact ⟨h₁,h₂⟩

lemma ordinary_rule {a b c} (ha : a ∈ book) (hb : b ∈ book) (hc : c ∈ book)
    (h : See a b c) (hi : cnt (enter a) (enter b) (enter c) ≠ 2)
    (ho : cnt (leave a) (leave b) (leave c) ≠ 1) :
    Uniform (cnt (enter a) (enter b) (enter c)) ∧
    Uniform (cnt (leave a) (leave b) (leave c)) ∧ decide (a = b ∧ b = c) = true := by
  have hx := Growth.Binary.compare ha hb hc
    ⟨bare (ok _ _ _ hi) (rev (Walk.out a) (Walk.out b) (Walk.out c) ho) h.visible,h.2⟩
  obtain ⟨rfl,rfl⟩ := hx
  exact ⟨uniform _, uniform _, by simp⟩

lemma aligned_rule {a b c} (ha : a ∈ PairJoin.Y) (hb : b ∈ PairJoin.Y)
    (hc : c ∈ PairJoin.Y) (h : See a b c)
    (ho : cnt (leave a) (leave b) (leave c) ≠ 1) :
    Uniform (cnt (leave a) (leave b) (leave c)) ∧ decide (a = b ∧ b = c) = true := by
  obtain ⟨rfl,rfl⟩ := tailCheck a ha b hb c hc h.1
    (rev (Walk.out a) (Walk.out b) (Walk.out c) ho)
  exact ⟨uniform _,by simp⟩

/-- An independent tiling on the given number of cells. The two ports are oriented.
    The natural number after the two ports is the score including the initial boundary. -/
inductive Tile : ℕ → List ℕ → Bool → Bool → ℕ → Bool → Prop where
  | nil (u : Bool) : Tile 0 [] u u u.toNat true
  | step {n xs v t p} (i : ℕ) (hi : i ∈ book) (rest : Tile n xs (leave i) v t p) :
      Tile (n+1) (i::xs) (enter i) v ((enter i).toNat + t) p
  | pair {n xs v t p} (i : ℕ) (hi : i ∈ PairJoin.Y) (rest : Tile n xs (leave i) v t p) :
      Tile (n+2) (X::i::xs) false v (2+t) false

inductive Seen : List ℕ → List ℕ → List ℕ → Prop where
  | nil : Seen [] [] []
  | step {a b c xs ys zs} (h : See a b c) (rest : Seen xs ys zs) :
      Seen (a::xs) (b::ys) (c::zs)

lemma Seen.rotate {xs ys zs} (h : Seen xs ys zs) : Seen ys zs xs := by
  induction h with
  | nil => exact .nil
  | step e _ ih => exact .step e.rotate ih

lemma Seen.split {a b c xs ys zs} (h : Seen (a::xs) (b::ys) (c::zs)) :
    See a b c ∧ Seen xs ys zs := by cases h; exact ⟨by assumption,by assumption⟩

lemma first {n xs a b s p} (h : Tile (n+1) xs a b s p) :
    ∃ i is, xs = i::is ∧ i ∈ X :: book := by
  cases h with
  | step i hi _ => exact ⟨i,_,rfl,List.mem_cons_of_mem _ hi⟩
  | pair i _ _ => exact ⟨X,_,rfl,by simp⟩

lemma noDouble {n xs a b s p i j ys zs} (h : Tile (n+1) xs a b s p)
    (hi : i ∈ PairJoin.Y) (hj : j ∈ PairJoin.Y) (H : Seen xs (i::ys) (j::zs)) : False := by
  obtain ⟨k,ks,rfl,hk⟩ := first h
  exact Bool.false_ne_true ((twoCheck k hk i hi j hj).symm.trans H.split.1.pass)

def Built (n : ℕ) (xs ys zs : List ℕ) (a b c u v w : Bool)
    (i j k : ℕ) (p q r : Bool) : Prop :=
  ∃ e, Path n (cnt a b c) (cnt u v w) (i+j+k) (p && q && r) e ∧
    (e = true → xs = ys ∧ ys = zs)

lemma Built.undo {n xs ys zs a b c u v w i j k p q r}
    (h : Built n ys zs xs b c a v w u j k i q r p) :
    Built n xs ys zs a b c u v w i j k p q r := by
  obtain ⟨e,t,f⟩ := h
  refine ⟨e,?_,fun H => ⟨((f H).1.trans (f H).2).symm,(f H).1⟩⟩
  simpa only [cnt, Nat.add_comm, Nat.add_left_comm, Nat.add_assoc,
    Bool.and_comm, Bool.and_left_comm, Bool.and_assoc] using t

end PairJoin
end

-- PairBuild
section
open Growth Growth.Binary
namespace PairJoin

def Derive (n : ℕ) : Prop :=
  ∀ {xs ys zs a b c u v w i j k p q r},
    Tile n xs a u i p → Tile n ys b v j q → Tile n zs c w k r →
    Seen xs ys zs → Built n xs ys zs a b c u v w i j k p q r

private lemma mono {n} (ih : Derive n) {xs ys zs u v w i j k p q r x y z}
    (hx : x ∈ book) (hy : y ∈ book) (hz : z ∈ book)
    (tx : Tile n xs (leave x) u i p) (ty : Tile n ys (leave y) v j q)
    (tz : Tile n zs (leave z) w k r) (h : Seen (x::xs) (y::ys) (z::zs)) :
    Built (n+1) (x::xs) (y::ys) (z::zs) (enter x) (enter y) (enter z)
      u v w ((enter x).toNat+i) ((enter y).toNat+j) ((enter z).toNat+k) p q r := by
  obtain ⟨e,t,eq⟩ := ih tx ty tz h.split.2
  refine ⟨decide (x=y ∧ y=z) && e,?_,?_⟩
  · have f := Path.ordinary (ordinary_rule hx hy hz h.split.1) t
    simpa only [cnt,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using f
  · simp only [Bool.and_eq_true,decide_eq_true_eq]
    rintro ⟨⟨rfl,rfl⟩,he⟩
    rw [(eq he).1,(eq he).2]
    exact ⟨rfl,rfl⟩

private lemma together {n} (ih : Derive n) {xs ys zs u v w i j k p q r x y z}
    (hx : x ∈ PairJoin.Y) (hy : y ∈ PairJoin.Y) (hz : z ∈ PairJoin.Y)
    (tx : Tile n xs (leave x) u i p) (ty : Tile n ys (leave y) v j q)
    (tz : Tile n zs (leave z) w k r)
    (h : Seen (X::x::xs) (X::y::ys) (X::z::zs)) :
    Built (n+2) (X::x::xs) (X::y::ys) (X::z::zs) false false false
      u v w (2+i) (2+j) (2+k) false false false := by
  obtain ⟨e,t,eq⟩ := ih tx ty tz h.split.2.split.2
  refine ⟨decide (x=y ∧ y=z) && e,?_,?_⟩
  · have f := Path.allPairs (aligned_rule hx hy hz h.split.2.split.1) t
    rw [show 2+i+(2+j)+(2+k) = 6+(i+j+k) by omega]
    exact f
  · simp only [Bool.and_eq_true,decide_eq_true_eq]
    rintro ⟨⟨rfl,rfl⟩,he⟩
    rw [(eq he).1,(eq he).2]
    exact ⟨rfl,rfl⟩

private lemma mixed {n} (ih : Derive n) {xs ys zs u v w i j k p q r x y z}
    (hx : x ∈ PairJoin.Y) (hy : y ∈ book) (hz : z ∈ book)
    (tx : Tile n xs (leave x) u i p) (ty : Tile (n+1) ys (leave y) v j q)
    (tz : Tile (n+1) zs (leave z) w k r)
    (h : Seen (X::x::xs) (y::ys) (z::zs)) :
    Built (n+2) (X::x::xs) (y::ys) (z::zs) false (enter y) (enter z)
      u v w (2+i) ((enter y).toNat+j) ((enter z).toNat+k) false q r := by
  obtain ⟨a,b,c,d⟩ := guardCheck y hy z hz h.split.1.pass
  generalize ey : leave y = b' at ty
  generalize ez : leave z = c' at tz
  cases ty with
  | step y' hy' ty' =>
    cases tz with
    | step z' hz' tz' =>
      obtain ⟨e,t,_⟩ := ih tx ty' tz' h.split.2.split.2
      refine ⟨false,?_,by simp⟩
      rw [a,b]
      simp only [Bool.false_and,Bool.toNat_true]
      have f := Path.onePair t
      have fy : enter y' = false := ey.symm.trans c
      have fz : enter z' = false := ez.symm.trans d
      simp only [fy,fz,Bool.toNat_false]
      convert f using 1 <;> first | rfl | omega
    | pair z' hz' tz' =>
      exact False.elim (Bool.false_ne_true ((crossCheck x hx y' hy').symm.trans
        h.split.2.split.1.rotate.rotate.pass))
  | pair y' hy' ty' =>
    cases tz with
    | step z' hz' tz' =>
      exact False.elim (Bool.false_ne_true ((crossCheck x hx z' hz').symm.trans
        h.split.2.split.1.flip.pass))
    | pair z' hz' tz' =>
      exact False.elim (noDouble tx hy' hz' h.split.2.split.2)

theorem derive (n : ℕ) : Derive n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro xs ys zs a b c u v w i j k p q r tx ty tz h
    cases tx with
    | nil a =>
      cases ty
      cases tz
      exact ⟨true,.nil _ (by cases a <;> cases b <;> cases c <;> decide),fun _ => ⟨rfl,rfl⟩⟩
    | step x hx tx =>
      cases ty with
      | step y hy ty =>
        cases tz with
        | step z hz tz => exact mono (ih _ (by omega)) hx hy hz tx ty tz h
        | pair z hz tz => exact (mixed (ih _ (by omega)) hz hx hy tz tx ty h.rotate.rotate).undo.undo
      | pair y hy ty =>
        cases tz with
        | step z hz tz => exact (mixed (ih _ (by omega)) hy hz hx ty tz tx h.rotate).undo
        | pair z hz tz => exact (noDouble tx hy hz h.split.2).elim
    | pair x hx tx =>
      cases ty with
      | step y hy ty =>
        cases tz with
        | step z hz tz => exact mixed (ih _ (by omega)) hx hy hz tx ty tz h
        | pair z hz tz => exact (noDouble ty hz hx h.split.2.rotate).elim
      | pair y hy ty =>
        cases tz with
        | step z hz tz => exact (noDouble tz hx hy h.split.2.rotate.rotate).elim
        | pair z hz tz => exact together (ih _ (by omega)) hx hy hz tx ty tz h
end PairJoin
end

-- Pivot
section
open Growth Growth.Binary
namespace PairJoin

/-- A mask of pins for which a comparison against another member of the
    same mask may be omitted. These are the raw eight-bit junction rows. -/
def exc (x : ℕ) : ℕ :=
  if x = 6 then 6 else
  if [248,185,233,241,121,217].contains x then x ^^^ 255 else 0

def once (x y z : ℕ) := (x ||| y ||| z) ^^^ ((x &&& y) ||| (x &&& z) ||| (y &&& z))
def twice (x y z : ℕ) := ((x &&& y) ||| (x &&& z) ||| (y &&& z)) ^^^ (x &&& y &&& z)
def exclude (x c : ℕ) := if (exc x &&& c) = 0 then 0 else exc x
def blocked (x y z : ℕ) :=
  let c := once x y z
  exclude x c ||| exclude y c ||| exclude z c

set_option maxHeartbeats 6000000 in
lemma cut : ∀ x ∈ usual, ∀ y ∈ usual, ∀ z ∈ usual,
    (x = y ∧ y = z) ∨ (twice x y z &&& blocked x y z) ≠ twice x y z := by
  decide +kernel

def total (x y z i : ℕ) := cnt (x.testBit i) (y.testBit i) (z.testBit i)
lemma oneAt (x y z i : ℕ) : (once x y z).testBit i = true ↔ total x y z i = 1 := by
  simp only [once,total,Nat.testBit_xor,Nat.testBit_and,Nat.testBit_or]
  cases x.testBit i <;> cases y.testBit i <;> cases z.testBit i <;> decide
lemma twoAt (x y z i : ℕ) : (twice x y z).testBit i = true ↔ total x y z i = 2 := by
  simp only [twice,total,Nat.testBit_xor,Nat.testBit_and,Nat.testBit_or]
  cases x.testBit i <;> cases y.testBit i <;> cases z.testBit i <;> decide

def freePin (x i j : ℕ) := ¬((exc x).testBit i = true ∧ (exc x).testBit j = true)

lemma clear {x c i j : ℕ} (h : (exclude x c).testBit i = false)
    (t : c.testBit j = true) : freePin x i j := by
  rintro ⟨hi,hj⟩
  have ne : exc x &&& c ≠ 0 := by
    intro he
    have f := congrArg (fun a : ℕ => a.testBit j) he
    simp [Nat.testBit_and,hj,t] at f
  simp [exclude,ne,hi] at h

lemma pivot {x y z : ℕ} (a : x ∈ usual) (b : y ∈ usual) (c : z ∈ usual)
    (ne : ¬(x=y ∧ y=z)) : ∃ i, total x y z i = 2 ∧
      ∀ j, total x y z j = 1 → freePin x i j ∧ freePin y i j ∧ freePin z i j := by
  have h := (cut x a y b z c).resolve_left ne
  have ex : ∃ i, (twice x y z).testBit i = true ∧ (blocked x y z).testBit i = false := by
    by_contra! hn
    apply h
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_and]
    cases he : (twice x y z).testBit i
    · rfl
    · simp [hn i he]
  obtain ⟨i,t,e⟩ := ex
  refine ⟨i,(twoAt x y z i).mp t,fun j hj => ?_⟩
  have f := (oneAt x y z j).mpr hj
  simp only [blocked,Nat.testBit_or,Bool.or_eq_false_iff] at e
  exact ⟨clear e.1.1 f,clear e.1.2 f,clear e.2 f⟩
end PairJoin
end

-- Seal
section
open Growth Growth.Binary
namespace PairJoin

abbrev Pin := Fin 7
def L : Pin → ℕ := ![0,2,3,4,5,6,7]
def R : Pin → ℕ := ![0,1,2,4,6,5,3]

def Covers (p : Pin → ℕ) (e : ℕ) : Prop :=
  ∀ i : Fin 8, i.val = e ∨ ∃ j : Pin, p j = i.val
lemma coverL : Covers L 1 := by unfold Covers; decide +kernel
lemma coverR : Covers R 7 := by unfold Covers; decide +kernel

lemma pin {x y z : ℕ} (a : x ∈ usual) (b : y ∈ usual) (c : z ∈ usual)
    {p e} (cv : Covers p e) (ext : total x y z e ≠ 2)
    (ne : ¬(x=y ∧ y=z)) : ∃ i : Pin, total x y z (p i) = 2 ∧
      ∀ j : Pin, total x y z (p j) = 1 →
      freePin x (p i) (p j) ∧ freePin y (p i) (p j) ∧ freePin z (p i) (p j) := by
  obtain ⟨u,hu,k⟩ := pivot a b c ne
  have lt : u < 8 := by
    by_contra! hn
    have ok8 : ∀ r ∈ usual, r < 2^8 := by decide +kernel
    have bound : (2:ℕ)^8 ≤ 2^u := Nat.pow_le_pow_right (by decide) hn
    unfold total at hu
    rw [Nat.testBit_eq_false_of_lt ((ok8 x a).trans_le bound),
        Nat.testBit_eq_false_of_lt ((ok8 y b).trans_le bound),
        Nat.testBit_eq_false_of_lt ((ok8 z c).trans_le bound)] at hu
    contradiction
  rcases cv ⟨u,lt⟩ with eq|⟨i,hi⟩
  · exact (ext ((show u=e from eq) ▸ hu)).elim
  change p i = u at hi
  exact ⟨i,hi.symm ▸ hu, fun j hj => by rw [hi]; exact k _ hj⟩

lemma inv (x y z : Bool) : cnt (!x) (!y) (!z) + cnt x y z = 3 := by
  cases x <;> cases y <;> cases z <;> decide

structure Fan where
  left : ℕ
  right : ℕ
  word : Pin → List ℕ
  score : Pin → ℕ
  clean : Pin → Bool

def Fan.fits (x : Fan) (n : ℕ) : Prop :=
  x.left ∈ usual ∧ x.right ∈ usual ∧
  (∀ i, Tile n (x.word i) (!(x.left.testBit (L i))) (x.right.testBit (R i))
      (x.score i) (x.clean i)) ∧
  (∀ i j, x.clean i = true → freePin x.left (L i) (L j) →
      freePin x.right (R j) (R i) → x.score j ≤ x.score i + n/3)

def Agree (x y z : Fan) : Prop :=
  x.left = y.left ∧ y.left = z.left ∧ x.right = y.right ∧ y.right = z.right ∧
    x.word = y.word ∧ y.word = z.word

theorem lock {x y z : Fan} {n : ℕ}
    (hx : x.fits n) (hy : y.fits n) (hz : z.fits n)
    (hl : total x.left y.left z.left 1 ≠ 2)
    (hr : total x.right y.right z.right 7 ≠ 2)
    (see : ∀ i, Seen (x.word i) (y.word i) (z.word i)) : Agree x y z := by
  let a (i : Pin) := total x.left y.left z.left (L i)
  let b (i : Pin) := total x.right y.right z.right (R i)
  let score (i : Pin) := x.score i + y.score i + z.score i
  let clean (i : Pin) := x.clean i && y.clean i && z.clean i
  have path (i : Pin) : ∃ e, Path n (3 - a i) (b i) (score i) (clean i) e ∧
      (e = true → x.word i = y.word i ∧ y.word i = z.word i) := by
    have w := derive n (hx.2.2.1 i) (hy.2.2.1 i) (hz.2.2.1 i) (see i)
    unfold Built at w
    have h := inv (x.left.testBit (L i)) (y.left.testBit (L i)) (z.left.testBit (L i))
    have g : 3 - a i = cnt (!(x.left.testBit (L i))) (!(y.left.testBit (L i)))
        (!(z.left.testBit (L i))) := by unfold a total; omega
    rw [g]
    exact w
  have low (i) (h : a i = 2) : b i = 1 ∧ score i = n+1 ∧ clean i = true := by
    obtain ⟨_,t,_⟩ := path i
    exact forward t (by omega)
  have high (i) (h : b i = 2) : a i = 1 ∧ score i = 2*(n+1) := by
    obtain ⟨_,t,_⟩ := path i
    have g := backward t h
    omega
  have left : x.left = y.left ∧ y.left = z.left := by
    by_contra ne
    obtain ⟨i,hi,pl⟩ := pin hx.1 hy.1 hz.1 coverL hl ne
    obtain ⟨e,m,t⟩ := low i hi
    have nr : ¬(x.right=y.right ∧ y.right=z.right) := by
      rintro ⟨g,f⟩
      unfold b total at e
      rw [g,f] at e
      have u := uniform (z.right.testBit (R i))
      unfold Uniform at u
      omega
    obtain ⟨j,hj,pr⟩ := pin hx.2.1 hy.2.1 hz.2.1 coverR hr nr
    obtain ⟨f,q⟩ := high j hj
    obtain ⟨a₁,a₂,a₃⟩ := pl j f
    obtain ⟨b₁,b₂,b₃⟩ := pr i e
    simp only [clean,Bool.and_eq_true] at t
    have k₁ := hx.2.2.2 i j t.1.1 a₁ b₁
    have k₂ := hy.2.2.2 i j t.1.2 a₂ b₂
    have k₃ := hz.2.2.2 i j t.2 a₃ b₃
    unfold score at m q
    omega
  have uni (i) : Uniform (a i) := by
    unfold a total
    rw [left.1,left.2]
    exact uniform _
  have right : x.right = y.right ∧ y.right = z.right := by
    by_contra ne
    obtain ⟨j,hj,_⟩ := pin hx.2.1 hy.2.1 hz.2.1 coverR hr ne
    have g := (high j hj).1
    have f := uni j
    unfold Uniform at f
    omega
  have same (i) : x.word i = y.word i ∧ y.word i = z.word i := by
    obtain ⟨e,w,g⟩ := path i
    have u := uni i
    have v : Uniform (b i) := by
      unfold b total
      rw [right.1,right.2]
      exact uniform _
    unfold Uniform at u v
    exact g (recover w (by omega) (by omega)).2.2
  exact ⟨left.1,left.2,right.1,right.2,funext fun i => (same i).1,funext fun i => (same i).2⟩
end PairJoin
end

-- WitnessData
section
namespace PairJoin
/-- Byte pairs of witness rows, indexed by two raw pins. -/
def packed : Nat → Nat
  | 163 => 1067617132865354722489516332746662906267951167265489178059031035146006053843303240606354569468355216849595410394849238216471600415004411293720072198402931221993506002717789504615108848932393167059246845095823088252755850210150677036870250071003957937845370855736187418251945766350454198922179751305609216
  | 114 => 1828421597812666093295884364540783251159541485987020121364267748081531725097781768845515170983574362950363461034063333720408640502647652992919942292085381369502626991265530128843840589148019693164412892277064175553383246038070341263850021208269328765845812403221010713232923985186799333523681180198174720
  | 170 => 1228343423804061394845238197918302990240975330408563278673622131441523221538914104629196475213454571975701868092456004322381562119889020205432501296081386091694304780645057851231036693300113727682783731875631156970331830273169756598883674353753616383614163802136221258098876257213838612377177998369554432
  | 99 => 1753414687461251118878128859432559762650173016180550999570210649663434756365291949178217173644151229202337587428299951704848290952350591848113993718047577839538942339421412983764199265920917053223643223189809651088999935698568318421195001857231594636799054794839444833820163628433798908270876073556770816
  | 58 => 1992695331860969057817942347894637207107109572620365787368541761086767602090083007132180529418062948676312407640808750170930320174679357697065284905845746712045531940472862788418043523095596703377754377143229706779407112560850072479335334725089518233799352630717258915947554074858962237896348145957797888
  | 248 => 489308391748060665820432407004334372037334767490627918275048796605109861985827705480818602113788617100661283186170334980582154335347711152525042729717758752920394668613116329777361021891008826177570896816944799465027192001155167688947762951547064748717738820725482996750303956765410103857564604606447616
  | 185 => 1933510156265507116482710258169735683583706786653773941846918265313602774360629932004801956677416041533225551663919192835650180461946570928713778064639707783508877807835461228179641463558092466764699813614924185681005610886686709033370416366260194312440460832621552906734700168272111018284770145551450112
  | 233 => 574757585387202956219741377853281020223225694766701425026160184070807825716969491326612766478799323803862042990888276445291141439918677027715130601038164553166327701533077522445591876749570358569461373883537048026739449925394271050947260737839876312412677626629577818773934017136954858318862102758096896
  | 241 => 489016545607874599271834823117885688733972235695130855005221622864890133729814227848533439716145500857614644949416896895352127474426611788565822950279166988535114592787764061525211591236520113954123969936091829479314933904059544047274098486041097937027374812444570599565737783474756584594818259557154816
  | 121 => 1990069865723113593516933482023816387077304522449375792723252491802539920519279340187564997523904199522390528381183518465362207673247876308428953274756270088750079888268817399672627315548221945050068745451529034744562264360368427726832820683861488463763919457795764578982132877801052484440253667239657472
  | 228 => 489728086458190644142005833695424258777599257441500863937960672512464629836457515732448520678187333712846683347283378645397802537244011820750003709312018458867757788935127501009507753916918311710360937425237524943384942643129723488616440100605483479614296610241538667563755942794234211533631507977666560
  | 53 => 2503473124755715787530634621738099416604616110019721076510445544847496245586554270708881534000213563517911388059793980791403185274089848366960653038106212930120151492876609633020595550532102293500639862330505308102233789425626864052796742172552915575232846449423588216574558232643324158835175368091107328
  | 108 => 1989442018948192034182607240383604115127234222547345768995762343210029788882667317505738667281428547357161147513446243958216402495339821270651858252762268548720303020713096846133526054330298173787935773961902492133721909208825936002913498337762332601443577242743817334825821811500668101757438473521004544
  | 210 => 71114097756011880745282995253261907962693037302958612702827121848400393201410175665390811740220193668767435950354606895507906706354361348892042603628247038269629470219173910862626252777934985443192667899740236724887874686768377922786870950575898236842094123202448468384850177423821457592954350377435136
  | 180 => 1987063591988667954570122561681975846640589162743497406278346263750820627893027341336341721258029159820220285331566661206112507827343000131330959815185172908910125662664236636566905024613353173050000598155858293929847318689261919054309036482497942729544902857858916711793314346626103157845446066876645376
  | 45 => 2589181383576462548138133852759873399890122042896778695502741602177947781405777822498542191565941530814641264958519546118836565857199396743711073773680345907786444028534997323887205035359915449454193184048257323348760943929944163307580490874888119543312057277395378035214120719967111556114856817080270848
  | 75 => 1581964287633001173290667901844937726570287325420077093784575247441578023707060892130100836020527445119411747040293755136316376224176322820267993455823383629424889801457463829251005154016673321245983646124311498701891304179075294187004075175471415051485489201976985788608378284984137668739015436369723392
  | 147 => 810466318334113023335878034368147698377593727906178256749884036745896789781390380782282423875616120997208496956031358377479715040755811113665243468653578285285830930044613917777634476700331064980710798603774802649953329252307746721326968523357403139082785709112480899717259199214454013186969949223059456
  | 202 => 71114097808470905027737415892201545546184302347555116064458367522981128124392753911385216465701361827800031538202417495086767197424254975504298564864239849728582318323097546092109796822285910075870741390063092717557994506883492775382260978232260622388441960139790968327339476515330108174302395550466048
  | 217 => 1674013336969319335704994312586524865632186592439889494876338811504537557376732400241827325427385906002809703796461850905075192671780861460471239295048190570950236042385377098776030961463473965404635412669424489264388020899734607346045228433252294284247548664294023729695541908691343796379968166918488064
  | 197 => 1513081036901198080514189866532666517649588976906261388550532071540000961997724134148456145600972461340999243928568030581959816571755558371656192540159162662228925035891319580329674487373666799123835629069460495260891867685559083278902864189140657068352374565982657855922052423030038498225051381199863808
  | 6 => 2257025010769527999931431006643538330085621389523835366710324213713017588998374664481461093714786873250662282751673465100673917828051228423075874461929167070779436143895479114961140174241813478531268109095754852926136156868652070206193420252144136774596411289830056360006737014897181762214492629787541504
  | 27 => 2171596009286288863882450096662154346787989786487906037993805492027261176566457687019875808229058017681467486427478019189579759303106655431549465642612323116135793820442543264346329125709426385105314227502073003350796168594041457770748038310178601929293571356980878806268883911096973352662433633786200064
  | 141 => 811387160094341280886552830229142626411634013242604897455046725033374537115102672565215581841216547788127627639922262344339832793026004853353269436540908378487365973125963164776710488595682201633900920227565193094943221053882275077135496063587413848769183822593016822983671160771631450907989510825050112
  | 85 => 1582895470206235958384590614824415785901719868260845309817010736135054891656305237051644946242028442945414774834864410929775256600848124053181188339816002129600142797570951781094356960124750426642562404024333921243564386295043310500711050676898387306891295208046491409759910685463440722351422099642515456
  | 92 => 1678118571016413755612322331008832829398416848611030758608902174774835340282394237763800480758110124815332382258475585294668465981915030779277471654197701319799861745903368693035076048805917528133607112768081865372792534279414150596384978381557771563635861639149774769478387242413254649893295095509745664
  | 156 => 2327636830677023701955172218761671062985110958448013489787963878310382399258180363798517620856574914610458608668225805392036600131559006106222337929020432074809136959000962080028201510969978789713637783600807954868118967992116002363845525394832381915771362207902240417844442113839939557996669800807464960
  | _ => 0
end PairJoin
end

-- Optimal
section
open Growth Growth.Binary
namespace PairJoin
set_option maxHeartbeats 9000000
set_option maxRecDepth 20000

def firstRow (x i j : ℕ) : ℕ := (packed x >>> (16*(8*i+j))) % 256
def nextRow (x i j : ℕ) : ℕ := (packed x >>> (16*(8*i+j)+8)) % 256

def checkEntry (x i j : ℕ) : Prop :=
  let y := firstRow x i j
  let z := nextRow x i j
  y ∈ usual ∧ z ∈ usual ∧ twice x y z = 2^i ∧ (once x y z).testBit j = true
instance (x i j : ℕ) : Decidable (checkEntry x i j) := by unfold checkEntry; infer_instance
instance (x i j : ℕ) : Decidable (freePin x i j) := by unfold freePin; infer_instance

lemma checked : ∀ x ∈ usual, ∀ i ∈ List.range 8, ∀ j ∈ List.range 8,
    i ≠ j → freePin x i j → checkEntry x i j := by
  decide +kernel

def Forced (x i j : ℕ) : Prop :=
  ∃ y ∈ usual, ∃ z ∈ usual, twice x y z = 2^i ∧ total x y z j = 1

theorem exactPin {x i j : ℕ} (a : x ∈ usual) (h : i < 8) (k : j < 8)
    (ne : i ≠ j) : freePin x i j ↔ Forced x i j := by
  constructor
  · intro f
    obtain ⟨b,c,t,u⟩ := checked _ a _ (List.mem_range.mpr h) _ (List.mem_range.mpr k) ne f
    exact ⟨_,b,_,c,t,(oneAt ..).mp u⟩
  · rintro ⟨y,b,z,c,d,e⟩
    have no : ¬(x = y ∧ y = z) := by
      rintro ⟨rfl,rfl⟩
      have u := uniform (x.testBit j)
      unfold Uniform at u
      unfold total at e
      omega
    obtain ⟨r,s,t⟩ := pivot a b c no
    have g := (twoAt ..).mpr s
    rw [d,Nat.testBit_two_pow] at g
    have eq : i = r := by simpa [eq_comm] using g
    exact eq.symm ▸ (t j e).1
end PairJoin
end

-- Joint
section
open Growth Growth.Binary
namespace PairJoin
def keep (x r : ℕ) (i j : Pin) : Prop :=
  freePin x (L i) (L j) ∧ freePin r (R j) (R i)
lemma lPins : ∀ i : Pin, L i < 8 ∧ ∀ j, L i = L j → i = j := by decide +kernel
lemma rPins : ∀ i : Pin, R i < 8 ∧ ∀ j, R i = R j → i = j := by decide +kernel

theorem exactEdge {x r : ℕ} (h : x ∈ usual) (g : r ∈ usual) {i j : Pin}
    (ne : i ≠ j) : keep x r i j ↔ Forced x (L i) (L j) ∧ Forced r (R j) (R i) :=
  and_congr (exactPin h (lPins i).1 (lPins j).1 (fun e => ne ((lPins i).2 j e)))
    (exactPin g (rPins j).1 (rPins i).1 (fun e => ne ((rPins i).2 j e.symm)))

/-- A comparison policy depending on both rows. Only the singleton cases of the
    local proof are demanded here. Extra information from the paths is not modeled. -/
def CoversSingletons (policy : ℕ → ℕ → Pin → Pin → Prop) : Prop :=
  ∀ x ∈ usual, ∀ r ∈ usual, ∀ y ∈ usual, ∀ z ∈ usual, ∀ s ∈ usual, ∀ t ∈ usual,
  ∀ i j : Pin, i ≠ j →
    twice x y z = 2^(L i) → total x y z (L j) = 1 →
    twice r s t = 2^(R j) → total r s t (R i) = 1 →
    ∃ u v : Pin, total x y z (L u) = 2 ∧ total r s t (R v) = 2 ∧ policy x r u v

theorem necessary {policy : ℕ → ℕ → Pin → Pin → Prop} (good : CoversSingletons policy)
    {x r : ℕ} (h : x ∈ usual) (g : r ∈ usual) {i j : Pin}
    (ne : i ≠ j) (ok : keep x r i j) : policy x r i j := by
  obtain ⟨⟨y,b,z,c,d,e⟩,⟨s,f,t,k,m,n⟩⟩ := (exactEdge h g ne).mp ok
  obtain ⟨u,v,p,q,w⟩ := good x h r g y b z c s f t k i j ne d e m n
  have a := (twoAt ..).mpr p
  have o := (twoAt ..).mpr q
  rw [d,Nat.testBit_two_pow] at a
  rw [m,Nat.testBit_two_pow] at o
  have a' : i = u := (lPins i).2 _ (by simpa [eq_comm] using a)
  have o' : j = v := (rPins j).2 _ (by simpa [eq_comm] using o)
  rw [a',o']
  exact w

theorem sharp : CoversSingletons keep := by
  intro x h r g y b z c s f t k i j ne d e m n
  refine ⟨i,j,(twoAt ..).mp ?_,(twoAt ..).mp ?_,(exactEdge h g ne).mpr ?_⟩
  · simp [d]
  · simp [m]
  · exact ⟨⟨y,b,z,c,d,e⟩,⟨s,f,t,k,m,n⟩⟩
end PairJoin
end
