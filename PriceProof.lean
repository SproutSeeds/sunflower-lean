module

public import Pool

@[expose] public section

-- Payload
section
/- The counting argument for parallel paths with arbitrary natural weights per word.
   Adapted from FlowMoney, FlowBands, FlowSteps and TwinCost. -/
open Finset Marked Marked.Block Marked.Tri Flow
namespace Payload
noncomputable section
open Classical
variable {I J B : Type}

def joined (P : Block I) (Q : Block J) (p : P.A → ℕ) (q : Q.A → ℕ)
    (x : (join P Q).A) := p x.val.1 * q x.val.2

def along (P : Block I) (p : P.A → ℕ) : (n : ℕ) → (path P n).A → ℕ
  | 0, _ => 1
  | n+1, x => joined P (path P n) p (along P p n) x

def ways (P : Block I) (p : P.A → ℕ) (test : P.A → Prop) : Matrix := fun a b =>
  ∑ x, if P.src x = a ∧ (!P.dst x) = b ∧ test x then p x else 0

def fees (P : Block I) (p : P.A → ℕ) : Matrix := ways P p fun _ => True

lemma ways_join (P : Block I) (Q : Block J) (p : P.A → ℕ) (q : Q.A → ℕ)
    (test : (join P Q).A → Prop) (a b : Bool) (f : Q.A → Prop)
    (hf : ∀ x : (join P Q).A, P.src x.val.1 = a → (test x ↔ f x.val.2)) :
    ways (join P Q) (joined P Q p q) test a b = fees P p a false * ways Q q f false b +
      fees P p a true * ways Q q f true b := by
  let L : Finset (P.A × Q.A) := univ.filter fun x => Q.src x.2 = !P.dst x.1
  let w := fun x : P.A × Q.A =>
    if P.src x.1 = a ∧ (!Q.dst x.2) = b ∧ f x.2 then p x.1 * q x.2 else 0
  trans ∑ x ∈ L, w x
  · rw [sum_subtype L (p := fun x => Q.src x.2 = !P.dst x.1) (by simp [L]) w]
    apply sum_congr rfl
    intro x _
    unfold joined
    by_cases h : P.src x.val.1 = a
    · simp only [join,hf x h,w]
    simp [w,join,h]
  rw [show L = univ.filter (fun x => Q.src x.2 = !P.dst x.1) from rfl,
    sum_filter,Fintype.sum_prod_type]
  simp only [fees,ways,sum_mul,← sum_add_distrib]
  apply sum_congr rfl
  intro x _
  simp only [mul_sum,← sum_add_distrib]
  apply sum_congr rfl
  intro y _
  by_cases ha : P.src x = a
  · cases P.dst x <;> cases Q.src y <;> simp [ha,w]
  simp [ha,w]

variable [Fintype J]

def linkedMass (P : Block I) (p : P.A → ℕ) (a b : J → Bool) (ok : (J → P.A) → Prop) : ℕ :=
  ∑ w : J → P.A, if ok w ∧ (∀ j,a j = !P.src (w j)) ∧ (∀ j,b j = !P.dst (w j))
    then ∏ j, p (w j) else 0

lemma independent (P : Block I) (p : P.A → ℕ) (a b : J → Bool) (f : P.A → Prop) :
    linkedMass P p a b (fun w => ∀ j, f (w j)) =
      ∏ j, ways P p f (!a j) (b j) := by
  unfold linkedMass ways
  rw [Fintype.prod_sum (κ := fun _ : J => P.A)]
  apply sum_congr rfl
  intro w _
  have equiv : ((∀ j, f (w j)) ∧ (∀ j,a j = !P.src (w j)) ∧ (∀ j,b j = !P.dst (w j))) ↔
      ∀ j, P.src (w j) = (!a j) ∧ (!P.dst (w j)) = b j ∧ f (w j) := by
    constructor
    · rintro ⟨v,l,u⟩ j
      exact ⟨by rw [l j,Bool.not_not],(u j).symm,v j⟩
    · intro h
      exact ⟨fun j => (h j).2.2,fun j => by rw [(h j).1,Bool.not_not],fun j => (h j).2.1.symm⟩
  simp only [equiv]
  split
  next h =>
    apply prod_congr rfl
    intro j _
    rw [ite_eq_left (h j)]
  next h =>
    obtain ⟨j,hj⟩ := not_forall.mp h
    exact (prod_eq_zero (mem_univ j) (ite_eq_right hj)).symm

def window (P : Block I) (p : P.A → ℕ) (n l u : ℕ) : Matrix :=
  ways (path P n) (along P p n) (bounds P n l u)

lemma strip_price (P : Block I) (p : P.A → ℕ) (n l : ℕ) (a b : J → Bool) :
    linkedMass (path P n) (along P p n) a b (strip P n l) =
      (∏ j, window P p n l (l+n/3) (!a j) (b j)) -
        (∏ j, window P p n (l+1) (l+n/3) (!a j) (b j)) := by
  let u := l+n/3
  have h : linkedMass (path P n) (along P p n) a b (strip P n l) +
      linkedMass (path P n) (along P p n) a b (box P n (l+1) u) =
      linkedMass (path P n) (along P p n) a b (box P n l u) := by
    unfold linkedMass
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro w _
    have sub (h : box P n (l+1) u w) : box P n l u w :=
      fun j => ⟨(Nat.le_succ _).trans (h j).1,(h j).2⟩
    by_cases h : box P n (l+1) u w
    · have e := sub h
      have k : ¬strip P n l w := fun hh => hh.2 h
      simp only [k,h,e,false_and,true_and,↓reduceIte,zero_add]
    · have k : strip P n l w ↔ box P n l u w := ⟨fun e => e.1,fun e => ⟨e,h⟩⟩
      simp only [k,h,false_and,↓reduceIte,add_zero]
  rw [show box (J := J) P n (l+1) u = (fun w => ∀ j, bounds P n (l+1) u (w j)) from rfl,
    show box (J := J) P n l u = (fun w => ∀ j, bounds P n l u (w j)) from rfl] at h
  rw [independent,independent] at h
  exact Nat.eq_sub_of_add_eq h

lemma price_eq [Nonempty J] (P : Block I) (p : P.A → ℕ) (n : ℕ) (a b : J → Bool) :
    linkedMass (path P n) (along P p n) a b (spread P n) = price n (window P p n) a b := by
  unfold price
  simp only [← strip_price,linkedMass]
  rw [sum_comm (s := range (n+2))]
  apply sum_congr rfl
  intro w _
  simp only [ite_and]
  exact strip_sum P n w _

lemma level_spec (P : Block I) (p : P.A → ℕ) (n k : ℕ) (a b : Bool) :
    ways (path P n) (along P p n) (fun x => heads P n x = k) a b = level (fees P p) n k a b := by
  induction n generalizing k a with
  | zero =>
    let y : (path P 0).A := a
    unfold ways
    rw [sum_eq_single_of_mem y (mem_univ _)]
    · have h₁ : (path P 0).src y = a := rfl
      have h₂ : (path P 0).dst y = (!a) := rfl
      have h₃ : heads P 0 y = bit a := rfl
      have h₄ : along P p 0 y = 1 := rfl
      have q : ((path P 0).src y = a ∧ (!(path P 0).dst y) = b ∧ heads P 0 y = k)
          ↔ (a = b ∧ bit a = k) := by simp [h₁,h₂,h₃]
      simp only [h₄,q,level]
    intro x _ he
    have e : (path P 0).src x ≠ a := he
    simp [e]
  | succ n ih =>
    let Q := path P n
    let test (x : (join P Q).A) := bit (P.src x.val.1) + heads P n x.val.2 = k
    change ways (join P Q) (joined P Q p (along P p n)) test a b = _
    by_cases h : bit a ≤ k
    · have hf (x : (join P Q).A) (e : P.src x.val.1 = a) :
          test x ↔ heads P n x.val.2 = k-bit a := by
        dsimp only [test]
        rw [e]
        omega
      rw [ways_join P Q p (along P p n) test a b (fun x => heads P n x = k-bit a) hf]
      unfold Q
      rw [ih,ih,level,ite_eq_left h]
    have hf (x : (join P Q).A) (e : P.src x.val.1 = a) : test x ↔ False := by
      dsimp only [test]
      rw [e]
      exact iff_false_intro (fun g => h ((Nat.le_add_right _ _).trans_eq g))
    rw [ways_join P Q p (along P p n) test a b (fun _ => False) hf,level,ite_eq_right h]
    simp [ways]

lemma window_eq (P : Block I) (p : P.A → ℕ) (n l u : ℕ) :
    window P p n l u = evaluate (fees P p) n l u := by
  funext a b
  have eq : ((List.range (n+2)).toFinset) = range (n+2) := by ext; simp
  unfold evaluate windowSum
  rw [← List.sum_toFinset _ List.nodup_range,eq]
  have piece (k : ℕ) : (if l ≤ k ∧ k ≤ u then level (fees P p) n k a b else 0) =
      ∑ x, if l ≤ k ∧ k ≤ u then
        (if (path P n).src x = a ∧ (!(path P n).dst x) = b ∧ heads P n x = k
         then along P p n x else 0) else 0 := by
    by_cases h : l ≤ k ∧ k ≤ u
    · simp only [h,true_and,↓reduceIte,←level_spec,ways]
      apply sum_congr rfl
      intro x _
      split_ifs <;> rfl
    simp [h]
  simp only [piece]
  rw [sum_comm (s := range (n+2))]
  unfold window ways
  apply sum_congr rfl
  intro x _
  rw [sum_eq_single_of_mem (heads P n x) (mem_range.mpr (Nat.lt_succ_of_le (heads_le _ _ _)))]
  · unfold bounds
    split_ifs <;> first | rfl | tauto
  intro k _ h
  simp [Ne.symm h]

variable [Fintype B]
def parallelPay (r : Rate) (H K : Junction B J) (P : Block I) (p : P.A → ℕ)
    (accept : (J → P.A) → Prop) (x : (Twin.parallel H K P accept).A) :=
  bill r H x.val.1 * (bill r K x.val.2.1 * ∏ j, p (x.val.2.2 j))

lemma close_eq (r : Rate) (H K : Junction B J) (P : Block I) (p : P.A → ℕ) (accept : (J → P.A) → Prop) :
    fees (Twin.parallel H K P accept) (parallelPay r H K P p accept) =
      Twin.close (pins r H) (pins r K) (fun a b => linkedMass P p a b accept) := by
  funext a b
  let f := fun x : Twin.Row H K P =>
    if H.outer x.1 = a ∧ K.outer x.2.1 = (!b) then
      bill r H x.1 * (bill r K x.2.1 * ∏ j, p (x.2.2 j)) else 0
  let L := (univ : Finset (Twin.Row H K P)).filter (Twin.fits H K P accept)
  trans ∑ x ∈ L, f x
  · rw [sum_subtype L (p := Twin.fits H K P accept) (by simp [L]) f]
    apply sum_congr rfl
    intro x _
    have eq : (!(Twin.parallel H K P accept).dst x) = b ↔ K.outer x.val.2.1 = (!b) := by
      change (!K.outer x.val.2.1) = b ↔ _
      cases b <;> cases K.outer x.val.2.1 <;> decide
    simp only [eq, and_true,f,parallelPay]
    rfl
  unfold L Twin.close
  rw [sum_filter,Fintype.sum_prod_type,← gather]
  apply sum_congr rfl
  intro x _
  rw [Fintype.sum_prod_type,← gather]
  by_cases ha : H.outer x = a
  · simp only [ha,↓reduceIte,mul_sum]
    apply sum_congr rfl
    intro y _
    by_cases hb : K.outer y = (!b)
    · simp only [hb,↓reduceIte,linkedMass,mul_sum]
      apply sum_congr rfl
      intro w _
      simp [f,ha,hb,Twin.fits,mul_ite]
    simp [hb,f,ha]
  simp [ha,f]

lemma cost_eq [Nonempty J] (r : Rate) (H K : Junction B J) (P : Block I) (p : P.A → ℕ) (n : ℕ) :
    fees (Twin.theta H K P n) (parallelPay r H K (path P n) (along P p n) (spread P n)) = Twin.close (pins r H) (pins r K) (price n (window P p n)) := by
  refine (close_eq r H K (path P n) (along P p n) (spread P n)).trans ?_
  simp only [price_eq]

end
end Payload
end

-- WideBlock
section
open Finset Growth Growth.Parity Growth.Walk Marked Marked.Tri Flow

namespace Wide
noncomputable section

def one : Marked.Block Empty where
  A := ↥bookA.toFinset
  src x := enter 20 x.val
  dst x := out x.val
  emit _ i := nomatch i

def bits (x : one.A) (j : Fin 20) := inside 20 x.val j
def stamp (x : one.A) := Repriced.weight x.val
def labels (x : one.A) := symbol x.val

lemma mem (x : one.A) : x.val ∈ bookA := List.mem_toFinset.mp x.property

theorem unique : (Ribbon.augment one bits).lock := by
  intro x y z h
  have u := Marker.validA
  have s := complete (d:=20) (u.bounded _ (mem x)) (u.bounded _ (mem y))
    (u.bounded _ (mem z)) h.1 (fun i => h.2.2 (.inr i)) h.2.1
  obtain ⟨a,b⟩ := u.strong _ (mem x) _ (mem y) _ (mem z) s
  exact ⟨Subtype.ext a,Subtype.ext b⟩

def group := Twin.theta Spokes.hub Stack49.other one 24
def visible := Twin.showTheta Spokes.hub Stack49.other one bits 24
def value := Payload.parallelPay Stack49.rate Spokes.hub Stack49.other (path one 24)
  (Payload.along one stamp 24) (spread one 24)

theorem recover : (Ribbon.augment group visible).lock :=
  Twin.recover Spokes.safe Stack49.safe_other unique 24

end
open Marked.Tri
def base : Matrix := fun a b =>
  (bookA.map fun x => if enter 20 x = a then
    if (!out x) = b then Repriced.weight x else 0 else 0).sum

theorem base_spec : Payload.fees one stamp = base := by
  classical
  funext a b
  let f := fun x : ℕ => if enter 20 x = a then
    if (!out x) = b then Repriced.weight x else 0 else 0
  trans ∑ x ∈ bookA.toFinset, f x
  · rw [← sum_attach]
    unfold Payload.fees Payload.ways
    apply sum_congr rfl
    intro x _
    simp only [f,and_true,ite_and]
    rfl
  exact List.sum_toFinset f Marker.validA.nodup
end Wide
end

-- WideRate
section
open Growth Growth.Binary Marked Marked.Tri Flow Finset
namespace Wide
open Stack49 (scaled kindList lowerPrice endBits factorize other lastRow rate price_le close_le)
set_option maxHeartbeats 400000000
set_option maxRecDepth 26000

def z : ℕ := 786833931098020
def grid : ℕ := 10^14
def unit : ℕ := z^40 / grid
def lo : Matrix
  | false,false => 53693489700171
  | false,true => 32947740948446
  | true,false => 64110928103816
  | true,true => 53590950440080
def hi : Matrix := fun i j => lo i j + 1

lemma scale_eq : unit*grid = z^40 := by decide +kernel

theorem brackets : ∀ a b, scaled unit lo a b ≤ base a b ∧
    base a b ≤ scaled unit hi a b := by decide +kernel

def interval (n : ℕ) (p q r s : ℕ) :=
  ((List.range (n+2)).map (fun l =>
    Ribbon.cost4 (band lo n l (l+n/3)) p q r s -
    Ribbon.cost4 (band hi n (l+1) (l+n/3)) p q r s)).sum

def weightAt (n : ℕ) (x y : ℕ) :=
  let w := kindList x y
  force (Ribbon.times (false,false) w) fun p =>
    force (Ribbon.times (false,true) w) fun q =>
      force (Ribbon.times (true,false) w) fun r =>
        force (Ribbon.times (true,true) w) fun s => interval n p q r s

lemma weightAt_spec (n : ℕ) (x y : ℕ) :
    lowerPrice n lo hi (Spokes.mask x) (endBits y) = weightAt n x y := by
  unfold lowerPrice Stack49.group
  simp only [weightAt, force_eq, interval, Ribbon.price4]
  have he : (List.range (n+2)).toFinset = range (n+2) := by ext; simp
  rw [← List.sum_toFinset _ List.nodup_range,he]
  simp only [factorize,band,fast_eq,Flow.evaluate]


def summary : Matrix := fun a b =>
  Spokes.points a fun x => SecondPort.points (!b) fun y => weightAt 24 x y

theorem summary_eq (a b : Bool) :
    Twin.close (pins rate Spokes.hub) (pins rate other) (lowerPrice 24 lo hi) a b =
      summary a b := by
  rw [Twin.at_rows]
  let f := fun s => ∑ y : other.A, if other.outer y = (!b) then
    bill rate other y * lowerPrice 24 lo hi s (other.inner y) else 0
  refine (Spokes.collapse rate a f).trans ?_
  refine congrArg (Spokes.points a) ?_
  funext x
  refine (lastRow rate (!b) (lowerPrice 24 lo hi (Spokes.mask x))).trans ?_
  exact congrArg (SecondPort.points (!b)) (funext (weightAt_spec 24 x))


theorem lower_fee (a b : Bool) : unit^168 * summary a b ≤ Payload.fees group value a b := by
  have h : Payload.window one stamp 24 = Flow.evaluate base 24 := by
    funext l u
    rw [Payload.window_eq,base_spec]
  have e := Payload.cost_eq rate Spokes.hub other one stamp 24
  rw [h] at e
  rw [show Payload.fees group value = _ from e, ← summary_eq]
  exact close_le _ _ (price_le (fun i j => (brackets i j).1)
    (fun i j => (brackets i j).2) 24) a b

def ray (b : Bool) : ℕ := if b then 10^16 else 8581120538907060

theorem test : ∀ a, grid^168 * ray a ≤
    summary a false * ray false + summary a true * ray true := by
  decide +kernel

theorem gain (a : Bool) : (z^40)^168 * ray a ≤
    Payload.fees group value a false * ray false + Payload.fees group value a true * ray true := by
  rw [←scale_eq, mul_pow, Nat.mul_assoc]
  refine (Nat.mul_le_mul_left _ (test a)).trans ?_
  rw [Nat.mul_add, ← Nat.mul_assoc, ← Nat.mul_assoc]
  exact Nat.add_le_add (Nat.mul_le_mul_right _ (lower_fee a false))
    (Nat.mul_le_mul_right _ (lower_fee a true))

end Wide
end

-- BandMono
section
/- Bounds on weighted path tuples using only lower input estimates. -/
open Finset Growth Marked Marked.Tri Flow
namespace Rise
open Stack49 (scaled level_le lowerPrice group_scale Pins)
set_option maxHeartbeats 2400000
set_option maxRecDepth 8000

structure Gap (a b c d : ℕ) : Prop where
  left : b ≤ a
  right : d ≤ c
  tail : b ≤ d
  diff : a-b ≤ c-d

variable {a b c d u v w x : ℕ}

lemma Gap.add (h : Gap a b c d) (k : Gap u v w x) :
    Gap (a+u) (b+v) (c+w) (d+x) := by
  rcases h with ⟨_,_,_,_⟩
  rcases k with ⟨_,_,_,_⟩
  constructor <;> omega

private lemma expand (h : b ≤ a) (k : v ≤ u) :
    a*u-b*v = (a-b)*u+b*(u-v) := by
  rw [Nat.sub_mul,Nat.mul_sub]
  have f := Nat.mul_le_mul_right u h
  have g := Nat.mul_le_mul_left b k
  omega

lemma Gap.mul (h : Gap a b c d) (k : Gap u v w x) :
    Gap (a*u) (b*v) (c*w) (d*x) := by
  refine ⟨Nat.mul_le_mul h.left k.left,Nat.mul_le_mul h.right k.right,
    Nat.mul_le_mul h.tail k.tail,?_⟩
  rw [expand h.left k.left,expand h.right k.right]
  have e : u ≤ w := by rcases k with ⟨_,_,_,_⟩; omega
  exact Nat.add_le_add (Nat.mul_le_mul h.diff e) (Nat.mul_le_mul h.tail k.diff)

lemma Gap.product {I : Type} (s : Finset I) (f g h k : I → ℕ)
    (p : ∀ i, Gap (f i) (g i) (h i) (k i)) :
    Gap (∏ i ∈ s, f i) (∏ i ∈ s, g i) (∏ i ∈ s, h i) (∏ i ∈ s, k i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [prod_empty]; constructor <;> decide
  | @insert i s hi ih => simp only [prod_insert hi]; exact (p i).mul ih

lemma gap_band {L M : Matrix} (h : ∀ i j, L i j ≤ M i j) (n l u : ℕ) (i j : Bool) :
    Gap (evaluate L n l u i j) (evaluate L n (l+1) u i j)
      (evaluate M n l u i j) (evaluate M n (l+1) u i j) := by
  unfold evaluate windowSum
  generalize List.range (n+2) = s
  induction s with
  | nil => simp only [List.map_nil,List.sum_nil]; constructor <;> decide
  | cons k s ih =>
    simp only [List.map_cons,List.sum_cons]
    refine Gap.add ?_ ih
    have ht := level_le h n k i j
    split_ifs <;> constructor <;> omega

theorem mono {L M : Matrix} (h : ∀ i j, L i j ≤ M i j)
    (n : ℕ) (a b : Pins) :
    price n (evaluate L n) a b ≤ price n (evaluate M n) a b := by
  unfold price
  apply sum_le_sum
  intro l _
  exact (Gap.product univ _ _ _ _ (fun j => gap_band h n l (l+n/3) (!(a j)) (b j))).diff

theorem positive {L M : Matrix} {s : ℕ} (h : ∀ i j, scaled s L i j ≤ M i j)
    (n : ℕ) (a b : Pins) :
    s^(n*7) * lowerPrice n L L a b ≤ price n (evaluate M n) a b :=
  (Stack49.price_le (s:=s) (L:=L) (M:=scaled s L) (U:=L)
    (fun _ _ => le_rfl) (fun _ _ => le_rfl) n a b).trans (mono h n a b)

end Rise
end

-- WideTags
section
open Finset Growth Growth.Parity Growth.Walk Marked Marked.Tri Flow
namespace Wide
noncomputable section
open Tag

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

abbrev Items := Fin 7 × space (Fin 10) 24

def word {I T : Type} (P : Marked.Block I) (g : P.A → T → Tag) :
    (n : ℕ) → (path P n).A → space T n → Tag
  | 0, _, i => nomatch i
  | n+1, x, i => Sum.elim (g x.val.1) (word P g n x.val.2) i

def agree {I T R : Type} (P : Marked.Block I) (g : P.A → T → Tag)
    (f : P.A → R → Bool) : Prop :=
  ∀ x y z, (∀ i, ok (g x i) (g y i) (g z i)) → ∀ j, hit (f x j) (f y j) (f z j)

lemma word_agree {I T R : Type} {P : Marked.Block I} {g : P.A → T → Tag}
    {f : P.A → R → Bool} (h : agree P g f) (n : ℕ) :
    agree (path P n) (word P g n) (Ribbon.showPath P f n) := by
  induction n with
  | zero => intro x y z e j; exact nomatch (show Empty from j)
  | succ n ih =>
    intro x y z e j
    change R ⊕ space R n at j
    cases j with
    | inl j => exact h x.val.1 y.val.1 z.val.1 (fun i => e (.inl i)) j
    | inr j => exact ih x.val.2 y.val.2 z.val.2 (fun i => e (.inr i)) j

lemma word_bill {I T : Type} [Fintype T] {P : Marked.Block I} {g : P.A → T → Tag}
    {p : P.A → ℕ} (h : ∀ x, p x = ∏ i, Repriced.bill (g x i))
    (n : ℕ) (x : (path P n).A) :
    Payload.along P p n x = ∏ i, Repriced.bill (word P g n x i) := by
  induction n with
  | zero => exact (Fintype.prod_empty (fun i : Empty => Repriced.bill (word P g 0 x i))).symm
  | succ n ih =>
    change p x.val.1 * Payload.along P p n x.val.2 =
      ∏ i : T ⊕ space T n, Repriced.bill (word P g (n+1) x i)
    rw [Fintype.prod_sum_type, h, ih]
    rfl

def tags (x : group.A) (i : Items) := word one labels 24 (x.val.2.2 i.1) i.2

theorem tags_ok : agree group tags visible := by
  have main : agree one labels bits :=
    fun x y z h => coded Marker.validA (mem x) (mem y) (mem z) h
  intro x y z h j
  exact word_agree main 24 (x.val.2.2 j.1) (y.val.2.2 j.1) (z.val.2.2 j.1)
    (fun i => h (j.1,i)) j.2

theorem tags_cost (x : group.A) : value x = ∏ i, Repriced.bill (tags x i) := by
  unfold value Payload.parallelPay
  simp only [Flow.bill,Fintype.prod_empty,one_mul]
  rw [Fintype.prod_prod_type]
  exact prod_congr rfl fun j _ =>
    word_bill (P:=one) (g:=labels) (p:=stamp) (fun _ => rfl) 24 (x.val.2.2 j)

abbrev Places (k : ℕ) := space Items k ⊕ Unit
def pattern (k : ℕ) (x : (path group k).A) : Places k → Tag :=
  Sum.elim (word group tags k x) (fun _ => color ((path group k).dst x))

lemma count (k : ℕ) : Fintype.card (space Items k) = 10 * 168 * k := by
  simp only [path_card, Items, Fintype.card_prod, Fintype.card_fin]


def keep (k : ℕ) := univ.filter fun x => (path group k).src x = true

theorem safe (k : ℕ) (x y w : (path group k).A)
    (hx : x ∈ keep k) (hy : y ∈ keep k) (hw : w ∈ keep k)
    (h : ∀ i, ok (pattern k x i) (pattern k y i) (pattern k w i)) :
    x = y ∧ y = w := by
  have he : Fintype.card (space (Empty ⊕ Empty ⊕ Fin 7 × space Empty 24) k) = 0 := by
    simp [path_card]
  have := Fintype.card_eq_zero_iff.mp he
  refine Ribbon.shown_lock recover k x y w ⟨?_,?_,?_⟩
  · change hit ((path group k).src x) ((path group k).src y) ((path group k).src w)
    rw [(mem_filter.mp hx).2,(mem_filter.mp hy).2,(mem_filter.mp hw).2]
    exact hit_diag _
  · exact compatible_bit _ _ _ (h (.inr ()))
  rintro (i|i)
  · exact isEmptyElim i
  exact word_agree tags_ok k x y w (fun j => h (.inl j)) i

end
end Wide
end

-- RiseRate
section
open Growth Growth.Binary Marked Marked.Tri Flow Finset
namespace Rise
theorem band21 {L M : Matrix} {s : ℕ}
    (h : ∀ a b, Stack49.scaled s L a b ≤ M a b) (x y : Stack49.Pins) :
    s^147 * Stack49.lowerPrice 21 L L x y ≤ price 21 (evaluate M 21) x y :=
  positive h 21 x y

private theorem combine {n u g : ℕ} {f L : Matrix} {v : Bool → ℕ}
    (h : n ≤ u*g)
    (ht : ∀ a, g^147 * v a ≤ L a false * v false + L a true * v true)
    (hl : ∀ a b, u^147 * L a b ≤ f a b) (a : Bool) :
    n^147 * v a ≤ f a false * v false + f a true * v true := by
  refine le_trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left h 147)) ?_
  rw [mul_pow, Nat.mul_assoc]
  refine (Nat.mul_le_mul_left _ (ht a)).trans ?_
  rw [Nat.mul_add, ← Nat.mul_assoc, ← Nat.mul_assoc]
  exact Nat.add_le_add (Nat.mul_le_mul_right _ (hl a false))
    (Nat.mul_le_mul_right _ (hl a true))
end Rise

namespace MidWide
open Rise (positive)
open Stack49 (scaled kindList lowerPrice endBits factorize other lastRow rate close_le)
set_option maxHeartbeats 400000000
set_option maxRecDepth 30000

noncomputable section
def group := Twin.theta Spokes.hub other Wide.group 21
def visible := Twin.showTheta Spokes.hub other Wide.group Wide.visible 21
def value := Payload.parallelPay rate Spokes.hub other (path Wide.group 21)
  (Payload.along Wide.group Wide.value 21) (spread Wide.group 21)

theorem recover : (Ribbon.augment group visible).lock :=
  Twin.recover Spokes.safe Stack49.safe_other Wide.recover 21
end

def z : ℕ := 786834480299373
def grid : ℕ := 10^14
def divisor : ℕ := 100470150133450 * grid^166
def unit : ℕ := Wide.unit^168 * divisor
def lo : Matrix
  | false,false => 55925810250296
  | false,true => 37419039903191
  | true,false => 65222360265748
  | true,true => 43563956413469

theorem scale_win : z^6720 ≤ unit * grid := by decide +kernel

theorem first : ∀ a b, scaled divisor lo a b ≤ Wide.summary a b := by decide +kernel

theorem floor_bound (a b : Bool) :
    scaled unit lo a b ≤ Payload.fees Wide.group Wide.value a b := by
  refine le_trans ?_ (Wide.lower_fee a b)
  unfold scaled unit
  rw [Nat.mul_assoc]
  exact Nat.mul_le_mul_left _ (first a b)

def interval (n : ℕ) (p q r s : ℕ) :=
  ((List.range (n+2)).map (fun l =>
    Ribbon.cost4 (band lo n l (l+n/3)) p q r s -
    Ribbon.cost4 (band lo n (l+1) (l+n/3)) p q r s)).sum

def weightAt (n : ℕ) (x y : ℕ) :=
  let w := kindList x y
  force (Ribbon.times (false,false) w) fun p =>
    force (Ribbon.times (false,true) w) fun q =>
      force (Ribbon.times (true,false) w) fun r =>
        force (Ribbon.times (true,true) w) fun s => interval n p q r s

lemma weightAt_spec (n : ℕ) (x y : ℕ) :
    lowerPrice n lo lo (Spokes.mask x) (endBits y) = weightAt n x y := by
  unfold lowerPrice Stack49.group
  simp only [weightAt, force_eq, interval, Ribbon.price4]
  have he : (List.range (n+2)).toFinset = range (n+2) := by ext; simp
  rw [← List.sum_toFinset _ List.nodup_range,he]
  simp only [factorize,band,fast_eq,Flow.evaluate]


def summary : Matrix := fun a b =>
  Spokes.points a fun x => SecondPort.points (!b) fun y => weightAt 21 x y

theorem summary_eq (a b : Bool) :
    Twin.close (pins rate Spokes.hub) (pins rate other) (lowerPrice 21 lo lo) a b =
      summary a b := by
  rw [Twin.at_rows]
  let f := fun s => ∑ y : other.A, if other.outer y = (!b) then
    bill rate other y * lowerPrice 21 lo lo s (other.inner y) else 0
  refine (Spokes.collapse rate a f).trans ?_
  refine congrArg (Spokes.points a) ?_
  funext x
  refine (lastRow rate (!b) (lowerPrice 21 lo lo (Spokes.mask x))).trans ?_
  exact congrArg (SecondPort.points (!b)) (funext (weightAt_spec 21 x))


theorem lower_fee (a b : Bool) : unit^147 * summary a b ≤ Payload.fees group value a b := by
  have h : Payload.window Wide.group Wide.value 21 =
      Flow.evaluate (Payload.fees Wide.group Wide.value) 21 := by
    funext l u
    exact Payload.window_eq Wide.group Wide.value 21 l u
  have e := Payload.cost_eq rate Spokes.hub other Wide.group Wide.value 21
  rw [h] at e
  rw [show Payload.fees group value = _ from e, ← summary_eq]
  exact close_le _ _ (Rise.band21 floor_bound) a b

end MidWide

namespace Rise
open Stack49 (scaled kindList lowerPrice endBits factorize other lastRow rate close_le)
set_option maxHeartbeats 400000000
set_option maxRecDepth 30000

noncomputable section
def group := Twin.theta Spokes.hub other MidWide.group 21
def visible := Twin.showTheta Spokes.hub other MidWide.group MidWide.visible 21
def value := Payload.parallelPay rate Spokes.hub other (path MidWide.group 21)
  (Payload.along MidWide.group MidWide.value 21) (spread MidWide.group 21)

theorem recover : (Ribbon.augment group visible).lock :=
  Twin.recover Spokes.safe Stack49.safe_other MidWide.recover 21
end

noncomputable def held (n : ℕ) : ℕ :=
  Classical.choose (show ∃ m : ℕ, m = n from ⟨n,rfl⟩)

theorem held_eq (n : ℕ) : held n = n :=
  Classical.choose_spec (show ∃ m : ℕ, m = n from ⟨n,rfl⟩)

noncomputable def z : ℕ := held MidWide.z
def grid : ℕ := MidWide.grid
def divisor : ℕ := grid^146
noncomputable def unit : ℕ := held (MidWide.unit^147 * divisor)
def lo : Matrix
  | false,false => 63569762714171
  | false,true => 41179268284744
  | true,false => 55631265283480
  | true,true => 35963129756143

theorem scale_win : (z^6720)^147 ≤ unit * grid := by
  have h := Nat.pow_le_pow_left MidWide.scale_win 147
  rw [mul_pow] at h
  rw [z, held_eq, unit, held_eq]
  unfold divisor
  rw [Nat.mul_assoc, ← pow_succ]
  exact h

theorem first : ∀ a b, scaled divisor lo a b ≤ MidWide.summary a b := by decide +kernel

theorem floor_bound (a b : Bool) :
    scaled unit lo a b ≤ Payload.fees MidWide.group MidWide.value a b := by
  refine le_trans ?_ (MidWide.lower_fee a b)
  unfold scaled unit
  rw [held_eq, Nat.mul_assoc]
  exact Nat.mul_le_mul_left _ (first a b)

def interval (n : ℕ) (p q r s : ℕ) :=
  ((List.range (n+2)).map (fun l =>
    Ribbon.cost4 (band lo n l (l+n/3)) p q r s -
    Ribbon.cost4 (band lo n (l+1) (l+n/3)) p q r s)).sum

def weightAt (n : ℕ) (x y : ℕ) :=
  let w := kindList x y
  force (Ribbon.times (false,false) w) fun p =>
    force (Ribbon.times (false,true) w) fun q =>
      force (Ribbon.times (true,false) w) fun r =>
        force (Ribbon.times (true,true) w) fun s => interval n p q r s

lemma weightAt_spec (n : ℕ) (x y : ℕ) :
    lowerPrice n lo lo (Spokes.mask x) (endBits y) = weightAt n x y := by
  unfold lowerPrice Stack49.group
  simp only [weightAt, force_eq, interval, Ribbon.price4]
  have he : (List.range (n+2)).toFinset = range (n+2) := by ext; simp
  rw [← List.sum_toFinset _ List.nodup_range,he]
  simp only [factorize,band,fast_eq,Flow.evaluate]


def summary : Matrix := fun a b =>
  Spokes.points a fun x => SecondPort.points (!b) fun y => weightAt 21 x y

theorem summary_eq (a b : Bool) :
    Twin.close (pins rate Spokes.hub) (pins rate other) (lowerPrice 21 lo lo) a b =
      summary a b := by
  rw [Twin.at_rows]
  let f := fun s => ∑ y : other.A, if other.outer y = (!b) then
    bill rate other y * lowerPrice 21 lo lo s (other.inner y) else 0
  refine (Spokes.collapse rate a f).trans ?_
  refine congrArg (Spokes.points a) ?_
  funext x
  refine (lastRow rate (!b) (lowerPrice 21 lo lo (Spokes.mask x))).trans ?_
  exact congrArg (SecondPort.points (!b)) (funext (weightAt_spec 21 x))


theorem lower_fee (a b : Bool) : unit^147 * summary a b ≤ Payload.fees group value a b := by
  have h : Payload.window MidWide.group MidWide.value 21 =
      Flow.evaluate (Payload.fees MidWide.group MidWide.value) 21 := by
    funext l u
    exact Payload.window_eq MidWide.group MidWide.value 21 l u
  have e := Payload.cost_eq rate Spokes.hub other MidWide.group MidWide.value 21
  rw [h] at e
  rw [show Payload.fees group value = _ from e, ← summary_eq]
  exact close_le _ _ (Rise.band21 floor_bound) a b

def ray (b : Bool) : ℕ := if b then 10^16 else 17922896476795075

theorem test : ∀ a, grid^147 * ray a ≤
    summary a false * ray false + summary a true * ray true := by decide +kernel

theorem gain (a : Bool) : ((z^6720)^147)^147 * ray a ≤
    Payload.fees group value a false * ray false + Payload.fees group value a true * ray true := by
  exact combine scale_win test lower_fee a

end Rise
end

-- RiseTags
section
open Finset Growth Growth.Parity Growth.Walk Marked Marked.Tri Flow
namespace MidWide
noncomputable section
open Tag
open Wide (word word_bill agree word_agree)
set_option maxRecDepth 26000
set_option maxHeartbeats 4000000

abbrev Items := Fin 7 × space Wide.Items 21
def tags (x : group.A) (i : Items) := word Wide.group Wide.tags 21 (x.val.2.2 i.1) i.2

theorem tags_ok : agree group tags visible := by
  intro x y z h j
  exact word_agree Wide.tags_ok 21 (x.val.2.2 j.1) (y.val.2.2 j.1) (z.val.2.2 j.1)
    (fun i => h (j.1,i)) j.2

theorem tags_cost (x : group.A) : value x = ∏ i, Repriced.bill (tags x i) := by
  unfold value Payload.parallelPay
  simp only [Flow.bill,Fintype.prod_empty,one_mul]
  rw [Fintype.prod_prod_type]
  exact prod_congr rfl fun j _ =>
    word_bill (P:=Wide.group) (g:=Wide.tags) (p:=Wide.value) Wide.tags_cost 21 (x.val.2.2 j)

end
end MidWide

namespace Rise
noncomputable section
open Tag
open Wide (word word_bill agree word_agree)
set_option maxRecDepth 26000
set_option maxHeartbeats 4000000

abbrev Items := Fin 7 × space MidWide.Items 21
def tags (x : group.A) (i : Items) := word MidWide.group MidWide.tags 21 (x.val.2.2 i.1) i.2

theorem tags_ok : agree group tags visible := by
  intro x y z h j
  exact word_agree MidWide.tags_ok 21 (x.val.2.2 j.1) (y.val.2.2 j.1) (z.val.2.2 j.1)
    (fun i => h (j.1,i)) j.2

theorem tags_cost (x : group.A) : value x = ∏ i, Repriced.bill (tags x i) := by
  unfold value Payload.parallelPay
  simp only [Flow.bill,Fintype.prod_empty,one_mul]
  rw [Fintype.prod_prod_type]
  exact prod_congr rfl fun j _ =>
    word_bill (P:=MidWide.group) (g:=MidWide.tags) (p:=MidWide.value) MidWide.tags_cost 21 (x.val.2.2 j)

abbrev Places (k : ℕ) := space Items k ⊕ Unit
def pattern (k : ℕ) (x : (path group k).A) : Places k → Tag :=
  Sum.elim (word group tags k x) (fun _ => color ((path group k).dst x))

lemma count (k : ℕ) : Fintype.card (space Items k) = 1680 * 147 * 147 * k := by
  simp only [path_card, Wide.Items, MidWide.Items, Items, Fintype.card_prod, Fintype.card_fin]


def keep (k : ℕ) := univ.filter fun x => (path group k).src x = false

theorem safe (k : ℕ) (x y w : (path group k).A)
    (hx : x ∈ keep k) (hy : y ∈ keep k) (hw : w ∈ keep k)
    (h : ∀ i, ok (pattern k x i) (pattern k y i) (pattern k w i)) :
    x = y ∧ y = w := by
  have he : Fintype.card (space (Empty ⊕ Empty ⊕ Fin 7 × space (Empty ⊕ Empty ⊕ Fin 7 × space (Empty ⊕ Empty ⊕ Fin 7 × space Empty 24) 21) 21) k) = 0 := by
    simp [path_card]
  have := Fintype.card_eq_zero_iff.mp he
  refine Ribbon.shown_lock recover k x y w ⟨?_,?_,?_⟩
  · change hit ((path group k).src x) ((path group k).src y) ((path group k).src w)
    rw [(mem_filter.mp hx).2,(mem_filter.mp hy).2,(mem_filter.mp hw).2]
    exact hit_diag _
  · exact compatible_bit _ _ _ (h (.inr ()))
  rintro (i|i)
  · exact isEmptyElim i
  exact word_agree tags_ok k x y w (fun j => h (.inl j)) i

end
end Rise
end

-- RisePath
section
open Finset Growth Marked Marked.Block Flow
namespace Rise
noncomputable section
set_option maxRecDepth 18000
set_option maxHeartbeats 3000000
def matrix (k : ℕ) := Payload.fees (path group k) (Payload.along group value k)
def total (k : ℕ) (a : Bool) := matrix k a false + matrix k a true

theorem mass (k : ℕ) (a : Bool) : total k a =
    ∑ x ∈ univ.filter (fun x => (path group k).src x = a), Payload.along group value k x := by
  unfold total matrix Payload.fees Payload.ways
  rw [←sum_add_distrib,sum_filter]
  apply sum_congr rfl
  intro x _
  cases e : (path group k).dst x <;> simp

lemma start (a : Bool) : total 0 a = 1 := by
  rw [mass]
  change (∑ x ∈ univ.filter (fun x : Bool => x = a), (1:ℕ)) = 1
  cases a <;> decide

lemma update (k : ℕ) (a b : Bool) :
    matrix (k+1) a b =
      Payload.fees group value a false * matrix k false b +
      Payload.fees group value a true * matrix k true b := by
  exact Payload.ways_join group (path group k) value (Payload.along group value k)
    (fun _ => True) a b (fun _ => True) (fun _ _ => Iff.rfl)

lemma next (k : ℕ) (a : Bool) :
    total (k+1) a =
      Payload.fees group value a false * total k false +
      Payload.fees group value a true * total k true := by
  unfold total
  rw [update,update,Nat.mul_add,Nat.mul_add,add_add_add_comm]

private lemma step {g v w u s t l m : ℕ}
    (h : g * v ≤ l * w + m * u) {r d : ℕ}
    (b : r * w ≤ d * s) (c : r * u ≤ d * t) :
    g * r * v ≤ d * (l * s + m * t) := by
  calc
    _ = r * (g * v) := by ac_rfl
    _ ≤ r * (l * w + m * u) := Nat.mul_le_mul_left _ h
    _ = l * (r * w) + m * (r * u) := by ring
    _ ≤ l * (d * s) + m * (d * t) :=
      Nat.add_le_add (Nat.mul_le_mul_left _ b) (Nat.mul_le_mul_left _ c)
    _ = _ := by ring

theorem income (k : ℕ) (a : Bool) :
    (((z^6720)^147)^147)^k * ray a ≤ ray false * total k a := by
  induction k generalizing a with
  | zero =>
    rw [start,pow_zero,one_mul,mul_one]
    cases a <;> decide
  | succ k ih =>
    rw [pow_succ',next]
    exact step (gain a) (ih false) (ih true)

theorem enough (k : ℕ) : z^((6720*147*147)*k) ≤ total k false := by
  rw [pow_mul, pow_mul, pow_mul]
  apply Nat.le_of_mul_le_mul_left _ (show 0 < ray false by decide)
  rw [Nat.mul_comm]
  exact income k false

end
end Rise
end

-- RisePrice
section
open Finset Growth Growth.Parity
open Growth.Four (Quad fits pool labels primary)
open Growth.Repriced (row bill row_pos scale loss loss_pos allowed groups)
namespace Rise
open Wide (word word_bill)
noncomputable section
open Marked Flow
set_option maxRecDepth 32000
set_option maxHeartbeats 6000000

lemma cover (k : ℕ) (x : (path group k).A) :
    (Payload.along group value k x : ℝ) / (scale:ℝ)^((6720*147*147)*k) ≤
    ∏ i, row (pattern k x i) := by
  have hc : 1 ≤ row (color ((path group k).dst x)) := by
    cases (path group k).dst x <;> norm_num [color,row,Repriced.bill,scale]
  have he : (Payload.along group value k x : ℝ) / (scale:ℝ)^((6720*147*147)*k) =
      ∏ i, row (word group tags k x i) := by
    rw [word_bill tags_cost]
    simp only [row,Nat.cast_prod,prod_div_distrib,prod_const,
      card_univ,count,←pow_mul]
    rw [show 4 * (1680 * 147 * 147 * k) = 6720 * 147 * 147 * k by omega]
  unfold Places pattern
  rw [Fintype.prod_sum_type,he]
  simp only [Fintype.prod_unique]
  exact le_mul_of_one_le_right (prod_nonneg fun _ _ => (row_pos _).le) hc

theorem scores (k : ℕ) :
    scored fits Repriced.value (fun _ : Places k => fun _ => True)
      (loss * ∑ x ∈ keep k, ∏ i, row (pattern k x i)) := by
  rw [mul_sum]
  refine scored.outer _ (fun x => allowed (pattern k x)) _ (by intros; trivial)
    ?_ (fun x _ => groups (pattern k x))
  intro x hx y hy w hw h
  refine safe k x y w hx hy hw fun i => ?_
  obtain ⟨a,b,c,ha,hb,hc,hf⟩ := h i
  exact (primary _ _ _ a ha b hb c hc hf).1

lemma yield_bound (k : ℕ) :
    ((z:ℝ)/scale)^((6720*147*147)*k) ≤ ∑ x ∈ keep k, ∏ i, row (pattern k x i) := by
  have h := enough k
  rw [mass] at h
  have hh : (z:ℝ)^((6720*147*147)*k) ≤ ∑ x ∈ keep k, (Payload.along group value k x : ℝ) := by
    unfold keep
    exact_mod_cast h
  rw [div_pow]
  refine (div_le_div_of_nonneg_right hh (by positivity)).trans ?_
  rw [Finset.sum_div]
  exact sum_le_sum fun x _ => cover k x

theorem improved : Price Four.pool (786834480299373 / 10000000000000) := by
  obtain ⟨c,hc,h⟩ := Repriced.fees
  refine price_block (m := 6720*147*147) (e := 4) (z := 291) (by decide +kernel)
    (by decide) (by norm_num) (mul_pos hc loss_pos) ?_
  intro k
  refine ⟨Places k × Fin 4,inferInstance,?_,Pack.lower (Repriced.realize hc h (scores k)) ?_⟩
  · simp only [Places,Fintype.card_prod,Fintype.card_sum,Fintype.card_fin,Fintype.card_unit,count]
    omega
  rw [mul_assoc]
  have hw := yield_bound k
  rw [show ((z:ℝ)/scale) = 786834480299373 / 10000000000000 by norm_num [z,held_eq,MidWide.z,scale]] at hw
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hw loss_pos.le) hc.le

end
end Rise
end
