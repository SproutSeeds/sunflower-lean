module

public import PriceProof
public import TransferProof

@[expose] public section

-- Score
section
open Growth Growth.Binary PairJoin JointPaths Finset
open Census (Key key)
open JointRows (RowMatrix)
open Lift857
namespace Score
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000
open scoped Classical
noncomputable section

def O : RowMatrix := ⟨0,0,0,0⟩
def entry (r : RowMatrix) : Bool → Bool → ℕ
  | false,false => r.a
  | false,true => r.b
  | true,false => r.c
  | true,true => r.d
def combine (m x y : RowMatrix) : RowMatrix :=
  ⟨m.a*x.a + m.b*x.c, m.a*x.b + m.b*x.d,
    m.c*y.a + m.d*y.c, m.c*y.b + m.d*y.d⟩

def sweep (m prev : RowMatrix) : List RowMatrix → List RowMatrix
  | [] => [combine m O prev]
  | x::xs => combine m x prev :: sweep m x xs

def table (m : RowMatrix) : ℕ → List RowMatrix
  | 0 => [⟨1,0,0,0⟩,⟨0,0,0,1⟩]
  | n+1 => sweep m O (table m n)
def get : List RowMatrix → ℕ → RowMatrix
  | [],_ => O
  | x::_,0 => x
  | _::xs,k+1 => get xs k
def score (r : RowMatrix) (k : ℕ) (F : Key → ℝ) : ℝ :=
  r.a*F ⟨false,false,k,true⟩ + r.b*F ⟨false,true,k,true⟩ +
  r.c*F ⟨true,false,k,true⟩ + r.d*F ⟨true,true,k,true⟩
def totalAt (F : Key → ℝ) : ℕ → List RowMatrix → ℝ
  | _,[] => 0
  | k,x::xs => score x k F + totalAt F (k+1) xs

def act (r : RowMatrix) (a : Bool) (F : Key → ℝ) (j : Key) :=
  (entry r a j.a : ℝ) * F (push a j)
def shift (m y : RowMatrix) (k : ℕ) (F : Key → ℝ) : ℝ :=
  (m.c*y.a + m.d*y.c:ℕ)*F ⟨true,false,k,true⟩ +
  (m.c*y.b + m.d*y.d:ℕ)*F ⟨true,true,k,true⟩

lemma pair (m x y : RowMatrix) (k : ℕ) (F : Key → ℝ) :
    score (combine m x y) k F + shift m x (k+1) F =
    shift m y k F + (score x k (act m false F) + score x k (act m true F)) := by
  simp [score,shift,combine,act,entry,push,Nat.add_comm 1 k]
  ring

lemma scan (m y : RowMatrix) (k : ℕ) (xs : List RowMatrix) (F : Key → ℝ) :
    totalAt F k (sweep m y xs) =
    shift m y k F + (totalAt (act m false F) k xs + totalAt (act m true F) k xs) := by
  induction xs generalizing y k with
  | nil => simp [totalAt,sweep,score,shift,combine,O]
  | cons x xs ih =>
    rw [sweep,totalAt,ih,totalAt,totalAt,←add_assoc,pair]
    ring
lemma linear (x : ℝ) (F : Key → ℝ) (k : ℕ) (xs : List RowMatrix) :
    totalAt (fun j => x*F j) k xs = x * totalAt F k xs := by
  induction xs generalizing k with
  | nil => simp [totalAt]
  | cons a l ih =>
    rw [totalAt,totalAt,ih]
    unfold score
    ring

def B : ℕ := 10^26
lemma Bpos : (0:ℝ) < B := by norm_num [B]
lemma changeWeight (m : RowMatrix) (a : Bool) (F : Key → ℝ) :
    (fun k : Key => gridRow m a k.a * F (push a k)) =
    fun k => (B:ℝ)⁻¹ * act m a F k := by
  funext k
  have e : gridRow m a k.a = (entry m a k.a:ℝ) / B := by
    cases a <;> cases k.a <;> norm_num [gridRow,entry,B]
  rw [e,act]
  ring

theorem exact_count (m : RowMatrix) (n : ℕ) (F : Key → ℝ) :
    (B:ℝ)^n * walks (gridRow m) n F = totalAt F 0 (table m n) := by
  induction n generalizing F with
  | zero =>
    simp [walks,table,totalAt,score,key,Census.empty,add_comm]
  | succ n ih =>
    rw [walks,Fintype.sum_bool,table,scan,pow_succ,mul_comm ((B:ℝ)^n),mul_assoc,mul_add,ih,ih]
    rw [changeWeight,changeWeight,linear,linear]
    have h := Bpos.ne'
    rw [mul_add,←mul_assoc,←mul_assoc,mul_inv_cancel₀ h]
    simp [shift,O,add_comm]

def probe (k : Key) (j : Key) : ℝ := if j=k then 1 else 0
lemma probe_one (x : RowMatrix) (i : ℕ) (k : Key) :
    score x i (probe k) = if k.clean ∧ i=k.k then (entry x k.a k.b : ℝ) else 0 := by
  rcases k with ⟨a,b,j,c⟩
  cases a <;> cases b <;> cases c <;> by_cases g : i=j <;> simp [g,score,probe,entry]

lemma index_exact (xs : List RowMatrix) (i : ℕ) (k : Key) :
    totalAt (probe k) i xs =
      if k.clean ∧ i ≤ k.k then (entry (get xs (k.k-i)) k.a k.b : ℝ) else 0 := by
  induction xs generalizing i with
  | nil =>
    have o : entry O k.a k.b = 0 := by cases k.a <;> cases k.b <;> rfl
    simp [get,totalAt,o]
  | cons a l ih =>
    rw [totalAt,probe_one,ih]
    by_cases h : k.clean
    · rcases lt_trichotomy i k.k with z|z|z
      · have u : k.k-i = (k.k-(i+1))+1 := by omega
        simp [h,z.ne,z.le,show i+1 ≤ k.k by omega,u,get]
      · simp [z,h,get]
      simp [h,z.ne',not_le.mpr z,show ¬i+1 ≤ k.k by omega]
    simp [h]

def num (m : RowMatrix) (n : ℕ) (k : Key) :=
  if k.clean then entry (get (table m n) k.k) k.a k.b else 0

theorem hits_num (m : RowMatrix) (n : ℕ) (k : Key) :
    (B:ℝ)^n * hits (gridRow m) n k = num m n k := by
  change (B:ℝ)^n * walks (gridRow m) n (probe k) = _
  rw [exact_count,index_exact]
  cases h : k.clean <;> simp [h,num]

end
end Score

namespace Score
open scoped Classical
noncomputable section

def sumNat (m : RowMatrix) (w : ℕ) (a b : Bool) : ℕ :=
  ∑ e : Ends, if matchEnds a b e then
    ∑ k ∈ profiles (3*w) w e, ∏ i, num m (3*w) (k i) else 0

lemma product_clear (m : RowMatrix) (n : ℕ) (k : JointPaths.Profile) :
    (B:ℝ)^(n*7) * (∏ i, hits (gridRow m) n (k i)) =
       ((∏ i, num m n (k i) : ℕ):ℝ) := by
  rw [Nat.cast_prod]
  simp_rw [← hits_num]
  rw [prod_mul_distrib,prod_const,card_univ,pow_mul]
  rfl

lemma advance_clear (m : RowMatrix) (w : ℕ) (a b : Bool) :
    (B:ℝ)^((3*w)*7) * advance (gridRow m) w a b = sumNat m w a b := by
  rw [advance,collect,mul_sum,sumNat,Nat.cast_sum]
  apply sum_congr rfl
  intro e _
  by_cases h : matchEnds a b e
  · rw [ite_eq_left h,ite_eq_left h,mul_sum,Nat.cast_sum]
    exact sum_congr rfl fun k _ => product_clear m _ k
  rw [ite_eq_right h,ite_eq_right h,mul_zero,Nat.cast_zero]

def IntegerStep (m z : RowMatrix) (w : ℕ) :=
  ∀ a b, B^((3*w)*7)*entry z a b ≤ B * sumNat m w a b

lemma grid (m : RowMatrix) (a b : Bool) : gridRow m a b = (entry m a b:ℝ)/B := by
  cases a <;> cases b <;> norm_num [entry,gridRow,B]

theorem transfer (m z : RowMatrix) (w : ℕ) :
    Transition m z w ↔ IntegerStep m z w := by
  unfold Transition IntegerStep
  apply forall_congr'
  intro a
  apply forall_congr'
  intro b
  rw [grid,← mul_le_mul_iff_right₀ (pow_pos Bpos ((3*w)*7)),advance_clear,
    ← mul_div_assoc,div_le_iff₀ Bpos,mul_comm (_:ℝ) (B:ℝ)]
  norm_cast

end
end Score
end

-- Coordinates
section
open Growth Growth.Binary PairJoin JointPaths
open Lift857 (alphabet Ends matchEnds)
open Census (Key)
namespace Seg
set_option maxHeartbeats 1300000
set_option maxRecDepth 5000
abbrev Vec := Pin → ℕ
structure Block where
  lo : Vec
  hi : Vec
def startBit (x : ℕ) (i : Pin) := !(x.testBit (L i))
def endBit (y : ℕ) (i : Pin) := y.testBit (PairJoin.R i)
def cell (x y : ℕ) (i : Pin) (k : ℕ) : Key :=
  ⟨startBit x i, endBit y i,k,true⟩
def inRange (d : Seg.Block) (v : Vec) : Prop := ∀ i, d.lo i ≤ v i ∧ v i ≤ d.hi i
def word (x y : ℕ) (v : Vec) : Profile := fun i => cell x y i (v i)
abbrev Grid := List JointRows.RowMatrix
def read (g : Grid) (k : Key) : ℕ :=
  if k.clean then Score.entry (Score.get g k.k) k.a k.b else 0

def pins : List Pin := [0,1,2,3,4,5,6]
lemma pin_mem : ∀ i : Pin, i ∈ pins := by decide +kernel
end Seg
end

-- Boxes
section
open Census (Key)
open PairJoin JointPaths Finset
open Lift857 (alphabet Ends)
namespace Seg
set_option maxHeartbeats 2000000
set_option maxRecDepth 8000
variable {w x y : ℕ} {d : Seg.Block} {v : Vec}
def tile (x y : ℕ) (d : Seg.Block) : Pin → Finset Key :=
  fun i => (Icc (d.lo i) (d.hi i)).image (cell x y i)

theorem of_tile {k} (h : k ∈ Fintype.piFinset (tile x y d)) :
    inRange d (fun i => (k i).k) ∧ word x y (fun i => (k i).k) = k := by
  have rep (i : Pin) := mem_image.mp (Fintype.mem_piFinset.mp h i)
  constructor
  · intro i
    obtain ⟨n,p,e⟩ := rep i
    dsimp only
    rw [← e]
    exact mem_Icc.mp p
  · funext i
    obtain ⟨n,_,e⟩ := rep i
    unfold word
    dsimp only
    rw [← e]
    rfl

end Seg
end

-- Products
section
open PairJoin JointPaths Finset Growth Growth.Binary
open Lift857 (Ends matchEnds)
open Census (Key)
namespace Seg
set_option maxHeartbeats 2200000
set_option maxRecDepth 8000

def area (g : Grid) (x y : ℕ) (d : Seg.Block) : ℕ :=
  (pins.map fun i =>
    ((List.range' (d.lo i) (d.hi i+1-d.lo i)).map fun k => read g (cell x y i k)).sum).prod

lemma iv (l h : ℕ) : Icc l h = (List.range' l (h+1-l)).toFinset := by
  ext k
  simp only [mem_Icc,List.mem_toFinset,List.mem_range',one_mul]
  constructor
  · intro e; exact ⟨k-l,by omega,by omega⟩
  · rintro ⟨i,a,b⟩; omega

theorem area_eq (g : Grid) (x y : ℕ) (d : Seg.Block) :
    area g x y d = ∑ k ∈ Fintype.piFinset (tile x y d), ∏ i, read g (k i) := by
  have p : (univ : Finset Pin) = pins.toFinset := by ext i; simp [pin_mem]
  rw [← prod_univ_sum (tile x y d) (fun _ => read g),p,List.prod_toFinset _ (by decide : pins.Nodup)]
  unfold area
  congr 1
  apply List.map_congr_left
  intro i _
  have inj : Function.Injective (cell x y i) := fun a b h => congrArg Key.k h
  rw [tile,sum_image inj.injOn,iv,List.sum_toFinset _ (List.nodup_range' _)]

theorem pack {α β : Type} (ds : List α) (m : α → ℕ) (u : Finset β)
    (set : α → Finset β) (pay : β → ℕ)
    (sub : ∀ d ∈ ds, set d ⊆ u)
    (sep : ds.Pairwise (fun a b => Disjoint (set a) (set b)))
    (cost : ∀ d ∈ ds, m d ≤ ∑ x ∈ set d, pay x) :
    (ds.map m).sum ≤ ∑ x ∈ u, pay x := by
  classical
  induction ds generalizing u with
  | nil => simp
  | cons d ds ih =>
    rw [List.map_cons,List.sum_cons]
    obtain ⟨a,b⟩ := List.pairwise_cons.mp sep
    have t : ∀ e ∈ ds, set e ⊆ u \ set d := by
      intro e he x hx
      exact mem_sdiff.mpr ⟨sub e (List.mem_cons_of_mem d he) hx,
        fun h => disjoint_left.mp (a e he) h hx⟩
    have c := ih (u \ set d) t b (fun e he => cost e (List.mem_cons_of_mem d he))
    exact (Nat.add_le_add (cost d (by simp)) c).trans
      (le_of_eq ((add_comm _ _).trans (sum_sdiff (sub d (by simp)))))

end Seg
end

-- Strips
section
open PairJoin JointPaths Finset Growth Growth.Binary
open Lift857 (Ends matchEnds)
open Census (Key)
open Seg (word inRange tile cell area read Grid)
namespace Bands
set_option maxHeartbeats 2400000
set_option maxRecDepth 10000

def slab (l h : ℕ) : Seg.Block := ⟨fun _ => l,fun _ => h⟩
def box (x y l h : ℕ) := Fintype.piFinset (tile x y (slab l h))
def cap (w m : ℕ) := min (3*w+1) (m+w)
def strip (x y w m : ℕ) := box x y m (cap w m) \ box x y (m+1) (cap w m)

lemma in_box {x y l h : ℕ} {k : Profile} :
    k ∈ box x y l h ↔ (∀ i, l ≤ (k i).k ∧ (k i).k ≤ h) ∧
      word x y (fun i => (k i).k) = k := by
  refine ⟨fun b => Seg.of_tile b,?_⟩
  rintro ⟨r,e⟩
  apply Fintype.mem_piFinset.mpr
  intro i
  exact mem_image.mpr ⟨(k i).k,mem_Icc.mpr (r i),congrFun e i⟩

lemma sub_box (x y l h : ℕ) : box x y (l+1) h ⊆ box x y l h := by
  intro k a
  obtain ⟨r,e⟩ := in_box.mp a
  exact in_box.mpr ⟨fun i => ⟨(Nat.le_succ _).trans (r i).1,(r i).2⟩,e⟩

lemma separate (x y w : ℕ) {m n : ℕ} (h : m < n) :
    Disjoint (strip x y w m) (strip x y w n) := by
  apply disjoint_left.mpr
  intro k a b
  obtain ⟨l,e⟩ := in_box.mp (mem_sdiff.mp a).1
  have r := (in_box.mp (mem_sdiff.mp b).1).1
  exact (mem_sdiff.mp a).2 (in_box.mpr ⟨fun i => ⟨le_trans h (r i).1,(l i).2⟩,e⟩)

lemma covered (e : Ends) (w m : ℕ) :
    strip e.val.1 e.val.2 w m ⊆ Lift857.profiles (3*w) w e := by
  classical
  intro k a
  obtain ⟨r,eq⟩ := in_box.mp (mem_sdiff.mp a).1
  refine mem_filter.mpr ⟨Fintype.mem_piFinset.mpr ?_,Or.inl ⟨?_,?_⟩⟩
  · intro i
    have p : (k i).clean = true := congrArg Key.clean (congrFun eq i).symm
    have t := (r i).2.trans (min_le_left _ _)
    refine mem_image.mpr ⟨((k i).a,(k i).b,(k i).k),mem_product.mpr
      ⟨mem_univ _,mem_product.mpr ⟨mem_univ _,mem_range.mpr (by dsimp; omega)⟩⟩,?_⟩
    change Key.mk (k i).a (k i).b (k i).k true = k i
    rw [← p]
  · intro i
    rw [← congrFun eq i]
    exact ⟨rfl,rfl⟩
  · intro i j _ _
    have t : (k j).k ≤ m+w := (r j).2.trans (min_le_right _ _)
    have u := (r i).1
    omega

def piece (g : Grid) (w x y m : ℕ) :=
  area g x y (slab m (cap w m)) - area g x y (slab (m+1) (cap w m))
theorem strip_mass (g : Grid) (w x y m : ℕ) :
    piece g w x y m = ∑ k ∈ strip x y w m, ∏ i, read g (k i) := by
  have t := sum_sdiff (f:=fun k : Profile => ∏ i, read g (k i)) (sub_box x y m (cap w m))
  rw [piece,Seg.area_eq,Seg.area_eq]
  change (∑ k ∈ box x y m (cap w m), ∏ i, read g (k i)) -
      (∑ k ∈ box x y (m+1) (cap w m), ∏ i, read g (k i)) = _
  rw [← t,Nat.add_sub_cancel,strip]

def rowSum (g : Grid) (w x y : ℕ) := ((List.range (3*w+2)).map (piece g w x y)).sum
theorem row_bound (g : Grid) (w : ℕ) (e : Ends) :
    rowSum g w e.val.1 e.val.2 ≤ ∑ k ∈ Lift857.profiles (3*w) w e, ∏ i, read g (k i) := by
  apply Seg.pack _ _ _ (strip e.val.1 e.val.2 w) (fun k => ∏ i, read g (k i))
  · exact fun m _ => covered e w m
  · exact List.pairwise_lt_range.imp (fun h => separate _ _ _ h)
  · exact fun m _ => le_of_eq (strip_mass _ _ _ _ m)
end Bands
end

-- Shape
section
open PairJoin Finset Growth Growth.Binary
open Seg (Grid)
open Lift857 (Ends matchEnds)
open JointRows (RowMatrix)
namespace Bands
set_option maxRecDepth 12000
set_option maxHeartbeats 3200000

abbrev Pattern := List (Bool × Bool)
abbrev Table := List (Pattern × ℕ)
def digit (p : Bool × Bool) := p.1.toNat*2+p.2.toNat
def putBit (p : Bool × Bool) : Pattern → Pattern
  | [] => [p]
  | x :: xs => if digit p ≤ digit x then p :: x :: xs else x :: putBit p xs

lemma put_perm (p : Bool × Bool) (l : Pattern) : (putBit p l).Perm (p :: l) := by
  induction l with
  | nil => exact List.Perm.refl _
  | cons x xs ih =>
    rw [putBit]
    split
    · exact List.Perm.refl _
    · exact (ih.cons x).trans (List.Perm.swap p x xs)

def arrange : Pattern → Pattern
  | [] => []
  | x :: xs => putBit x (arrange xs)

lemma arrange_perm (l : Pattern) : (arrange l).Perm l := by
  induction l with
  | nil => exact List.Perm.refl _
  | cons x xs ih => exact (put_perm x _).trans (ih.cons x)

def pattern (x y : ℕ) : Pattern :=
  arrange (Seg.pins.map (fun i => (Seg.startBit x i, Seg.endBit y i)))
def interval (g : Grid) (l h : ℕ) (p : Bool × Bool) :=
  ((List.range' l (h+1-l)).map fun k => Score.entry (Score.get g k) p.1 p.2).sum
def volume (g : Grid) (l h : ℕ) (s : Pattern) := (s.map (interval g l h)).prod
def band (g : Grid) (w : ℕ) (s : Pattern) :=
  ((List.range (3*w+2)).map fun m =>
    volume g m (cap w m) s - volume g (m+1) (cap w m) s).sum

lemma volume_eq (g : Grid) (l h x y : ℕ) :
    volume g l h (pattern x y) = Seg.area g x y (slab l h) := by
  unfold volume pattern
  rw [((arrange_perm _).map _).prod_eq,List.map_map]
  rfl
lemma band_eq (g : Grid) (w x y : ℕ) :
    band g w (pattern x y) = rowSum g w x y := by
  simp only [band,rowSum,volume_eq]
  rfl

def bump (s : Pattern) : Table → Table
  | [] => [(s,1)]
  | (t,k)::ts => if s = t then (t,k+1)::ts else (t,k)::bump s ts
def compress : List Pattern → Table
  | [] => []
  | s::ss => bump s (compress ss)
def eval (v : Pattern → ℕ) (t : Table) := (t.map (fun z => z.2 * v z.1)).sum
lemma add_one (v : Pattern → ℕ) (s : Pattern) (t : Table) :
    eval v (bump s t) = v s + eval v t := by
  induction t with
  | nil => simp [bump,eval]
  | cons z t ih =>
    obtain ⟨u,k⟩ := z
    by_cases e : s = u
    · simp only [bump,e,ite_true,eval,List.map_cons,List.sum_cons,add_mul,one_mul]
      omega
    · unfold eval at ih
      simp only [bump,ite_eq_right e,eval,List.map_cons,List.sum_cons,ih]
      omega
lemma compress_eq (v : Pattern → ℕ) (ss : List Pattern) :
    eval v (compress ss) = (ss.map v).sum := by
  induction ss with
  | nil => rfl
  | cons s ss ih => rw [compress,add_one,ih,List.map_cons,List.sum_cons]

def selected (a b : Bool) (x y : ℕ) :=
  if x.testBit 1 = a ∧ (!(y.testBit 7)) = b then [pattern x y] else []
def classes (a b : Bool) := compress (usual.flatMap fun x => usual.flatMap (selected a b x))

lemma expand {α : Type} (v : Pattern → ℕ) (f : α → List Pattern) (xs : List α) :
    ((xs.flatMap f).map v).sum = (xs.map fun x => ((f x).map v).sum).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih => rw [List.flatMap_cons,List.map_append,List.sum_append,ih,List.map_cons,List.sum_cons]

theorem expand_sum (v : Pattern → ℕ) (a b : Bool) (xs : List ℕ) (nd : xs.Nodup) :
    eval v (compress (xs.flatMap fun x => xs.flatMap (selected a b x))) =
      ∑ e : ↥(xs.toFinset ×ˢ xs.toFinset),
        if e.val.1.testBit 1 = a ∧ (!(e.val.2.testBit 7)) = b
        then v (pattern e.val.1 e.val.2) else 0 := by
  let S := xs.toFinset ×ˢ xs.toFinset
  let f (i : ℕ × ℕ) := if i.1.testBit 1 = a ∧ (!(i.2.testBit 7)) = b then
    v (pattern i.1 i.2) else 0
  change _ = ∑ i : ↥S, f i.val
  rw [← sum_subtype S (p:=fun i => i ∈ S) (fun _ => Iff.rfl) f]
  unfold S
  rw [sum_product,List.sum_toFinset _ nd,compress_eq,expand]
  apply congrArg List.sum
  refine List.map_congr_left fun x _ => ?_
  rw [expand,List.sum_toFinset _ nd]
  apply congrArg List.sum
  refine List.map_congr_left fun y _ => ?_
  simp only [selected,f]
  split <;> simp

theorem class_eq (v : Pattern → ℕ) (a b : Bool) :
    eval v (classes a b) =
      ∑ e : Ends, if matchEnds a b e then v (pattern e.val.1 e.val.2) else 0 :=
  expand_sum v a b usual (by decide +kernel)

theorem band_lower (m : RowMatrix) (w : ℕ) (a b : Bool) :
    eval (band (Score.table m (3*w)) w) (classes a b) ≤ Score.sumNat m w a b := by
  classical
  rw [class_eq,Score.sumNat]
  apply sum_le_sum
  intro e _
  by_cases h : matchEnds a b e
  · rw [ite_eq_left h,ite_eq_left h,band_eq]
    exact row_bound _ _ e
  simp [h]

def enough (m z : RowMatrix) (w : ℕ) (a b : Bool) (t : Table) :=
  Score.B^((3*w)*7)*Score.entry z a b ≤ Score.B * eval (band (Score.table m (3*w)) w) t

theorem step {m z : RowMatrix} {w : ℕ} {a b : Bool} {t : Table}
    (ht : classes a b = t) (n : enough m z w a b t) :
    Score.B^((3*w)*7)*Score.entry z a b ≤ Score.B*Score.sumNat m w a b := by
  subst t
  exact Nat.le_trans n (Nat.mul_le_mul_left _ (band_lower m w a b))

end Bands
end

-- Rows
section
open Growth Growth.Binary PairJoin Finset
open Lift857 (Deck Safe mat gridRow Below)
open JointRows (RowMatrix)
namespace Bands
set_option maxRecDepth 12000
set_option maxHeartbeats 2400000
open scoped Classical
noncomputable section

def plainDeck : Deck where
  A := ↥(book.toFinset)
  read i := ⟨[i.val],enter i.val,leave i.val,0,true⟩
  width := 1
  size _ := rfl

theorem plainSafe : Safe plainDeck := by
  intro x y z h a b
  have u := ordinary_rule (List.mem_toFinset.mp x.property) (List.mem_toFinset.mp y.property)
    (List.mem_toFinset.mp z.property) h.split.1 a b
  obtain ⟨f,g⟩ := of_decide_eq_true u.2.2
  exact ⟨Subtype.ext f,Subtype.ext g⟩

end
end Bands
end

-- Classes
section
open JointRows (RowMatrix)
namespace Bands
set_option maxHeartbeats 22000000
set_option maxRecDepth 32000
def t00 : Table :=
  [([(false,false),(false,true),(false,true),(false,true),(true,false),(true,false),(true,false)],15),
   ([(false,false),(false,false),(false,true),(false,true),(true,false),(true,false),(true,true)],45),
   ([(false,false),(false,false),(false,false),(false,true),(true,false),(true,true),(true,true)],40),
   ([(false,false),(false,false),(false,true),(false,true),(true,false),(true,true),(true,true)],30),
   ([(false,false),(false,false),(false,false),(false,true),(true,true),(true,true),(true,true)],10),
   ([(false,false),(false,true),(false,true),(false,true),(true,false),(true,false),(true,true)],10),
   ([(false,false),(false,false),(false,true),(false,true),(false,true),(true,false),(true,false)],15),
   ([(false,false),(false,false),(false,false),(false,true),(false,true),(true,false),(true,true)],35),
   ([(false,false),(false,false),(false,true),(false,true),(false,true),(true,false),(true,true)],20),
   ([(false,false),(false,false),(false,false),(false,false),(false,true),(true,true),(true,true)],10),
   ([(false,false),(false,true),(false,true),(false,true),(false,true),(true,false),(true,false)],10)]
theorem c00 : classes false false = t00 := by decide +kernel
def t01 : Table :=
  [([(false,false),(false,true),(false,true),(false,true),(true,false),(true,false),(true,true)],40),
   ([(false,false),(false,false),(false,true),(false,true),(true,false),(true,true),(true,true)],45),
   ([(false,false),(false,false),(false,true),(false,true),(true,false),(true,false),(true,false)],5),
   ([(false,false),(false,false),(false,true),(false,true),(true,true),(true,true),(true,true)],5),
   ([(false,false),(false,false),(false,false),(false,true),(true,true),(true,true),(true,true)],15),
   ([(false,false),(false,false),(false,false),(false,true),(true,false),(true,false),(true,true)],5),
   ([(false,false),(false,true),(false,true),(false,true),(true,false),(true,true),(true,true)],5),
   ([(false,false),(false,false),(false,true),(false,true),(false,true),(true,false),(true,true)],35),
   ([(false,false),(false,false),(false,false),(false,false),(false,true),(true,false),(true,true)],5),
   ([(false,false),(false,false),(false,false),(false,true),(false,true),(true,true),(true,true)],15),
   ([(false,false),(false,true),(false,true),(false,true),(false,true),(true,false),(true,false)],10),
   ([(false,false),(false,true),(false,true),(false,true),(false,true),(true,false),(true,true)],5),
   ([(false,false),(false,false),(false,false),(false,false),(false,false),(true,true),(true,true)],1),
   ([(false,true),(false,true),(false,true),(false,true),(false,true),(true,false),(true,false)],1)]
theorem c01 : classes false true = t01 := by decide +kernel
def t10 : Table :=
  [([(false,false),(false,true),(false,true),(true,false),(true,false),(true,false),(true,true)],40),
   ([(false,false),(false,true),(false,true),(true,false),(true,false),(true,true),(true,true)],30),
   ([(false,false),(false,false),(false,false),(true,false),(true,true),(true,true),(true,true)],15),
   ([(false,false),(false,false),(false,true),(true,false),(true,false),(true,true),(true,true)],45),
   ([(false,false),(false,false),(false,true),(true,false),(true,true),(true,true),(true,true)],10),
   ([(false,false),(true,false),(true,false),(true,false),(true,true),(true,true),(true,true)],5),
   ([(false,false),(true,false),(true,false),(true,true),(true,true),(true,true),(true,true)],5),
   ([(false,true),(true,false),(true,false),(true,false),(true,false),(true,true),(true,true)],5),
   ([(false,true),(false,true),(false,true),(true,false),(true,false),(true,false),(true,true)],10)]
theorem c10 : classes true false = t10 := by decide +kernel
def t11 : Table :=
  [([(false,false),(false,true),(false,true),(true,false),(true,false),(true,true),(true,true)],45),
   ([(false,true),(false,true),(false,true),(true,false),(true,false),(true,false),(true,true)],15),
   ([(false,false),(false,false),(false,true),(true,false),(true,false),(true,false),(true,true)],5),
   ([(false,false),(false,false),(false,true),(true,false),(true,true),(true,true),(true,true)],40),
   ([(false,false),(false,true),(false,true),(true,false),(true,true),(true,true),(true,true)],5),
   ([(false,false),(true,false),(true,false),(true,true),(true,true),(true,true),(true,true)],5),
   ([(false,true),(true,false),(true,false),(true,false),(true,true),(true,true),(true,true)],5),
   ([(false,true),(true,false),(true,false),(true,false),(true,false),(true,false),(true,true)],1),
   ([(false,false),(true,false),(true,true),(true,true),(true,true),(true,true),(true,true)],1),
   ([(false,false),(false,false),(false,false),(true,false),(true,false),(true,true),(true,true)],5),
   ([(false,true),(false,true),(false,true),(true,false),(true,false),(true,true),(true,true)],5)]
theorem c11 : classes true true = t11 := by decide +kernel
end Bands
end

-- Dimension
section
open Growth Growth.Binary Finset Filter
open JointRows (RowMatrix)
open Lift857 (Deck Safe gridRow grid_nonnegative Below mat v dim outerJoin width_join outerSafe)
namespace Bands
noncomputable section
set_option maxHeartbeats 2500000
set_option maxRecDepth 15000
def finalDeck := outerJoin (outerJoin (outerJoin (outerJoin (outerJoin plainDeck 8) 7) 7) 7) 8
theorem finalSafe : Safe finalDeck :=
  outerSafe RowCover.covered (outerSafe RowCover.covered (outerSafe RowCover.covered
    (outerSafe RowCover.covered (outerSafe RowCover.covered plainSafe 8) 7) 7) 7) 8

theorem dimension : 24*finalDeck.width = dim := by
  rw [finalDeck,width_join,width_join,width_join,width_join,width_join]
  rw [show plainDeck.width = 1 by rfl]
  decide +kernel

end
end Bands
end

-- Upgrade
section
open Growth Growth.Binary PairJoin Finset Filter
open Lift857 (Deck mat gridRow grid_nonnegative Below v dim outerJoin width_join)
open JointRows (RowMatrix)
open Bands (plainDeck finalDeck)
namespace Upgrade
set_option maxRecDepth 18000
set_option maxHeartbeats 3000000

def units (k : ℕ) : Binary.Mode → ℕ
  | .inl false => k
  | .inl true => 46 * Four.scale
  | .inr _ => Four.scale
noncomputable def cost (k : ℕ) (m : Binary.Mode) := (units k m : ℝ) / Four.scale
lemma nonneg (k : ℕ) (m : Binary.Mode) : 0 ≤ cost k m := by
  unfold cost
  positivity
theorem budget {k : ℕ} (h : Price Four.pool ((k:ℝ)/Four.scale)) :
    uniformCost Binary.letters (cost k) := by
  refine Growth.bundle (nonneg k) ?_
  rintro ((_|_)|x)
  · exact h
  · rw [show cost k (.inl true) = 46 by norm_num [cost,units,Four.scale]]
    have hs : Qleaf.toFinset.card = 46 := by decide +kernel
    simpa only [hs,Nat.cast_ofNat,Binary.letters] using
      Price.of_alone (diagonal (X := Qleaf) (d := 10) (by decide +kernel))
  rw [show cost k (.inr x) = 1 by norm_num [cost,units,Four.scale]]
  have one : Alone [(x:ℕ)] := by simp [Alone]
  simpa [Binary.letters] using Price.of_alone one

theorem certified : Price Four.pool (((786834480299373:ℕ):ℝ)/Four.scale) := by
  simpa only [Four.scale,Nat.cast_ofNat] using Rise.improved

def charge (k : ℕ) (a b : Bool) (i : ℕ) :=
  if enter i = a ∧ leave i = b then units k (field i 0) * units k (field i 1) else 0

def ready (k t : ℕ) (r : RowMatrix) :=
  ∀ a b, t^24 * Score.entry r a b ≤ 10^(13*24) * (book.map (charge k a b)).sum

theorem plainPrice (k : ℕ) (a b : Bool) :
    mat plainDeck (cost k) a b = ((book.map (charge k a b)).sum:ℝ)/Score.B := by
  rw [Lift857.matrix_sum]
  let pay (i : ℕ) := if enter i = a ∧ leave i = b then Lift857.price (cost k) i else 0
  have e : ∀ i, pay i = (charge k a b i : ℝ)/Score.B := by
    intro i
    unfold pay charge
    split
    · rw [Lift857.price,cost,cost,div_mul_div_comm,Nat.cast_mul]
      have t : (Four.scale:ℝ)*Four.scale = Score.B := by norm_num [Four.scale,Score.B]
      rw [t]
    · simp
  rw [← List.sum_toFinset _ (by decide +kernel : book.Nodup),Nat.cast_sum,Finset.sum_div]
  simp_rw [← e]
  rw [sum_subtype book.toFinset (p:=fun i => i ∈ book.toFinset) (fun _ => Iff.rfl) pay]
  apply sum_congr rfl
  intro i _
  change (if enter i.val = a ∧ leave i.val = b then ([i.val].map (Lift857.price (cost k))).prod else 0) = _
  simp [pay]

noncomputable def rate (t : ℕ) : ℝ := (t:ℝ)/10^13
def funded (k t : ℕ) (d : Deck) (x : RowMatrix) :=
  Below (rate t ^ (24*d.width)) (gridRow x) (mat d (cost k))

theorem seed {k t : ℕ} {x : RowMatrix} (h : ready k t x) : funded k t plainDeck x := by
  intro a b
  rw [plainPrice,Score.grid,show 24*plainDeck.width=24 by rfl,←mul_div_assoc,
    div_le_div_iff_of_pos_right Score.Bpos,rate,div_pow,div_mul_eq_mul_div,
    div_le_iff₀ (by positivity),mul_comm (((book.map (charge k a b)).sum):ℝ),← pow_mul]
  exact_mod_cast h a b

theorem carry {k t : ℕ} {d : Deck} {x z : RowMatrix} {w : ℕ}
    (s : funded k t d x) (u : Lift857.Transition x z w) : funded k t (outerJoin d w) z := by
  have g : 0 ≤ rate t := by unfold rate; positivity
  unfold funded
  rw [width_join,Lift857.advance_exact,
    show 24*(7*(d.width*(3*w)))=(24*d.width)*((3*w)*7) by ring,pow_mul]
  exact Lift857.advance_step (pow_nonneg g _) (grid_nonnegative x) s w u

theorem finish {k t : ℕ} {x : RowMatrix} (h : Price Four.pool ((k:ℝ)/Four.scale))
    (gt : 1 < rate t) (m : funded k t finalDeck x)
    (margin : ∀ a, (101/100)*Lift857.v a ≤ 4*gridRow x a false + gridRow x a true) :
    rate t < Problem857.mu 3 ∧
      ∀ᶠ n : ℕ in atTop, ∃ F : Finset (Finset (Fin n)),
        Problem857.free 3 n F ∧ rate t ^ n < F.card := by
  have g := zero_lt_one.trans gt
  unfold funded at m
  rw [Bands.dimension] at m
  apply Lift857.promote gt (d:=dim) (by decide)
  rw [← Bands.dimension]
  apply Lift857.scalable finalDeck (cost k) Bands.finalSafe (budget h) (nonneg k) (by positivity)
  intro a
  rw [Bands.dimension,Lift857.decomposition,mul_assoc]
  apply (mul_le_mul_of_nonneg_left (margin a) (pow_nonneg g.le dim)).trans
  rw [mul_add,mul_left_comm _ (4:ℝ)]
  exact add_le_add (mul_le_mul_of_nonneg_left (m a false) (by norm_num)) (m a true)

end Upgrade
end

-- Reused
section
open JointRows (RowMatrix)
open Lift857 (gridRow)
namespace Upgrade
namespace Reused
set_option maxHeartbeats 22000000
set_option maxRecDepth 32000
def r0 : RowMatrix := ⟨51985783568127430443315055,30975620113709242910791012,73099173697725944699641672,51985783568127430443315055⟩
def r1 : RowMatrix := ⟨53057025821872829119801996,33967114047465342712671390,72647725201133690163423928,46432095808273719579736430⟩
def r2 : RowMatrix := ⟨57919732704116641014485174,36805895881089003133782209,65562218683808827312465275,41573968320464345259294268⟩
def r3 : RowMatrix := ⟨65184606845865039800950393,41272376653008911733920634,54395642430913384023201871,34366456935236318521865992⟩
def r4 : RowMatrix := ⟨75205585796567365185718412,47513635766217581194724140,38990062912890383639780512,24585957194718624877703325⟩
def r5 : RowMatrix := ⟨94233025017326919372601038,59425768016209440462481847,23206841811060690279813502,14624973899102701978037270⟩

theorem initial : ready 786834480299373 15742607028659 r0 := by unfold ready; decide +kernel
theorem link1 : Lift857.Transition r0 r1 8 := by
  apply (Score.transfer _ _ _).mpr
  intro a b
  cases a <;> cases b
  · apply Bands.step Bands.c00; unfold Bands.enough; decide +kernel
  · apply Bands.step Bands.c01; unfold Bands.enough; decide +kernel
  · apply Bands.step Bands.c10; unfold Bands.enough; decide +kernel
  · apply Bands.step Bands.c11; unfold Bands.enough; decide +kernel
theorem link2 : Lift857.Transition r1 r2 7 := by
  apply (Score.transfer _ _ _).mpr
  intro a b
  cases a <;> cases b
  · apply Bands.step Bands.c00; unfold Bands.enough; decide +kernel
  · apply Bands.step Bands.c01; unfold Bands.enough; decide +kernel
  · apply Bands.step Bands.c10; unfold Bands.enough; decide +kernel
  · apply Bands.step Bands.c11; unfold Bands.enough; decide +kernel
theorem link3 : Lift857.Transition r2 r3 7 := by
  apply (Score.transfer _ _ _).mpr
  intro a b
  cases a <;> cases b
  · apply Bands.step Bands.c00; unfold Bands.enough; decide +kernel
  · apply Bands.step Bands.c01; unfold Bands.enough; decide +kernel
  · apply Bands.step Bands.c10; unfold Bands.enough; decide +kernel
  · apply Bands.step Bands.c11; unfold Bands.enough; decide +kernel
theorem link4 : Lift857.Transition r3 r4 7 := by
  apply (Score.transfer _ _ _).mpr
  intro a b
  cases a <;> cases b
  · apply Bands.step Bands.c00; unfold Bands.enough; decide +kernel
  · apply Bands.step Bands.c01; unfold Bands.enough; decide +kernel
  · apply Bands.step Bands.c10; unfold Bands.enough; decide +kernel
  · apply Bands.step Bands.c11; unfold Bands.enough; decide +kernel
theorem link5 : Lift857.Transition r4 r5 8 := by
  apply (Score.transfer _ _ _).mpr
  intro a b
  cases a <;> cases b
  · apply Bands.step Bands.c00; unfold Bands.enough; decide +kernel
  · apply Bands.step Bands.c01; unfold Bands.enough; decide +kernel
  · apply Bands.step Bands.c10; unfold Bands.enough; decide +kernel
  · apply Bands.step Bands.c11; unfold Bands.enough; decide +kernel

theorem funded_all : funded 786834480299373 15742607028659 Bands.finalDeck r5 :=
  carry (carry (carry (carry (carry (seed initial) link1) link2) link3) link4) link5

theorem margin (a : Bool) : (101/100)*Lift857.v a ≤ 4*gridRow r5 a false + gridRow r5 a true := by
  cases a <;> norm_num [Lift857.v,gridRow,r5]

theorem lower :
    (15742607028659:ℝ)/10000000000000 < Problem857.mu 3 ∧
      ∀ᶠ n : ℕ in Filter.atTop, ∃ F : Finset (Finset (Fin n)),
        Problem857.free 3 n F ∧ ((15742607028659:ℝ)/10000000000000) ^ n < F.card := by
  have gt : 1 < rate 15742607028659 := by norm_num [rate]
  have e : rate 15742607028659 = (15742607028659:ℝ)/10000000000000 := by norm_num [rate]
  exact e ▸ finish certified gt funded_all margin
end Reused
end Upgrade
end

#print axioms Upgrade.Reused.lower
