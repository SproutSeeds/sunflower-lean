module

public import JunctionProof

@[expose] public section

-- Line
section
open Growth Growth.Binary PairJoin JointPaths
open Census (Entry)
namespace Lift857
set_option maxHeartbeats 1600000
set_option maxRecDepth 6000
open scoped Classical
noncomputable section
/-- Distinct labels remain distinct even when their observable words coincide. -/
structure Deck where
  A : Type
  [finite : Fintype A]
  read : A → Entry
  width : ℕ
  size : ∀ x, (read x).word.length = width
attribute [instance] Deck.finite

variable (D : Deck)
def Safe : Prop := ∀ x y z : D.A,
  Seen (D.read x).word (D.read y).word (D.read z).word →
  cnt (D.read x).a (D.read y).a (D.read z).a ≠ 2 →
  cnt (D.read x).b (D.read y).b (D.read z).b ≠ 1 →
  x = y ∧ y = z

theorem split {xs ys zs a b c : List ℕ} {m : ℕ}
    (hx : xs.length = m) (hy : ys.length = m) (hz : zs.length = m)
    (h : Seen (xs++a) (ys++b) (zs++c)) : Seen xs ys zs ∧ Seen a b c := by
  induction m generalizing xs ys zs with
  | zero =>
    simp only [List.length_eq_zero_iff] at hx hy hz
    subst xs ys zs
    exact ⟨.nil,h⟩
  | succ m ih =>
    cases xs <;> cases ys <;> cases zs <;> simp at hx hy hz
    obtain ⟨p,e⟩ := h.split
    have g := ih hx hy hz e
    exact ⟨.step p g.1,g.2⟩

def zero : Deck where
  A := Bool
  read := Census.empty
  width := 0
  size _ := rfl

def prepend (T : Deck) : Deck where
  A := {p : D.A × T.A // (D.read p.1).b = (T.read p.2).a}
  read p := ⟨(D.read p.val.1).word ++ (T.read p.val.2).word,(D.read p.val.1).a,
    (T.read p.val.2).b,(D.read p.val.1).a.toNat + (T.read p.val.2).k,(T.read p.val.2).clean⟩
  width := D.width + T.width
  size _ := by simp only [List.length_append,D.size,T.size]

def line : ℕ → Deck
  | 0 => zero
  | n+1 => prepend D (line n)

theorem line_width (n) : (line D n).width = D.width*n := by
  induction n with
  | zero => simp [line,zero]
  | succ n ih => change D.width + (line D n).width = _; rw [ih,Nat.mul_succ,Nat.add_comm]

def Traces (T : Deck) (n : ℕ) := ∀ x y z : T.A,
  Seen (T.read x).word (T.read y).word (T.read z).word →
  ∃ u, Path n (cnt (T.read x).a (T.read y).a (T.read z).a)
    (cnt (T.read x).b (T.read y).b (T.read z).b)
    ((T.read x).k+(T.read y).k+(T.read z).k)
    ((T.read x).clean && (T.read y).clean && (T.read z).clean) u ∧
    (u = true → Uniform (cnt (T.read x).a (T.read y).a (T.read z).a) → x = y ∧ y = z)

lemma traces_prepend (safe : Safe D) {T : Deck} {n} (h : Traces T n) :
    Traces (prepend D T) (n+1) := by
  rintro ⟨⟨x,xs⟩,hx⟩ ⟨⟨y,ys⟩,hy⟩ ⟨⟨z,zs⟩,hz⟩ seen
  obtain ⟨e,f⟩ := split (D.size x) (D.size y) (D.size z) seen
  obtain ⟨u,p,q⟩ := h xs ys zs f
  change (D.read x).b = (T.read xs).a at hx
  change (D.read y).b = (T.read ys).a at hy
  change (D.read z).b = (T.read zs).a at hz
  let b := decide (x = y ∧ y = z)
  have localStep : cnt (D.read x).a (D.read y).a (D.read z).a ≠ 2 →
      cnt (T.read xs).a (T.read ys).a (T.read zs).a ≠ 1 →
      Uniform (cnt (D.read x).a (D.read y).a (D.read z).a) ∧
      Uniform (cnt (T.read xs).a (T.read ys).a (T.read zs).a) ∧ b = true := by
    rw [← hx,← hy,← hz]
    intro a d
    obtain ⟨rfl,rfl⟩ := safe x y z e a d
    exact ⟨uniform _,uniform _,by simp [b]⟩
  refine ⟨b && u,?_,?_⟩
  · simpa only [prepend,cnt,Nat.add_comm,Nat.add_left_comm,Nat.add_assoc] using
      Path.ordinary localStep p
  · intro g _
    obtain ⟨a,c⟩ := Bool.and_eq_true_iff.mp g
    obtain ⟨d,k⟩ := of_decide_eq_true a
    obtain ⟨l,m⟩ := q c (by rw [← hx,← hy,← hz,d,k]; exact uniform _)
    exact ⟨Subtype.ext (Prod.ext d l),Subtype.ext (Prod.ext k m)⟩

theorem traces (h : Safe D) (n) : Traces (line D n) n := by
  induction n with
  | zero =>
    change Traces zero 0
    intro x y z _
    change Bool at x y z
    refine ⟨true,Path.nil (cnt x y z) (by cases x <;> cases y <;> cases z <;> decide),?_⟩
    change true = true → Uniform (cnt x y z) → x=y ∧ y=z
    cases x <;> cases y <;> cases z <;> simp [Uniform,cnt]
  | succ n ih => exact traces_prepend D h ih

theorem safeLine (h : Safe D) (n) : Safe (line D n) := by
  intro x y z see hi ho
  obtain ⟨_,p,g⟩ := traces D h n x y z see
  obtain ⟨a,_,b⟩ := recover p hi ho
  exact g b a
end
end Lift857
end

-- Placement
section
open Growth Growth.Binary PairJoin Finset Sunflower
namespace Lift857
set_option maxHeartbeats 2200000
set_option maxRecDepth 6000
open scoped Classical
noncomputable section

def pick (xs : List ℕ) {d : ℕ} (h : xs.length = d) (i : Fin d) :=
  xs[i.val]'(by rw [h]; exact i.isLt)
theorem stitch {d : ℕ} {xs ys zs : List ℕ} (x : xs.length = d) (y : ys.length = d)
    (z : zs.length = d) (p : ∀ i : Fin d, See (pick xs x i) (pick ys y i) (pick zs z i)) :
    Seen xs ys zs := by
  induction d generalizing xs ys zs with
  | zero =>
    simp only [List.length_eq_zero_iff] at x y z
    subst xs ys zs
    exact .nil
  | succ m ih =>
    cases xs <;> cases ys <;> cases zs <;> simp at x y z
    exact .step (p 0) (ih x y z fun i => p i.succ)

lemma project {x y z : ℕ} (h : ∀ i : Fin 4, hit (plain x i) (plain y i) (plain z i)) :
    sf (bareMask x) (bareMask y) (bareMask z) := by
  have bound (k) : bareMask k < 2^7 :=
    lt_of_le_of_lt (show k &&& 120 ≤ 120 from Nat.and_le_right) (by decide)
  refine to_sf (bound x) (bound y) (bound z) fun i => ?_
  simp only [bareMask,Nat.testBit_and]
  fin_cases i
  · simp [hit,show Nat.testBit 120 0 = false by decide]
  · simp [hit,show Nat.testBit 120 1 = false by decide]
  · simp [hit,show Nat.testBit 120 2 = false by decide]
  · simpa [Binary.plain,show Nat.testBit 120 3 = true by decide] using h 0
  · simpa [Binary.plain,show Nat.testBit 120 4 = true by decide] using h 1
  · simpa [Binary.plain,show Nat.testBit 120 5 = true by decide] using h 2
  · simpa [Binary.plain,show Nat.testBit 120 6 = true by decide] using h 3

abbrev Slots (d : ℕ) := Fin d × Fin 2
abbrev Point (d : ℕ) := (Fin d × Fin 4) ⊕ (Slots d × Fin 10) ⊕ Unit
variable (D : Deck)
def symbol (x : D.A) := pick (D.read x).word (D.size x)
def mode (x : D.A) (i : Slots D.width) := field (symbol D x i.1) i.2
def showBits (x : D.A × (Slots D.width → ℕ)) : Point D.width → Bool
  | .inl ij => plain (symbol D x.1 ij.1) ij.2
  | .inr (.inl q) => (x.2 q.1).testBit q.2.val
  | .inr (.inr _) => !(D.read x.1).b

def row (start : Bool) := univ.filter fun x : D.A => (D.read x).a = start
def codes (start : Bool) (F : D.A → Finset (Slots D.width → ℕ)) :=
  (row D start).sigma F
def display (x : (_a : D.A) × (Slots D.width → ℕ)) := showBits D (x.1,x.2)

theorem place (safe : Safe D) (start : Bool) (F : D.A → Finset (Slots D.width → ℕ))
    (mem : ∀ a, ∀ x ∈ F a, ∀ i, x i ∈ letters (mode D a i))
    (ok : ∀ a, strong (F a)) {n} (hn : 24 * D.width + 1 ≤ n) :
    (codes D start F).card ≤ sp 3 n := by
  refine support _ (display D) ?_ ?_
  · rintro ⟨a,x⟩ hx ⟨b,y⟩ hy ⟨c,z⟩ hz h
    simp only [codes,row,mem_sigma,mem_filter,mem_univ,true_and] at hx hy hz
    have masks (i : Slots D.width) : sf (x i) (y i) (z i) :=
      to_sf (Growth.Binary.length _ _ (mem a x hx.2 i)) (Growth.Binary.length _ _ (mem b y hy.2 i))
        (Growth.Binary.length _ _ (mem c z hz.2 i)) fun j => h (.inr (.inl (i,j)))
    have seen : Seen (D.read a).word (D.read b).word (D.read c).word := by
      refine stitch (D.size a) (D.size b) (D.size c) fun i => ⟨project fun j => h (.inl (i,j)),?_⟩
      intro j
      exact ⟨_,mem a x hx.2 (i,j),_,mem b y hy.2 (i,j),_,mem c z hz.2 (i,j),masks (i,j)⟩
    have l : cnt (D.read a).a (D.read b).a (D.read c).a ≠ 2 := by
      rw [hx.1,hy.1,hz.1]
      cases start <;> decide
    have r : cnt (D.read a).b (D.read b).b (D.read c).b ≠ 1 := by
      have bits : hit (!(D.read a).b) (!(D.read b).b) (!(D.read c).b) := h (.inr (.inr ()))
      revert bits
      cases (D.read a).b <;> cases (D.read b).b <;> cases (D.read c).b <;> decide
    obtain ⟨rfl,rfl⟩ := safe a b c seen l r
    obtain ⟨rfl,rfl⟩ := ok a _ hx.2 _ hy.2 _ hz.2 masks
    exact ⟨rfl,rfl⟩
  simp only [Point,Slots,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin,Fintype.card_unit]
  omega

def price (p : Binary.Mode → ℝ) (m : ℕ) := p (field m 0) * p (field m 1)
def cash (p : Binary.Mode → ℝ) (x : D.A) := Census.weight (price p) (D.read x)
def pay (p : Binary.Mode → ℝ) (f : Bool → ℝ) (start : Bool) :=
  ∑ x ∈ row D start, cash D p x * f (D.read x).b
lemma slot_prod (p : Binary.Mode → ℝ) (x : D.A) :
    (∏ i, p (mode D x i)) = cash D p x := by
  rw [Fintype.prod_prod_type]
  simp only [Fin.prod_univ_two,mode,cash,Census.weight]
  have words : List.ofFn (symbol D x) = (D.read x).word := by
    apply List.ext_getElem
    · rw [List.length_ofFn,D.size]
    · intro i h k
      rw [List.getElem_ofFn]
      rfl
  conv_rhs => rw [← words,List.map_ofFn]
  rw [List.prod_ofFn]
  rfl

theorem placed (safe : Safe D) (start : Bool) {p : Binary.Mode → ℝ} {c : ℝ}
    (funds : ∀ (I : Type) [Fintype I] (f : I → Binary.Mode), Pack (fun i => letters (f i)) (c * ∏ i, p (f i)))
    {n} (hn : 24 * D.width + 1 ≤ n) : c * pay D p (fun _ => 1) start ≤ sp 3 n := by
  have e := fun a => funds _ (mode D a)
  unfold Pack at e
  choose F hm hf hw using e
  refine le_trans ?_ (Nat.cast_le.mpr (place D safe start F hm hf hn))
  simp only [codes,card_sigma,Nat.cast_sum,pay,mul_one,mul_sum]
  apply sum_le_sum
  intro a ha
  simpa only [slot_prod] using hw a
end
end Lift857
end

-- Revenue
section
open Growth Growth.Binary PairJoin Finset Sunflower
namespace Lift857
set_option maxHeartbeats 2200000
set_option maxRecDepth 6000
open scoped Classical
noncomputable section
variable (D : Deck) (p : Binary.Mode → ℝ)
lemma cash_nonneg (hp : ∀ m, 0 ≤ p m) (x : D.A) : 0 ≤ cash D p x := by
  rw [← slot_prod]
  exact prod_nonneg fun i _ => hp _
lemma pay_zero (f : Bool → ℝ) (a : Bool) : pay zero p f a = f a := by
  simp only [pay,row,sum_filter]
  cases a <;> simp [zero,cash,Census.empty,Census.weight] <;> intro h <;> exact (h (mem_univ _)).elim

lemma pay_prepend (T : Deck) (f : Bool → ℝ) (a : Bool) :
    pay (prepend D T) p f a = pay D p (pay T p f) a := by
  let L : Finset (D.A × T.A) := univ.filter fun x => (D.read x.1).b = (T.read x.2).a
  let W := fun x : D.A × T.A => if (D.read x.1).a = a then
      cash D p x.1 * (cash T p x.2 * f (T.read x.2).b) else 0
  trans ∑ x ∈ L,W x
  · rw [sum_subtype L (p:=fun x => (D.read x.1).b = (T.read x.2).a)
        (by simp [L]) W,pay,row,sum_filter]
    apply sum_congr rfl
    intro x _
    simp only [W,prepend,cash,Census.weight,List.map_append,List.prod_append,mul_assoc]
  rw [show L = univ.filter (fun x => (D.read x.1).b = (T.read x.2).a) from rfl,
    sum_filter,Fintype.sum_prod_type,pay,row,sum_filter]
  apply sum_congr rfl
  intro x _
  by_cases e : (D.read x).a = a
  · simp only [e,ite_true,pay,row,sum_filter,mul_sum,W,mul_ite,mul_zero]
    apply sum_congr rfl
    intro y _
    simp only [eq_comm]
  simp [W,e]

def v (u : Bool) : ℝ := if u then 1 else 4
lemma income {r : ℝ} (hr : 0 ≤ r) (hp : ∀ m, 0 ≤ p m)
    (e : ∀ a, r*v a ≤ pay D p v a) (n : ℕ) (a : Bool) :
    r^n*v a ≤ 4*pay (line D n) p (fun _ => 1) a := by
  induction n generalizing a with
  | zero =>
    rw [line,pay_zero]
    cases a <;> norm_num [v]
  | succ n ih =>
    rw [line,pay_prepend,pow_succ,mul_assoc]
    refine (mul_le_mul_of_nonneg_left (e a) (pow_nonneg hr n)).trans ?_
    rw [pay,pay,mul_sum,mul_sum]
    apply sum_le_sum
    intro x _
    rw [mul_left_comm (r^n),mul_left_comm (4:ℝ)]
    exact mul_le_mul_of_nonneg_left (ih _) (cash_nonneg D p hp x)

theorem scalable (safe : Safe D) (funds : uniformCost Binary.letters p)
    (hp : ∀ m, 0 ≤ p m) {r : ℝ} (hr : 0 ≤ r)
    (e : ∀ a, r*v a ≤ pay D p v a) : Step.scalable (24*D.width) r := by
  obtain ⟨c,hc,f⟩ := funds
  refine ⟨c,hc,fun k n h => ?_⟩
  have p0 := income D p hr hp e k false
  rw [show v false = 4 from rfl] at p0
  refine le_trans (mul_le_mul_of_nonneg_left (by linarith only [p0] :
    r^k ≤ pay (line D k) p (fun _ => 1) false) hc.le) ?_
  apply placed _ (safeLine D safe k) false f
  rwa [line_width,← Nat.mul_assoc]
end
end Lift857
end

-- Gather
section
open Growth Growth.Binary PairJoin JointPaths
open Census (Entry Key)
namespace Lift857
set_option maxHeartbeats 1800000
set_option maxRecDepth 6000
open scoped Classical
noncomputable section

def flat (d : Words) : List Pin → List ℕ
  | [] => []
  | i::l => (d i).word ++ flat d l
def seven : List Pin := [0,1,2,3,4,5,6]
def gather (e : Rows) (d : Words) : Entry :=
  ⟨flat d seven,e.1.testBit 1,!(e.2.testBit 7),0,true⟩
lemma sizeFlat (u : Words) (l : List Pin) (m : ℕ) (h : ∀ i, (u i).word.length = m) :
    (flat u l).length = l.length*m := by
  induction l with
  | nil => simp [flat]
  | cons i t ih => simp [flat,h,ih,Nat.add_mul,Nat.add_comm]
lemma divide {u v w : Words} (l : List Pin) {m : ℕ}
    (hx : ∀ i, (u i).word.length = m) (hy : ∀ i, (v i).word.length = m)
    (hz : ∀ i, (w i).word.length = m) (h : Seen (flat u l) (flat v l) (flat w l)) :
    ∀ i ∈ l, Seen (u i).word (v i).word (w i).word := by
  induction l with
  | nil => simp
  | cons i t ih =>
    obtain ⟨p,q⟩ := split (hx i) (hy i) (hz i) h
    intro j hj
    rcases List.mem_cons.mp hj with rfl|v
    · exact p
    exact ih q j v

abbrev Ends := ↥(usual.toFinset ×ˢ usual.toFinset)
lemma admittedRows (e : Ends) : e.val.1 ∈ usual ∧ e.val.2 ∈ usual := by
  simpa only [Finset.mem_product,List.mem_toFinset] using e.property

-- The ordinary and paired joins share a finite sum over endpoint rows.
def bundle {A : Type} [Fintype A] (label : A → Ends) (get : A → Words) (m : ℕ)
    (h : ∀ x i, (get x i).word.length = m) : Deck where
  A := A
  read x := gather (label x).val (get x)
  width := 7*m
  size x := sizeFlat _ seven m (h x)

theorem safeBundle {A : Type} [Fintype A] (e : A → Ends) (g : A → Words) (m : ℕ)
    (h : ∀ x i, (g x i).word.length = m)
    (good : ∀ x y z, total (e x).val.1 (e y).val.1 (e z).val.1 1 ≠ 2 →
      total (e x).val.2 (e y).val.2 (e z).val.2 7 ≠ 2 →
      (∀ i, Seen (g x i).word (g y i).word (g z i).word) → x=y ∧ y=z) :
    Safe (bundle e g m h) := by
  intro x y z v l r
  apply good x y z l
  · have p := inv ((e x).val.2.testBit 7) ((e y).val.2.testBit 7) ((e z).val.2.testBit 7)
    change cnt (!( (e x).val.2.testBit 7)) (!((e y).val.2.testBit 7)) (!((e z).val.2.testBit 7)) ≠ 1 at r
    unfold total
    omega
  intro i
  exact divide seven (h x) (h y) (h z) v i ((by decide +kernel : ∀ j : Pin, j ∈ seven) i)
end
end Lift857
end

-- OrdinaryLift
section
open Growth Growth.Binary PairJoin JointPaths
open Census (Entry Key key keys)
namespace Lift857
set_option maxHeartbeats 2200000
set_option maxRecDepth 8000
open scoped Classical
noncomputable section
def vals (D : Deck) (x : Pin → D.A) : Words := fun i => D.read (x i)
def scores (D : Deck) (x : Pin → D.A) : Profile := keys (vals D x)
abbrev Spoke (D : Deck) (w : ℕ) :=
  {x : Ends × (Pin → D.A) // Accept policy w x.1.val (scores D x.2)}
def endOf {D : Deck} {w : ℕ} (x : Spoke D w) := x.val.1
def body {D : Deck} {w : ℕ} (x : Spoke D w) := vals D x.val.2

def parallel (D : Deck) (w : ℕ) :=
  bundle (fun x : Spoke D w => endOf x) body D.width (fun _ _ => D.size _)
def outerJoin (D : Deck) (w : ℕ) := parallel (line D (3*w)) w
theorem width_join (D : Deck) (w) :
    (outerJoin D w).width = 7*(D.width*(3*w)) := by
  change 7*(line D (3*w)).width = _
  rw [line_width]

variable {D : Deck} {w : ℕ} {x y z : Spoke D w}
def ends (x y z : Spoke D w) : Triple := ((endOf x).val,(endOf y).val,(endOf z).val)
def profile (x : Spoke D w) := scores D x.val.2
lemma ports (u : Spoke D w) (i) :
    (body u i).a = !((endOf u).val.1.testBit (L i)) ∧
    (body u i).b = (endOf u).val.2.testBit (R i) := (valid u.property).1 i

lemma transport (ht : Traces D (3*w))
    (seen : ∀ i, Seen (body x i).word (body y i).word (body z i).word) :
    Flow w (ends x y z) (profile x) (profile y) (profile z) ∧
    ∀ i, a (ends x y z) i ≠ 1 → b (ends x y z) i ≠ 1 →
      x.val.2 i = y.val.2 i ∧ y.val.2 i = z.val.2 i := by
  let s := ends x y z
  have path (i) : ∃ u, Path (3*w) (3 - a s i) (b s i)
        ((profile x i).k + (profile y i).k + (profile z i).k)
        ((profile x i).clean && (profile y i).clean && (profile z i).clean) u ∧
        (u = true → Uniform (3-a s i) → x.val.2 i=y.val.2 i ∧ y.val.2 i=z.val.2 i) := by
    have q := ht (x.val.2 i) (y.val.2 i) (z.val.2 i) (seen i)
    have na : 3 - a s i = cnt (body x i).a (body y i).a (body z i).a := by
      rw [(ports x i).1,(ports y i).1,(ports z i).1]
      have u := inv ((endOf x).val.1.testBit (L i)) ((endOf y).val.1.testBit (L i))
        ((endOf z).val.1.testBit (L i))
      unfold a total
      dsimp only [s,ends]
      omega
    have nb : b s i = cnt (body x i).b (body y i).b (body z i).b := by
      rw [(ports x i).2,(ports y i).2,(ports z i).2]
      rfl
    rw [na,nb]
    exact q
  have equal (i) (l : a s i ≠ 1) (r : b s i ≠ 1) :
      x.val.2 i = y.val.2 i ∧ y.val.2 i = z.val.2 i := by
    obtain ⟨_,p,g⟩ := path i
    obtain ⟨u,_,v⟩ := recover p (by omega) r
    exact g v u
  refine ⟨⟨?_,?_,?_⟩,equal⟩
  · intro i h
    obtain ⟨_,p,_⟩ := path i
    change a s i = 2 at h
    obtain ⟨j,d,c⟩ := forward p (by omega)
    simp only [Bool.and_eq_true] at c
    exact ⟨j,c.1.1,c.1.2,c.2,d⟩
  · intro i h
    obtain ⟨_,p,_⟩ := path i
    obtain ⟨j,d⟩ := backward p h
    change a s i = 1 ∧ _
    exact ⟨by omega,d⟩
  · intro i l r
    obtain ⟨f,g⟩ := equal i l r
    exact ⟨congrArg (fun a => key (D.read a)) f,congrArg (fun a => key (D.read a)) g⟩

theorem parallelSafe (cert : Covered policy) (ht : Traces D (3*w)) :
    Safe (parallel D w) := by
  apply safeBundle
  intro x y z l r see
  obtain ⟨f,g⟩ := transport (x:=x) (y:=y) (z:=z) ht see
  obtain ⟨p,q⟩ := rowAgreement cert f x.property y.property z.property
    ⟨admittedRows (endOf x),admittedRows (endOf y),admittedRows (endOf z)⟩ l r
  have eq (i) : x.val.2 i = y.val.2 i ∧ y.val.2 i = z.val.2 i := by
    apply g
    · unfold a total
      rw [p,q]
      have j := uniform ((ends x y z).2.2.1.testBit (L i))
      unfold Uniform at j
      omega
    · unfold b total
      rw [p,q]
      have j := uniform ((ends x y z).2.2.2.testBit (R i))
      unfold Uniform at j
      omega
  exact ⟨Subtype.ext (Prod.ext (Subtype.ext p) (funext fun i => (eq i).1)),
    Subtype.ext (Prod.ext (Subtype.ext q) (funext fun i => (eq i).2))⟩

theorem outerSafe (cert : Covered policy) (h : Safe D) (w) :
    Safe (outerJoin D w) := parallelSafe cert (traces D h _)

def tower (D : Deck) : List ℕ → Deck
  | [] => D
  | w::t => tower (outerJoin D w) t
theorem towerSafe (cert : Covered policy) (h : Safe D) (ns) :
    Safe (tower D ns) := by
  induction ns generalizing D with
  | nil => exact h
  | cons w t ih => exact ih (outerSafe cert h w)
end
end Lift857
end

-- Terminal
section
open Growth Growth.Binary PairJoin JointPaths Filter Sunflower
namespace Lift857
set_option maxHeartbeats 2400000
set_option maxRecDepth 7000
open scoped Classical
noncomputable section

def dim : ℕ := 2151700443648
def cellMass (D : Deck) (p : Binary.Mode → ℝ) (a b : Bool) :=
  pay D p (fun j => if j = b then 1 else 0) a
lemma decomposition (D : Deck) (p : Binary.Mode → ℝ) (a : Bool) :
    pay D p v a = 4 * cellMass D p a false + cellMass D p a true := by
  simp only [cellMass,pay,Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  cases (D.read i).b <;> simp [v,mul_comm]

lemma wins (x : ℝ) (h : 0 < x) : x < x*(101/100) := by linarith
theorem promote {b : ℝ} {d : ℕ} (hb : 1 < b) (hd : 0 < d)
    (s : Step.scalable d (b^d*(101/100))) :
    b < Problem857.mu 3 ∧
      ∀ᶠ n : ℕ in atTop, ∃ F : Finset (Finset (Fin n)),
        Problem857.free 3 n F ∧ b^n < F.card := by
  have hr := wins (b^d) (pow_pos (zero_lt_one.trans hb) d)
  constructor
  · simpa only [Problem857.mu,Problem857.size_eq,Growth.capacity,one_div] using
      Step.capacity_gt hb hr hd s
  filter_upwards [Step.eventually_big hb hr hd s] with n hn
  obtain ⟨F,hf,hc⟩ := Sunflower.exists_card_eq_sp (n := n) (by decide : 1 ≤ 3)
  exact ⟨F,hf,by rw [hc]; exact hn⟩

end
end Lift857
end

-- Stages
section
open Growth Growth.Binary PairJoin JointPaths Finset
open Census (Key key)
namespace Lift857
set_option maxHeartbeats 2400000
set_option maxRecDepth 6000
open scoped Classical
noncomputable section

abbrev Matrix2 := Bool → Bool → ℝ
abbrev Fees := Binary.Mode → ℝ
def mat (D : Deck) (p : Fees) : Matrix2 := cellMass D p

/-- Seven paths pay independently once the two endpoint rows have been fixed. -/
theorem flatPrice (p : Fees) (e : Rows) (u : Words) :
    Census.weight (price p) (gather e u) = ∏ i, Census.weight (price p) (u i) := by
  simp only [Census.weight,gather,seven,flat,List.map_append,List.prod_append,
    List.map_nil,List.prod_nil,mul_one]
  simp [Pin,Fin.prod_univ_succ]

abbrev matchEnds (a b : Bool) (e : Ends) : Prop :=
  e.val.1.testBit 1 = a ∧ (!(e.val.2.testBit 7)) = b
def collect (c : Ends → ℝ) : Matrix2 := fun a b =>
  ∑ e : Ends, if matchEnds a b e then c e else 0
lemma matrix_sum (D : Deck) (p : Fees) (a b : Bool) :
    mat D p a b = ∑ x : D.A, if (D.read x).a = a ∧ (D.read x).b = b then cash D p x else 0 := by
  simp only [mat,cellMass,pay,row,sum_filter]
  refine sum_congr rfl fun x _ => ?_
  by_cases e : (D.read x).a = a <;> by_cases f : (D.read x).b = b <;> simp [e,f]

def push (a : Bool) (k : Key) : Key := ⟨a,k.b,a.toNat+k.k,k.clean⟩
def walks (M : Matrix2) : ℕ → (Key → ℝ) → ℝ
  | 0,F => ∑ i : Bool, F (key (Census.empty i))
  | n+1,F => ∑ a : Bool, walks M n (fun k => M a k.a * F (push a k))
def onKeys (D : Deck) (p : Fees) (F : Key → ℝ) :=
  ∑ x : D.A, cash D p x * F (key (D.read x))

lemma sum_first (D : Deck) (p : Fees) (b : Bool) (G : Bool → ℝ) :
    (∑ a, mat D p a b * G a) =
    ∑ x : D.A, if (D.read x).b = b then cash D p x * G (D.read x).a else 0 := by
  simp_rw [matrix_sum,sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro x _
  by_cases h : (D.read x).b = b <;> simp [h,ite_mul]

lemma key_prepend (D T : Deck) (p : Fees) (F : Key → ℝ) :
    onKeys (prepend D T) p F =
    ∑ a : Bool, onKeys T p (fun k => mat D p a k.a * F (push a k)) := by
  let L := univ.filter fun x : D.A × T.A => (D.read x.1).b = (T.read x.2).a
  let W := fun x : D.A × T.A =>
    cash T p x.2 * (cash D p x.1 * F (push (D.read x.1).a (key (T.read x.2))))
  trans ∑ x ∈ L, W x
  · rw [sum_subtype L (p:=fun x => (D.read x.1).b = (T.read x.2).a) (by simp [L]) W,onKeys]
    apply sum_congr rfl
    intro x _
    simp only [W,prepend,cash,Census.weight,key,List.map_append,List.prod_append,push]
    ring
  unfold L onKeys
  rw [sum_filter,Fintype.sum_prod_type,sum_comm]
  conv_rhs => rw [sum_comm]
  apply sum_congr rfl
  intro y _
  rw [← mul_sum,sum_first,mul_sum]
  apply sum_congr rfl
  intro x _
  by_cases h : (D.read x).b = (T.read y).a <;> simp [W,key,h]

theorem walks_exact (D : Deck) (p : Fees) (n : ℕ) (F : Key → ℝ) :
    onKeys (line D n) p F = walks (mat D p) n F := by
  induction n generalizing F with
  | zero =>
    rw [line,walks]
    change (∑ i : Bool, Census.weight (price p) (Census.empty i) * F (key (Census.empty i))) = _
    simp [Census.weight,Census.empty]
  | succ n ih =>
    rw [line,key_prepend,walks]
    exact sum_congr rfl fun a _ => ih _

end
end Lift857

/-! Ordinary joins by score profile -/
open Growth Growth.Binary PairJoin JointPaths Finset
open Census (Key key)
namespace Lift857
set_option maxHeartbeats 500000
set_option maxRecDepth 6000
open scoped Classical
noncomputable section

def alphabet (n : ℕ) :=
  ((univ : Finset Bool) ×ˢ (univ : Finset Bool) ×ˢ range (n+2)).image
    (fun z => Key.mk z.1 z.2.1 z.2.2 true)
lemma score_limit (D : Deck) (n) (x : (line D n).A) :
    ((line D n).read x).k ≤ n+1 ∧ ((line D n).read x).clean = true := by
  induction n with
  | zero =>
    change (x:Bool).toNat ≤ 0+1 ∧ true = true
    cases x <;> decide
  | succ n ih =>
    obtain ⟨⟨x,y⟩,_⟩ := x
    change (D.read x).a.toNat + ((line D n).read y).k ≤ n+1+1 ∧
      ((line D n).read y).clean = true
    refine ⟨?_, (ih y).2⟩
    have limit := (ih y).1
    cases (D.read x).a <;> simp <;> omega

lemma inAlphabet (D : Deck) (n) (x : (line D n).A) :
    key ((line D n).read x) ∈ alphabet n := by
  obtain ⟨l,c⟩ := score_limit D n x
  let u := (line D n).read x
  apply mem_image.mpr
  refine ⟨(u.a,u.b,u.k),mem_product.mpr ⟨mem_univ _,mem_product.mpr ⟨mem_univ _,mem_range.mpr ?_⟩⟩,?_⟩
  · exact Nat.lt_succ_of_le l
  · simp [u,key,c]

def profiles (n w : ℕ) (e : Ends) :=
  (Fintype.piFinset (fun _ : Pin => alphabet n)).filter (Accept policy w e.val)
def weightAt (D : Deck) (p : Fees) (k : Key) :=
  ∑ x : D.A with key (D.read x) = k, cash D p x

def permittedLines (D : Deck) (w : ℕ) (e : Ends) :=
  univ.filter fun x : Pin → D.A => Accept policy w e.val (scores D x)
theorem reindex (D : Deck) (p : Fees) (n w : ℕ) (e : Ends)
    (bound : ∀ x, key (D.read x) ∈ alphabet n) :
    (∑ x ∈ permittedLines D w e, ∏ i, cash D p (x i)) =
      ∑ k ∈ profiles n w e, ∏ i, weightAt D p (k i) := by
  have maps : ∀ x ∈ permittedLines D w e, scores D x ∈ profiles n w e := by
    intro x h
    exact mem_filter.mpr ⟨Fintype.mem_piFinset.mpr (fun i => bound (x i)),(mem_filter.mp h).2⟩
  rw [← sum_fiberwise_of_maps_to maps]
  apply sum_congr rfl
  intro k hk
  let B := fun i => univ.filter fun x => key (D.read x) = k i
  have fiber : (permittedLines D w e).filter (fun x => scores D x = k) =
      Fintype.piFinset B := by
    ext x
    simp only [permittedLines,mem_filter,mem_univ,true_and,Fintype.mem_piFinset,B]
    constructor
    · rintro ⟨_,rfl⟩ i
      rfl
    intro h
    have eq : scores D x = k := funext h
    exact ⟨eq.symm ▸ (mem_filter.mp hk).2,eq⟩
  rw [fiber]
  exact (prod_univ_sum B (fun _ => cash D p)).symm

theorem parallel_sum (D : Deck) (w : ℕ) (p : Fees) :
    mat (parallel D w) p = collect (fun e =>
      ∑ x ∈ permittedLines D w e, ∏ i, cash D p (x i)) := by
  funext a b
  rw [matrix_sum]
  let Q := fun x : Ends × (Pin → D.A) => Accept policy w x.1.val (scores D x.2)
  let W := fun x : Ends × (Pin → D.A) => if matchEnds a b x.1 then
    Census.weight (price p) (gather x.1.val (vals D x.2)) else 0
  trans ∑ x ∈ univ.filter Q,W x
  · rw [sum_subtype _ (p:=Q) (by simp) W]
    rfl
  rw [sum_filter,Fintype.sum_prod_type]
  apply sum_congr rfl
  intro e _
  by_cases h : matchEnds a b e
  · simp only [W,Q,flatPrice,permittedLines,sum_filter]
    rw [ite_eq_left h]
    apply sum_congr rfl
    intro x _
    rw [ite_eq_left h]
    rfl
  simp [W,h]

def hits (M : Matrix2) (n : ℕ) (k : Key) :=
  walks M n (fun j => if j = k then 1 else 0)
theorem hits_exact (D : Deck) (p : Fees) (n : ℕ) (k : Key) :
    weightAt (line D n) p k = hits (mat D p) n k := by
  rw [hits,← walks_exact,weightAt,onKeys,sum_filter]
  apply sum_congr rfl
  intro x _
  split <;> simp
def advance (M : Matrix2) (w : ℕ) : Matrix2 :=
  collect fun e => ∑ k ∈ profiles (3*w) w e, ∏ i, hits M (3*w) (k i)
theorem advance_exact (D : Deck) (p : Fees) (w : ℕ) :
    mat (outerJoin D w) p = advance (mat D p) w := by
  rw [outerJoin,parallel_sum]
  apply congrArg collect
  funext e
  rw [reindex _ _ (3*w) _ _ (inAlphabet D _)]
  simp_rw [hits_exact]
end
end Lift857

/-! One-sided propagation through an ordinary join -/
open Growth Growth.Binary PairJoin JointPaths Finset
open Census (Key key)
namespace Lift857
set_option maxHeartbeats 500000
set_option maxRecDepth 6000
open scoped Classical
noncomputable section
def Positive (X : Matrix2) := ∀ a b, 0 ≤ X a b
def Below (c : ℝ) (X Y : Matrix2) := ∀ a b, c*X a b ≤ Y a b

variable {X Y : Matrix2} {c d : ℝ}
theorem walks_lower (hc : 0 ≤ c) (hx : Positive X) (h : Below c X Y)
    (n : ℕ) (hd : 0 ≤ d) (F G : Key → ℝ) (f : ∀ k, 0 ≤ F k) (g : ∀ k, d*F k ≤ G k) :
    0 ≤ walks X n F ∧ c^n*d*walks X n F ≤ walks Y n G := by
  induction n generalizing d F G with
  | zero =>
    rw [walks,walks,pow_zero,one_mul,mul_sum]
    exact ⟨sum_nonneg (fun i _ => f _),sum_le_sum (fun i _ => g _)⟩
  | succ n ih =>
    have step (a : Bool) := ih (mul_nonneg hc hd)
      (fun k => X a k.a * F (push a k)) (fun k => Y a k.a * G (push a k))
      (fun k => mul_nonneg (hx _ _) (f _)) (fun k => by
        rw [mul_mul_mul_comm]
        exact mul_le_mul (h _ _) (g _) (mul_nonneg hd (f _))
          ((mul_nonneg hc (hx _ _)).trans (h _ _)))
    rw [walks,walks,pow_succ,mul_assoc (c^n) c d,mul_sum]
    exact ⟨sum_nonneg (fun a _ => (step a).1),sum_le_sum (fun a _ => (step a).2)⟩

theorem hits_lower (hc : 0 ≤ c) (hx : Positive X) (h : Below c X Y)
    (n : ℕ) (k : Key) :
    0 ≤ hits X n k ∧ c^n*hits X n k ≤ hits Y n k := by
  let F := fun j => if j = k then (1:ℝ) else 0
  have f : ∀ j, 0 ≤ F j := by intro j; unfold F; split <;> norm_num
  simpa only [hits,F,mul_one] using
    walks_lower hc hx h n zero_le_one F F f (fun _ => le_of_eq (one_mul _))

theorem advance_lower (hc : 0 ≤ c) (hx : Positive X) (h : Below c X Y) (w : ℕ) :
    Below (c^((3*w)*7)) (advance X w) (advance Y w) := by
  intro a b
  simp only [advance,collect,mul_sum]
  apply sum_le_sum
  intro e _
  by_cases t : matchEnds a b e
  · rw [ite_eq_left t,ite_eq_left t,mul_sum]
    apply sum_le_sum
    intro k _
    have q := fun i => hits_lower hc hx h (3*w) (k i)
    have l := prod_le_prod₀ (s:=univ) (fun i _ => mul_nonneg (pow_nonneg hc (3*w)) (q i).1)
      (fun i _ => (q i).2)
    rw [prod_mul_distrib,prod_const,card_univ] at l
    rw [pow_mul]
    exact l
  rw [ite_eq_right t,ite_eq_right t,mul_zero]

theorem advance_step {Z : Matrix2} (hc : 0 ≤ c) (hx : Positive X) (h : Below c X Y)
    (w : ℕ) (e : ∀ a b, Z a b ≤ advance X w a b) :
    Below (c^((3*w)*7)) Z (advance Y w) :=
  fun a b => (mul_le_mul_of_nonneg_left (e a b) (pow_nonneg hc _)).trans
    (advance_lower hc hx h w a b)
end
end Lift857
open Filter
namespace Lift857
set_option maxHeartbeats 500000
set_option maxRecDepth 6000
noncomputable section
open JointRows (RowMatrix)
def gridRow (R : RowMatrix) : Matrix2
  | false,false => (R.a:ℝ)/10^26
  | false,true => (R.b:ℝ)/10^26
  | true,false => (R.c:ℝ)/10^26
  | true,true => (R.d:ℝ)/10^26
lemma grid_nonnegative (R : RowMatrix) : Positive (gridRow R) := by
  intro a b
  cases a <;> cases b <;> simp only [gridRow] <;> positivity

def Transition (X Z : RowMatrix) (w : ℕ) :=
  ∀ a b, gridRow Z a b ≤ advance (gridRow X) w a b
end
end Lift857
end
