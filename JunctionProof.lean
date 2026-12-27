module

public import PortLabels

@[expose] public section

-- Count
section
open PairJoin
namespace Census
structure Entry where
  word : List ℕ
  a : Bool
  b : Bool
  k : ℕ
  clean : Bool
  deriving DecidableEq

def empty (a : Bool) : Entry := ⟨[],a,a,a.toNat,true⟩
section
variable {R : Type} [CommSemiring R]
def weight (w : ℕ → R) (q : Entry) := (q.word.map w).prod
end
structure Key where
  a : Bool
  b : Bool
  k : ℕ
  clean : Bool
  deriving DecidableEq

def key (e : Entry) : Key := ⟨e.a,e.b,e.k,e.clean⟩
def keys (e : Pin → Entry) (i : Pin) := key (e i)
def admitted (n x r : ℕ) (k : Pin → Key) : Prop :=
  (∀ i, (k i).a = !(x.testBit (L i)) ∧ (k i).b = r.testBit (R i)) ∧
  (∀ i j, (k i).clean = true → keep x r i j → (k j).k ≤ (k i).k + n/3)
instance (n x r : ℕ) (k : Pin → Key) : Decidable (admitted n x r k) := by
  unfold admitted keep
  infer_instance
def ports (x r : ℕ) (k : Pin → Key) :=
  ∀ i, (k i).a = !(x.testBit (L i)) ∧ (k i).b = r.testBit (R i)
end Census
end

-- MatrixBound
section
namespace JointRows
structure RowMatrix where
  a : Nat
  b : Nat
  c : Nat
  d : Nat
end JointRows
end

-- EndpointRule
section
open Growth Growth.Binary PairJoin
namespace JointPaths

abbrev Rows := ℕ × ℕ
abbrev Triple := Rows × Rows × Rows
abbrev Rule := Rows → Pin → Pin → Pin → Bool → Prop

def a (s : Triple) (i : Pin) := total s.1.1 s.2.1.1 s.2.2.1 (L i)
def b (s : Triple) (i : Pin) := total s.1.2 s.2.1.2 s.2.2.2 (R i)
def Each (s : Triple) (P : Rows → Prop) : Prop := P s.1 ∧ P s.2.1 ∧ P s.2.2
def Common (s : Triple) (i j : Pin) := Each s (fun e => keep e.1 e.2 i j)

structure Scenario (s : Triple) : Prop where
  ok : Each s (fun e => e.1 ∈ usual ∧ e.2 ∈ usual)
  outsideL : total s.1.1 s.2.1.1 s.2.2.1 1 ≠ 2
  outsideR : total s.1.2 s.2.1.2 s.2.2.2 7 ≠ 2
  diff : ¬ (s.1.1=s.2.1.1 ∧ s.2.1.1=s.2.2.1)
  forward : ∀ i, a s i = 2 → b s i = 1
  backward : ∀ i, b s i = 2 → a s i = 1

def Basic (s : Triple) (i j : Pin) := a s i = 2 ∧ b s j = 2 ∧ Common s i j
def Stable (s : Triple) (i j k : Pin) (high : Bool) :=
  a s k ≠ 1 ∧ b s k ≠ 1 ∧ if high then Common s i k else Common s k j
def Clear (P : Rule) (s : Triple) (i j : Pin) :=
  Each s (fun e => ∀ k v, P e i j k v → Stable s i j k v)
def HasEdge (P : Rule) (s : Triple) := ∃ i j, Basic s i j ∧ Clear P s i j
def Covered (P : Rule) := ∀ s, Scenario s → HasEdge P s

theorem basicExists {s : Triple} (f : Scenario s) : ∃ i j, Basic s i j := by
  obtain ⟨⟨p,u⟩,⟨q,v⟩,r,w⟩ := f.ok
  obtain ⟨i,h,d⟩ := pin p q r coverL f.outsideL f.diff
  have one := f.forward i h
  have diff : ¬ (s.1.2=s.2.1.2 ∧ s.2.1.2=s.2.2.2) := by
    rintro ⟨x,y⟩
    unfold b total at one
    rw [x,y] at one
    have z := uniform (s.2.2.2.testBit (R i))
    unfold Uniform at z
    omega
  obtain ⟨j,g,m⟩ := pin u v w coverR f.outsideR diff
  obtain ⟨l₁,l₂,l₃⟩ := d j (f.backward j g)
  obtain ⟨r₁,r₂,r₃⟩ := m i one
  exact ⟨i,j,h,g,⟨l₁,r₁⟩,⟨l₂,r₂⟩,l₃,r₃⟩

/-- Intersect permissions with the requirements of any uncovered scenario.
For a covered table this restriction makes no change. -/
def guarded (P : Rule) : Rule := fun e i j k v =>
  P e i j k v ∧ ∀ s : Triple, Scenario s → ¬ HasEdge P s → Basic s i j →
    (e = s.1 ∨ e = s.2.1 ∨ e = s.2.2) → Stable s i j k v

theorem safeRule (P : Rule) : Covered (guarded P) := by
  intro s f
  by_cases h : HasEdge P s
  · obtain ⟨i,j,c,h₁,h₂,h₃⟩ := h
    exact ⟨i,j,c,fun k u a => h₁ k u a.1,fun k u a => h₂ k u a.1,fun k u a => h₃ k u a.1⟩
  obtain ⟨i,j,e⟩ := basicExists f
  exact ⟨i,j,e,fun _ _ t => t.2 s f h e (.inl rfl),fun _ _ t => t.2 s f h e (.inr (.inl rfl)),
    fun _ _ t => t.2 s f h e (.inr (.inr rfl))⟩

theorem exactRule {P : Rule} (h : Covered P) : guarded P = P := by
  funext e i j k v
  exact propext ⟨And.left,fun a => ⟨a,fun s f g => False.elim (g (h s f))⟩⟩

end JointPaths
end

-- Conflict
section
open Growth Growth.Binary PairJoin Census
namespace JointPaths
abbrev Profile := Pin → Key
def small (w : ℕ) (v : Profile) (i : Pin) := (v i).clean = true ∧ (v i).k ≤ w
def large (w : ℕ) (v : Profile) (j : Pin) := 2*w < (v j).k
def gap (w : ℕ) (v : Profile) (i j : Pin) :=
  (v i).clean = true ∧ (v i).k + w < (v j).k
def Permit (P : Rule) (w : ℕ) (e : Rows) (v : Profile) : Prop :=
  ∀ i j, keep e.1 e.2 i j → gap w v i j →
    ¬ (small w v i ∧ large w v j) ∧
    ∃ k t, P e i j k t ∧ if t then large w v k else small w v k

lemma protectedPair {P w e v} (h : Permit P w e v) (i j : Pin) (q : keep e.1 e.2 i j)
    (a : small w v i) (b : large w v j) : False := by
  have m := a.2
  unfold large at b
  exact (h i j q ⟨a.1,by omega⟩).1 ⟨a,b⟩

structure Scores (w : ℕ) (s : Triple) (x y z : Profile) : Prop where
  lo : ∀ i, a s i = 2 → (x i).clean = true ∧ (y i).clean = true ∧ (z i).clean = true ∧
    (x i).k + (y i).k + (z i).k = 3*w + 1
  hi : ∀ j, b s j = 2 → (x j).k + (y j).k + (z j).k = 2*(3*w+1)
  same : ∀ k, a s k ≠ 1 → b s k ≠ 1 → x k = y k ∧ y k = z k

theorem conflict {P w s x y z}
    (cover : Covered P) (row : Scenario s)
    (t : Scores w s x y z) (p : Permit P w s.1 x) (q : Permit P w s.2.1 y)
    (r : Permit P w s.2.2 z) : False := by
  obtain ⟨i,j,⟨u,v,k₁,k₂,k₃⟩,d₁,d₂,d₃⟩ := cover s row
  obtain ⟨c₁,c₂,c₃,lo⟩ := t.lo i u
  have hi := t.hi j v
  have noHigh (k : Pin) (h : Stable s i j k true) : ¬large w x k ∧ ¬large w y k ∧ ¬large w z k := by
    obtain ⟨l,m,h⟩ := h
    have f : Common s i k := h
    obtain ⟨ex,ey⟩ := t.same k l m
    have px := protectedPair p i k f.1
    have py := protectedPair q i k f.2.1
    have pz := protectedPair r i k f.2.2
    have one : small w x i ∨ small w y i ∨ small w z i := by
      simp only [small,c₁,c₂,c₃,true_and]
      omega
    have ne : ¬ large w x k := by
      intro H
      rcases one with ax|ay|az
      · exact px ax H
      · exact py ay (by unfold large at H ⊢; rwa [← ex])
      · exact pz az (by unfold large at H ⊢; rwa [← ey,← ex])
    simp only [large,← ey,← ex] at ne ⊢
    exact ⟨ne,ne,ne⟩
  have noLow (k : Pin) (h : Stable s i j k false) : ¬small w x k ∧ ¬small w y k ∧ ¬small w z k := by
    obtain ⟨l,m,h⟩ := h
    have f : Common s k j := h
    obtain ⟨ex,ey⟩ := t.same k l m
    have one : large w x j ∨ large w y j ∨ large w z j := by unfold large; omega
    have ne : ¬ small w x k := by
      intro H
      rcases one with ax|ay|az
      · exact protectedPair p _ _ f.1 H ax
      · exact protectedPair q _ _ f.2.1 (by unfold small at H ⊢; rwa [← ex]) ay
      · exact protectedPair r _ _ f.2.2 (by unfold small at H ⊢; rwa [← ey,← ex]) az
    simp only [small,← ey,← ex] at ne ⊢
    exact ⟨ne,ne,ne⟩
  have one : gap w x i j ∨ gap w y i j ∨ gap w z i j := by
    simp only [gap,c₁,c₂,c₃,true_and]
    omega
  rcases one with g|g|g
  · obtain ⟨k,t,f,l⟩ := (p i j k₁ g).2
    cases t
    · exact (noLow k (d₁ k false f)).1 l
    · exact (noHigh k (d₁ k true f)).1 l
  · obtain ⟨k,t,f,l⟩ := (q i j k₂ g).2
    cases t
    · exact (noLow k (d₂ k false f)).2.1 l
    · exact (noHigh k (d₂ k true f)).2.1 l
  obtain ⟨k,t,f,l⟩ := (r i j k₃ g).2
  cases t
  · exact (noLow k (d₃ k false f)).2.2 l
  · exact (noHigh k (d₃ k true f)).2.2 l

end JointPaths
end

-- Mechanism
section
open Growth Growth.Binary PairJoin Census
namespace JointPaths
set_option maxHeartbeats 1500000
/-- Counted extra profiles have only one excess gap, including on omitted edges. -/
def Bonus (P : Rule) (w : ℕ) (e : Rows) (v : Profile) (i j : Pin) :=
  i ≠ j ∧ keep e.1 e.2 i j ∧ gap w v i j ∧
  (v j).k ≤ (v i).k + 2*w ∧
  ((v i).k > w ∨ (v j).k ≤ 2*w) ∧
  (∀ k, k ≠ i → k ≠ j →
    (v k).k ≤ (v i).k + w ∧ ((v k).clean = true → (v j).k ≤ (v k).k + w)) ∧
  (∃ k t, k ≠ i ∧ k ≠ j ∧ P e i j k t ∧ if t then large w v k else small w v k)
def Admits (P : Rule) (w : ℕ) (e : Rows) (v : Profile) :=
  admitted (3*w) e.1 e.2 v ∨ (ports e.1 e.2 v ∧ ∃ i j, Bonus P w e v i j)

theorem unique {P w e v i j} (h : Bonus P w e v i j) {s t} (g : gap w v s t) :
    s = i ∧ t = j := by
  obtain ⟨_,_,⟨_,hi⟩,_,_,rest,_⟩ := h
  obtain ⟨c,f⟩ := g
  have top : (v t).k ≤ (v j).k ∧ (t ≠ j → (v t).k ≤ (v i).k+w) := by
    by_cases a : t = i
    · subst t; omega
    by_cases b : t = j
    · subst t; exact ⟨le_rfl,fun h => False.elim (h rfl)⟩
    have u := (rest _ a b).1
    omega
  have bot : s = i := by
    by_contra a
    by_cases b : s = j
    · subst s; omega
    have u := (rest _ a b).2 c
    omega
  subst s
  exact ⟨rfl,by by_contra q; have := top.2 q; omega⟩

theorem disjoint {P w e v i j} (h : Bonus P w e v i j) :
    ¬ admitted (3*w) e.1 e.2 v := by
  rintro ⟨_,f⟩
  have y := f i j h.2.2.1.1 h.2.1
  have z := h.2.2.1.2
  omega

theorem sound {P w e v} (h : Admits P w e v) : ports e.1 e.2 v ∧ Permit P w e v := by
  rcases h with ⟨q,f⟩ | ⟨q,i,j,p⟩
  · refine ⟨q,?_⟩
    rintro i j r ⟨c,l⟩
    have z := f i j c r
    omega
  refine ⟨q,?_⟩
  intro s t _ g
  obtain ⟨rfl,rfl⟩ := unique p g
  obtain ⟨_,_,_,_,side,_,k,l,_,_,a,b⟩ := p
  refine ⟨?_,k,l,a,b⟩
  rintro ⟨⟨_,c⟩,d⟩
  unfold large at d
  omega

end JointPaths
end

-- Rectangle
section
open Growth Growth.Binary PairJoin Census Finset
namespace JointPaths

abbrev Shape := Finset Pin × Finset Pin
/-- Every excess, including any on a dropped comparison, belongs to this rectangle. -/
structure Block (P : Rule) (w : ℕ) (e : Rows) (v : Profile) (d : Shape) : Prop where
  edge : ∃ i ∈ d.1, ∃ j ∈ d.2, keep e.1 e.2 i j
  exactGaps : ∀ i j, gap w v i j ↔ i ∈ d.1 ∧ j ∈ d.2
  width : ∀ i ∈ d.1, ∀ j ∈ d.2, (v j).k ≤ (v i).k + 2*w
  safe : ∀ i ∈ d.1, ∀ j ∈ d.2, (v i).k > w ∨ (v j).k ≤ 2*w
  witness : ∃ k t, k ∉ d.1 ∧ k ∉ d.2 ∧
    (if t then large w v k else small w v k) ∧
    ∀ i ∈ d.1, ∀ j ∈ d.2, keep e.1 e.2 i j → P e i j k t

def Accept (P : Rule) (w : ℕ) (e : Rows) (v : Profile) :=
  admitted (3*w) e.1 e.2 v ∨ (ports e.1 e.2 v ∧ ∃ d, Block P w e v d)

variable {P : Rule} {w : ℕ} {e : Rows} {v : Profile} {d z : Shape}
theorem exclusive (h : Block P w e v d) : ¬admitted (3*w) e.1 e.2 v := by
  rintro ⟨_,k⟩
  obtain ⟨i,u,j,g,m⟩ := h.edge
  obtain ⟨c,b⟩ := (h.exactGaps i j).2 ⟨u,g⟩
  have := k i j c m
  omega

theorem uniqueShape (h : Block P w e v d) (g : Block P w e v z) : d = z := by
  obtain ⟨i,u,j,r,_⟩ := h.edge
  have f (s t) := (h.exactGaps s t).symm.trans (g.exactGaps s t)
  obtain ⟨a,b⟩ := (f i j).mp ⟨u,r⟩
  refine Prod.ext (Finset.ext fun s => ?_) (Finset.ext fun t => ?_)
  · exact ⟨fun x => ((f s j).mp ⟨x,r⟩).1,fun x => ((f s j).mpr ⟨x,b⟩).1⟩
  · exact ⟨fun x => ((f i t).mp ⟨u,x⟩).2,fun x => ((f i t).mpr ⟨a,x⟩).2⟩

theorem embeds (h : Admits P w e v) : Accept P w e v := by
  rcases h with a|⟨p,i,j,t⟩
  · exact .inl a
  have ne {s m : Pin} (g : gap w v s m) : s = i ∧ m = j := unique t g
  obtain ⟨_,c,g,b,l,_,k,r,u,q,y,h⟩ := t
  refine .inr ⟨p,({i},{j}),⟨i,mem_singleton_self _,j,mem_singleton_self _,c⟩,?_,?_,?_,?_⟩
  · intro s m
    simp only [mem_singleton]
    exact ⟨ne,by rintro ⟨rfl,rfl⟩; exact g⟩
  · simpa only [mem_singleton, forall_eq] using b
  · simpa only [mem_singleton, forall_eq] using l
  · refine ⟨k,r,by simpa only [mem_singleton] using u,by simpa only [mem_singleton] using q,h,?_⟩
    simpa only [mem_singleton, forall_eq] using (fun _ : keep e.1 e.2 i j => y)

theorem valid (h : Accept P w e v) : ports e.1 e.2 v ∧ Permit P w e v := by
  rcases h with t | ⟨q,d,r⟩
  · exact sound (.inl t)
  refine ⟨q,?_⟩
  intro i j u m
  obtain ⟨a,b⟩ := (r.exactGaps i j).1 m
  obtain ⟨k,z,_,_,h,g⟩ := r.witness
  refine ⟨?_,k,z,g _ a _ b u,h⟩
  have := r.safe _ a _ b
  rintro ⟨⟨_,l⟩,v⟩
  unfold large at v
  omega

/-- The interior of the five, four, three or two remaining paths is independent
once the extremal source and target scores have been fixed. -/
theorem windows (h : Block P w e v d) {i j k : Pin}
    (a : i ∈ d.1) (b : j ∈ d.2) (u : k ∉ d.1) (r : k ∉ d.2) :
    (v k).k ≤ (v i).k+w ∧ ((v k).clean = true → (v j).k ≤ (v k).k+w) := by
  have c := ((h.exactGaps i j).2 ⟨a,b⟩).1
  exact ⟨le_of_not_gt fun t => r (((h.exactGaps i k).1 ⟨c,t⟩).2),
    fun f => le_of_not_gt fun t => u (((h.exactGaps k j).1 ⟨f,t⟩).1)⟩

end JointPaths
end

-- RecoveryLaw
section
open Growth Growth.Binary PairJoin Census
namespace JointPaths
variable {s : Triple} {w : ℕ} {x y z : Profile}
structure Flow (w : ℕ) (s : Triple) (x y z : Profile) : Prop where
  lo : ∀ i, a s i = 2 → b s i = 1 ∧
    (x i).clean = true ∧ (y i).clean = true ∧ (z i).clean = true ∧
    (x i).k + (y i).k + (z i).k = 3*w+1
  hi : ∀ j, b s j = 2 → a s j = 1 ∧ (x j).k + (y j).k + (z j).k = 2*(3*w+1)
  same : ∀ k, a s k ≠ 1 → b s k ≠ 1 → x k = y k ∧ y k = z k

theorem rowAgreement {P} (h : Covered P) (f : Flow w s x y z)
    (a₁ : Accept P w s.1 x) (a₂ : Accept P w s.2.1 y) (a₃ : Accept P w s.2.2 z)
    (ok : Each s (fun e => e.1 ∈ usual ∧ e.2 ∈ usual))
    (hl : total s.1.1 s.2.1.1 s.2.2.1 1 ≠ 2)
    (hr : total s.1.2 s.2.1.2 s.2.2.2 7 ≠ 2) : s.1 = s.2.1 ∧ s.2.1 = s.2.2 := by
  have l : s.1.1 = s.2.1.1 ∧ s.2.1.1 = s.2.2.1 := by
    by_contra d
    have row : Scenario s := ⟨ok,hl,hr,d,fun i u => (f.lo _ u).1,fun j v => (f.hi _ v).1⟩
    exact conflict h row ⟨fun i u => (f.lo _ u).2,fun j v => (f.hi _ v).2,f.same⟩
      (valid a₁).2 (valid a₂).2 (valid a₃).2
  have r : s.1.2 = s.2.1.2 ∧ s.2.1.2 = s.2.2.2 := by
    by_contra d
    obtain ⟨j,p,_⟩ := pin ok.1.2 ok.2.1.2 ok.2.2.2 coverR hr d
    have m := (f.hi j p).1
    unfold a total at m
    rw [l.1,l.2] at m
    have u := uniform (s.2.2.1.testBit (L j))
    unfold Uniform at u
    omega
  exact ⟨Prod.ext l.1 r.1,Prod.ext l.2 r.2⟩

abbrev Words := Pin → Entry
end JointPaths
end

-- Bands always use the ordinary admissibility clause.
namespace JointPaths
def policy : Rule := fun _ _ _ _ _ => False
end JointPaths
namespace RowCover
open JointPaths
theorem covered : Covered policy := by
  intro s f
  obtain ⟨i,j,e⟩ := basicExists f
  exact ⟨i,j,e,fun _ _ t => False.elim t,fun _ _ t => False.elim t,fun _ _ t => False.elim t⟩
end RowCover
