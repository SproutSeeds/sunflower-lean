module

public import Relations

@[expose] public section

/- Complementary adjacent ports. The interior bits and a single terminal
   bit suffice when the initial input is fixed. -/
open Finset
namespace Growth
namespace Walk

def enter (d h : ℕ) := h.testBit (d+1)
def out (h : ℕ) := h.testBit 0
def nextBit (h : ℕ) := !out h
def inside (d : ℕ) (h : ℕ) (j : Fin d) := h.testBit (j.val+1)

def front {k : ℕ} (x : ℕ) (u : Fin k → ℕ) : Fin (k+1) → ℕ := Fin.cons x u

@[simp] lemma front_zero {k x} {u : Fin k → ℕ} : front x u 0 = x := rfl
@[simp] lemma front_succ {k x} {u : Fin k → ℕ} (i : Fin k) : front x u i.succ = u i := by
  simp [front]

def paths (L : List ℕ) (d : ℕ) : (k : ℕ) → Bool → Finset (Fin k → ℕ)
  | 0, _ => {fun _ => 0}
  | k+1, a => (L.toFinset.filter (fun h => enter d h = a)).biUnion fun h =>
      (paths L d k (nextBit h)).image (front h)

def terminal : (k : ℕ) → Bool → (Fin k → ℕ) → Bool
  | 0, a, _ => !a
  | k+1, _, u => terminal k (nextBit (u 0)) (fun i => u i.succ)

variable {d k : ℕ} {L : List ℕ} {a b c : Bool}

@[simp] lemma terminal_front {h} {u : Fin k → ℕ} :
    terminal (k+1) a (front h u) = terminal k (nextBit h) u := by simp [terminal]

lemma step {x : Fin (k+1) → ℕ} (hx : x ∈ paths L d (k+1) a) :
    ∃ h ∈ L, enter d h = a ∧ ∃ u ∈ paths L d k (nextBit h), front h u = x := by
  simpa only [paths, mem_biUnion, mem_filter, List.mem_toFinset,mem_image, and_assoc] using hx

lemma letters {x : Fin k → ℕ} (hx : x ∈ paths L d k a) (i : Fin k) : x i ∈ L := by
  induction k generalizing a with
  | zero => exact Fin.elim0 i
  | succ k ih =>
    obtain ⟨t,ht,_,u,hu,rfl⟩ := step hx
    refine Fin.cases ?_ (fun j => ?_) i
    · exact ht
    · simpa using ih hu j

lemma complete {x y z : ℕ} (hx : x < 2^(d+2)) (hy : y < 2^(d+2)) (hz : z < 2^(d+2))
    (hi : hit (enter d x) (enter d y) (enter d z))
    (hm : ∀ j, hit (inside d x j) (inside d y j) (inside d z j))
    (ho : hit (out x) (out y) (out z)) : sf x y z := by
  refine to_sf hx hy hz fun ⟨i,h⟩ => ?_
  change hit (x.testBit i) (y.testBit i) (z.testBit i)
  rcases i with _|i
  · exact ho
  by_cases h' : i < d
  · exact hm ⟨i,h'⟩
  rw [show i = d by omega]
  exact hi

/-- Forward propagation allows a bad output with exactly two ones, since
    the next inputs are then admissible. The final bit forces equality
    backwards. The extra hypotheses may come from auxiliary letters. -/
theorem flow {x y z : Fin k → ℕ} (hx : x ∈ paths L d k a)
    (hy : y ∈ paths L d k b) (hz : z ∈ paths L d k c)
    (hi : hit a b c) (ht : hit (terminal k a x) (terminal k b y) (terminal k c z))
    (f : Fin k → Prop)
    (hs : ∀ i, hit (enter d (x i)) (enter d (y i)) (enter d (z i)) →
      hit (out (x i)) (out (y i)) (out (z i)) →
      enter d (x i) = enter d (y i) ∧ enter d (y i) = enter d (z i) ∧
      out (x i) = out (y i) ∧ out (y i) = out (z i) ∧ f i) :
    a = b ∧ b = c ∧ ∀ i, f i := by
  induction k generalizing a b c with
  | zero =>
    have hbase : ∀ a b c : Bool, hit a b c → hit (!a) (!b) (!c) → a = b ∧ b = c := by decide
    exact ⟨(hbase a b c hi ht).1,(hbase a b c hi ht).2,fun i => Fin.elim0 i⟩
  | succ k ih =>
    obtain ⟨r,hr,rfl,u,hu,rfl⟩ := step hx
    obtain ⟨s,hs',rfl,v,hv,rfl⟩ := step hy
    obtain ⟨t,ht',rfl,w,hw,rfl⟩ := step hz
    have local_eq : hit (out r) (out s) (out t) →
        enter d r = enter d s ∧ enter d s = enter d t ∧
        out r = out s ∧ out s = out t ∧ f 0 := hs 0 hi
    have hn : hit (nextBit r) (nextBit s) (nextBit t) := by
      by_cases h : hit (out r) (out s) (out t)
      · obtain ⟨_,_,h₁,h₂,_⟩ := local_eq h
        rw [nextBit,nextBit,nextBit,h₁,h₂]
        exact hit_diag _
      · exact hit_iff _ _ _ h
    simp only [terminal_front] at ht
    obtain ⟨h1,h2,htail⟩ := ih hu hv hw hn ht (fun i => f i.succ)
      (fun i => by simpa using hs i.succ)
    have ho : hit (out r) (out s) (out t) := by
      rw [Bool.not_inj h1,Bool.not_inj h2]
      exact hit_diag _
    obtain ⟨ha,hb,_,_,hf⟩ := local_eq ho
    exact ⟨ha,hb,Fin.cases hf htail⟩

theorem sync (hl : ∀ x ∈ L, x < 2^(d+2))
    {x y z : Fin k → ℕ} (hx : x ∈ paths L d k a)
    (hy : y ∈ paths L d k b) (hz : z ∈ paths L d k c)
    (hi : hit a b c)
    (hm : ∀ i j, hit (inside d (x i) j) (inside d (y i) j) (inside d (z i) j))
    (ht : hit (terminal k a x) (terminal k b y) (terminal k c z))
    (hs : ∀ i, sf (x i) (y i) (z i) → x i = y i ∧ y i = z i) :
    a = b ∧ b = c ∧ x = y ∧ y = z := by
  have hg := flow hx hy hz hi ht (fun i => x i = y i ∧ y i = z i) (by
    intro i he ho
    obtain ⟨h₁,h₂⟩ := hs i (complete (hl _ (letters hx i)) (hl _ (letters hy i))
      (hl _ (letters hz i)) he (hm i) ho)
    simp only [h₁,h₂,and_self])
  exact ⟨hg.1,hg.2.1,funext fun i => (hg.2.2 i).1, funext fun i => (hg.2.2 i).2⟩

end Walk
end Growth
#print axioms Growth.Walk.flow
#print axioms Growth.Walk.sync
