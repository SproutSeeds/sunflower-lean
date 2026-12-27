module

public import MatrixScreen

@[expose] public section

/- Base-three points. For fixed first point x, a packed grid tests every
   ordered pair (y,z) at once, including repeated points. -/
namespace Growth.Cap
open Grid

def digit (x s : ℕ) : ZMod 3 := Fin.ofNat 3 (x / 3^s)

def line (d x y z : ℕ) := ∀ i : Fin d, digit x i + digit y i + digit z i = 0

theorem rotate {d x y z} (h : line d x y z) : line d y z x := by
  intro i
  rw [add_comm _ (digit x i),←add_assoc,h i]

def pick (a : ZMod 3) (f : ZMod 3 → ℕ) :=
  if a = 0 then f 0 else if a = 1 then f 1 else f 2

private lemma picked (a : ZMod 3) (f : ZMod 3 → ℕ) : pick a f = f a := by
  have h : ∀ x : ZMod 3, x = 0 ∨ x = 1 ∨ x = 2 := by decide
  rcases h a with rfl|rfl|rfl <;> rfl

def cell (l : List ℕ) (s : ℕ) (a b : ZMod 3) :=
  column (fun z => decide (a + b + digit z s = 0)) l

def matrix (l : List ℕ) (s : ℕ) (a : ZMod 3) : ℕ :=
  rows l.length (fun y => pick (digit y s) (cell l s a)) l

def sweep (l : List ℕ) (diag : Bool) (x : ℕ) : ℕ → ℕ
  | 0 => if diag then off l else rows l.length (fun _ => column (fun _ => true) l) l
  | d+1 => sweep l diag x d &&& pick (digit x d) (matrix l d)

private lemma keeps_line {l : List ℕ} {x d : ℕ} {i j : ℕ} (hi : i < l.length)
    (hj : j < l.length) {diag : Bool} (hn : ¬(diag = true ∧ l[i] = l[j]))
    (h : line d x l[i] l[j]) : (sweep l diag x d).testBit (i*l.length+j) = true := by
  induction d with
  | zero =>
    cases diag with
    | false =>
      apply keeps _ _ hi
      rw [bit_column _ hj]
    | true =>
      apply keeps _ _ hi
      rw [bit_column _ hj]
      exact bne_iff_ne.mpr fun he => hn ⟨rfl,he⟩
  | succ d ih =>
    rw [sweep,Nat.testBit_and,ih (fun a => h a.castSucc),Bool.true_and,picked]
    apply keeps _ _ hi
    rw [picked,cell,bit_column _ hj]
    exact decide_eq_true (h (Fin.last d))

def screen (d : ℕ) (X Y : List ℕ) (diag : Bool) : Bool :=
  X.all fun x => sweep Y diag x d == 0

theorem checked {d : ℕ} {X Y : List ℕ} {diag : Bool} (h : screen d X Y diag = true)
    {x y z : ℕ} (hx : x ∈ X) (hy : y ∈ Y) (hz : z ∈ Y) (hs : line d x y z) :
    diag = true ∧ y = z := by
  simp only [screen,List.all_eq_true,beq_iff_eq] at h
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hy
  obtain ⟨j,hj,rfl⟩ := List.mem_iff_getElem.mp hz
  by_contra hn
  have hb := keeps_line hi hj hn hs
  rw [h x hx] at hb
  simp at hb

/-- No two marked and one ordinary point can sum to zero. Each class is a cap. -/
structure Pair where
  dim : ℕ
  labels : Bool → List ℕ
  side : ∀ b, screen dim (labels b) (labels b) true = true
  cross : screen dim (labels false) (labels true) false = true

theorem Pair.hit_of (p : Pair) {a b c : Bool} {x y z : ℕ} (hx : x ∈ p.labels a)
    (hy : y ∈ p.labels b) (hz : z ∈ p.labels c) (h : line p.dim x y z) : hit a b c := by
  cases a <;> cases b <;> cases c <;> try decide
  · exact False.elim (Bool.false_ne_true (checked p.cross hx hy hz h).1)
  · exact False.elim (Bool.false_ne_true (checked p.cross hy hz hx (rotate h)).1)
  · exact False.elim (Bool.false_ne_true (checked p.cross hz hx hy (rotate (rotate h))).1)

theorem Pair.unique (p : Pair) {a : Bool} {x y z : ℕ} (hx : x ∈ p.labels a)
    (hy : y ∈ p.labels a) (hz : z ∈ p.labels a) (h : line p.dim x y z) : x = y ∧ y = z :=
  ⟨(checked (p.side a) hz hx hy (rotate (rotate h))).2,(checked (p.side a) hx hy hz h).2⟩

end Growth.Cap
#print axioms Growth.Cap.checked
