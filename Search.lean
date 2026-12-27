module

public import Relations

@[expose] public section

/- An exact bit-parallel test for the finite alphabets. Each bit of an integer
   indexes one candidate third letter. Intersect the allowed columns one at
   a time. A zero result rules out every candidate at once. -/
namespace Growth

def column (P : ℕ → Bool) : List ℕ → ℕ
  | [] => 0
  | a :: l => Nat.bit (P a) (column P l)

lemma bit_column (P : ℕ → Bool) {l : List ℕ} {i : ℕ} (h : i < l.length) :
    (column P l).testBit i = P l[i] := by
  induction l generalizing i with
  | nil => simp at h
  | cons a l ih =>
    cases i with
    | zero => simp [column]
    | succ i => rw [column, Nat.testBit_bit_succ, ih (by simpa using h), List.getElem_cons_succ]

def permit (l : List ℕ) (s : ℕ) (a b : Bool) : ℕ :=
  if a && b then column (fun z => z.testBit s) l
  else if a || b then column (fun z => !z.testBit s) l
  else column (fun _ => true) l

lemma bit_permit {l : List ℕ} {i : ℕ} (h : i < l.length) (s : ℕ) {a b : Bool}
    (hh : hit a b (l[i].testBit s)) : (permit l s a b).testBit i = true := by
  cases a <;> cases b <;> simp [permit,bit_column _ h,hit] at hh ⊢ <;> simp_all

def candidates (l : List ℕ) (x y : ℕ) : ℕ → ℕ
  | 0 => column (fun _ => true) l
  | d+1 => candidates l x y d &&& permit l d (x.testBit d) (y.testBit d)

theorem survives {l : List ℕ} {x y z : ℕ} (hz : z ∈ l) (hf : sf x y z) (d : ℕ) :
    candidates l x y d ≠ 0 := by
  obtain ⟨i,h,rfl⟩ := List.mem_iff_getElem.mp hz
  suffices (candidates l x y d).testBit i = true by
    intro he
    simp [he] at this
  induction d with
  | zero => rw [candidates,bit_column _ h]
  | succ d ih =>
    rw [candidates,Nat.testBit_and,ih,Bool.true_and]
    apply bit_permit h d
    have h₁ := congrArg (fun k : ℕ => k.testBit d) hf.1
    have h₂ := congrArg (fun k : ℕ => k.testBit d) hf.2
    simp only [Nat.testBit_and] at h₁ h₂
    exact ⟨h₁,h₂⟩

def screen (d : ℕ) (X Y Z : List ℕ) (diag : Bool) : Bool :=
  X.all fun x => Y.all fun y =>
    (diag && x == y) || (candidates Z x y d == 0)

lemma separate {X Y Z : List ℕ} {d : ℕ} (h : screen d X Y Z false = true) : apart X Y Z := by
  simp only [screen,List.all_eq_true,Bool.false_and,Bool.false_or,beq_iff_eq] at h
  exact fun a ha b hb _ hc hs => survives hc hs d (h a ha b hb)

lemma diagonal {X : List ℕ} {d : ℕ} (h : screen d X X X true = true) : Alone X := by
  simp only [screen,List.all_eq_true,Bool.true_and,Bool.or_eq_true,beq_iff_eq] at h
  exact fun a ha b hb c hc hs => ⟨(h a ha b hb).resolve_right (survives hc hs d),
    (h b hb c hc).resolve_right (survives ha (sf_cycle hs) d)⟩

end Growth
#print axioms Growth.survives
