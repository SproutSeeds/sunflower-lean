module

public import Search

@[expose] public section

/- Test all ordered pairs of possible second and third words at once.
   Each row occupies one string of bits, with low bits first. Only the
   implication from a real collision to a surviving bit is needed. -/
namespace Growth.Grid

def rows (n : ℕ) (f : ℕ → ℕ) : List ℕ → ℕ
  | [] => 0
  | a :: l => f a ||| (rows n f l <<< n)

lemma keeps (n : ℕ) (f : ℕ → ℕ) {l : List ℕ} {i j : ℕ} (hi : i < l.length)
    (h : (f l[i]).testBit j = true) :
    (rows n f l).testBit (i*n+j) = true := by
  induction l generalizing i with
  | nil => simp at hi
  | cons a l ih =>
    cases i with
    | zero =>
      simp only [List.getElem_cons_zero] at h
      simp only [rows,Nat.zero_mul,Nat.zero_add,Nat.testBit_or,h,Bool.true_or]
    | succ i =>
      have h' := ih (i := i) (by simpa using hi) h
      rw [rows,Nat.testBit_or,Nat.testBit_shiftLeft,Nat.succ_mul]
      rw [decide_eq_true (show i*n+n+j ≥ n by omega),show i*n+n+j-n=i*n+j by omega,h']
      simp

def off (l : List ℕ) := rows l.length (fun y => column (fun z => y != z) l) l

def grid (l : List ℕ) (s : ℕ) (a : Bool) : ℕ :=
  rows l.length (fun y =>
    if y.testBit s then permit l s a true else permit l s a false) l

def sieve (l : List ℕ) (x : ℕ) : ℕ → ℕ
  | 0 => off l
  | d+1 => sieve l x d &&& (if x.testBit d then grid l d true else grid l d false)

lemma retains {l : List ℕ} {x : ℕ} {i j : ℕ} (hi : i < l.length) (hj : j < l.length)
    (hn : l[i] ≠ l[j]) (h : sf x l[i] l[j]) (d : ℕ) :
    (sieve l x d).testBit (i*l.length+j) = true := by
  induction d with
  | zero =>
    apply keeps _ _ hi
    rw [bit_column _ hj]
    exact bne_iff_ne.mpr hn
  | succ d ih =>
    rw [sieve,Nat.testBit_and,ih,Bool.true_and]
    rw [show (if x.testBit d then grid l d true else grid l d false) =
      grid l d (x.testBit d) by cases x.testBit d <;> rfl]
    apply keeps _ _ hi
    rw [show (if l[i].testBit d then permit l d (x.testBit d) true
      else permit l d (x.testBit d) false) = permit l d (x.testBit d) (l[i].testBit d)
      by cases l[i].testBit d <;> rfl]
    apply bit_permit hj
    have h₁ := congrArg (fun k : ℕ => k.testBit d) h.1
    have h₂ := congrArg (fun k : ℕ => k.testBit d) h.2
    simp only [Nat.testBit_and] at h₁ h₂
    exact ⟨h₁,h₂⟩

def passes (l : List ℕ) (d : ℕ) : Bool := l.all (fun x => sieve l x d == 0)

theorem strong {l : List ℕ} {d : ℕ} (hc : passes l d = true) : Alone l := by
  simp only [passes,List.all_eq_true,beq_iff_eq] at hc
  have hs : ∀ x ∈ l, ∀ y ∈ l, ∀ z ∈ l, sf x y z → y = z := by
    intro x hx y hy z hz hf
    obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hy
    obtain ⟨j,hj,rfl⟩ := List.mem_iff_getElem.mp hz
    by_contra hn
    have h := retains hi hj hn hf d
    rw [hc x hx] at h
    simp at h
  exact fun x hx y hy z hz h =>
    ⟨hs z hz x hx y hy (sf_cycle (sf_cycle h)),hs x hx y hy z hz h⟩

end Growth.Grid
#print axioms Growth.Grid.strong
