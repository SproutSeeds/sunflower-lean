module

public import Sunflower

@[expose] public section

/- Bit masks represent subsets. Throughout this construction we allow repetitions
   in an equal-intersection triple and require every such triple to be constant. -/
open Finset Sunflower
namespace Growth

def sf (x y z : ℕ) : Prop := x &&& y = x &&& z ∧ x &&& y = y &&& z

instance (x y z : ℕ) : Decidable (sf x y z) := by unfold sf; infer_instance

def hit (x y z : Bool) : Prop := (x && y) = (x && z) ∧ (x && y) = (y && z)

instance (x y z : Bool) : Decidable (hit x y z) := by unfold hit; infer_instance

lemma hit_iff (x y z : Bool) : ¬hit x y z → hit (!x) (!y) (!z) := by
  cases x <;> cases y <;> cases z <;> decide

lemma hit_diag (x : Bool) : hit x x x := ⟨rfl,rfl⟩
lemma sf_diag (x : ℕ) : sf x x x := ⟨rfl,rfl⟩
lemma sf_cycle {x y z : ℕ} (h : sf x y z) : sf y z x := by
  unfold sf at *
  rw [Nat.and_comm y x,Nat.and_comm z x]
  exact ⟨h.2.symm,h.2.symm.trans h.1⟩

lemma sf_flip {x y z : ℕ} (h : sf x y z) : sf y x z := by
  unfold sf at *
  rw [Nat.and_comm y x]
  exact ⟨h.2,h.1⟩

private lemma hit_eq (a b c : Bool) : hit a b c ↔ ((a || b) && c) = (a && b) := by
  cases a <;> cases b <;> cases c <;> decide

lemma sf_iff {x y z : ℕ} : sf x y z ↔ (x ||| y) &&& z = x &&& y := by
  constructor
  · rintro ⟨h,g⟩
    apply Nat.eq_of_testBit_eq
    intro i
    have h₁ := congrArg (fun k : ℕ => k.testBit i) h
    have h₂ := congrArg (fun k : ℕ => k.testBit i) g
    simp only [Nat.testBit_and,Nat.testBit_or] at *
    exact (hit_eq _ _ _).mp ⟨h₁,h₂⟩
  · intro h
    have hh : ∀ i, hit (x.testBit i) (y.testBit i) (z.testBit i) := by
      intro i
      have h₁ := congrArg (fun k : ℕ => k.testBit i) h
      simp only [Nat.testBit_and,Nat.testBit_or] at h₁
      exact (hit_eq _ _ _).mpr h₁
    constructor <;> apply Nat.eq_of_testBit_eq <;> intro i <;> simp only [Nat.testBit_and]
    · exact (hh i).1
    · exact (hh i).2

lemma to_sf {x y z b : ℕ} (hx : x < 2^b) (hy : y < 2^b) (hz : z < 2^b)
    (h : ∀ i : Fin b, hit (x.testBit i) (y.testBit i) (z.testBit i)) : sf x y z := by
  have hh : ∀ i, hit (x.testBit i) (y.testBit i) (z.testBit i) := by
    intro i
    by_cases hi : i < b
    · exact h ⟨i,hi⟩
    have hb : (2:ℕ)^b ≤ 2^i := Nat.pow_le_pow_right (by decide) (by omega)
    rw [Nat.testBit_eq_false_of_lt (hx.trans_le hb), Nat.testBit_eq_false_of_lt (hy.trans_le hb),
      Nat.testBit_eq_false_of_lt (hz.trans_le hb)]
    exact hit_diag _
  constructor <;> apply Nat.eq_of_testBit_eq <;> intro i <;> simp only [Nat.testBit_and]
  · exact (hh i).1
  · exact (hh i).2

def Alone (L : List ℕ) : Prop :=
  ∀ x ∈ L, ∀ y ∈ L, ∀ z ∈ L, sf x y z → x = y ∧ y = z

def apart (X Y Z : List ℕ) : Prop :=
  ∀ x ∈ X, ∀ y ∈ Y, ∀ z ∈ Z, ¬sf x y z

lemma apart.cycle {X Y Z : List ℕ} (h : apart X Y Z) : apart Y Z X :=
  fun _ hy _ hz _ hx f => h _ hx _ hy _ hz (sf_cycle (sf_cycle f))

lemma apart.flip {X Y Z : List ℕ} (h : apart X Y Z) : apart Y X Z :=
  fun _ hy _ hx _ hz f => h _ hx _ hy _ hz (sf_flip f)

def test (X Y Z : List ℕ) (diag : Bool) : Bool :=
  X.all fun x => Y.all fun y => Z.all fun z =>
    ((x ||| y) &&& z != x &&& y) || (diag && x == y && y == z)

lemma apart_of {X Y Z : List ℕ} (h : test X Y Z false = true) : apart X Y Z := by
  simp only [test,List.all_eq_true,Bool.false_and,Bool.or_false,bne_iff_ne] at h
  exact fun a ha b hb c hc hs => h a ha b hb c hc (sf_iff.mp hs)

lemma alone_of {X : List ℕ} (h : test X X X true = true) : Alone X := by
  simp only [test,List.all_eq_true,Bool.true_and,Bool.or_eq_true,bne_iff_ne,
    Bool.and_eq_true,beq_iff_eq] at h
  exact fun a ha b hb c hc hs => (h a ha b hb c hc).resolve_left (not_not.mpr (sf_iff.mp hs))

end Growth
