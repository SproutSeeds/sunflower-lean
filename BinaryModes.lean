module

public import GroupWalk

@[expose] public section

/- Two replaceable positions, four bare bits and complementary ports.
   A literal entry in a slot has a fixed ten-bit output. -/
namespace Growth.Binary
open Four

abbrev Mode := Bool ⊕ Fin 1024

def letters : Mode → List ℕ
  | .inl false => pool
  | .inl true => Qleaf
  | .inr v => [v]

def units : Mode → ℕ
  | .inl false => 786578913489132
  | .inl true => 46 * scale
  | .inr _ => scale

noncomputable def fee (m : Mode) := (units m:ℝ)/scale

lemma fee_pos (m : Mode) : 0 < fee m := by
  rcases m with ((_|_)|v) <;> norm_num [fee,units,scale]

theorem funds : uniformCost letters fee := by
  refine bundle (fun m => (fee_pos m).le) ?_
  rintro ((_|_)|x)
  · exact ordinary
  · rw [show fee (.inl true) = 46 by norm_num [fee,units,scale]]
    have hs : Qleaf.toFinset.card = 46 := by decide +kernel
    simpa only [hs,Nat.cast_ofNat,letters] using
      Price.of_alone (diagonal (X := Qleaf) (d := 10) (by decide +kernel))
  rw [show fee (.inr x) = 1 by norm_num [fee,units,scale]]
  have h : Alone [(x:ℕ)] := by simp [Alone]
  simpa [letters] using Price.of_alone h

theorem length : ∀ m, ∀ x ∈ letters m, x < 2^10 := by
  rintro ((_|_)|v)
  · decide +kernel
  · decide +kernel
  simp [letters]

def full := pool ++ Qleaf

private lemma sub (a : Bool) : ∀ x ∈ letters (.inl a), x ∈ full := by
  cases a <;> decide +kernel

private lemma contact {a b c : Bool} {x y z : ℕ}
    (hx : x ∈ letters (.inl a)) (hy : y ∈ letters (.inl b)) (hz : z ∈ letters (.inl c))
    (h : sf x y z) : hit a b c := by
  have f := separate (X := Qleaf) (Y := Qleaf) (Z := pool) (d := 10) (by decide +kernel)
  cases a <;> cases b <;> cases c <;> try decide
  · exact (f _ hy _ hz _ hx (sf_cycle h)).elim
  · exact (f _ hz _ hx _ hy (sf_cycle (sf_cycle h))).elim
  exact (f _ hx _ hy _ hz h).elim

private lemma one {a b : Bool} {x y : ℕ}
    (hx : x ∈ letters (.inl a)) (hy : y ∈ letters (.inl b)) (h : sf 0 x y) :
    a = false ∧ b = false := by
  have f : apart [0] Qleaf full := separate (d := 10) (by decide +kernel)
  cases a
  · refine ⟨rfl,?_⟩
    cases b
    · rfl
    exact (f 0 (by simp) _ hy _ (sub false _ hx) (sf_flip (sf_cycle (sf_cycle h)))).elim
  exact (f 0 (by simp) _ hx _ (sub _ _ hy) h).elim

/-- In a mixed triple rotate until the fixed entries come first. -/
def maybe : Mode → Mode → Mode → Bool
  | .inl a, .inl b, .inl c => decide (hit a b c)
  | .inr v, .inl a, .inl b => v != 0 || (!a && !b)
  | .inr v, .inr w, .inl _ => candidates full v w 10 != 0
  | .inr v, .inr w, .inr u => decide (sf v w u)
  | _, _, _ => true

theorem sound {a b c : Mode} {x y z : ℕ} (hx : x ∈ letters a)
    (hy : y ∈ letters b) (hz : z ∈ letters c) (h : sf x y z) : maybe a b c = true := by
  rcases a with a|v <;> rcases b with b|w <;> rcases c with c|u <;> try rfl
  · exact decide_eq_true (contact hx hy hz h)
  · simp only [letters,List.mem_singleton] at hx
    subst x
    by_cases hv : v = 0
    · subst v
      obtain ⟨rfl,rfl⟩ := one hy hz h
      rfl
    simp [maybe,hv]
  · simp only [letters,List.mem_singleton] at hx hy
    subst x y
    exact bne_iff_ne.mpr (survives (sub c _ hz) h 10)
  simp only [letters,List.mem_singleton] at hx hy hz
  subst x y z
  exact decide_eq_true h

end Growth.Binary
#print axioms Growth.Binary.funds
#print axioms Growth.Binary.sound
