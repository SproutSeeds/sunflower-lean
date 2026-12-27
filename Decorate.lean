module

public import Prices
public import Alphabet

@[expose] public section

open Finset
namespace Growth

/-- A price valid uniformly for any sequence of letters from a group of modes. -/
def cost (p : Mode → ℝ) (G : Mode → Prop) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ (I : Type) [Fintype I] (f : I → Mode), (∀ i, G (f i)) →
    Pack (fun i => letters (f i)) (c * ∏ i, p (f i))

variable {p : Mode → ℝ} {G H' : Mode → Prop}

lemma cost.single {a : Mode} (ha : Price (letters a) (p a)) :
    cost p (fun b => b = a) := by
  obtain ⟨c,hc,h⟩ := ha
  refine ⟨c,hc,fun I _ f hf => ?_⟩
  simp only [hf,prod_const,card_univ]
  exact h I

lemma cost.merge (hp : ∀ a, 0 ≤ p a) (hG : cost p G) (hH : cost p H') :
    cost p (fun b => G b ∨ H' b) := by
  classical
  obtain ⟨c,hc,h₁⟩ := hG
  obtain ⟨d,hd,h₂⟩ := hH
  refine ⟨c*d,by positivity,fun I _ f hf => ?_⟩
  let P := fun i => G (f i)
  rw [← Fintype.prod_subtype_mul_prod_subtype P,mul_mul_mul_comm]
  exact Pack.split P (h₁ {i // P i} (fun i => f i) (fun i => i.2))
    (h₂ {i // ¬P i} (fun i => f i) (fun i => (hf i).resolve_left i.2))
    (mul_nonneg hc.le (prod_nonneg fun _ _ => hp _))

def raw : Mode → ℕ
  | .p => 73099953023462
  | .q => 46000000000000
  | .r => 10391029277219
  | .s => 3000000000000
  | .both => 84382302226888

noncomputable def fee (m : Mode) : ℝ := raw m / 1000000000000

theorem weights (m : Mode) : Price (letters m) (fee m) := by
  cases m with
  | p => simpa only [fee,raw,Nat.cast_ofNat,letters] using Marker.p_number
  | both => simpa only [fee,raw,Nat.cast_ofNat,letters] using Marker.b_number
  | q =>
    have h := Price.of_alone (diagonal (X := Qleaf) (d := 10) (by decide +kernel))
    have hs : Qleaf.toFinset.card = 46 := by decide +kernel
    norm_num [fee,letters,raw,hs] at h ⊢
    exact h
  | r => simpa only [fee,raw,Nat.cast_ofNat,letters] using r_number
  | s =>
    have h := Price.of_alone (alone_of (X := Sleaf) (by decide +kernel))
    have hs : Sleaf.toFinset.card = 3 := by decide +kernel
    norm_num [fee,letters,raw,hs] at h ⊢
    exact h

theorem arbitrary {p : Mode → ℝ} (hs : ∀ m, Price (letters m) (p m)) (hp : ∀ m, 0 ≤ p m) :
    ∃ c : ℝ, 0 < c ∧ ∀ (I : Type) [Fintype I] (f : I → Mode),
      Pack (fun i => letters (f i)) (c * ∏ i, p (f i)) := by
  have h := cost.merge hp
    (cost.merge hp (cost.single (hs .p)) (cost.single (hs .q)))
    (cost.merge hp (cost.single (hs .r))
      (cost.merge hp (cost.single (hs .s)) (cost.single (hs .both))))
  obtain ⟨c,hc,h'⟩ := h
  exact ⟨c,hc,fun I _ f => h' I f fun i => by cases f i <;> simp⟩

end Growth
#print axioms Growth.weights
#print axioms Growth.arbitrary
