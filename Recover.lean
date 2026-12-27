module

public import Coupling

@[expose] public section

namespace Growth
open Walk

/-- Decoding a single emitted step once its ports are known to be compatible. -/
theorem recover_step {a b c x y z : ℕ} (ha : a ∈ hubs) (hb : b ∈ hubs) (hc : c ∈ hubs)
    (hx : x ∈ Growth.letters (mode a)) (hy : y ∈ Growth.letters (mode b))
    (hz : z ∈ Growth.letters (mode c))
    (hi : hit (enter 5 a) (enter 5 b) (enter 5 c))
    (hm : ∀ j, hit (inside 5 (send a x) j) (inside 5 (send b y) j) (inside 5 (send c z) j))
    (hl : ∀ j : Fin 10, hit (x.testBit j) (y.testBit j) (z.testBit j))
    (ho : hit (out a) (out b) (out c)) :
    enter 5 a = enter 5 b ∧ enter 5 b = enter 5 c ∧ out a = out b ∧ out b = out c ∧
    mode a = mode b ∧ mode b = mode c ∧ sf x y z ∧ (x = y → y = z → a = b ∧ b = c) := by
  obtain ⟨ht,_,hx'⟩ := encodes a ha x hx
  obtain ⟨hu,_,hy'⟩ := encodes b hb y hy
  obtain ⟨hv,_,hz'⟩ := encodes c hc z hz
  obtain ⟨ht₁,ht₂,ht₃⟩ := preserves _ ht
  obtain ⟨hu₁,hu₂,hu₃⟩ := preserves _ hu
  obtain ⟨hv₁,hv₂,hv₃⟩ := preserves _ hv
  have hf := complete (d := 5) ht₁ hu₁ hv₁ (by rw [ht₂,hu₂,hv₂]; exact hi)
    hm (by rw [ht₃,hu₃,hv₃]; exact ho)
  have hg : sf (x%2^10) (y%2^10) (z%2^10) := by
    apply to_sf (b := 10) (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide))
      (Nat.mod_lt _ (by decide))
    intro j
    simp only [Nat.testBit_mod_two_pow,decide_eq_true j.isLt,Bool.true_and]
    exact hl j
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈⟩ := coupling ha hb hc hx hy hz hf hg
  refine ⟨h₁,h₂,h₃,h₄,h₅,h₆,to_sf hx' hy' hz' ?_,?_⟩
  · intro j
    by_cases h : j.val < 10
    · exact hl ⟨j.val,h⟩
    rw [show j.val = 10 by omega]
    exact h₇
  · rintro rfl rfl
    exact h₈ rfl rfl

def roles {k : ℕ} (x : Fin k → ℕ) := mode ∘ x

theorem recover_all {k : ℕ} {a b c x y z : Fin k → ℕ}
    (ha : a ∈ paths hubs 5 k false) (hb : b ∈ paths hubs 5 k false)
    (hc : c ∈ paths hubs 5 k false)
    (hx : ∀ i, x i ∈ Growth.letters (roles a i))
    (hy : ∀ i, y i ∈ Growth.letters (roles b i))
    (hz : ∀ i, z i ∈ Growth.letters (roles c i))
    (hm : ∀ i j, hit (inside 5 (send (a i) (x i)) j) (inside 5 (send (b i) (y i)) j)
      (inside 5 (send (c i) (z i)) j))
    (hl : ∀ i, ∀ j : Fin 10, hit ((x i).testBit j) ((y i).testBit j) ((z i).testBit j))
    (ht : hit (terminal k false a) (terminal k false b) (terminal k false c)) :
    roles a = roles b ∧ roles b = roles c ∧ (∀ i, sf (x i) (y i) (z i)) ∧
      (x = y → y = z → a = b ∧ b = c) := by
  have hs := (flow ha hb hc (hit_diag _) ht (fun i =>
      mode (a i) = mode (b i) ∧ mode (b i) = mode (c i) ∧ sf (x i) (y i) (z i) ∧
      (x i = y i → y i = z i → a i = b i ∧ b i = c i))
    (fun i hi ho => recover_step (Walk.letters ha i) (Walk.letters hb i) (Walk.letters hc i)
      (hx i) (hy i) (hz i) hi (hm i) (hl i) ho)).2.2
  refine ⟨funext fun i => (hs i).1,funext fun i => (hs i).2.1,fun i => (hs i).2.2.1,?_⟩
  intro h₁ h₂
  have he := fun i => (hs i).2.2.2 (congrFun h₁ i) (congrFun h₂ i)
  exact ⟨funext fun i => (he i).1,funext fun i => (he i).2⟩

end Growth
#print axioms Growth.recover_all
