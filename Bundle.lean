module

public import Outer

@[expose] public section

/- Price constants are paid once for each mode over the entire word. -/
open Finset
namespace Growth

variable {M : Type}
def uniformCost (L : M → List ℕ) (p : M → ℝ) :=
  ∃ c : ℝ, 0 < c ∧ ∀ (I : Type) [Fintype I] (f : I → M),
    Pack (fun i => L (f i)) (c * ∏ i, p (f i))

private lemma restrict_cost (L : M → List ℕ) (p : M → ℝ)
    (hn : ∀ a, 0 ≤ p a) (hp : ∀ a, Price (L a) (p a)) (S : Finset M) :
    ∃ c : ℝ, 0 < c ∧ ∀ (I : Type) [Fintype I] (f : I → M), (∀ i, f i ∈ S) →
      Pack (fun i => L (f i)) (c * ∏ i, p (f i)) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    refine ⟨1, by norm_num, fun I _ f hf => ?_⟩
    have : IsEmpty I := ⟨fun i => notMem_empty _ (hf i)⟩
    refine ⟨{fun _ => 0},fun _ _ i => isEmptyElim i,?_,by simp⟩
    intro a _ b _ c _ _
    exact ⟨Subsingleton.elim _ _, Subsingleton.elim _ _⟩
  | @insert a S _ ih =>
    obtain ⟨c,hc,h⟩ := ih
    obtain ⟨d,hd,g⟩ := hp a
    refine ⟨d*c, by positivity, fun I _ f hf => ?_⟩
    let P := fun i => f i = a
    rw [← Fintype.prod_subtype_mul_prod_subtype P,mul_mul_mul_comm]
    refine Pack.split P ?_ ?_ (mul_nonneg hd.le (prod_nonneg fun _ _ => hn _))
    · have hu : ∀ i : {i // P i}, f i = a := fun i => i.property
      simpa only [hu, prod_const,card_univ] using (show
        Pack (fun _ : {i // P i} => L a) (d * p a ^ Fintype.card {i // P i}) from g _)
    exact h _ _ fun i => (mem_insert.mp (hf i)).resolve_left i.property

theorem bundle [Fintype M] {L : M → List ℕ} {p : M → ℝ}
    (hn : ∀ a, 0 ≤ p a) (hp : ∀ a, Price (L a) (p a)) : uniformCost L p := by
  obtain ⟨c,hc,h⟩ := restrict_cost L p hn hp univ
  exact ⟨c,hc,fun I _ f => h I f fun _ => mem_univ _⟩

/-- The block step may use any finite index type with the right number of symbols. -/
theorem price_block {L : List ℕ} {z m e : ℕ} {c r : ℝ}
    (hz : z ∈ L) (hm : 0 < m) (hr : 1 ≤ r) (hc : 0 < c)
    (H : ∀ k : ℕ, ∃ I : Type, ∃ _ : Fintype I, Fintype.card I = m*k+e ∧
      UnitPack I L (c*r^(m*k))) : Price L r := by
  have h₀ : 0 < r := zero_lt_one.trans_le hr
  let d := min c 1
  have hd : 0 < d := lt_min hc zero_lt_one
  refine ⟨d/r^(m+e),by positivity,fun I _ => ?_⟩
  let n := Fintype.card I
  let k := (n-e)/m
  by_cases hn : n < e
  · apply UnitPack.one hz
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity), one_mul]
    exact (mul_le_of_le_one_left (by positivity) (min_le_right c 1)).trans
      (pow_le_pow_right₀ hr (by change n ≤ m+e; omega))
  obtain ⟨he,hk⟩ := Parity.trim hm (le_of_not_gt hn)
  obtain ⟨J,fJ,hj,hp⟩ := H k
  have hh : Fintype.card J ≤ Fintype.card I := by rw [hj,Nat.mul_comm]; exact he
  refine Pack.lower (UnitPack.pad hp hh hz) ?_
  rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity),mul_assoc,←pow_add]
  exact mul_le_mul (min_le_left _ _) (pow_le_pow_right₀ hr hk) (by positivity) hc.le

end Growth
#print axioms Growth.bundle
#print axioms Growth.price_block
