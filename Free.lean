module

public import Pack

@[expose] public section

open Finset
namespace Growth

/-- A uniform count for a word alphabet, with a loss independent of its length. -/
def Price (L : List ℕ) (p : ℝ) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ (I : Type) [Fintype I], UnitPack I L (c * p^Fintype.card I)

theorem Price.mono {L : List ℕ} {p q : ℝ} (h : Price L p)
    (hq : 0 ≤ q) (hp : q ≤ p) : Price L q := by
  obtain ⟨c,hc,hd⟩ := h
  refine ⟨c,hc,fun I _ => Pack.lower (hd I) ?_⟩
  gcongr

theorem Price.of_alone {L : List ℕ} (h : Alone L) :
    Price L (L.toFinset.card : ℝ) := by
  refine ⟨1,by norm_num,fun I _ => ?_⟩
  simpa [UnitPack] using (Pack.direct (D := fun _ : I => L) (fun _ => h))

private lemma split_unique {A B : List ℕ} (ha : apart A A B) (hb : apart A B B)
    {x y z : Bool} (h : ∃ u ∈ (if x then A else B), ∃ v ∈ (if y then A else B),
      ∃ w ∈ (if z then A else B), sf u v w) : x = y ∧ y = z := by
  obtain ⟨u,hu,v,hv,w,hw,hf⟩ := h
  cases x <;> cases y <;> cases z <;> simp only [Bool.false_eq_true,↓reduceIte] at *
  · exact ⟨True.intro,True.intro⟩
  · exact False.elim (hb.cycle _ hu _ hv _ hw hf)
  · exact False.elim (hb.cycle.cycle _ hu _ hv _ hw hf)
  · exact False.elim (ha.cycle.cycle _ hu _ hv _ hw hf)
  · exact False.elim (hb _ hu _ hv _ hw hf)
  · exact False.elim (ha.cycle _ hu _ hv _ hw hf)
  · exact False.elim (ha _ hu _ hv _ hw hf)
  · exact ⟨True.intro,True.intro⟩

/-- If every collision is monochromatic, the two prices add. -/
theorem Price.add {L A B : List ℕ} {p q : ℝ} (ha : apart A A B) (hb : apart A B B)
    (hA : Price A p) (hB : Price B q) (hp : 0 ≤ p) (_hq : 0 ≤ q)
    (haL : ∀ x ∈ A, x ∈ L) (hbL : ∀ x ∈ B, x ∈ L) : Price L (p+q) := by
  classical
  obtain ⟨c,hc,hcA⟩ := hA
  obtain ⟨d,hd,hdB⟩ := hB
  refine ⟨c*d, by positivity, fun I _ => ?_⟩
  let weight : Bool → ℝ := fun x => if x then p else q
  have he : c*d*(p+q)^Fintype.card I =
      ∑ t : I → Bool, c*d * ∏ i, weight (t i) := by
    rw [← mul_sum, ← Fintype.prod_sum (fun (_ : I) (s : Bool) => weight s)]
    simp [weight]
  rw [he]
  refine Pack.outer univ (fun (t : I → Bool) i => if t i then A else B)
    (fun t => c*d * ∏ i, weight (t i)) ?_ ?_ ?_
  · intro t _ i
    split
    · exact haL
    · exact hbL
  · intro x _ y _ z _ h
    exact ⟨funext fun i => (split_unique ha hb (h i)).1,
      funext fun i => (split_unique ha hb (h i)).2⟩
  intro t _
  let P := fun i => t i = true
  have hg : (∏ i, weight (t i)) = p^Fintype.card {i // P i} * q^Fintype.card {i // ¬P i} := by
    rw [← Fintype.prod_subtype_mul_prod_subtype P]
    congr 1
    · simpa using (prod_congr (s₁ := (univ : Finset {i // P i})) rfl
        (g := fun _ => p) (f := fun i => weight (t i)) fun i _ =>
          (ite_eq_left (show t i = true from i.2)))
    · simpa using (prod_congr (s₁ := (univ : Finset {i // ¬P i})) rfl
        (g := fun _ => q) (f := fun i => weight (t i)) fun i _ =>
          (ite_eq_right (show ¬ t i = true from i.2)))
  rw [hg,mul_mul_mul_comm]
  refine Pack.split P ?_ ?_ (by positivity)
  · have hs : (fun i : {i // P i} => if t i then A else B) = (fun _ => A) :=
      funext fun i => ite_eq_left i.2
    rw [hs]
    exact hcA _
  · have hs : (fun i : {i // ¬P i} => if t i then A else B) = (fun _ => B) :=
      funext fun i => ite_eq_right i.2
    rw [hs]
    exact hdB _

end Growth
#print axioms Growth.Price.add
