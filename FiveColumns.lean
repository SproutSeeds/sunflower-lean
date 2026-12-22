module

public import FiveCore
public import FiveLattice

@[expose] public section

open Finset Sunflower
noncomputable section
namespace Five

/-- Row j assigns the last point to slot j. In each column only the
diagonal entry changes, gaining one point and retaining extensions. -/
structure Grid (r : Fin 3 → Row) : Prop where
  fixed : ∀ i j k, i ≠ j → i ≠ k → r j i = r k i
  shift : ∀ i j, i ≠ j → (r j i).l = (r i i).l + 1
  grow : ∀ i j, i ≠ j → (r i i).c = 0 → (r j i).c = 0

private lemma sameWeight {r : Fin 3 → Row} {p : ℝ} {k : Bool}
    (hg : Grid r) (i j : Fin 3) (h : i ≠ j)
    (hw : weight k (r i i).c = weight k (r j i).c) :
    q * proxy p k (r i i) * z^(r j i).u = proxy p k (r j i) * z^(r i i).u := by
  unfold proxy
  rw [hw, hg.shift i j h, pow_succ]
  ring

private lemma columnRatioA {r : Fin 3 → Row} {p : ℝ}
    (hg : Grid r) (i j : Fin 3) (h : i ≠ j) :
    ∃ a b : ℕ, q * proxy p true (r i i) * z^a = proxy p true (r j i) * z^b ∨
      q * proxy p true (r i i) * z^a = T * proxy p true (r j i) * z^b := by
  by_cases hc : (r i i).c = 0
  · exact ⟨_, _, Or.inl (sameWeight hg i j h (by simp [weight, hc, hg.grow i j h hc]))⟩
  by_cases hj : (r j i).c = 0
  · refine ⟨(r j i).u + 1, (r i i).u, Or.inr ?_⟩
    simp only [proxy, hg.shift i j h, pow_succ, weight, hc, hj, ite_true, ite_false]
    field_simp [zpos.ne']
  · exact ⟨_, _, Or.inl (sameWeight hg i j h (by simp [weight, hc, hj]))⟩

private lemma columnRatioB {r : Fin 3 → Row} {p : ℝ}
    (hg : Grid r) (i j : Fin 3) (h : i ≠ j) :
    ∃ a b : ℕ, q * proxy p false (r i i) * z^a = proxy p false (r j i) * z^b ∨
      U * q * proxy p false (r i i) * z^a = proxy p false (r j i) * z^b := by
  by_cases hc : (r i i).c = 0
  · exact ⟨_, _, Or.inl (sameWeight hg i j h (by simp [weight, hc, hg.grow i j h hc]))⟩
  by_cases hj : (r j i).c = 0
  · refine ⟨(r j i).u, (r i i).u, Or.inr ?_⟩
    simp [proxy, hg.shift i j h, pow_succ, weight, hc, hj]
    ring
  · exact ⟨_, _, Or.inl (sameWeight hg i j h (by simp [weight, hc, hj]))⟩

/-- The pair comparison is available even when the third row is exceptional. -/
lemma gridPair {r : Fin 3 → Row} {p : ℝ} (hp : 0 < p) (hg : Grid r)
    (i j : Fin 3) (h : i ≠ j) :
    (2*(1.027:ℝ))^2 * (proxy p false (r j i) * proxy p false (r i i)) ≤
      (proxy p false (r j i) + proxy p false (r i i))^2 :=
  latticePair (proxy_pos hp _ _) (proxy_pos hp _ _) (columnRatioB hg i j h)

/- Off the diagonal the same entry occurs twice. -/
private lemma columnRepeat (v : Fin 3 → ℝ) (i j : Fin 3)
    (hv : ∀ a, i ≠ a → v a = v j) :
    (∑ a, v a) = 2*v j + v i ∧ (∏ a, v a) = (v j)^2 * v i := by
  let s := univ.erase i
  have hc : s.card = 2 := by simp [s, card_erase_of_mem]
  have he : ∀ a ∈ s, v a = v j := fun a ha => hv a (mem_erase.mp ha).1.symm
  constructor
  · rw [← sum_erase_add univ v (mem_univ i)]
    change (∑ a ∈ s, v a) + v i = _
    rw [sum_congr rfl he, sum_const, hc, nsmul_eq_mul, Nat.cast_ofNat]
  · rw [← prod_erase_mul univ v (mem_univ i)]
    change (∏ a ∈ s, v a) * v i = _
    rw [prod_congr rfl he, prod_const, hc]

private lemma columnBound {r : Fin 3 → Row} {p : ℝ} (hp : 0 < p) (hg : Grid r)
    (k : Bool) (i : Fin 3) :
    (3*(4/5:ℝ))^3 * (∏ j, proxy p k (r j i)) ≤
      floorCube k * (∑ j, proxy p k (r j i))^3 := by
  obtain ⟨j, hj⟩ := exists_ne i
  obtain ⟨hs, hm⟩ := columnRepeat (fun j => proxy p k (r j i)) i j
    (fun a ha => congrArg (proxy p k) (hg.fixed i a j ha hj.symm))
  rw [hs, hm]
  cases k
  · exact latticeB (proxy_pos hp _ _) (proxy_pos hp _ _) (columnRatioB hg i j hj.symm)
  · exact latticeA (proxy_pos hp _ _) (proxy_pos hp _ _) (columnRatioA hg i j hj.symm)

/-- Multiply the three column inequalities. The common coefficient cancels
using the lower product bounds in the three rows. -/
lemma columns {r : Fin 3 → Row} {p : ℝ} {k : Bool} (hp : 0 < p) (hg : Grid r)
    (hr : ∀ j, Ordinary p k (r j)) : 9*(4/5:ℝ) ≤ ∑ j, total p (r j) := by
  let w := fun j i => proxy p k (r j i)
  let v := fun i => ∑ j, w j i
  let b := 3*(4/5:ℝ)
  have hw : ∀ j i, 0 ≤ w j i := fun _ _ => (proxy_pos hp _ _).le
  have hv : ∀ i, 0 ≤ v i := fun i => sum_nonneg fun j _ => hw j i
  have hb : 0 ≤ b := by norm_num [b]
  have hf : 0 < floorCube k := by
    cases k
    · exact pow_pos Upos 2
    · exact Tpos
  have hrows : (floorCube k)^3 ≤ ∏ i, ∏ j, w j i := by
    rw [prod_comm]
    calc
      _ = ∏ _j : Fin 3, floorCube k := by simp
      _ ≤ _ := prod_le_prod₀ (fun _ _ => hf.le) (fun j _ => (hr j).product)
  have hproduct : b^3 ≤ ∏ i, v i := by
    apply le_of_pow_le_pow_left₀ (show 3 ≠ 0 by decide) (prod_nonneg fun i _ => hv i)
    apply le_of_mul_le_mul_right _ (pow_pos hf 3)
    calc
      _ ≤ (b^3)^3 * (∏ i, ∏ j, w j i) :=
        mul_le_mul_of_nonneg_left hrows (by positivity)
      _ = ∏ i, b^3 * (∏ j, w j i) := by simp [prod_mul_distrib]
      _ ≤ ∏ i, floorCube k * (v i)^3 :=
        prod_le_prod₀ (fun i _ => mul_nonneg (by positivity) (prod_nonneg fun j _ => hw j i))
          (fun i _ => columnBound hp hg k i)
      _ = _ := by rw [prod_mul_distrib, prod_const, card_univ, Fintype.card_fin,
        ← prod_pow, mul_comm]
  calc
    _ = 3*b := by unfold b; ring
    _ ≤ ∑ i, v i := triple hv hb hproduct
    _ = ∑ j, ∑ i, w j i := sum_comm
    _ ≤ _ := sum_le_sum fun j _ => by
      rw [(hr j).exact_sum]
      exact sum_le_sum fun i _ => (hr j).lower i

end Five

#print axioms Five.columns
#print axioms Five.gridPair
