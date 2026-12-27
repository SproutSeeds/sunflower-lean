module

public import Walk

@[expose] public section

open Finset
namespace Growth.Walk

noncomputable def val (f : ℕ → ℝ) {k : ℕ} (x : Fin k → ℕ) : ℝ := ∏ i, f (x i)

lemma front_injective {k : ℕ} (x : ℕ) :
    Function.Injective (front (k := k) x) := by
  intro u v h
  exact funext fun i => by simpa using congrFun h i.succ

theorem recurrence (L : List ℕ) (d : ℕ) (f : ℕ → ℝ) (k : ℕ) (a : Bool) :
    (∑ x ∈ paths L d (k+1) a, val f x) =
    ∑ h ∈ L.toFinset.filter (fun h => enter d h = a), f h *
      ∑ u ∈ paths L d k (nextBit h), val f u := by
  let G := fun h => (paths L d k (nextBit h)).image (front h)
  have hG : (↑(L.toFinset.filter (fun h => enter d h = a)) : Set ℕ).PairwiseDisjoint G := by
    intro x _ y _ hne
    apply disjoint_left.mpr
    intro z hx hy
    obtain ⟨u,_,rfl⟩ := mem_image.mp hx
    obtain ⟨v,_,he⟩ := mem_image.mp hy
    exact hne (congrFun he 0).symm
  rw [paths,sum_biUnion hG]
  refine sum_congr rfl fun h _ => ?_
  unfold G
  rw [sum_image (front_injective h).injOn,mul_sum]
  refine sum_congr rfl fun u _ => ?_
  simp [val,Fin.prod_univ_succ]

/-- A positive test vector certifies a lower bound without any limiting
    eigenvalue computation. -/
theorem transfer {L : List ℕ} {d : ℕ} {f : ℕ → ℝ} {r : ℝ} {v : Bool → ℝ}
    (hn : ∀ h ∈ L, 0 ≤ f h) (hv : ∀ a, v a ≤ 1)
    (ht : ∀ a, r * v a ≤ ∑ h ∈ L.toFinset.filter (fun h => enter d h = a), f h * v (nextBit h))
    (hr : 0 ≤ r) (k : ℕ) (a : Bool) :
    v a * r^k ≤ ∑ x ∈ paths L d k a, val f x := by
  induction k generalizing a with
  | zero => simpa [paths,val] using hv a
  | succ k ih =>
    rw [recurrence,pow_succ, show v a * (r^k*r) = r*v a*r^k by ring]
    refine (mul_le_mul_of_nonneg_right (ht a) (pow_nonneg hr k)).trans ?_
    rw [sum_mul]
    refine sum_le_sum fun h hh => ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (ih _) (hn _ (List.mem_toFinset.mp (mem_filter.mp hh).1))

theorem from_nat (L : List ℕ) (d : ℕ) (hL : L.Nodup)
    (f : ℕ → ℝ) (v : Bool → ℝ) (g : ℕ → ℕ) (a : Bool) (scale : ℝ)
    (hg : ∀ h ∈ L, scale * (f h * v (nextBit h)) = g h) :
    scale * (∑ h ∈ L.toFinset.filter (fun h => enter d h = a), f h * v (nextBit h)) =
    (((L.map (fun h => if enter d h = a then g h else 0)).sum : ℕ) : ℝ) := by
  rw [mul_sum,sum_filter,← List.sum_toFinset _ hL,Nat.cast_sum]
  refine sum_congr rfl fun h hh => ?_
  split
  · exact hg h (List.mem_toFinset.mp hh)
  · exact (Nat.cast_zero (R := ℝ)).symm

end Growth.Walk
#print axioms Growth.Walk.transfer
