module

public import Transfer

@[expose] public section

open Finset
namespace Growth.Walk

/-- The row test uses natural numbers throughout. -/
def pass (L : List ℕ) (d : ℕ) (w : ℕ → ℕ) (v : Bool → ℕ)
    (D x y e : ℕ) (a : Bool) : Prop :=
  x^e * v a * D < y^e *
    (L.map fun h => if enter d h = a then w h * v (nextBit h) else 0).sum

instance (L : List ℕ) (d : ℕ) (w : ℕ → ℕ) (v : Bool → ℕ)
    (D x y e : ℕ) (a : Bool) : Decidable (pass L d w v D x y e a) := by
  unfold pass; infer_instance

theorem cert {L : List ℕ} {d : ℕ} {w : ℕ → ℕ} {v : Bool → ℕ}
    {D x y e M : ℕ} (hd : 0 < D) (hy : 0 < y) (hm : 0 < M)
    (hv : ∀ a, v a ≤ M) (hL : L.Nodup) (h : ∀ a, pass L d w v D x y e a) :
    ∃ r : ℝ, ((x:ℝ)/y)^e < r ∧
      ∀ k a, ((v a:ℝ)/M) * r^k ≤
        ∑ u ∈ paths L d k a, val (fun j => (w j:ℝ)/D) u := by
  let f := fun j => (w j:ℝ)/D
  let t := fun a => (v a:ℝ)/M
  let s := ((x:ℝ)/y)^e
  let m := fun a => ∑ j ∈ L.toFinset.filter (fun j => enter d j = a), f j * t (nextBit j)
  have hrow (a : Bool) : s * t a < m a := by
    have hc := from_nat L d hL f t (fun j => w j * v (nextBit j)) a ((D:ℝ)*M) (by
      intro j _
      unfold f t
      push_cast
      field_simp)
    change (D:ℝ)*M*m a = _ at hc
    have hh := h a
    unfold pass at hh
    have hh' := (Nat.cast_lt (α := ℝ)).mpr hh
    rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_pow,Nat.cast_mul,Nat.cast_pow,←hc] at hh'
    unfold s t
    rw [div_pow]
    field_simp
    field_simp at hh'
    linarith only [hh']
  let gap := min (m true - s*t true) (m false - s*t false)
  have hg : 0 < gap := lt_min (sub_pos.mpr (hrow _)) (sub_pos.mpr (hrow _))
  have ht : ∀ a, t a ≤ 1 := fun a => (div_le_one (by positivity : (0:ℝ) < M)).2
    (Nat.cast_le.mpr (hv a))
  refine ⟨s+gap,lt_add_of_pos_right _ hg,fun k a => transfer (f := f) (v := t)
    (fun j _ => by unfold f; positivity) ht ?_ (by unfold s; positivity) k a⟩
  intro b
  have hh : gap ≤ m b - s*t b := by cases b; exact min_le_right _ _; exact min_le_left _ _
  calc
    _ = s*t b + gap*t b := add_mul _ _ _
    _ ≤ s*t b + gap := add_le_add le_rfl (mul_le_of_le_one_right hg.le (ht b))
    _ ≤ m b := by linarith only [hh]

end Growth.Walk
#print axioms Growth.Walk.cert
