module

public import Quota

@[expose] public section

open Finset
namespace Growth.Four
open Parity Tag
noncomputable section

set_option maxRecDepth 4000

def loss := 1 / row mark ^ 234

lemma loss_pos : 0 < loss := by
  unfold loss
  exact one_div_pos.mpr (pow_pos (row_pos mark) 234)

variable (I : Type) [Fintype I]

private lemma fixed (x : Quad) (hx : 1 ≤ value x) (hl : x ∈ slab mark) :
    scored fits value (fun _ : I => (· ∈ slab mark)) 1 := by
  refine ⟨Unit,inferInstance,fun _ _ => x,fun _ _ => hl,?_,?_⟩
  · intros
    exact ⟨Subsingleton.elim _ _,Subsingleton.elim _ _⟩
  simpa using one_le_pow₀ (n := Fintype.card I) hx

private lemma spare : scored fits value (fun _ : I => (· ∈ slab mark)) 1 :=
  fixed I (mark,even,even,even) (by norm_num [value,cost,token,scale]) (by decide +kernel)

theorem stocked : scored fits value (fun _ : I => (· ∈ slab mark))
    (loss * row mark ^ Fintype.card I) := by
  let k := Fintype.card I / 234
  let m := Fintype.card I % 234
  have e : Fintype.card I = Fintype.card ((Fin k × Fin 234) ⊕ Fin m) := by
    simp only [Fintype.card_sum,Fintype.card_prod,Fintype.card_fin]
    rw [Nat.mul_comm]
    exact (Nat.div_add_mod _ _).symm
  have h := scored.power (J := Fin k) coupon (pow_nonneg (row_pos _).le _)
  have ht := h.pair (spare (Fin m)) (pow_nonneg (pow_nonneg (row_pos _).le _) _) zero_le_one
  have hr := ht.reindex (Fintype.equivOfCardEq e)
  have eq : (fun i : I => Sum.elim (fun p : Fin k × Fin 234 => marked p.2)
      (fun _ : Fin m => (· ∈ slab mark)) (Fintype.equivOfCardEq e i)) =
      (fun _ : I => (· ∈ slab mark)) := by
    funext i
    cases Fintype.equivOfCardEq e i <;> rfl
  rw [eq,Fintype.card_fin,mul_one,←pow_mul] at hr
  refine scored.lower hr ?_
  rw [loss,one_div,←div_eq_inv_mul,div_le_iff₀ (pow_pos (row_pos mark) _),←pow_add]
  exact pow_le_pow_right₀ (by norm_num [row,bill,scale])
    (by unfold k; omega)

variable {I}

def allowed (f : I → Tag) (i : I) (x : Quad) := x ∈ slab (f i)

theorem groups (f : I → Tag) :
    scored fits value (allowed f) (loss * ∏ i, row (f i)) := by
  classical
  let P (i : I) := f i = mark
  rw [←Fintype.prod_subtype_mul_prod_subtype P,←mul_assoc]
  refine scored.split P ?_ ?_ (mul_nonneg loss_pos.le (prod_nonneg fun _ _ => (row_pos _).le))
    (prod_nonneg fun _ _ => (row_pos _).le)
  · have h (i : {i // P i}) : f i = mark := i.2
    unfold allowed
    simp only [h,prod_const,card_univ]
    exact stocked _
  have g := scored.direct (w := value) (R := fits)
    (L := fun i : {i // ¬P i} => allowed f i)
    (fun i => (slab (f i)).toFinset) (fun _ _ h => List.mem_toFinset.mp h)
    (fun i a ha b hb c hc h => (primary _ _ _ a (List.mem_toFinset.mp ha)
      b (List.mem_toFinset.mp hb) c (List.mem_toFinset.mp hc) h).2 i.2 rfl rfl)
  have he (i : {i // ¬P i}) := normal (f i) i.2
  simpa only [he] using g

end
end Growth.Four
#print axioms Growth.Four.groups
