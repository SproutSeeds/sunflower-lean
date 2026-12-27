module

public import Seasons

@[expose] public section

open Finset
namespace Growth.Erase

variable (I : Type) [Fintype I] [DecidableEq I]

def all : Finset (Word I) := univ.filter fun x => x.1 ∉ x.2

lemma eligible {x : Word I} (hx : x ∈ all I) : x.1 ∉ x.2 := (mem_filter.mp hx).2

lemma num_all : (all I).card = Fintype.card I * 2^(Fintype.card I - 1) := by
  have h (i : I) : univ.filter (fun S : Finset I => i ∉ S) = (univ.erase i).powerset := by
    ext S
    simp [mem_powerset,subset_iff]
  have e := sum_boole (R := ℕ) (fun x : Word I => x.1 ∉ x.2) univ
  rw [Nat.cast_id] at e
  unfold all
  rw [←e,Fintype.sum_prod_type]
  simp only [sum_boole,h,card_powerset,card_erase_of_mem (mem_univ _),
    card_univ,sum_const,nsmul_eq_mul,Nat.cast_id]

theorem density :
    ∃ B : Finset (Word I), (∀ x ∈ B, x.1 ∉ x.2) ∧
      (∀ x ∈ B, ∀ y ∈ B, ∀ z ∈ B, contact x y z → x = y ∧ y = z) ∧
      (55871388:ℝ)/400000000 * (Fintype.card I * 2^(Fintype.card I - 1)) ≤ B.card := by
  have ht (x : Word I) (hx : x ∈ all I) : x.2.card < Fintype.card I := by
    rw [← card_univ]
    exact card_lt_card ⟨subset_univ _,fun hh => eligible I hx (hh (mem_univ _))⟩
  obtain ⟨B,hB,hs,hc⟩ := weighted (Fintype.card I) (all I) (fun _ => eligible I)
    ht (fun _ => 1) (fun _ _ => zero_le_one)
  exact ⟨B,fun _ hx => eligible I (hB hx),hs,by simpa [num_all] using hc⟩

end Growth.Erase
#print axioms Growth.Erase.density
