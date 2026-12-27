module

public import BinaryAlign
public import Decode

@[expose] public section

open Finset Sunflower
namespace Growth.Binary
open Four

abbrev Points (k : ℕ) := (Fin k × Fin 4) ⊕ (Index k × Fin 10) ⊕ Unit
abbrev Data (k : ℕ) := Σ _ : Fin k → ℕ, Index k → ℕ

def bits {k : ℕ} (x : Data k) : Points k → Bool
  | .inl (i,j) => plain (x.1 i) j
  | .inr (.inl (i,j)) => (x.2 i).testBit j
  | .inr (.inr _) => Walk.terminal k false x.1

theorem embed {k : ℕ} (F : (Fin k → ℕ) → Finset (Index k → ℕ))
    (hm : ∀ a, ∀ x ∈ F a, ∀ i, x i ∈ letters (kinds a i))
    (hs : ∀ a, strong (F a)) {n : ℕ} (hn : 24*k+1 ≤ n) :
    ((Walk.paths book 6 k false).sigma F).card ≤ sp 3 n := by
  refine support _ bits ?_ ?_
  · rintro ⟨a,x⟩ hx ⟨b,y⟩ hy ⟨c,z⟩ hz h
    simp only [mem_sigma] at hx hy hz
    have hf (i : Index k) : sf (x i) (y i) (z i) :=
      to_sf (length _ _ (hm a x hx.2 i)) (length _ _ (hm b y hy.2 i))
        (length _ _ (hm c z hz.2 i)) (fun j => h (.inr (.inl (i,j))))
    obtain ⟨rfl,rfl⟩ := align hx.1 hy.1 hz.1 (fun i j => h (.inl (i,j))) (h (.inr (.inr ())))
      (fun i => ⟨_,hm a x hx.2 i,_,hm b y hy.2 i,_,hm c z hz.2 i,hf i⟩)
    obtain ⟨rfl,rfl⟩ := hs a _ hx.2 _ hy.2 _ hz.2 hf
    exact ⟨rfl,rfl⟩
  simp only [Points,Index,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin,Fintype.card_unit]
  omega

def worth (h : ℕ) := ∏ j, units (field h j)

theorem build :
    ∃ c : ℝ, 0 < c ∧ ∀ k n : ℕ, 24*k+1 ≤ n →
      c * (∑ a ∈ Walk.paths book 6 k false,
        Walk.val (fun j => (worth j:ℝ) / ((scale^2:ℕ):ℝ)) a) ≤ sp 3 n := by
  obtain ⟨c,hc,h⟩ := funds
  refine ⟨c,hc,fun k n hn => ?_⟩
  have he := fun a : Fin k → ℕ => h (Index k) (kinds a)
  unfold Pack at he
  choose F hm hs hb using he
  refine le_trans ?_ (Nat.cast_le.mpr (embed F hm hs hn))
  rw [card_sigma,Nat.cast_sum,mul_sum]
  refine sum_le_sum fun a _ => ?_
  have hz : Walk.val (fun j => (worth j:ℝ)/((scale^2:ℕ):ℝ)) a =
      ∏ i, fee (kinds a i) := by
    rw [Fintype.prod_prod_type]
    simp only [fee,kinds,Walk.val,worth,Nat.cast_prod,Nat.cast_pow,prod_div_distrib,prod_const,
      card_univ,Fintype.card_fin]
  rw [hz]
  exact hb a

end Growth.Binary
#print axioms Growth.Binary.embed
#print axioms Growth.Binary.build
