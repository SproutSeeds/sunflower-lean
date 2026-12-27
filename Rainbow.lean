module

public import Masks
public import Free
public import Ternary

@[expose] public section

/- Directed edges on three points have three colors. Every nonconstant
   collision is rainbow. A ternary cap therefore synchronizes their colors. -/
open Finset Sunflower
namespace Growth

def edges := R1 ++ R2 ++ R3

def paint (v : ZMod 3) := if v = 0 then R1 else if v = 1 then R2 else R3

private lemma painted : ∀ v, ∀ x ∈ paint v, x ∈ edges := by decide +kernel
private lemma names : ∀ v, (paint v).toFinset.card = 2 := by decide +kernel
private lemma flat : ∀ v, Alone (paint v) := by
  have a := alone_of (X := R1) (by decide +kernel)
  have b := alone_of (X := R2) (by decide +kernel)
  have c := alone_of (X := R3) (by decide +kernel)
  intro v
  unfold paint
  split
  · exact a
  split
  · exact b
  · exact c

private lemma colors : ∀ a b c : ZMod 3, ∀ x ∈ paint a, ∀ y ∈ paint b, ∀ z ∈ paint c,
    sf x y z → a+b+c = 0 := by decide +kernel

theorem paint_cap {n : ℕ} {D : Finset (Fin n → ZMod 3)} (hc : IsCapSet D) :
    UnitPack (Fin n) edges ((D.card:ℝ)*2^n) := by
  have hw : (D.card:ℝ)*2^n = ∑ _ ∈ D, (2:ℝ)^n := by simp
  rw [hw]
  refine Pack.outer D (fun a i => paint (a i)) (fun _ => (2:ℝ)^n)
    (fun _ _ _ => painted _) ?_ ?_
  · intro a ha b hb c hc' h
    apply hc a ha b hb c hc'
    funext i
    obtain ⟨x,hx,y,hy,z,hz,hf⟩ := h i
    exact colors _ _ _ x hx y hy z hz hf
  intro a _
  simpa only [names, Nat.cast_ofNat,prod_const,card_univ,Fintype.card_fin] using
    Pack.direct (D := fun i => paint (a i)) (fun _ => flat _)

lemma cap_witness (n : ℕ) :
    ∃ D : Finset (Fin n → ZMod 3), IsCapSet D ∧ D.card = capNum n := by
  classical
  have hne : ((univ : Finset (Finset (Fin n → ZMod 3))).filter IsCapSet).Nonempty :=
    ⟨{0}, mem_filter.2 ⟨mem_univ _, isCapSet_singleton _⟩⟩
  obtain ⟨D,hD,hsup⟩ := exists_mem_eq_sup _ hne Finset.card
  exact ⟨D,(mem_filter.mp hD).2,hsup.symm⟩

theorem price_r {v K : ℝ} (hk : 0 < K)
    (h : ∀ n : ℕ, v^n ≤ K * capNum n) : Price edges (2*v) := by
  have hE : Price edges (2*v) := by
    refine ⟨1/K, by positivity, fun I _ => ?_⟩
    obtain ⟨D,hD,hc⟩ := cap_witness (Fintype.card I)
    have hp := Pack.reindex (paint_cap hD) (Fintype.equivFin I)
    refine Pack.lower hp ?_
    rw [hc,mul_pow,one_div,← div_eq_inv_mul,div_le_iff₀ hk]
    have hh := mul_le_mul_of_nonneg_left (h (Fintype.card I))
      (pow_nonneg (by norm_num : (0:ℝ) ≤ 2) (Fintype.card I))
    linarith only [hh]
  exact hE

theorem edge_number : Price edges (4391029277219/1000000000000) := by
  convert price_r (v := 4391029277219/2000000000000)
    (by norm_num : (0:ℝ) < 64) cap_floor_six using 1
  norm_num

theorem r_number : Price RL (10391029277219/1000000000000) := by
  have h0 : Price R0 6 := by
    have hsize : R0.toFinset.card = 6 := by decide +kernel
    simpa [hsize] using Price.of_alone (alone_of (X := R0) (by decide +kernel))
  have h : Price RL (6+4391029277219/1000000000000) := Price.add
    (apart_of (by decide +kernel)) (apart_of (by decide +kernel))
    h0 edge_number (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel)
  convert h using 1
  norm_num

end Growth
#print axioms Growth.paint_cap
#print axioms Growth.price_r
#print axioms Growth.r_number
