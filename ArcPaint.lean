module

public import Bundle
public import Rainbow
public import CapRate

@[expose] public section

/- Project twenty directed arcs onto a ternary digit. Two disjoint
   triangles and two free labels occur above the zero digit. -/
open Finset Sunflower
namespace Growth.Arc

def two := [35,584]
def six := [14,100,112,138,641,529]
def plus := X6
def minus := [140,134,656,145,84,52]
def zero := two ++ six
def all := zero ++ plus ++ minus

def tri (i : ZMod 3) : List ℕ :=
  if i = 0 then [14,100] else if i = 1 then [112,138] else [641,529]

def list (i : ZMod 3) : List ℕ :=
  if i = 0 then zero else if i = 1 then plus else minus

def scale : ℕ := 1000000000000

def rate (i : ZMod 3) : ℕ := if i = 0 then 6454325126597 else 6000000000000
noncomputable def fee (i : ZMod 3) : ℝ := (rate i : ℝ)/scale

private lemma paint_cap {n : ℕ} {D : Finset (Fin n → ZMod 3)} (hc : IsCapSet D) :
    UnitPack (Fin n) six ((D.card:ℝ)*2^n) := by
  have sub : ∀ v, ∀ x ∈ tri v, x ∈ six := by decide +kernel
  have names : ∀ v, (tri v).toFinset.card = 2 := by decide +kernel
  have flat : ∀ v, Alone (tri v) := by
    have h : ∀ v, test (tri v) (tri v) (tri v) true = true := by decide +kernel
    exact fun v => alone_of (h v)
  have colors : ∀ a b c : ZMod 3, ∀ x ∈ tri a, ∀ y ∈ tri b, ∀ z ∈ tri c,
      sf x y z → a+b+c = 0 := by decide +kernel
  have hw : (D.card:ℝ)*2^n = ∑ _ ∈ D, (2:ℝ)^n := by simp
  rw [hw]
  refine Pack.outer D (fun a i => tri (a i)) (fun _ => (2:ℝ)^n)
    (fun _ _ _ => sub _) ?_ ?_
  · intro a ha b hb c hc' h
    apply hc a ha b hb c hc'
    funext i
    obtain ⟨x,hx,y,hy,z,hz,hf⟩ := h i
    exact colors _ _ _ x hx y hy z hz hf
  intro a _
  simpa only [names,Nat.cast_ofNat,prod_const,card_univ,Fintype.card_fin] using
    Pack.direct (D := fun i => tri (a i)) (fun _ => flat _)

private theorem digit_zero : Price zero (6454325126597/1000000000000) := by
  let v := (4454325126597/2000000000000:ℝ)
  have hv : 0 < v := by norm_num [v]
  have he : Price six (2*v) := by
    refine ⟨1/v^36, by positivity, fun I _ => ?_⟩
    obtain ⟨D,hD,hc⟩ := cap_witness (Fintype.card I)
    have hp := Pack.reindex (paint_cap hD) (Fintype.equivFin I)
    refine Pack.lower hp ?_
    rw [hc,mul_pow,one_div,←div_eq_inv_mul,div_le_iff₀ (by positivity)]
    have hh := mul_le_mul_of_nonneg_left (Cap.rate (Fintype.card I))
      (pow_nonneg (by norm_num : (0:ℝ) ≤ 2) (Fintype.card I))
    unfold v
    linarith only [hh]
  have ht : Price two 2 := by
    have hs : two.toFinset.card = 2 := by decide +kernel
    simpa only [hs,Nat.cast_ofNat] using Price.of_alone (alone_of (X := two) (by decide +kernel))
  have hz : Price zero (2+2*v) := Price.add (apart_of (by decide +kernel))
    (apart_of (by decide +kernel)) ht he (by norm_num) (by positivity)
    (by decide +kernel) (by decide +kernel)
  convert hz using 1
  norm_num [v]

theorem available : uniformCost list fee := by
  have h₁ : Price plus 6 := by
    have hs : plus.toFinset.card = 6 := by decide +kernel
    simpa only [hs,Nat.cast_ofNat] using Price.of_alone (alone_of (X := plus) (by decide +kernel))
  have h₂ : Price minus 6 := by
    have hs : minus.toFinset.card = 6 := by decide +kernel
    simpa only [hs,Nat.cast_ofNat] using Price.of_alone (alone_of (X := minus) (by decide +kernel))
  apply bundle (by intro a; unfold fee; positivity)
  intro x
  unfold list fee rate scale
  split
  · simpa only [Nat.cast_ofNat] using digit_zero
  split
  · convert h₁ using 1
    norm_num
  convert h₂ using 1
  norm_num

set_option maxRecDepth 2000 in
set_option maxHeartbeats 6000000 in
theorem sum_zero : ∀ a b c : ZMod 3, ∀ x ∈ list a, ∀ y ∈ list b, ∀ z ∈ list c,
    sf x y z → a+b+c = 0 := by decide +kernel

theorem contained : ∀ a, ∀ x ∈ list a, x ∈ all := by decide +kernel

end Growth.Arc
#print axioms Growth.Arc.sum_zero
#print axioms Growth.Arc.available
