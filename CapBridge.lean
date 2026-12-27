module

public import Capacity
public import CapRate

@[expose] public section

/- All numerical cap estimates interface through a uniform lower bound.
   The hypothesis remains visible for any input not proved in this package. -/
open Finset Filter Sunflower
namespace Growth

def HasCaps (v : ℝ) : Prop := ∃ K : ℝ, 0 < K ∧ ∀ n : ℕ, v^n ≤ K * capNum n

def prices (e : ℕ) : Mode → ℕ
  | .both => 79991272949669 + e
  | .r => 6000000000000 + e
  | m => raw m

theorem cap_prices {e : ℕ} (hc : HasCaps ((e:ℝ)/2000000000000)) (m : Mode) :
    Price (letters m) ((prices e m:ℝ)/1000000000000) := by
  obtain ⟨K,hK,h⟩ := hc
  have he : Price edges ((e:ℝ)/1000000000000) := by
    convert price_r hK h using 1
    ring
  cases m with
  | p => exact weights .p
  | q => exact weights .q
  | s => exact weights .s
  | r =>
    have h0 : Price R0 6 := by
      have hsize : R0.toFinset.card = 6 := by decide +kernel
      simpa [hsize] using Price.of_alone (alone_of (X := R0) (by decide +kernel))
    have hh := Price.add (L := RL)
      (apart_of (by decide +kernel)) (apart_of (by decide +kernel))
      h0 he (by norm_num) (by positivity) (by decide +kernel) (by decide +kernel)
    simp only [prices,letters,Nat.cast_add,Nat.cast_ofNat]
    convert hh using 1
    ring
  | both =>
    have hh := Price.add (L := BL) (separate (d := 11) (by decide +kernel))
      (separate (d := 11) (by decide +kernel)) he Marker.priceB
      (by positivity) (by norm_num) (by decide +kernel) (by decide +kernel)
    simp only [prices,letters,Nat.cast_add,Nat.cast_ofNat]
    convert hh using 1
    ring

def vector (u : ℕ) (a : Bool) : ℕ := if a then u else 100000000000000

theorem from_caps {e x u : ℕ} (hc : HasCaps ((e:ℝ)/2000000000000))
    (hu : u ≤ 100000000000000) (hx : 100000000000000 < x)
    (hr : ∀ a, Walk.pass hubs 5 (fun j => prices e (mode j)) (vector u)
      1000000000000 x 100000000000000 15 a) :
    (x:ℝ)/100000000000000 < capacity ∧
    (∀ᶠ n : ℕ in atTop, ((x:ℝ)/100000000000000)^n < sp 3 n) := by
  have h := from_prices (w := prices e) (by decide) (by decide) hx
    (fun m => by simpa only [Nat.cast_ofNat] using cap_prices hc m)
    (by intro a; cases a; exact le_rfl; exact hu) (by change 0 < 100000000000000; decide) hr
  push_cast at h
  exact h

theorem cap_bound : 1.57248610704126 < capacity ∧
    (∀ᶠ n : ℕ in atTop, (1.57248610704126:ℝ)^n < sp 3 n) := by
  have hc : HasCaps (((4454325126597:ℕ):ℝ)/2000000000000) := by
    push_cast
    exact ⟨_,by positivity,Cap.rate⟩
  have h := from_caps (e := 4454325126597) (x := 157248610704126) (u := 96765628221007)
    hc (by decide) (by decide) (by decide +kernel)
  norm_num at h ⊢
  exact h

theorem conditional_cap_bound (hc : HasCaps 2.230432325) :
    1.57248797937308 < capacity ∧
    (∀ᶠ n : ℕ in atTop, (1.57248797937308:ℝ)^n < sp 3 n) := by
  have h := from_caps (e := 4460864650000) (x := 157248797937308) (u := 96770865518792)
    (by norm_num at hc ⊢; exact hc) (by decide) (by decide) (by decide +kernel)
  norm_num at h ⊢
  exact h

end Growth
#print axioms Growth.cap_prices
#print axioms Growth.from_caps
#print axioms Growth.cap_bound
#print axioms Growth.conditional_cap_bound
