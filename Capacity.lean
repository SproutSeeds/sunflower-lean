module

public import Decode
public import Asymptotic

@[expose] public section

open Finset Sunflower Filter
namespace Growth

theorem from_prices {D x y : ℕ} {w : Mode → ℕ} {v : Bool → ℕ} (hd : 0 < D) (hy : 0 < y)
    (hx : y < x) (hp : ∀ m, Price (letters m) ((w m:ℝ)/D))
    (hn : ∀ a, v a ≤ v false) (hv : 0 < v false)
    (h : ∀ a, Walk.pass hubs 5 (fun j => w (mode j)) v D x y 15 a) :
    (x:ℝ)/y < capacity ∧ (∀ᶠ n : ℕ in atTop, ((x:ℝ)/y)^n < sp 3 n) := by
  have hL : hubs.Nodup := by decide +kernel
  obtain ⟨r,hr,hc⟩ := Walk.cert hd hy hv hn hL h
  obtain ⟨c,hc',hb⟩ := build hp (fun _ => by positivity)
  have hs : scalable r := by
    refine ⟨c,hc',fun k n hkn => ?_⟩
    have hh := hc k false
    rw [div_self (by positivity),one_mul] at hh
    exact (mul_le_mul_of_nonneg_left hh hc'.le).trans (hb k n hkn)
  have ht : 1 < (x:ℝ)/y := (one_lt_div (by positivity)).mpr (Nat.cast_lt.mpr hx)
  exact ⟨capacity_gt ht hr hs,eventually_big ht hr hs⟩

def vec (a : Bool) : ℕ := if a then 96714929790242 else 100000000000000

theorem pass_rows : ∀ a, Walk.pass hubs 5 (fun j => raw (mode j)) vec
    1000000000000 15724679807593 10000000000000 15 a := by
  decide +kernel

theorem two_star_bound : 1.5724679807593 < capacity ∧
    (∀ᶠ n : ℕ in atTop, (1.5724679807593:ℝ)^n < sp 3 n) := by
  have h := from_prices (w := raw) (by decide) (by decide) (by decide)
    (fun m => by simpa only [fee,Nat.cast_ofNat] using weights m)
    (by decide +kernel) (by decide +kernel) pass_rows
  norm_num at h ⊢
  exact h

end Growth
#print axioms Growth.from_prices
#print axioms Growth.two_star_bound
