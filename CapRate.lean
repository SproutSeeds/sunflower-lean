module

public import CapWalk

@[expose] public section

open Finset Sunflower
namespace Growth.Cap

private theorem cap_mono {k n : ℕ} (h : k ≤ n) : capNum k ≤ capNum n := by
  classical
  unfold capNum
  refine Finset.sup_le fun D hD => ?_
  have hc : IsCapSet D := (mem_filter.mp hD).2
  let pad (x : Fin k → ZMod 3) (j : Fin n) : ZMod 3 :=
    if hj : j.val < k then x ⟨j.val,hj⟩ else 0
  have atPos (x : Fin k → ZMod 3) (i : Fin k) : pad x (Fin.castLE h i) = x i := by
    simp [pad]
  have inj : Function.Injective pad := by
    intro x y eq
    funext i
    exact (atPos x i).symm.trans ((congrFun eq _).trans (atPos y i))
  have cap : IsCapSet (D.image pad) := by
    intro x hx y hy z hz sum
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hx
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hy
    obtain ⟨c,hc',rfl⟩ := mem_image.mp hz
    have zero : a + b + c = 0 := by
      funext i
      have := congrFun sum (Fin.castLE h i)
      simpa only [Pi.add_apply,Pi.zero_apply,atPos] using this
    obtain ⟨e,f⟩ := hc _ ha _ hb _ hc' zero
    exact ⟨congrArg _ e,congrArg _ f⟩
  have bound := card_le_capNum cap
  rw [card_image_of_injective _ inj] at bound
  exact bound

theorem rate (n : ℕ) : (4454325126597/2000000000000:ℝ)^n ≤
    (4454325126597/2000000000000:ℝ)^36 * capNum n := by
  let b := (4454325126597/2000000000000:ℝ)
  have hb : 1 ≤ b := by norm_num [b]
  have h₀ : 0 ≤ b := zero_le_one.trans hb
  by_cases hn : n = 0
  · have hh : 1 ≤ capNum n := by
      simpa using card_le_capNum (isCapSet_singleton (0 : Fin n → ZMod 3))
    rw [hn,pow_zero]
    exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ hb) (by exact_mod_cast hn ▸ hh)
  let k := (n-1)/36
  have hm : 36*k+1 ≤ n := by unfold k; omega
  have he : n ≤ 36+36*k := by unfold k; omega
  calc
    b^n ≤ b^(36+36*k) := pow_le_pow_right₀ hb he
    _ = b^36 * b^(36*k) := pow_add _ _ _
    _ ≤ _ := mul_le_mul_of_nonneg_left
      ((powers k).trans (Nat.cast_le.mpr (cap_mono hm))) (pow_nonneg h₀ _)

end Growth.Cap
#print axioms Growth.Cap.rate
