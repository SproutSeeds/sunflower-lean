module

public import Sunflower

@[expose] public section

/-!
Concrete ternary cap sets. The two finite checks need only look at pairs.
A list of base-three integers supplies the points. A bit table contains each listed point and
omits the unique completion of each pair of distinct points.
-/

open Finset Sunflower
namespace Growth

private def point (d x : ℕ) (i : Fin d) : ZMod 3 :=
  Fin.ofNat 3 (x / 3^i.val)

private def pairTest {d : ℕ} (s : List ℕ) (accept : (Fin d → ZMod 3) → Bool) : Bool :=
  s.all fun x => accept (point d x) && s.all fun y =>
    (x == y) || !(accept (-(point d x + point d y)))

private theorem pair_bound {d : ℕ} {s : List ℕ} (hs : s.Nodup)
    {accept : (Fin d → ZMod 3) → Bool} (h : pairTest s accept = true) :
    s.length ≤ capNum d := by
  classical
  simp only [pairTest, List.all_eq_true, Bool.and_eq_true, Bool.or_eq_true,
    beq_iff_eq, Bool.not_eq_true'] at h
  have forced (x : ℕ) (hx : x ∈ s) (y : ℕ) (hy : y ∈ s) (z : ℕ) (hz : z ∈ s)
      (sum : point d x + point d y + point d z = 0) : x = y := by
    rcases (h x hx).2 y hy with e|e
    · exact e
    have eq : -(point d x + point d y) = point d z := (eq_neg_of_add_eq_zero_right sum).symm
    rw [eq, (h z hz).1] at e
    contradiction
  have inj : Set.InjOn (point d) ↑s.toFinset := by
    intro x hx y hy eq
    simp only [Finset.mem_coe, List.mem_toFinset] at hx hy
    apply forced x hx y hy y hy
    rw [eq]
    funext i
    exact (show ∀ v : ZMod 3, v + v + v = 0 by decide) _
  have cap : IsCapSet (s.toFinset.image (point d)) := by
    intro x hx y hy z hz sum
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hy
    obtain ⟨k,hk,rfl⟩ := mem_image.mp hz
    simp only [List.mem_toFinset] at hi hj hk
    have eq := forced i hi j hj k hk sum
    have eq' := forced j hj k hk i hi (by rw [add_comm _ (point d i), ←add_assoc, sum])
    exact ⟨congrArg _ eq,congrArg _ eq'⟩
  have bound := card_le_capNum cap
  rwa [card_image_of_injOn inj, List.toFinset_card_of_nodup hs] at bound

/- Two opposite quadratic graphs and the last two points on the third slice. -/
private def rows4 : List ℕ :=
  [0, 10, 11, 12, 15, 22, 23, 25, 26, 27, 40, 41, 43, 44, 46, 47, 48, 51, 63, 72]

private def table4 (x : Fin 4 → ZMod 3) : Bool :=
  Nat.testBit 4731592628974584372225
    ((x 0).val + 3*(x 1).val + 9*(x 2).val + 27*(x 3).val)

set_option maxHeartbeats 2000000 in
theorem cap20 : 20 ≤ capNum 4 :=
  pair_bound (s := rows4) (accept := table4) (by decide +kernel) (by decide +kernel)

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

private theorem cap_power {d m : ℕ} {a C : ℝ} (hd : 0 < d) (h : m ≤ capNum d)
    (ha : 1 ≤ a) (hp : a ^ d ≤ (m : ℝ)) (hc : a^(d-1) ≤ C) (n : ℕ) :
    a^n ≤ C * (capNum n : ℝ) := by
  have remainder : n % d ≤ d - 1 := Nat.le_sub_one_of_lt (Nat.mod_lt _ hd)
  have h₁ : a^(n%d) ≤ C := (pow_le_pow_right₀ ha remainder).trans hc
  have h₂ : a^(d*(n/d)) ≤ (capNum n : ℝ) := by
    rw [pow_mul]
    have mono := cap_mono (Nat.div_mul_le_self n d)
    have b := (pow_capNum_le (n/d) d).trans mono
    refine (pow_le_pow_left₀ (show 0 ≤ a ^ d from pow_nonneg (by linarith) _) hp (n/d)).trans ?_
    exact_mod_cast (Nat.pow_le_pow_left h (n/d)).trans b
  have a0 : 0 ≤ a := by linarith
  have c0 := (pow_nonneg a0 _).trans hc
  calc
    _ = a^(n%d) * a^(d*(n/d)) := by rw [←pow_add,Nat.mod_add_div]
    _ ≤ _ := mul_le_mul h₁ h₂ (pow_nonneg a0 _) c0

theorem cap_floor (n : ℕ) : (21147/10000 : ℝ)^n ≤ 27 * Sunflower.capNum n :=
  cap_power (by decide) cap20 (by norm_num) (by norm_num) (by norm_num) n

/- The 112-point size in dimension six is classical. These points were generated
by taking eight orbits under cyclic shifts of seven ternary coordinates modulo
the constants and sign, with the last coordinate normalized to zero. -/
private def rows6 : List ℕ :=
  [1, 2, 3, 6, 9, 17, 18, 22, 27, 31, 47, 51, 54, 62, 64, 66, 81, 89, 93, 106,
  110, 118, 122, 130, 141, 151, 153, 158, 162, 166, 176, 186, 192, 198, 205, 212,
  217, 233, 236, 241, 243, 250, 256, 267, 278, 279, 284, 295, 302, 308, 316, 318,
  325, 330, 341, 344, 354, 364, 366, 370, 380, 390, 400, 404, 416, 421, 423, 428,
  437, 439, 453, 458, 459, 463, 469, 474, 486, 491, 498, 512, 520, 524, 528, 532,
  544, 554, 558, 565, 576, 583, 586, 590, 594, 602, 614, 615, 626, 628, 634, 636,
  650, 651, 658, 670, 676, 688, 692, 699, 708, 713, 723, 728]

private def table6 (x : Fin 6 → ZMod 3) : Bool :=
  Nat.testBit
    1456176637738920815458597689989173042175861589859495809044117655462811450591964446632171396667089467735195068904695314122587508017610771769020834391684559282624678467763774763513350724914283404068849312072282648474944078
    ((x 0).val + 3*(x 1).val + 9*(x 2).val + 27*(x 3).val + 81*(x 4).val + 243*(x 5).val)

set_option maxHeartbeats 20000000 in
theorem cap112 : 112 ≤ capNum 6 :=
  pair_bound (s := rows6) (accept := table6) (by decide +kernel) (by decide +kernel)

theorem cap_floor_six (n : ℕ) : (4391029277219/2000000000000 : ℝ)^n ≤ 64 * Sunflower.capNum n :=
  cap_power (by decide) cap112 (by norm_num) (by norm_num) (by norm_num) n

#print axioms Growth.cap_floor
#print axioms Growth.cap_floor_six

end Growth
