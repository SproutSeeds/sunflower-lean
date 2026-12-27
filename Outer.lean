module

public import OuterRows
public import Padding

@[expose] public section

/- A finite integer row inequality supplies a uniform price at arbitrary
   lengths. A partial block costs a fixed factor, independent of length. -/
namespace Growth.Parity

lemma trim {m r n : ℕ} (hm : 0 < m) (hn : r ≤ n) :
    let k := (n-r)/m
    k*m+r ≤ n ∧ n ≤ m*k + (m+r) := by
  dsimp
  have he := Nat.mod_add_div (n-r) m
  have hl := Nat.mod_lt (n-r) hm
  rw [mul_comm _ m]
  omega

theorem block_price {L book : List ℕ} {width : Fin 10 → ℕ} {cost : Fin 10 → Tag → ℕ}
    (tile : ∀ j, Layout L (width j) (cost j))
    {z u x y m : ℕ} (hz : z ∈ L) (hs : ∑ j, width j = m) (hm : 0 < m)
    (hg : Good book) (hp : ∀ b, 1 ≤ cost 0 (color b))
    (hu : 100000000000000 ≤ u) (hu' : u ≤ 200000000000000)
    (hy : 0 < y) (hx : y < x)
    (hr : ∀ a, Walk.pass book 20 (w cost) (vec u) 1 x y m a) :
    Price L ((x:ℝ)/y) := by
  let base := (x:ℝ)/y
  have h₁' : 1 ≤ base := (one_le_div (by positivity)).mpr (Nat.cast_le.mpr hx.le)
  have h₀ : 0 < base := zero_lt_one.trans_le h₁'
  refine ⟨(1/2)/base^(m+width 0),by positivity,fun I _ => ?_⟩
  let n := Fintype.card I
  let k := (n-width 0)/m
  by_cases hn : n < width 0
  · apply UnitPack.one hz
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity), one_mul]
    have hl : base^(Fintype.card I) ≤ base^(m+width 0) :=
      pow_le_pow_right₀ h₁' (by change n ≤ m+width 0; omega)
    exact (mul_le_of_le_one_left (by positivity) (by norm_num : (1:ℝ)/2 ≤ 1)).trans hl
  obtain ⟨he,hk⟩ := trim hm (le_of_not_gt hn)
  have hh : Fintype.card (domain (fill tile k)) ≤ Fintype.card I := by
    rw [width_sum,hs]
    exact he
  refine Pack.lower (UnitPack.pad (full tile hg hp hu hu' hy hr k) hh hz) ?_
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity),mul_assoc]
  change (1/2:ℝ)*base^n ≤ (1/2:ℝ)*(base^(m*k)*base^(m+width 0))
  rw [← pow_add]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h₁' hk) (by norm_num)

end Growth.Parity
#print axioms Growth.Parity.block_price
