module

public import Sunflower

@[expose] public section

noncomputable section
namespace Scale

def zeta : ℝ := 1 / Real.sqrt 27
def baseQ : ℝ := 1 - 2*zeta
def ideal (N : ℝ) := N*zeta/baseQ
def radius (T h : ℕ) : ℝ := 2*(T:ℝ)*h/3+2

lemma zpos : 0 < zeta := by unfold zeta; positivity

private lemma z_bounds : 3/16 ≤ zeta ∧ zeta ≤ 8/41 := by
  have hlo : (41:ℝ)/8 ≤ Real.sqrt 27 := by
    nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 27 by norm_num), Real.sqrt_nonneg (27:ℝ)]
  have hhi : Real.sqrt 27 ≤ (16:ℝ)/3 := by
    nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 27 by norm_num)]
  unfold zeta
  rw [le_div_iff₀ (by positivity), div_le_iff₀ (by positivity)]
  constructor <;> linarith

lemma qpos : 0 < baseQ := by
  unfold baseQ
  linarith only [z_bounds.2]

private lemma ideal_bounds {N : ℝ} (hN : 0 ≤ N) :
    3*N/10 ≤ ideal N ∧ ideal N ≤ 8*N/25 := by
  unfold ideal
  rw [le_div_iff₀ qpos, div_le_iff₀ qpos]
  unfold baseQ
  constructor
  · linarith only [mul_le_mul_of_nonneg_left z_bounds.1 hN]
  · linarith only [mul_le_mul_of_nonneg_left z_bounds.2 hN]

/-- The same estimate applies to the block width, the degree increment
    and their difference. Keeping the difference avoids a doubled error. -/
private lemma offset {T l h : ℕ} (hl : l ≤ T) {a : ℝ} (ha : 0 ≤ a) (hh : a ≤ h) :
    -(2*(T:ℝ)*h) ≤ 3*(l:ℝ)*a - T*a ∧ 3*(l:ℝ)*a - T*a ≤ 2*(T:ℝ)*h := by
  have he : (l:ℝ)*a ≤ T*a := mul_le_mul_of_nonneg_right (by exact_mod_cast hl) ha
  have hb : (T:ℝ)*a ≤ T*h := mul_le_mul_of_nonneg_left hh (by positivity)
  have h₀ : 0 ≤ (l:ℝ)*a := by positivity
  constructor <;> linarith only [he, hb, h₀]

/-- Simultaneous range estimates for all four factorial arguments
    and the three errors in the comparison with the ideal parameters. -/
theorem ranges {n j T h b m D v l : ℕ} (hn : 0 < n) (hl : l ≤ T) (hb : b ≤ h)
    (hj : n ≤ 4*j) (hk : 4*j ≤ 3*n) (hd : 3*D+T*h = n-j)
    (hv : 3*v+T*b+2 = m) (hm : |(m:ℝ)-ideal ((n-j:ℕ):ℝ)| ≤ 3/2)
    (hc : radius T h ≤ (n:ℝ)/200) :
    (m ≤ j ∧ v+T*b ≤ m) ∧
    (let x := ideal ((n-j:ℕ):ℝ)
     let y := ((n-j:ℕ):ℝ)/3
     let w := x+y-x/3
     let r := ((D+l*h:ℕ):ℝ)
     let d := ((v+l*b:ℕ):ℝ)
     let L := (n:ℝ)/16
     let W := radius T h
     L ≤ x ∧ L ≤ y ∧ (n:ℝ)/50 ≤ x/3 ∧ L ≤ w ∧ L ≤ (m:ℝ) ∧ L ≤ r ∧
       (n:ℝ)/50 ≤ d ∧ L ≤ (m:ℝ)+r-d ∧ |r-y| ≤ W ∧ |d-x/3| ≤ W ∧
       |(m:ℝ)+r-d-w| ≤ W) := by
  let x := ideal ((n-j:ℕ):ℝ)
  let y := ((n-j:ℕ):ℝ)/3
  let w := x+y-x/3
  let r := ((D+l*h:ℕ):ℝ)
  let d := ((v+l*b:ℕ):ℝ)
  have hD : 3*(D:ℝ)+(T:ℝ)*h = ((n-j:ℕ):ℝ) := by exact_mod_cast hd
  have hV : 3*(v:ℝ)+(T:ℝ)*b+2 = m := by exact_mod_cast hv
  have hB : (b:ℝ) ≤ h := by exact_mod_cast hb
  have hX : -(3/2:ℝ) ≤ (m:ℝ)-x ∧ (m:ℝ)-x ≤ 3/2 := abs_le.mp hm
  have hr : |r-y| ≤ radius T h := by
    have ho := offset hl (by positivity : (0:ℝ) ≤ h) (le_refl (h:ℝ))
    unfold r y radius
    rw [Nat.cast_add, Nat.cast_mul, abs_le]
    constructor <;> linarith only [hD, ho.1, ho.2]
  have hdeg : |d-x/3| ≤ radius T h := by
    have ho := offset hl (by positivity : (0:ℝ) ≤ b) hB
    unfold d radius
    rw [Nat.cast_add, Nat.cast_mul, abs_le]
    constructor <;> linarith only [hV, hX.1, hX.2, ho.1, ho.2]
  have hw : |(m:ℝ)+r-d-w| ≤ radius T h := by
    have ho := offset hl (sub_nonneg.mpr hB) (sub_le_self _ (by positivity))
    unfold r d w y radius
    simp only [Nat.cast_add, Nat.cast_mul, abs_le]
    constructor <;> linarith only [hD, hV, hX.1, hX.2, ho.1, ho.2]
  have hN : (n:ℝ) ≤ 4*((n-j:ℕ):ℝ) := by exact_mod_cast (show n ≤ 4*(n-j) by omega)
  have hN' : 4*((n-j:ℕ):ℝ) ≤ 3*(n:ℝ) := by exact_mod_cast (show 4*(n-j) ≤ 3*n by omega)
  have hJ : (n:ℝ) ≤ 4*(j:ℝ) := by exact_mod_cast hj
  have h₀ : 0 < (n:ℝ) := by exact_mod_cast hn
  have hc' : (2:ℝ) ≤ (n:ℝ)/200 := by
    refine le_trans ?_ hc
    unfold radius
    exact le_add_of_nonneg_left (by positivity)
  have hI : 3*((n-j:ℕ):ℝ)/10 ≤ x ∧ x ≤ 8*((n-j:ℕ):ℝ)/25 := ideal_bounds (by positivity)
  have hx : 3*(n:ℝ)/40 ≤ x := by linarith only [hN, hI.1]
  have hy : (n:ℝ)/12 ≤ y := by unfold y; linarith only [hN]
  have hW : (n:ℝ)/12 ≤ w := by unfold w; linarith only [hx, hy, h₀]
  have hmj : (m:ℝ) ≤ j := by linarith only [hJ, hI.2, hN', hX.2, hc']
  refine ⟨⟨by exact_mod_cast hmj, by omega⟩, ?_⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hr, hdeg, hw⟩
  · linarith only [hx, h₀]
  · exact (show (n:ℝ)/16 ≤ (n:ℝ)/12 by linarith only [h₀]).trans hy
  · linarith only [hx, h₀]
  · exact (show (n:ℝ)/16 ≤ (n:ℝ)/12 by linarith only [h₀]).trans hW
  · linarith only [hx, hX.1, hc']
  · linarith only [hy, (abs_le.mp hr).1, hc, h₀]
  · linarith only [hx, (abs_le.mp hdeg).1, hc, h₀]
  · linarith only [hW, (abs_le.mp hw).1, hc, h₀]

#print axioms Scale.ranges
end Scale
