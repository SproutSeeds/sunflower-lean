module

public import Ranges
public import Convert

@[expose] public section

/- Effective version of the finite three-petal layer estimate.
   Equation (15), with no approximation markers. -/
open Real Finset Sunflower
noncomputable section
namespace Scale

def tilt (h b : ℕ) := (b:ℝ)*log zeta - (h:ℝ)*log baseQ
def pointCost (T h b l : ℕ) := exp (-((l:ℝ)-(T:ℝ)/3)*tilt h b)
def coefficient (n T h b : ℕ) : ℝ :=
  Real.sqrt (3*baseQ) * exp (cost n (radius T h)) / (T+1:ℕ) *
    ∑ l ∈ range (T+1), pointCost T h b l

lemma logz : log zeta = -(3/2)*log 3 := by
  unfold zeta
  rw [log_div (by norm_num) (by positivity),log_one,log_sqrt (by norm_num),
    show (27:ℝ) = 3^3 by norm_num, log_pow]
  norm_num
  ring

set_option maxHeartbeats 800000 in
theorem one_cost {n j T h b m D v l : ℕ} (hn : 0 < n) (hl : l ≤ T) (hb : b ≤ h)
    (hj : n ≤ 4*j) (hk : 4*j ≤ 3*n) (hd : 3*D+T*h = n-j)
    (hv : 3*v+T*b+2 = m) (hm : |(m:ℝ)-ideal ((n-j:ℕ):ℝ)| ≤ 3/2)
    (hc : radius T h ≤ (n:ℝ)/200) :
    3*(Windows.ratio m (D+l*h) (v+l*b) : ℝ) ≤ (baseQ^(1/(3:ℝ)))^(n-j) *
      Real.sqrt (3*baseQ) * exp (cost n (radius T h)) * pointCost T h b l := by
  obtain ⟨⟨_,hdm⟩,hx,hy,hz,hw,ha,hr,hb',hw',hrz,hdz,hwz⟩ :=
    ranges hn hl hb hj hk hd hv hm hc
  have hdm' : v+l*b ≤ m := le_trans (Nat.add_le_add_left (Nat.mul_le_mul_right b hl) v) hdm
  have hle : v+l*b ≤ m+(D+l*h) := by omega
  have hp : (0:ℝ) < ↑(n-j:ℕ) := by exact_mod_cast (show 0 < n-j by omega)
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hdr : 3*(D:ℝ)+(T:ℝ)*h = ((n-j:ℕ):ℝ) := by exact_mod_cast hd
  have hvr : 3*(v:ℝ)+(T:ℝ)*b+2 = m := by exact_mod_cast hv
  have hrad : 3/2 ≤ radius T h := by
    unfold radius
    linarith [show (0:ℝ) ≤ (T:ℝ)*h by positivity]
  unfold pointCost tilt
  refine leave_log hle zpos qpos hp rfl rfl logz ?_ ?_ ?_
  · push_cast
    linarith only [hdr]
  · push_cast
    linarith only [hvr]
  · rw [factorial_ratio hle]
    have hsub : ((m+(D+l*h)-(v+l*b):ℕ):ℝ) =
        (m:ℝ)+((D+l*h:ℕ):ℝ)-((v+l*b:ℕ):ℝ) := by rw [Nat.cast_sub hle, Nat.cast_add]
    rw [← hsub]
    apply log_estimate hn' hrad hx hy hz hw ha hr hb'
    · rw [hsub]
      exact hw'
    · omega
    · ring
    · exact hm
    · exact hrz
    · exact hdz
    · rw [hsub]
      exact hwz

theorem equation15 {n j T h b m D v : ℕ} {F : Finset (Finset (Fin n))}
    (hu : ∀ A ∈ F, A.card = j) (hf : SunflowerFree 3 F)
    (hn : 0 < n) (hb : b ≤ h) (hj : n ≤ 4*j) (hk : 4*j ≤ 3*n)
    (hd : 3*D+T*h = n-j) (hv : 3*v+T*b+2 = m)
    (hm : |(m:ℝ)-ideal ((n-j:ℕ):ℝ)| ≤ 3/2) (hc : radius T h ≤ (n:ℝ)/200) :
    (F.card : ℝ) ≤ n.choose j * (baseQ^(1/(3:ℝ)))^(n-j) * coefficient n T h b := by
  obtain ⟨⟨hle,huv⟩,_⟩ := ranges hn (Nat.zero_le T) hb hj hk hd hv hm hc
  have h₁ := Windows.block_layer hu hf
    (show 3*D+T*h = Fintype.card (Fin n)-j by simpa using hd) hle huv hv.ge
  rw [Fintype.card_fin] at h₁
  have h₂ := (Rat.cast_le (K := ℝ)).mpr h₁
  rw [Rat.cast_mul, Rat.cast_mul, Rat.cast_div, Rat.cast_sum] at h₂
  push_cast at h₂
  have h₃ := sum_le_sum (s := range (T+1)) (fun l hl =>
    one_cost hn (Nat.le_of_lt_succ (mem_range.mp hl)) hb hj hk hd hv hm hc)
  rw [← mul_sum, ← mul_sum] at h₃
  refine h₂.trans ?_
  have hh := mul_le_mul_of_nonneg_left h₃
    (show 0 ≤ (n.choose j : ℝ) / ((T:ℝ)+1) by positivity)
  unfold coefficient
  push_cast
  convert hh using 1 <;> ring

#print axioms Scale.one_cost
#print axioms Scale.equation15
end Scale
