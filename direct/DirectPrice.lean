import LogRefinement

/- Independent rational checks on the logarithms of all Naslund reference prices.
The proposed c is accepted only after a finite inequality in the kernel.
A failed price check drops the row. The final kernel check requires cancellation. -/
namespace Shannon.Flower.Wide.DirectPrice
open Tangent Refinement

def H : ℕ := 2^80*scale*scale
def start (c : ℕ) := ((2^80-1)*scale+c)*scale
def safe (r c : ℕ) := decide (scale*H ≤ squarings (start c) H 80 * r)

lemma logcheck {r c : ℕ} (hr : 0 < r) (ok : safe r c = true) :
    (scale:ℝ) * (0 - Real.log ((r:ℝ)/scale)) ≤ (c:ℝ) - scale := by
  have h := squareLower (start c) H 80 (by decide +kernel)
  have hs := Price.scale_pos
  have hr' : (0:ℝ)<r := by exact_mod_cast hr
  have hh : (0:ℝ)<H := by norm_num [H,scale]
  have le : (scale:ℝ)/r ≤ (squarings (start c) H 80 : ℝ)/H := by
    rw [div_le_div_iff₀ hr' hh]
    exact_mod_cast of_decide_eq_true ok
  have eq : (2:ℝ)^80 * ((start c:ℝ)/H - 1) = ((c:ℝ)-scale)/scale := by
    norm_num [start,H,scale]
    ring
  rw [eq] at h
  have m := (Real.log_le_iff_le_exp (by positivity : (0:ℝ)<(scale:ℝ)/r)).mpr (le.trans h)
  rw [← inv_div,Real.log_inv] at m
  rw [zero_sub,mul_comm]
  exact (le_div_iff₀ hs).mp m

def pay (n c : ℕ) (p : Price) : Bill :=
  if p.ref == 0 then .zero else
  if safe p.ref c then ⟨n*scale,n*(p.fee+c),times n p.terms⟩ else .zero

lemma sound {x : ℕ → ℝ} (n c : ℕ) {p : Price} (h : Price.Valid x p 1) :
    (pay n c p).Sound x := by
  unfold pay
  split
  · exact Bill.sound_zero
  next he =>
    have hr := Nat.pos_of_ne_zero (show p.ref ≠ 0 by simpa using he)
    split
    next hc =>
      obtain ⟨z,hz,ez⟩ := h.2 hr
      rw [Real.log_one] at ez
      have b : (scale:ℝ) + z ≤ (p.fee:ℝ) + c := by
        linarith only [ez,logcheck hr hc]
      refine ⟨_,hz.times n,?_⟩
      simp only [Nat.cast_mul,Nat.cast_add]
      rw [← mul_add]
      exact mul_le_mul_of_nonneg_left b (by positivity)
    · exact Bill.sound_zero

def charge (q : Quote) (n c : ℕ) : Bill :=
  match q with
  | .idle => .zero
  | .amount p => pay n c p

variable {α : Type} (price : Book → α → Quote) (b : Book)

def batch : List ((ℕ × α) × ℕ) → Bill
  | [] => .zero
  | ((n,a),c)::l => (charge (price b a) n c).plus (batch l)

theorem check (good : ∀ (M : Panel b) a, M.L (price b a) 1)
    (l : List ((ℕ × α) × ℕ)) (t : Bill) (done : Subtotal.agrees (batch price b l) t) : Checked b t := by
  rw [← Subtotal.agrees_eq (a := batch price b l) done]
  clear done
  intro M
  induction l with
  | nil => exact Bill.sound_zero
  | cons v l ih =>
    obtain ⟨⟨n,a⟩,c⟩ := v
    refine Bill.Sound.plus ?_ ih
    have h := good M a
    cases eq : price b a with
    | idle => exact Bill.sound_zero
    | amount p => rw [eq] at h; exact sound n c h

end Shannon.Flower.Wide.DirectPrice
