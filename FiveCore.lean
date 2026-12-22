module

public import FiveNumbers

@[expose] public section
open Finset Sunflower
noncomputable section
namespace Five

/-- A slot records the two separator degrees, the transversal number and
the number of points outside its upper endpoint. -/
structure Entry where
  u : ℕ
  d : ℕ
  c : ℕ
  l : ℕ

abbrev Row := Fin 3 → Entry

def value (p : ℝ) (a : Entry) : ℝ :=
  q^a.l * (z^a.u + β*z^a.d) / ((1+β)*p)

def charge (n : ℕ) : ℝ := if n = 0 then 0 else if n = 1 then 1 else 3

def adjusted (p : ℝ) (a : Entry) : ℝ :=
  value p a + 0.159 * (3*charge a.c - 1)

def total (p : ℝ) (r : Row) := ∑ i, adjusted p (r i)

/-- The first profile uses an extra upward degree. The second has no extra degree. -/
def weight (k : Bool) (c : ℕ) : ℝ :=
  if k then (if c = 0 then 1 else T/z)
  else (if c = 0 then U else 1)

def proxy (p : ℝ) (k : Bool) (a : Entry) : ℝ :=
  q^a.l * z^a.u / p * weight k a.c

def floorCube (k : Bool) : ℝ := if k then T else U^2

structure Ordinary (p : ℝ) (k : Bool) (r : Row) : Prop where
  exact_sum : total p r = ∑ i, value p (r i)
  lower : ∀ i, proxy p k (r i) ≤ value p (r i)
  product : floorCube k ≤ ∏ i, proxy p k (r i)
  bonus : k = true → ∀ i, proxy p false (r i) ≤ U * value p (r i)

def Classified (p : ℝ) (r : Row) : Prop :=
  3 * 0.841 ≤ total p r ∨ Ordinary p true r ∨ Ordinary p false r

lemma proxy_pos {p : ℝ} (hp : 0 < p) (k : Bool) (a : Entry) :
    0 < proxy p k a := by
  have := zpos
  have := qpos
  have := Tpos
  have := Upos
  unfold proxy weight
  split <;> split <;> positivity

/-- Cubing the target avoids auxiliary real roots in the local estimates. -/
lemma triple {w : Fin 3 → ℝ} (hw : ∀ i, 0 ≤ w i) {b : ℝ} (hb : 0 ≤ b)
    (h : b^3 ≤ ∏ i, w i) : 3*b ≤ ∑ i, w i := by
  have he := amgm_fin (k := 3) (by decide) w hw
  have hr := Real.rpow_le_rpow (by positivity) h (by positivity : (0:ℝ) ≤ 1 / (↑(3:ℕ) : ℝ))
  rw [one_div, Real.pow_rpow_inv_natCast hb (by decide : (3:ℕ) ≠ 0)] at hr
  norm_num at he hr
  linarith
end Five
