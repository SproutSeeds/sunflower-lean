module

public import FiveDegrees
public import FiveTail
public import FiveGroup
public import FiveRows

@[expose] public section

/- From concrete intervals to a three by three array. An off-diagonal
   endpoint omits x, the diagonal endpoint includes it. -/
open Finset Sunflower Transfer
noncomputable section
namespace Five

def ρ := rhoT 3 t

lemma tlt : t < 1 := by nlinarith [tsq]
lemma ρpos : 0 < ρ := rhoT_pos (by decide) tpos.le tlt.le

lemma ρcube : ρ^3 = q := by
  have h : (rhoT 3 t)^3 = 1 + t^3 - t := by
    simpa using rhoT_pow (k := 3) (by decide) tpos.le tlt.le
  rw [ρ, h, q, ← show z = t^3 from rfl, z_eq]
  ring

lemma base_eq : 1 + ρ = ck 3 := by
  simpa [ρ, t, alpha] using rhoT_opt (k := 3) (by decide)

variable {α : Type*} [Fintype α] [DecidableEq α]

def scale (A S : Finset α) := (ρ^2)^(Fintype.card α - A.card) * t^(A.card - S.card)

omit [DecidableEq α] in
lemma scale_pos (A S : Finset α) : 0 < scale A S :=
  mul_pos (pow_pos (pow_pos ρpos _) _) (pow_pos tpos _)

def entry (F : Finset (Finset α)) (A S H : Finset α) : Entry :=
  ⟨up F A S H, dn F A S H, tau F A H, Fintype.card α - H.card⟩

def line (F : Finset (Finset α)) (A S : Finset α) (σ : α → Fin 3) : Row :=
  fun i => entry F A S (A ∪ part A σ i)

lemma scale_cube (F : Finset (Finset α)) (A S : Finset α) (σ : α → Fin 3) :
    (scale A S)^3 = q^(∑ i, (line F A S σ i).l) * z^(A.card - S.card) := by
  change (scale A S)^3 = q^(∑ i, (Fintype.card α - (A ∪ part A σ i).card)) * _
  rw [slot_facts, scale, mul_pow, ← ρcube, z, ← pow_mul, ← pow_mul, ← pow_mul,
    ← pow_mul, ← pow_mul]
  norm_num
  ring

/-- Every completion produces an actual partition of the same outside set. -/
lemma fill_grid (F : Finset (Finset α)) (A S : Finset α) (σ : α → Fin 3)
    (x : α) (hx : x ∉ A) : Grid (fun j => line F A S (Function.update σ x j)) := by
  let H := fun (j i : Fin 3) => A ∪ part A (Function.update σ x j) i
  have off (i j : Fin 3) (h : i ≠ j) : x ∉ H j i := by
    simp [H, part, hx, Ne.symm h]
  have on (i j : Fin 3) (h : i ≠ j) : H i i = insert x (H j i) := by
    ext a
    by_cases e : a = x
    · simp [H, part, e, hx]
    · simp [H, part, e]
  constructor
  · intro i j k hj hk
    have he : H j i = H k i := by
      ext a
      by_cases e : a = x
      · rw [e]; simp only [off i j hj, off i k hk]
      · simp [H, part, Function.update_of_ne e]
    exact congrArg (entry F A S) he
  · intro i j hij
    change Fintype.card α - (H j i).card = Fintype.card α - (H i i).card + 1
    have hl := card_le_univ (H i i)
    rw [on i j hij, card_insert_of_notMem (off i j hij)] at hl ⊢
    omega
  · intro i j hij he
    change tau F A (H j i) = 0
    change tau F A (H i i) = 0 at he
    rw [on i j hij] at he
    exact Nat.eq_zero_of_le_zero ((cost_le (subset_insert x (H j i))).trans_eq he)

lemma assignments {F : Finset (Finset α)} (hF : SunflowerFree 3 F)
    {A S : Finset α} (hA : A ∈ F) (hSA : S ⊆ A)
    (σ : α → Fin 3) (x : α) (hx : x ∉ A) :
    9 * (4/5:ℝ) ≤ ∑ j : Fin 3, ∑ i : Fin 3,
      adjusted (scale A S) (entry F A S (A ∪ part A (Function.update σ x j) i)) := by
  refine grouped (scale_pos A S) (fill_grid F A S σ x hx) ?_
  exact fun j => classify (scale_pos A S)
    (scale_cube F A S (Function.update σ x j)) (budget hF hA hSA _)

/-- The outside set may be empty. In that case every slot is the same
    interval and no proper extension can occur. -/
lemma full_ground {F : Finset (Finset α)} (hF : SunflowerFree 3 F)
    {A S : Finset α} (hA : A ∈ F) (hSA : S ⊆ A) (he : A = univ) :
    (4/5:ℝ) ≤ adjusted (scale A S) (entry F A S A) := by
  let σ : α → Fin 3 := fun _ => 0
  have hall (i : Fin 3) : A ∪ part A σ i = A := by
    exact union_eq_left.mpr (by rw [he]; exact subset_univ _)
  have hem : tau F A A = 0 := by
    have hb : Blocks F A A ∅ := ⟨by simp, fun _ _ h h' => (h.not_ge h').elim⟩
    simpa using cover_bound hb
  have hc : ∀ i, (line F A S σ i).c = 0 := by simp only [line, entry, hall, hem, implies_true]
  have h := empty_row (scale_pos A S) (scale_cube F A S σ) (budget hF hA hSA σ) hc
  simp only [total, line, hall, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at h
  push_cast at h
  linarith
end Five
