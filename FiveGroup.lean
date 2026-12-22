module

public import FiveCombine
public import FiveColumns

@[expose] public section

open Finset
noncomputable section
namespace Five

/- Three assignments of the distinguished point. We use sums of the
   three entries in each row, so the target across rows is 9·4/5. -/
private lemma assemble (f : Fin 3 → ℝ) (a b : Fin 3 → Prop)
    (cl : ∀ j, 3 * 0.841 ≤ f j ∨ a j ∨ b j)
    (ha : ∀ j, a j → 3 * 0.796 ≤ f j) (hb : ∀ j, b j → 3 * 0.778 ≤ f j)
    (mix : ∀ i j, a i → b j → 3 * 0.88 ≤ f j)
    (pair : ∀ i j, i ≠ j → b i → b j → 3 * 1.57 ≤ f i + f j)
    (aa : (∀ i, a i) → 9*(4/5:ℝ) ≤ ∑ j, f j)
    (bb : (∀ i, b i) → 9*(4/5:ℝ) ≤ ∑ j, f j) :
    9*(4/5:ℝ) ≤ ∑ j, f j := by
  have single (i : Fin 3) : 3 * 0.778 ≤ f i := by
    rcases cl i with h|h|h
    · linarith
    · linarith [ha _ h]
    · exact hb _ h
  by_cases h : ∀ i, a i
  · exact aa h
  by_cases g : ∀ i, b i
  · exact bb g
  rw [Fin.sum_univ_three]
  by_cases ea : ∃ i, a i
  · obtain ⟨i,hi⟩ := ea
    have lower (j : Fin 3) : 3 * 0.796 ≤ f j := by
      rcases cl j with H|H|H
      · linarith
      · exact ha _ H
      · linarith [mix i j hi H]
    push Not at h
    obtain ⟨j,hj⟩ := h
    have high : 3 * 0.841 ≤ f j := by
      rcases cl j with H|H|H
      · exact H
      · contradiction
      · linarith [mix i j hi H]
    fin_cases j <;> norm_num at high <;>
      linarith only [high, lower 0, lower 1, lower 2]
  push Not at ea g
  obtain ⟨i,hi⟩ := g
  have high : 3 * 0.841 ≤ f i := ((cl i).resolve_right
    (fun he => he.elim (ea i) hi))
  have two (j k : Fin 3) (hne : j ≠ k) : 3 * 1.57 ≤ f j + f k := by
    rcases cl j with H|H|H
    · linarith only [H, single k]
    · exact (ea j H).elim
    rcases cl k with K|K|K
    · linarith only [K, single j]
    · exact (ea k K).elim
    · exact pair j k hne H K
  fin_cases i <;> norm_num at high <;>
    linarith only [high, two 0 1 (by decide), two 1 2 (by decide), two 0 2 (by decide)]

/-- With one point held out of a partition, the three possible additions
    give a local bound on the sum across all nine entries. -/
theorem grouped {r : Fin 3 → Row} {p : ℝ} (hp : 0 < p) (hg : Grid r)
    (hc : ∀ j, Classified p (r j)) :
    9 * (4/5:ℝ) ≤ ∑ j, total p (r j) := by
  refine assemble (fun j => total p (r j)) (fun j => Ordinary p true (r j))
    (fun j => Ordinary p false (r j)) hc (fun _ h => ordinary_floor hp h)
    (fun _ h => ordinary_floor hp h) ?_ ?_ (columns hp hg) (columns hp hg)
  · intro i j hi hj
    obtain ⟨k,hki,hkj⟩ : ∃ k : Fin 3, k ≠ i ∧ k ≠ j := by
      exact (by decide : ∀ a b : Fin 3, ∃ k : Fin 3, k ≠ a ∧ k ≠ b) i j
    exact mixed_floor hp hi hj k (hg.fixed k i j hki hkj)
  · intro i j hij hi hj
    exact pair_floor hp hi hj j (gridPair hp hg j i hij.symm)

end Five
