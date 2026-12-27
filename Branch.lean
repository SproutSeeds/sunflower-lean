module

public import Chances
public import Cosets

@[expose] public section

namespace Growth.Erase
open Finset
noncomputable section
open Classical
variable {n : ℕ}

def reward (w : V n) (s : ℕ) (H : Space n) :=
  flag (w ∉ H) * chance s (gap H)

lemma branch (w : V n) (H : Space n) (s : ℕ) :
    avg (fun v => reward w s (extend H v)) = reward w (s+1) H := by
  by_cases hw : w ∈ H
  · have h (v) : w ∈ extend H v := mem_extend.mpr (.inl hw)
    simp [reward,hw,h,avg_const]
  have h₀ := gap_pos hw
  obtain ⟨j,hj⟩ := Nat.exists_eq_succ_of_ne_zero h₀.ne'
  change gap H = j+1 at hj
  have one (v : V n) :
      reward w s (extend H v) = chance s j +
        (chance s (j+1)-chance s j) * flag (0 + v ∈ H) +
        (-chance s j) * flag (w + v ∈ H) := by
    by_cases hv : v ∈ H
    · have he : extend H v = H :=
        sup_eq_left.mpr ((Submodule.span_singleton_le_iff_mem v H).mpr hv)
      simp [reward, he,hj,hw,hv,no_overlap hw hv]
    by_cases hb : w+v ∈ H
    · have he : w ∈ extend H v := mem_extend.mpr (.inr hb)
      simp [reward,he,hv,hb]
    have he : w ∉ extend H v := by rw [mem_extend]; exact not_or_intro hw hb
    simp [reward,he,gap_extend hv,hj,hv,hb]
  rw [avg_congr one,avg_add,avg_add,avg_const,avg_mul,avg_mul,coset,coset,
    reward,on_flag hw,hj,chance_next]
  ring

end
end Growth.Erase
#print axioms Growth.Erase.branch
