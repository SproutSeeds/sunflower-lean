module

public import EraseTest

@[expose] public section

open Finset
namespace Growth.Erase

variable {I : Type} [DecidableEq I] {x y z : Word I} {G : ℕ → Rule I} {s : ℕ}

private lemma empty_case (hx : accept G s x) (hy : accept G s y)
    (hz : accept G s z) (ab : x.1 ≠ y.1) (ac : x.1 ≠ z.1) (bc : y.1 ≠ z.1)
    (h : contact x y z) (h₀ : y.1 ∉ x.2) (h₁ : z.1 ∉ x.2) (h₂ : x.1 ∈ y.2) :
    False := by
  obtain ⟨ha,d,hd,hd',ux⟩ := hx
  obtain ⟨hb,e,he,he',uy⟩ := hy
  obtain ⟨hc,f,hf,hf',uz⟩ := hz
  have ea := h.at_mark ab ac
  have eb := h.cycle.at_mark bc ab.symm
  have ec := h.cycle.cycle.at_mark ac.symm bc.symm
  have eqy : y.2 = insert x.1 (insert z.1 x.2) := by
    ext i
    simp only [mem_insert]
    by_cases hi : i = x.1 ∨ i = y.1 ∨ i = z.1
    · grind
    have hh := h.away (j := i) (by grind) (by grind) (by grind)
    grind
  have eqz : z.2 = insert y.1 x.2 := by
    ext i
    simp only [mem_insert]
    by_cases hi : i = x.1 ∨ i = y.1 ∨ i = z.1
    · grind
    have hh := h.cycle.cycle.away (j := i) (by grind) (by grind) (by grind)
    grind
  have sz : z.2.card = x.2.card+1 := by rw [eqz,card_insert_of_notMem h₀]
  have sy : y.2.card = x.2.card+2 := by
    rw [eqy,card_insert_of_notMem (by simp [ac,ha]),card_insert_of_notMem h₁]
  obtain rfl := same hd hf hd' hf' (by omega) (by omega)
  obtain rfl := same hd he hf' he' (by omega) (by omega)
  exact (G d).stop _ _ _ _ ux uy (by
    rw [eqy]
    exact (subset_insert z.1 x.2).trans (subset_insert _ _)) h₂

private lemma cycle_case (hx : accept G s x) (hy : accept G s y)
    (hz : accept G s z) (ab : x.1 ≠ y.1) (ac : x.1 ≠ z.1) (bc : y.1 ≠ z.1)
    (h : contact x y z) (h₀ : y.1 ∈ x.2) (h₁ : z.1 ∈ y.2) (h₂ : x.1 ∈ z.2) :
    False := by
  obtain ⟨ha,d,hd,hd',ux⟩ := hx
  obtain ⟨hb,e,he,he',uy⟩ := hy
  obtain ⟨hc,f,hf,hf',uz⟩ := hz
  have ea := h.at_mark ab ac
  have eb := h.cycle.at_mark bc ab.symm
  have ec := h.cycle.cycle.at_mark ac.symm bc.symm
  let C := x.2.erase y.1
  have a : x.1 ∉ C := by simp [C,ha]
  have b : y.1 ∉ C := by simp [C]
  have c : z.1 ∉ C := by simp [C]; grind
  have eqx : x.2 = insert y.1 C := (insert_erase h₀).symm
  have eqy : y.2 = insert z.1 C := by
    ext i
    simp only [C,mem_insert,mem_erase]
    by_cases hi : i = x.1 ∨ i = y.1 ∨ i = z.1
    · grind
    have hh := h.away (j := i) (by grind) (by grind) (by grind)
    grind
  have eqz : z.2 = insert x.1 C := by
    ext i
    simp only [C,mem_insert,mem_erase]
    by_cases hi : i = x.1 ∨ i = y.1 ∨ i = z.1
    · grind
    have hh := h.cycle.cycle.away (j := i) (by grind) (by grind) (by grind)
    grind
  rw [eqx,card_insert_of_notMem b] at hd'
  rw [eqy,card_insert_of_notMem c] at he'
  rw [eqz,card_insert_of_notMem a] at hf'
  obtain rfl := same hd he hd' he' (by omega) (by omega)
  obtain rfl := same hd hf hd' hf' (by omega) (by omega)
  rw [eqx] at ux
  rw [eqy] at uy
  rw [eqz] at uz
  exact (G d).triangle _ _ _ _ ux uy uz

theorem unique (hx : accept G s x) (hy : accept G s y)
    (hz : accept G s z) (h : contact x y z) : x = y ∧ y = z := by
  by_cases ab : x.1 = y.1
  · by_cases ac : x.1 = z.1
    · have bc := ab.symm.trans ac
      exact ⟨agree hx.1 hy.1 ab bc h, agree hy.1 hz.1 bc ac.symm h.cycle⟩
    exact (two hx hy hz ab ac h).elim
  have ab : x.1 ≠ y.1 := ab
  by_cases ac : x.1 = z.1
  · exact (two hx hz hy ac ab h.cycle.cycle.flip).elim
  by_cases bc : y.1 = z.1
  · exact (two hy hz hx bc ab.symm h.cycle).elim
  have ac : x.1 ≠ z.1 := ac
  have bc : y.1 ≠ z.1 := bc
  exfalso
  have a := h.at_mark ab ac
  have b := h.cycle.at_mark bc ab.symm
  have c := h.cycle.cycle.at_mark ac.symm bc.symm
  have h₀ := empty_case hx hy hz ab ac bc h
  have h₁ := empty_case hy hz hx bc ab.symm ac.symm h.cycle
  have h₂ := empty_case hz hx hy ac.symm bc.symm ab h.cycle.cycle
  have hv := h.cycle.cycle.flip
  have h₃ := empty_case hx hz hy ac ab bc.symm hv
  have h₄ := empty_case hz hy hx bc.symm ac.symm ab.symm hv.cycle
  have h₅ := empty_case hy hx hz ab.symm bc ac hv.cycle.cycle
  have h₆ := cycle_case hx hy hz ab ac bc h
  have h₇ := cycle_case hx hz hy ac ab bc.symm hv
  grind

end Growth.Erase
#print axioms Growth.Erase.unique
