module

public import BinaryBook

@[expose] public section

namespace Growth.Binary

def meets (a b c : ℕ) := sf (skeleton a) (skeleton b) (skeleton c) ∧
  ∀ j, ∃ u ∈ letters (field a j), ∃ v ∈ letters (field b j), ∃ w ∈ letters (field c j),
    sf u v w

variable {a b c : ℕ}

lemma meets.rotate (h : meets a b c) : meets b c a := by
  refine ⟨sf_cycle h.1,fun j => ?_⟩
  obtain ⟨u,hu,v,hv,w,hw,hf⟩ := h.2 j
  exact ⟨v,hv,w,hw,u,hu,sf_cycle hf⟩

lemma meets.apply {A B C : List ℕ} (h : meets a b c)
    (ht : check A B C = true) (ha : a ∈ A) (hb : b ∈ B) (hc : c ∈ C) :
    a = b ∧ b = c := by
  have hm (j) : maybe (field a j) (field b j) (field c j) = true := by
    obtain ⟨u,hu,v,hv,w,hw,hf⟩ := h.2 j
    exact sound hu hv hw hf
  simp only [check,List.all_eq_true] at ht
  simpa [admit,hm,h.1] using ht a ha b hb c hc

theorem compare (ha : a ∈ book) (hb : b ∈ book) (hc : c ∈ book) (h : meets a b c) :
    a = b ∧ b = c := by
  have roll : ∀ {x y z : ℕ}, y = z ∧ z = x → x = y ∧ y = z :=
    fun he => ⟨(he.1.trans he.2).symm,he.1⟩
  simp only [book,List.mem_append] at ha hb hc
  rcases ha with ha|ha <;> rcases hb with hb|hb <;> rcases hc with hc|hc
  · exact h.apply all_usual ha hb hc
  · exact roll (roll (h.rotate.rotate.apply one_extra hc ha hb))
  · exact roll (h.rotate.apply one_extra hb hc ha)
  · exact roll (h.rotate.apply two_extra hb hc ha)
  · exact h.apply one_extra ha hb hc
  · exact roll (roll (h.rotate.rotate.apply two_extra hc ha hb))
  · exact h.apply two_extra ha hb hc
  exact h.apply all_extra ha hb hc

abbrev Index (k : ℕ) := Fin k × Fin 2

def kinds {k : ℕ} (a : Fin k → ℕ) (i : Index k) := field (a i.1) i.2

theorem align {k : ℕ} {a b c : Fin k → ℕ}
    (ha : a ∈ Walk.paths book 6 k false)
    (hb : b ∈ Walk.paths book 6 k false) (hc : c ∈ Walk.paths book 6 k false)
    (hi : ∀ i j, hit (plain (a i) j) (plain (b i) j) (plain (c i) j))
    (ho : hit (Walk.terminal k false a) (Walk.terminal k false b) (Walk.terminal k false c))
    (hf : ∀ i, ∃ u ∈ letters (kinds a i), ∃ v ∈ letters (kinds b i),
      ∃ w ∈ letters (kinds c i), sf u v w) :
    a = b ∧ b = c := by
  have h := Walk.flow ha hb hc (hit_diag _) ho (fun i => a i = b i ∧ b i = c i)
  have eq := h (by
    intro i h₁ h₂
    obtain ⟨ab,bc⟩ := compare (Walk.letters ha i) (Walk.letters hb i) (Walk.letters hc i)
      ⟨bare h₁ h₂ (hi i),fun j => hf (i,j)⟩
    rw [ab,bc]
    exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩)
  exact ⟨funext fun i => (eq.2.2 i).1,funext fun i => (eq.2.2 i).2⟩

end Growth.Binary
#print axioms Growth.Binary.align
