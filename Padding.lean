module

public import Free

@[expose] public section

open Finset
namespace Growth

variable {I J : Type} [Fintype I] [Fintype J] {L : List ℕ} {b : ℝ}

lemma UnitPack.pad (h : UnitPack I L b)
    (hc : Fintype.card I ≤ Fintype.card J) {v : ℕ} (hv : v ∈ L) : UnitPack J L b := by
  classical
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hc
  obtain ⟨F,hm,hs,hb⟩ := h
  let f := fun x : I → ℕ => Function.extend e x (fun _ => v)
  have hf : ∀ x i, f x (e i) = x i := fun x i => e.injective.extend_apply x _ i
  have hin : Function.Injective f := by
    intro x y he
    exact funext fun i => by rw [← hf x i, ← hf y i, he]
  refine ⟨F.image f,?_,?_,by rwa [card_image_of_injective _ hin]⟩
  · intro y hy i
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
    by_cases hh : ∃ j, e j = i
    · obtain ⟨j,rfl⟩ := hh
      rw [hf]
      exact hm x hx j
    · rw [show f x i = v from Function.extend_apply' x (fun _ => v) i hh]
      exact hv
  intro x hx y hy z hz ht
  obtain ⟨a,ha,rfl⟩ := mem_image.mp hx
  obtain ⟨a',ha',rfl⟩ := mem_image.mp hy
  obtain ⟨a'',ha'',rfl⟩ := mem_image.mp hz
  obtain ⟨rfl,rfl⟩ := hs _ ha _ ha' _ ha'' fun i => by simpa only [hf] using ht (e i)
  exact ⟨rfl,rfl⟩

omit [Fintype I] in
lemma UnitPack.one {v : ℕ} (hv : v ∈ L) (hb : b ≤ 1) : UnitPack I L b := by
  refine ⟨{fun _ => v},?_,?_,by simpa using hb⟩
  · intro x hx i
    rw [mem_singleton.mp hx]
    exact hv
  · intro x hx y hy z hz _
    rw [mem_singleton.mp hx,mem_singleton.mp hy,mem_singleton.mp hz]
    exact ⟨rfl,rfl⟩

end Growth
#print axioms Growth.UnitPack.pad
