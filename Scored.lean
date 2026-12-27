module

public import Bundle

@[expose] public section

/- A weighted selection indexed by a finite message set. The conclusion on
   three messages includes repetitions, so it enforces injectivity as well. -/
open Finset
namespace Growth

abbrev Test (X : Type) := X → X → X → Prop
def scored {X I : Type} [Fintype I] (R : Test X) (w : X → ℝ)
    (L : I → X → Prop) (r : ℝ) : Prop :=
  ∃ T : Type, ∃ _ : Fintype T, ∃ f : T → I → X,
    (∀ a i, L i (f a i)) ∧
    (∀ a b c, (∀ i, R (f a i) (f b i) (f c i)) → a = b ∧ b = c) ∧
    r ≤ ∑ a, ∏ i, w (f a i)

variable {X I J : Type} [Fintype I] [Fintype J]
  {R : Test X} {w : X → ℝ} {L : I → X → Prop} {p q : ℝ}

lemma scored.lower (h : scored R w L p) (hp : q ≤ p) : scored R w L q := by
  obtain ⟨T,iT,f,hf,hs,he⟩ := h
  exact ⟨T,iT,f,hf,hs,hp.trans he⟩

lemma scored.reindex (h : scored R w L p) (e : J ≃ I) :
    scored R w (fun j => L (e j)) p := by
  obtain ⟨T,iT,f,hf,hs,he⟩ := h
  refine ⟨T,iT,fun a j => f a (e j),fun a j => hf a _,?_,?_⟩
  · intro a b c ht
    exact hs a b c fun i => by simpa using ht (e.symm i)
  exact he.trans (le_of_eq (sum_congr rfl fun a _ =>
    (e.prod_comp (fun i => w (f a i))).symm))

theorem scored.split (P : I → Prop) [DecidablePred P]
    (s : scored R w (fun i : {i // P i} => L i) p)
    (t : scored R w (fun i : {i // ¬P i} => L i) q)
    (hp : 0 ≤ p) (hq : 0 ≤ q) : scored R w L (p*q) := by
  obtain ⟨U,iU,f,hf,hs,he⟩ := s
  obtain ⟨V,iV,g,hg,ht,hd⟩ := t
  let F (x : U × V) (i : I) := if h : P i then f x.1 ⟨i,h⟩ else g x.2 ⟨i,h⟩
  have h₁ (x) (i : {i // P i}) : F x i = f x.1 i := by simp [F,i.2]
  have h₂ (x) (i : {i // ¬P i}) : F x i = g x.2 i := by simp [F,i.2]
  refine ⟨U × V,inferInstance,F,?_,?_,?_⟩
  · intro x i
    unfold F
    split <;> rename_i h
    · exact hf _ ⟨i,h⟩
    · exact hg _ ⟨i,h⟩
  · intro a b c h
    obtain ⟨a₁,b₁⟩ := hs a.1 b.1 c.1 fun i => by simpa only [h₁] using h i
    obtain ⟨a₂,b₂⟩ := ht a.2 b.2 c.2 fun i => by simpa only [h₂] using h i
    exact ⟨Prod.ext a₁ a₂,Prod.ext b₁ b₂⟩
  refine (mul_le_mul he hd hq (hp.trans he)).trans ?_
  rw [Fintype.sum_prod_type,sum_mul]
  apply le_of_eq
  refine sum_congr rfl fun a _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun b _ => ?_
  rw [←Fintype.prod_subtype_mul_prod_subtype P]
  simp only [h₁,h₂]

theorem scored.direct [DecidableEq I] (A : I → Finset X)
    (hl : ∀ i, ∀ a ∈ A i, L i a) (hr : ∀ i, ∀ a ∈ A i, ∀ b ∈ A i, ∀ c ∈ A i,
      R a b c → a = b ∧ b = c) :
    scored R w L (∏ i, ∑ a ∈ A i, w a) := by
  classical
  refine ⟨∀ i, ↥(A i),inferInstance,fun x i => x i,fun x i => hl i _ (x i).2,?_,?_⟩
  · intro x y z h
    have he (i : I) := hr i _ (x i).2 _ (y i).2 _ (z i).2 (h i)
    exact ⟨funext fun i => Subtype.ext (he i).1,funext fun i => Subtype.ext (he i).2⟩
  rw [←Fintype.prod_sum (fun i (x : ↥(A i)) => w x)]
  apply le_of_eq
  refine prod_congr rfl fun i _ => ?_
  exact (sum_attach (A i) w).symm

end Growth
#print axioms Growth.scored.split
#print axioms Growth.scored.direct
