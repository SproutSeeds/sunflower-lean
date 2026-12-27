module

public import Scored

@[expose] public section

open Finset
namespace Growth

variable {X I J : Type} [Fintype I] [Fintype J] {R : Test X} {w : X → ℝ}
  {L : I → X → Prop} {p q : ℝ}

theorem scored.outer {S : Type} (A : Finset S) (D : S → I → X → Prop) (g : S → ℝ)
    (hs : ∀ a ∈ A, ∀ i x, D a i x → L i x)
    (ht : ∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ A,
      (∀ i, ∃ x y z, D a i x ∧ D b i y ∧ D c i z ∧ R x y z) → a = b ∧ b = c)
    (hc : ∀ a ∈ A, scored R w (D a) (g a)) :
    scored R w L (∑ a ∈ A, g a) := by
  classical
  have hh : ∀ a : ↥A, scored R w (D a) (g a) := fun a => hc a a.2
  unfold scored at hh
  choose T iT f hf hu hv using hh
  refine ⟨Σ a,T a,inferInstance,fun x => f x.1 x.2,?_,?_,?_⟩
  · rintro ⟨a,u⟩ i
    exact hs a a.2 i _ (hf a u i)
  · rintro ⟨a,u⟩ ⟨b,v⟩ ⟨c,z⟩ h
    obtain ⟨ab,bc⟩ := ht a a.2 b b.2 c c.2 fun i =>
      ⟨_,_,_,hf a u i,hf b v i,hf c z i,h i⟩
    cases Subtype.ext ab
    cases Subtype.ext bc
    obtain ⟨rfl,rfl⟩ := hu a u v z h
    exact ⟨rfl,rfl⟩
  rw [←sum_attach A g,Fintype.sum_sigma]
  exact sum_le_sum fun a _ => hv a

theorem scored.power (h : scored R w L p) (hp : 0 ≤ p) :
    scored R w (fun i : J × I => L i.2) (p^Fintype.card J) := by
  classical
  obtain ⟨T,iT,f,hf,hs,he⟩ := h
  refine ⟨J → T,inferInstance,fun x i => f (x i.1) i.2,fun _ _ => hf _ _,?_,?_⟩
  · intro x y z ht
    have e (j : J) := hs (x j) (y j) (z j) fun i => ht (j,i)
    exact ⟨funext fun j => (e j).1,funext fun j => (e j).2⟩
  simp only [Fintype.prod_prod_type]
  rw [←Fintype.prod_sum (fun (_ : J) (x : T) => ∏ i, w (f x i)),prod_const,card_univ]
  exact pow_le_pow_left₀ hp he _

theorem scored.pair {D : J → X → Prop} (h : scored R w L p) (g : scored R w D q)
    (hp : 0 ≤ p) (hq : 0 ≤ q) :
    scored R w (Sum.elim L D) (p*q) := by
  obtain ⟨U,iU,f,hf,hs,he⟩ := h
  obtain ⟨V,iV,j,hj,ht,hd⟩ := g
  refine ⟨U × V,inferInstance,fun x => Sum.elim (f x.1) (j x.2),?_,?_,?_⟩
  · rintro u (i|i)
    · exact hf u.1 i
    · exact hj u.2 i
  · intro x y z h
    obtain ⟨xx,xy⟩ := hs x.1 y.1 z.1 fun i => h (.inl i)
    obtain ⟨yx,yy⟩ := ht x.2 y.2 z.2 fun i => h (.inr i)
    exact ⟨Prod.ext xx yx,Prod.ext xy yy⟩
  refine (mul_le_mul he hd hq (hp.trans he)).trans ?_
  rw [sum_mul,Fintype.sum_prod_type]
  apply le_of_eq
  refine sum_congr rfl fun a _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun b _ => ?_
  rw [Fintype.prod_sum_type]
  rfl

end Growth
#print axioms Growth.scored.outer
#print axioms Growth.scored.power
