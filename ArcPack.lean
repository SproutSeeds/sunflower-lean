module

public import ArcPaint

@[expose] public section

/- Combine a weighted ternary cap and one global word code on each color class.
   The loss in the latter is independent of the number of ternary slots. -/
open Finset
namespace Growth.Arc
open Cap

variable {I T : Type} [Fintype I]

abbrev domains (p : I → Pair) := Σ i, Fin (p i).dim

def mass (p : Pair) (x : ℕ) : ℕ := ∏ i : Fin p.dim, rate (digit x i)
def total (p : Pair) (b : Bool) : ℕ := ∑ x ∈ (p.labels b).toFinset, mass p x
noncomputable def worth (p : Pair) (b : Bool) : ℝ := (total p b:ℝ) / (scale:ℝ)^p.dim

lemma expand (p : Pair) (b : Bool) : worth p b =
    ∑ x ∈ (p.labels b).toFinset, ∏ i : Fin p.dim, fee (digit x i) := by
  simp only [worth,total,mass,fee,Nat.cast_sum,Nat.cast_prod,prod_div_distrib,
    prod_const,card_univ,Fintype.card_fin,sum_div]

theorem pack {c : ℝ} (hc : ∀ (J : Type) [Fintype J] (g : J → ZMod 3),
    Pack (fun j => list (g j)) (c * ∏ j, fee (g j)))
    (A : Finset T) (f : T → I → Bool) (p : I → Pair)
    (h : ∀ a ∈ A, ∀ b ∈ A, ∀ d ∈ A,
      (∀ i, hit (f a i) (f b i) (f d i)) → a = b ∧ b = d) :
    UnitPack (domains p) all (c * ∑ a ∈ A, ∏ i, worth (p i) (f a i)) := by
  classical
  let D (a : T) := Fintype.piFinset fun i => ((p i).labels (f a i)).toFinset
  let g (v : Σ _ : T, I → ℕ) (j : domains p) := digit (v.2 j.1) j.2
  have size : c * ∑ a ∈ A, ∏ i, worth (p i) (f a i) =
      ∑ v ∈ A.sigma D, c * ∏ j, fee (g v j) := by
    rw [sum_sigma,mul_sum]
    refine sum_congr rfl fun a _ => ?_
    simp only [expand,←mul_sum,Fintype.prod_sigma,g,D]
    rw [prod_univ_sum]
  rw [size]
  refine Pack.outer (A.sigma D) (fun v j => list (g v j)) (fun v => c * ∏ j, fee (g v j))
    (fun _ _ _ => contained _) ?_ (fun v _ => hc _ (g v))
  rintro ⟨a,u⟩ ha ⟨b,v⟩ hb ⟨d,w⟩ hd hs
  simp only [mem_sigma,D,Fintype.mem_piFinset,List.mem_toFinset] at ha hb hd
  have hl (i : I) : line (p i).dim (u i) (v i) (w i) := by
    intro j
    obtain ⟨x,hx,y,hy,z,hz,hf⟩ := hs ⟨i,j⟩
    exact sum_zero _ _ _ x hx y hy z hz hf
  obtain ⟨rfl,rfl⟩ := h a ha.1 b hb.1 d hd.1 fun i =>
    (p i).hit_of (ha.2 i) (hb.2 i) (hd.2 i) (hl i)
  have he := fun i => (p i).unique (ha.2 i) (hb.2 i) (hd.2 i) (hl i)
  have eu : u = v := funext fun i => (he i).1
  have ev : v = w := funext fun i => (he i).2
  rw [eu,ev]
  exact ⟨rfl,rfl⟩

end Growth.Arc
#print axioms Growth.Arc.pack
