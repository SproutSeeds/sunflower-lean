module

public import QuadPrice
public import Compose
public import Nest
public import NestArcs

@[expose] public section

/- At the aligned sequence of arc slots use one code, however many
   marked groups there are. All constants are paid once. -/
open Finset
namespace Growth.Four
open Parity Tag

def labels : Tag → List ℕ
  | even => Nest.ordinary
  | odd => Nest.stars
  | mark => NestArcs.all

def pool := Y ++ D ++ Sleaf ++ Arc.all

set_option maxRecDepth 3200
lemma subset_pool : ∀ a, ∀ x ∈ labels a, x ∈ pool := by decide +kernel

lemma maps {a b c : Tag} {x y z : ℕ} (hx : x ∈ labels a) (hy : y ∈ labels b)
    (hz : z ∈ labels c) (hf : sf x y z) : ok a b c := by
  have hh : ∀ i j k, ¬ok i j k → screen 10 (labels i) (labels j) (labels k) false = true := by
    decide +kernel
  exact of_not_not fun hn => separate (hh _ _ _ hn) _ hx _ hy _ hz hf

theorem fees : uniformCost labels price := by
  refine bundle (fun a => by unfold price scale; positivity) ?_
  intro a
  cases a with
  | even => exact Nest.number
  | odd =>
    have hc : Nest.stars.toFinset.card = 4 := by decide +kernel
    rw [show price odd = 4 by norm_num [price,token,scale]]
    simpa only [hc,labels,Nat.cast_ofNat] using
      Price.of_alone (alone_of (X := Nest.stars) (by decide +kernel))
  | mark => exact NestArcs.number

theorem realize {I : Type} [Fintype I] {L : I → Quad → Prop}
    {p c : ℝ} (hc : 0 < c)
    (h : ∀ (J : Type) [Fintype J] (g : J → Tag),
      Pack (fun i => labels (g i)) (c * ∏ i, price (g i)))
    (hs : scored fits value L p) :
    UnitPack (I × Fin 4) pool (c*p) := by
  classical
  obtain ⟨T,iT,f,_,ht,hw⟩ := hs
  let g (a : T) (i : I × Fin 4) := cells (f a i.1) i.2
  have hz (a : T) : (∏ j, value (f a j)) = ∏ i, price (g a i) := by
    rw [Fintype.prod_prod_type]
    exact prod_congr rfl fun j _ => quad_expand _
  refine Pack.lower (Pack.outer (D := fun _ : I × Fin 4 => pool) univ
    (fun a i => labels (g a i)) (fun a => c * ∏ i, price (g a i))
    (fun _ _ _ => subset_pool _) ?_ (fun a _ => h _ (g a))) ?_
  · intro a _ b _ d _ hf
    refine ht _ _ _ fun i => fits_of fun j => ?_
    obtain ⟨x,hx,y,hy,z,hz,h⟩ := hf (i,j)
    exact maps hx hy hz h
  rw [←mul_sum]
  exact mul_le_mul_of_nonneg_left (hw.trans (le_of_eq (sum_congr rfl fun a _ => hz a))) hc.le

end Growth.Four
#print axioms Growth.Four.fees
#print axioms Growth.Four.realize
