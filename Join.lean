module

public import Parity

@[expose] public section

open Finset
namespace Growth.Parity
noncomputable section
open Classical Tag
variable {L : List ℕ} {I J K : Type}

def glue (x : (I → ℕ) × (J → ℕ) × (K → ℕ)) : I ⊕ J ⊕ K → ℕ :=
  Sum.elim x.1 (Sum.elim x.2.1 x.2.2)

private lemma glue_inj : Function.Injective (glue (I := I) (J := J) (K := K)) := by
  intro x y h
  exact Prod.ext (funext fun i => congrFun h (.inl i)) (Prod.ext
    (funext fun j => congrFun h (.inr (.inl j))) (funext fun k => congrFun h (.inr (.inr k))))

variable (u : Block L I) (v : Block L J) (w : Block L K)

def part (s : Shape) : Finset (I ⊕ J ⊕ K → ℕ) :=
  (u.words s.1 ×ˢ (v.words s.2.1 ×ˢ w.words s.2.2)).image glue

private lemma match_part {s t r : Shape} {x y z}
    (hx : x ∈ part u v w s) (hy : y ∈ part u v w t) (hz : z ∈ part u v w r)
    (hf : ∀ i, sf (x i) (y i) (z i)) :
    align s t r ∧ (s = t → t = r → x = y ∧ y = z) := by
  obtain ⟨p,hp,rfl⟩ := mem_image.mp hx
  obtain ⟨q,hq,rfl⟩ := mem_image.mp hy
  obtain ⟨d,hd,rfl⟩ := mem_image.mp hz
  simp only [mem_product] at hp hq hd
  obtain ⟨ha,ha'⟩ := u.sync _ _ _ _ hp.1 _ hq.1 _ hd.1 (fun i => hf (.inl i))
  obtain ⟨hb,hb'⟩ := v.sync _ _ _ _ hp.2.1 _ hq.2.1 _ hd.2.1 (fun j => hf (.inr (.inl j)))
  obtain ⟨hc,hc'⟩ := w.sync _ _ _ _ hp.2.2 _ hq.2.2 _ hd.2.2 (fun k => hf (.inr (.inr k)))
  refine ⟨⟨ha,hb,hc⟩,?_⟩
  rintro rfl rfl
  obtain ⟨ha₁,ha₂⟩ := ha' rfl rfl
  obtain ⟨hb₁,hb₂⟩ := hb' rfl rfl
  obtain ⟨hc₁,hc₂⟩ := hc' rfl rfl
  exact ⟨congrArg glue (Prod.ext ha₁ (Prod.ext hb₁ hc₁)),
    congrArg glue (Prod.ext ha₂ (Prod.ext hb₂ hc₂))⟩

def join : Block L (I ⊕ J ⊕ K) where
  words a := (split a).toFinset.biUnion (part u v w)
  allowed := by
    intro a x hx i
    obtain ⟨s,_,hs⟩ := mem_biUnion.mp hx
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hs
    simp only [mem_product] at hp
    rcases i with i | j | k
    · exact u.allowed _ _ hp.1 i
    · exact v.allowed _ _ hp.2.1 j
    · exact w.allowed _ _ hp.2.2 k
  sync := by
    intro a b c x hx y hy z hz hf
    obtain ⟨s,hs,hx'⟩ := mem_biUnion.mp hx
    obtain ⟨t,ht,hy'⟩ := mem_biUnion.mp hy
    obtain ⟨r,hr,hz'⟩ := mem_biUnion.mp hz
    obtain ⟨hu,he⟩ := match_part u v w hx' hy' hz' hf
    obtain ⟨ho,hf'⟩ := compatible a b c s (List.mem_toFinset.mp hs) t
      (List.mem_toFinset.mp ht) r (List.mem_toFinset.mp hr) hu
    exact ⟨ho,fun hab hbc => he (hf' hab hbc).1 (hf' hab hbc).2⟩

theorem count_join : count (join u v w) = step (count u) (count v) (count w) := by
  funext a
  have hd : (↑(split a).toFinset : Set Shape).PairwiseDisjoint (part u v w) := by
    intro s hs t ht hn
    refine disjoint_left.mpr fun x hx hy => hn ?_
    have h := (match_part u v w hx hy hy fun _ => sf_diag _).1
    exact ((compatible a a a s (List.mem_toFinset.mp hs) t (List.mem_toFinset.mp ht)
      t (List.mem_toFinset.mp ht) h).2 rfl rfl).1
  have hn : (split a).Nodup := by cases a <;> decide +kernel
  change ((split a).toFinset.biUnion (part u v w)).card = _
  rw [card_biUnion hd,List.sum_toFinset _ hn]
  simp only [step,part,card_image_of_injective _ glue_inj,card_product,count]

def nullBlock (L : List ℕ) : Block L Empty where
  words a := if a = even then {Empty.elim} else ∅
  allowed _ _ _ i := i.elim
  sync := by
    intro a b c x hx y hy z hz _
    have h : ∀ a : Tag, ∀ x ∈ (if a = even then ({Empty.elim} : Finset (Empty → ℕ)) else ∅),
        a = even := by
      intro a x h
      by_contra hn
      simp [hn] at h
    rw [h a x hx,h b y hy,h c z hz]
    exact ⟨by decide,fun _ _ => ⟨funext (fun i => i.elim),funext (fun i => i.elim)⟩⟩

theorem count_null (L : List ℕ) : count (nullBlock L) = tally 1 0 0 := by
  funext t
  cases t <;> simp [count,nullBlock,tally]

end
end Growth.Parity
#print axioms Growth.Parity.join
#print axioms Growth.Parity.count_join
