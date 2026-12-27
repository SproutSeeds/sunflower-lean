module

public import ArcRate

@[expose] public section

/- The remaining sixteen arcs. Those pointing to the reserved star
   are free. Color the others by the perfect matchings of K₄. -/
open Finset Sunflower
namespace Growth.NestArcs

def free := [584,140,656,84]
def inner := [328,138,145,112,832,134,641,100,776,14,529,52]
def all := free ++ inner

def tri (i : ZMod 3) : List ℕ :=
  if i = 0 then [328,138,145,112] else if i = 1 then [832,134,641,100] else [776,14,529,52]

private lemma paint_cap {n : ℕ} {D : Finset (Fin n → ZMod 3)} (hc : IsCapSet D) :
    UnitPack (Fin n) inner ((D.card:ℝ)*4^n) := by
  have sub : ∀ v, ∀ x ∈ tri v, x ∈ inner := by decide +kernel
  have names : ∀ v, (tri v).toFinset.card = 4 := by decide +kernel
  have flat : ∀ v, Alone (tri v) := by
    have h : ∀ v, test (tri v) (tri v) (tri v) true = true := by decide +kernel
    exact fun v => alone_of (h v)
  have colors : ∀ a b c : ZMod 3, ∀ x ∈ tri a, ∀ y ∈ tri b, ∀ z ∈ tri c,
      sf x y z → a+b+c = 0 := by decide +kernel
  have hw : (D.card:ℝ)*4^n = ∑ _ ∈ D, (4:ℝ)^n := by simp
  rw [hw]
  refine Pack.outer D (fun a i => tri (a i)) (fun _ => (4:ℝ)^n)
    (fun _ _ _ => sub _) ?_ ?_
  · intro a ha b hb c hc' h
    apply hc a ha b hb c hc'
    funext i
    obtain ⟨x,hx,y,hy,z,hz,hf⟩ := h i
    exact colors _ _ _ x hx y hy z hz hf
  intro a _
  simpa only [names,Nat.cast_ofNat,prod_const,card_univ,Fintype.card_fin] using
    Pack.direct (D := fun i => tri (a i)) (fun _ => flat _)

theorem number : Price all (129086502531940/10000000000000) := by
  let v := (4454325126597/2000000000000:ℝ)
  have hv : 0 < v := by norm_num [v]
  have he : Price inner (4*v) := by
    refine ⟨1/v^36, by positivity, fun I _ => ?_⟩
    obtain ⟨D,hD,hc⟩ := cap_witness (Fintype.card I)
    have hp := Pack.reindex (paint_cap hD) (Fintype.equivFin I)
    refine Pack.lower hp ?_
    rw [hc,mul_pow,one_div,←div_eq_inv_mul,div_le_iff₀ (by positivity)]
    have hh := mul_le_mul_of_nonneg_left (Cap.rate (Fintype.card I))
      (pow_nonneg (by norm_num : (0:ℝ) ≤ 4) (Fintype.card I))
    unfold v
    linarith only [hh]
  have ht : Price free 4 := by
    have hs : free.toFinset.card = 4 := by decide +kernel
    simpa only [hs,Nat.cast_ofNat] using Price.of_alone (alone_of (X := free) (by decide +kernel))
  have hz : Price all (4+4*v) := Price.add (apart_of (by decide +kernel))
    (apart_of (by decide +kernel)) ht he (by norm_num) (by positivity)
    (by decide +kernel) (by decide +kernel)
  convert hz using 1
  norm_num [v]

end Growth.NestArcs
#print axioms Growth.NestArcs.number
