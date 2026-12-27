module

public import Relations

@[expose] public section

/- Independent codes and the union across distinguishable patterns. All
   cardinality targets are real, so partial blocks need only a fixed factor. -/
open Finset
namespace Growth

variable {I J K : Type}

def strong (F : Finset (I → ℕ)) : Prop :=
  ∀ x ∈ F, ∀ y ∈ F, ∀ z ∈ F, (∀ i, sf (x i) (y i) (z i)) → x = y ∧ y = z

def Pack (D : I → List ℕ) (b : ℝ) : Prop :=
  ∃ F : Finset (I → ℕ), (∀ x ∈ F, ∀ i, x i ∈ D i) ∧ strong F ∧ b ≤ F.card

def UnitPack (I : Type) (L : List ℕ) (b : ℝ) : Prop := Pack (fun _ : I => L) b

variable {D : I → List ℕ} {b c : ℝ}

lemma Pack.lower (hp : Pack D b) (h : c ≤ b) : Pack D c := by
  obtain ⟨F,hf,hu,hm⟩ := hp
  exact ⟨F,hf,hu,h.trans hm⟩

lemma Pack.larger (hp : Pack D b) {E : I → List ℕ} (h : ∀ i, ∀ a ∈ D i, a ∈ E i) :
    Pack E b := by
  obtain ⟨F,hf,hu,hm⟩ := hp
  exact ⟨F,fun _ hx i => h i _ (hf _ hx i),hu,hm⟩

lemma Pack.reindex (hp : Pack D b) (e : J ≃ I) : Pack (fun j => D (e j)) b := by
  classical
  obtain ⟨F,hf,hu,hm⟩ := hp
  let f := fun x : I → ℕ => x ∘ e
  have hf' : Function.Injective f := fun _ _ hh => funext fun i => by
    simpa [f] using congrFun hh (e.symm i)
  refine ⟨F.image f,?_,?_,by rwa [card_image_of_injective _ hf']⟩
  · intro y hy i
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
    exact hf _ hx _
  intro x hx y hy z hz h
  obtain ⟨a,ha,rfl⟩ := mem_image.mp hx
  obtain ⟨a',ha',rfl⟩ := mem_image.mp hy
  obtain ⟨a'',ha'',rfl⟩ := mem_image.mp hz
  obtain ⟨rfl,rfl⟩ := hu _ ha _ ha' _ ha'' fun i => by simpa [f] using h (e.symm i)
  exact ⟨rfl,rfl⟩

lemma Pack.split (p : I → Prop) [DecidablePred p]
    (hp : Pack (fun i : {i // p i} => D i) b)
    (hq : Pack (fun i : {i // ¬p i} => D i) c) (hb : 0 ≤ b) :
    Pack D (b*c) := by
  classical
  obtain ⟨F,hf,hu,hm⟩ := hp
  obtain ⟨G,hg,hv,hn⟩ := hq
  let f : (({i // p i} → ℕ) × ({i // ¬p i} → ℕ)) → I → ℕ :=
    fun w i => if h : p i then w.1 ⟨i,h⟩ else w.2 ⟨i,h⟩
  have f1 : ∀ w, ∀ i : {i // p i}, f w i = w.1 i :=
    fun w i => by simp [f,i.2]
  have f2 : ∀ w, ∀ i : {i // ¬p i}, f w i = w.2 i :=
    fun w i => by simp [f,i.2]
  have hfi : Function.Injective f := by
    intro x y hh
    exact Prod.ext (funext fun i => by rw [← f1 x,← f1 y,hh])
      (funext fun i => by rw [← f2 x,← f2 y,hh])
  refine ⟨(F ×ˢ G).image f,?_,?_,?_⟩
  · intro y hy i
    obtain ⟨w,hw,rfl⟩ := mem_image.mp hy
    obtain ⟨ha,hb'⟩ := mem_product.mp hw
    unfold f
    split
    · exact hf _ ha _
    · exact hg _ hb' _
  · intro x hx y hy z hz h
    obtain ⟨u,ha,rfl⟩ := mem_image.mp hx
    obtain ⟨v,hb',rfl⟩ := mem_image.mp hy
    obtain ⟨w,hc,rfl⟩ := mem_image.mp hz
    simp only [mem_product] at ha hb' hc
    obtain ⟨h1,h2⟩ := hu _ ha.1 _ hb'.1 _ hc.1 fun i => by
      simpa only [f1] using h i
    obtain ⟨h3,h4⟩ := hv _ ha.2 _ hb'.2 _ hc.2 fun i => by
      simpa only [f2] using h i
    exact ⟨congrArg f (Prod.ext h1 h3),congrArg f (Prod.ext h2 h4)⟩
  rw [card_image_of_injective _ hfi,card_product,Nat.cast_mul]
  exact mul_le_mul_of_nonneg_left hn hb |>.trans (mul_le_mul_of_nonneg_right hm (by positivity))

lemma Pack.direct [Fintype I] (hs : ∀ i, Alone (D i)) :
    Pack D (∏ i, ((D i).toFinset.card : ℝ)) := by
  classical
  refine ⟨Fintype.piFinset (fun i => (D i).toFinset),?_,?_,?_⟩
  · simpa only [Fintype.mem_piFinset,List.mem_toFinset] using
      (fun (_x : I → ℕ) (h : ∀ i, _x i ∈ D i) => h)
  · intro x hx y hy z hz h
    simp only [Fintype.mem_piFinset,List.mem_toFinset] at hx hy hz
    have ht := fun i => hs i _ (hx i) _ (hy i) _ (hz i) (h i)
    exact ⟨funext fun i => (ht i).1,funext fun i => (ht i).2⟩
  · rw [Fintype.card_piFinset,Nat.cast_prod]

/-- A set of patterns may be filled independently when a collision of three
    fillings forces equality of the patterns. -/
lemma Pack.outer {T : Type} (A : Finset T) (E : T → I → List ℕ) (w : T → ℝ)
    (hsub : ∀ a ∈ A, ∀ i, ∀ x ∈ E a i, x ∈ D i)
    (ht : ∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ A,
      (∀ i, ∃ x ∈ E a i, ∃ y ∈ E b i, ∃ z ∈ E c i, sf x y z) → a = b ∧ b = c)
    (hw : ∀ a ∈ A, Pack (E a) (w a)) :
    Pack D (∑ a ∈ A, w a) := by
  classical
  choose! F hm hu hb using hw
  have unique : ∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ A, ∀ x ∈ F a, ∀ y ∈ F b, ∀ z ∈ F c,
      (∀ i, sf (x i) (y i) (z i)) → a = b ∧ b = c :=
    fun a ha b hb' c hc x hx y hy z hz h => ht a ha b hb' c hc fun i =>
      ⟨x i,hm a ha _ hx i,y i,hm b hb' _ hy i,z i,hm c hc _ hz i,h i⟩
  have hd : (↑A : Set T).PairwiseDisjoint F := by
    intro a ha b hb' hne
    exact disjoint_left.mpr fun _ hx hy =>
      hne (unique a ha b hb' b hb' _ hx _ hy _ hy fun _ => sf_diag _).1
  refine ⟨A.biUnion F,?_,?_,?_⟩
  · intro x hx i
    obtain ⟨a,ha,h⟩ := mem_biUnion.mp hx
    exact hsub _ ha i _ (hm a ha x h i)
  · intro x hx y hy z hz h
    obtain ⟨a,ha,hx'⟩ := mem_biUnion.mp hx
    obtain ⟨b,hb',hy'⟩ := mem_biUnion.mp hy
    obtain ⟨c,hc,hz'⟩ := mem_biUnion.mp hz
    obtain ⟨rfl,rfl⟩ := unique a ha b hb' c hc x hx' y hy' z hz' h
    exact hu a ha x hx' y hy' z hz' h
  rw [card_biUnion hd,Nat.cast_sum]
  exact sum_le_sum hb

end Growth
#print axioms Growth.Pack.split
#print axioms Growth.Pack.outer
