module

public import Rail

@[expose] public section

/- A join hides the raw exit of the left component by setting the
   next input to its complement. -/
namespace Growth.Rail.Block
variable {I J : Type} {P Q R : Block I} {U V W : Block J}

def join (P : Block I) (U : Block J) : Block (I ⊕ J) where
  A := {x : P.A × U.A // U.src x.2 = !P.dst x.1}
  src x := P.src x.val.1
  dst x := U.dst x.val.2
  emit x := Sum.elim (P.emit x.val.1) (U.emit x.val.2)

theorem cut (hp : synced P Q R) (hu : synced U V W)
    {x : (join P U).A} {y : (join Q V).A} {z : (join R W).A}
    (h : linked (join P U) (join Q V) (join R W) x y z) :
    linked P Q R x.val.1 y.val.1 z.val.1 ∧ linked U V W x.val.2 y.val.2 z.val.2 := by
  have l : hit (P.dst x.val.1) (Q.dst y.val.1) (R.dst z.val.1) →
      linked P Q R x.val.1 y.val.1 z.val.1 :=
    fun a => ⟨h.1,a,fun i => h.2.2 (.inl i)⟩
  have r : linked U V W x.val.2 y.val.2 z.val.2 := by
    refine ⟨?_,h.2.1,fun i => h.2.2 (.inr i)⟩
    rw [x.property,y.property,z.property]
    by_cases hr : hit (P.dst x.val.1) (Q.dst y.val.1) (R.dst z.val.1)
    · obtain ⟨_,_,a,b⟩ := hp _ _ _ (l hr)
      rw [a,b]
      exact hit_diag _
    exact hit_iff _ _ _ hr
  obtain ⟨a,b,_⟩ := hu _ _ _ r
  rw [x.property,y.property] at a
  rw [y.property,z.property] at b
  exact ⟨l (by rw [Bool.not_inj a,Bool.not_inj b]; exact hit_diag _),r⟩

lemma synced.join (hp : synced P Q R) (hu : synced U V W) :
    synced (join P U) (join Q V) (join R W) := by
  intro x y z h
  obtain ⟨l,r⟩ := cut hp hu h
  obtain ⟨a,b,_⟩ := hp _ _ _ l
  exact ⟨a,b,(hu _ _ _ r).2.2⟩

lemma lock.join (hp : P.lock) (hu : U.lock) : (join P U).lock := by
  intro x y z h
  obtain ⟨l,r⟩ := cut hp.sync hu.sync h
  obtain ⟨a,b⟩ := hp _ _ _ l
  obtain ⟨c,d⟩ := hu _ _ _ r
  exact ⟨Subtype.ext (Prod.ext a c),Subtype.ext (Prod.ext b d)⟩

lemma apart.left (hp : apart P Q R) (hu : synced U V W) :
    apart (join P U) (join Q V) (join R W) :=
  fun _ _ _ h => hp _ _ _ (cut hp.sync hu h).1

lemma apart.right (hp : synced P Q R) (hu : apart U V W) :
    apart (join P U) (join Q V) (join R W) :=
  fun _ _ _ h => hu _ _ _ (cut hp hu.sync h).2

def alt (P Q : Block I) : Block I where
  A := P.A ⊕ Q.A
  src := Sum.elim P.src Q.src
  dst := Sum.elim P.dst Q.dst
  emit := Sum.elim P.emit Q.emit

lemma apart.alt (h : apart P Q R) {S : Block I} (j : apart S Q R) :
    apart (alt P S) Q R := by
  rintro (x|x) y z
  · exact h x y z
  exact j x y z

lemma lock.alt (hp : P.lock) (hq : Q.lock) (h : apart P P Q) (j : apart Q Q P) :
    (alt P Q).lock := by
  rintro (x|x) (y|y) (z|z) ht
  · obtain ⟨rfl,rfl⟩ := hp x y z ht
    exact ⟨rfl,rfl⟩
  · exact (h x y z ht).elim
  · exact (h.turn x y z ht).elim
  · exact (j.turn.turn x y z ht).elim
  · exact (h.turn.turn x y z ht).elim
  · exact (j.turn x y z ht).elim
  · exact (j x y z ht).elim
  obtain ⟨rfl,rfl⟩ := hq x y z ht
  exact ⟨rfl,rfl⟩

def pin (P : Block I) : Block I where
  A := {x : P.A // P.src x = true ∧ P.dst x = true}
  src x := P.src x.val
  dst x := P.dst x.val
  emit x := P.emit x.val

lemma lock.pin (h : P.lock) : P.pin.lock :=
  fun x y z ht => ⟨Subtype.ext (h x.val y.val z.val ht).1,Subtype.ext (h x.val y.val z.val ht).2⟩

lemma apart.pin (h : apart P Q R) : apart P.pin Q R := fun x => h x.val

lemma pin_sync (P Q : Block I) : synced P.pin P.pin Q := by
  have e : ∀ a, hit true true a → true = a := by decide
  intro x y z h
  have hi : hit (P.src x.val) (P.src y.val) (Q.src z) := h.1
  have ho : hit (P.dst x.val) (P.dst y.val) (Q.dst z) := h.2.1
  rw [x.property.1,y.property.1] at hi
  rw [x.property.2,y.property.2] at ho
  exact ⟨x.property.1.trans y.property.1.symm,y.property.1.trans (e _ hi),
    x.property.2.trans y.property.2.symm,y.property.2.trans (e _ ho)⟩

end Growth.Rail.Block
#print axioms Growth.Rail.Block.cut
