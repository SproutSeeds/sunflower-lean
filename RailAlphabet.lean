module

public import RailPay

@[expose] public section

open Finset
namespace Growth.Rail
open Block Pick Binary

abbrev Row := ↥usual.toFinset

def flag (x : Row) (j : Fin 2) := x.val.testBit (j.val+1)
def mark (g a : Bool) := if a then fixed else if g then small else wide
def tile (g : Bool) (x : Row) : Tile :=
  ⟨Binary.plain x.val,fun j => mark g (flag x j)⟩

def plainBlock (g : Bool) : Block Unit where
  A := Row
  src x := Walk.enter 6 x.val
  dst x := Walk.out x.val
  emit x _ := tile g x

abbrev Erased := {q : Row × Fin 2 // flag q.1 q.2 = true}

def erase (x : Erased) : Tile :=
  ⟨Binary.plain x.val.1.val,fun j => if j = x.val.2 then hole else (tile true x.val.1).ports j⟩

def missing : Block Unit where
  A := Erased
  src x := Walk.enter 6 x.val.1.val
  dst x := Walk.out x.val.1.val
  emit x _ := erase x

lemma row_mem (x : Row) : x.val ∈ usual := List.mem_toFinset.mp x.property

lemma to_flag {x y z : Row}
    (hi : hit (Walk.enter 6 x.val) (Walk.enter 6 y.val) (Walk.enter 6 z.val))
    (ho : hit (Walk.out x.val) (Walk.out y.val) (Walk.out z.val))
    (hf : ∀ j, hit (Binary.plain x.val j) (Binary.plain y.val j) (Binary.plain z.val j))
    (hs : ∀ j, hit (flag x j) (flag y j) (flag z j)) : x = y ∧ y = z := by
  have hb : ∀ a ∈ usual, a < 256 := by decide +kernel
  have h := all_usual
  simp only [check,List.all_eq_true] at h
  specialize h _ (row_mem x) _ (row_mem y) _ (row_mem z)
  have hm : admit x.val y.val z.val = true := by
    simp only [admit,field,hb _ (row_mem x),hb _ (row_mem y),hb _ (row_mem z),ite_true]
    rw [Bool.and_eq_true]
    exact ⟨decide_eq_true (hs 0),decide_eq_true (hs 1)⟩
  have he : x.val = y.val ∧ y.val = z.val := by simpa [hm,Binary.bare hi ho hf] using h
  exact ⟨Subtype.ext he.1,Subtype.ext he.2⟩

set_option maxRecDepth 3500
lemma narrow (g a : Bool) : ∀ x ∈ fill (mark g a), x ∈ Binary.letters (.inl a) := by
  cases g <;> cases a <;> decide +kernel

lemma plain_hit {g u v a b c : Bool}
    (h : matchSlot (mark g a) (mark u b) (mark v c)) : hit a b c := by
  obtain ⟨x,hx,y,hy,z,hz,hf⟩ := h
  have hh := sound (narrow g a _ hx) (narrow u b _ hy) (narrow v c _ hz) hf
  exact of_decide_eq_true hh

lemma hole_hit {a b u v : Bool}
    (h : matchSlot hole (mark u a) (mark v b)) : a = false ∧ b = false := by
  obtain ⟨x,hx,y,hy,z,hz,hf⟩ := h
  have h0 : x ∈ Binary.letters (.inr 0) := hx
  have hh := sound h0 (narrow u a _ hy) (narrow v b _ hz) hf
  simpa [maybe] using hh

lemma no_hole (a b : Bool) : ¬ matchSlot hole (mark true a) (mark true b) := by
  rintro h
  obtain ⟨rfl,rfl⟩ := hole_hit h
  have hp : Growth.apart [0] (fill small) (fill small) :=
    separate (d := 10) (by decide +kernel)
  obtain ⟨x,hx,y,hy,z,hz,hf⟩ := h
  exact hp _ hx _ hy _ hz hf

theorem plain_eq (g u v : Bool) {x y z : Row}
    (h : linked (plainBlock g) (plainBlock u) (plainBlock v) x y z) :
    x = y ∧ y = z :=
  to_flag h.1 h.2.1 (h.2.2 ()).1 fun j =>
    plain_hit (g := g) (u := u) (v := v) ((h.2.2 ()).2 j)

lemma plain_lock (g : Bool) : (plainBlock g).lock := fun _ _ _ => plain_eq _ _ _

lemma plain_sync (g u v : Bool) : synced (plainBlock g) (plainBlock u) (plainBlock v) := by
  intro x y z h
  obtain ⟨h1,h2⟩ := plain_eq g u v h
  exact ⟨congrArg (fun x : Row => Walk.enter 6 x.val) h1,
    congrArg (fun x : Row => Walk.enter 6 x.val) h2,
    congrArg (fun x : Row => Walk.out x.val) h1,congrArg (fun x : Row => Walk.out x.val) h2⟩

theorem one (u v : Bool) : Block.apart missing (plainBlock u) (plainBlock v) := by
  intro x y z h
  have he : x.val.1 = y ∧ y = z := to_flag h.1 h.2.1 (h.2.2 ()).1 (by
    intro j
    have hx : matchSlot (if j = x.val.2 then hole else mark true (flag x.val.1 j))
        (mark u (flag y j)) (mark v (flag z j)) := (h.2.2 ()).2 j
    split at hx
    · subst j
      obtain ⟨h1,h2⟩ := hole_hit hx
      rw [x.property,h1,h2]
      decide
    exact plain_hit hx)
  have hh : matchSlot hole (mark u (flag y x.val.2)) (mark v (flag z x.val.2)) := by
    simpa only [erase,missing,plainBlock,tile,ite_true] using (h.2.2 ()).2 x.val.2
  exact Bool.noConfusion (x.property.symm.trans
    ((congrArg (fun w => flag w x.val.2) he.1).trans (hole_hit hh).1))

end Growth.Rail
#print axioms Growth.Rail.one
