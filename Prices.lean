module

public import Tiles
public import Outer
public import Rainbow

@[expose] public section

namespace Growth.Marker
open Parity

set_option maxRecDepth 2500

theorem priceA : Price data (45099953023462/1000000000000) := by
  have ht : ∀ a, Walk.pass bookA 20 (w costA)
      (vec 140584217533566) 1 45099953023462 1000000000000 52 a := by decide +kernel
  have h := block_price tileA (z := 291) (by decide +kernel)
    (by decide +kernel) (by decide) validA (by decide +kernel)
    (by decide) (by decide) (by decide) (by decide) ht
  push_cast at h
  exact h

theorem priceB : Price combo (79991272949669/1000000000000) := by
  have ht : ∀ a, Walk.pass bookB 20 (w costB)
      (vec 140881811379685) 1 79991272949669 1000000000000 68 a := by decide +kernel
  have h := block_price tileB (z := 291) (by decide +kernel)
    (by decide +kernel) (by decide) validB (by decide +kernel)
    (by decide) (by decide) (by decide) (by decide) ht
  push_cast at h
  exact h

theorem p_number : Price PL (73099953023462/1000000000000) := by
  have hi : Price idle 28 := by
    have hc : idle.toFinset.card = 28 := by decide +kernel
    simpa [hc] using Price.of_alone (alone_of (X := idle) (by decide +kernel))
  have hp := Price.add (L := PL) (separate (d := 10) (by decide +kernel))
    (separate (d := 10) (by decide +kernel)) hi priceA
    (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel)
  convert hp using 1
  norm_num

theorem b_number : Price BL (84382302226888/1000000000000) := by
  have hp := Price.add (L := BL) (separate (d := 11) (by decide +kernel))
    (separate (d := 11) (by decide +kernel)) edge_number priceB
    (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel)
  convert hp using 1
  norm_num

end Growth.Marker
#print axioms Growth.Marker.p_number
#print axioms Growth.Marker.b_number
