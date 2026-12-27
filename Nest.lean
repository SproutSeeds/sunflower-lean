module

public import Tiles
public import Outer

@[expose] public section

/- Reserve the star 291 and its four outgoing arcs for a second, nested
   copy of the path construction. The twelve idle labels cost no parity. -/
namespace Growth.Nest
open Parity

def idle : List ℕ := [221,476,605,606,700,717,726,730,748,760,924,980]
def active : List ℕ :=
  [63,111,187,189,215,231,243,250,318,335,343,350,365,377,378,407,411,
   429,437,438,459,473,486,490,492,497,543,567,619,622,627,633,679,683,
   694,715,741,783,795,814,821,825,828,851,853,869,870,882,903,909,922,
   937,938,946,963,966,993,1008]
def special := [291]
def outgoing := [35,289,290,259]
def data := active ++ special ++ outgoing
def ordinary := Y ++ special ++ outgoing
def stars := [840,116,142,657]
set_option maxRecDepth 3200

theorem seed : Seed active special outgoing :=
  ⟨diagonal (d := 10) (by decide +kernel),alone_of (by decide +kernel),
    alone_of (by decide +kernel),separate (d := 10) (by decide +kernel),
    apart_of (by decide +kernel),separate (d := 10) (by decide +kernel),
    apart_of (by decide +kernel)⟩

noncomputable section
def ten :=
  let u := single seed
  let a := join u u u
  join a a (join u u (Marker.pair u))

def eleven :=
  let u := single seed
  let a := join u u (Marker.pair u)
  join (join u u u) a a

theorem size_ten : count ten = tally 436575042378766325 74541710921875076 298874091933667920 := by
  simp only [ten,Marker.pair,count_join,count_single,count_null]
  funext t
  cases t <;> decide +kernel

theorem size_eleven : count eleven =
    tally 25395894168890321926 4759994275847520733 19094344095391768956 := by
  simp only [eleven,Marker.pair,count_join,count_single,count_null]
  funext t
  cases t <;> decide +kernel

def wide (j : Fin 10) := j.val = 3 ∨ j.val = 8 ∨ j.val = 9
instance (j) : Decidable (wide j) := by unfold wide; infer_instance

def width (j : Fin 10) : ℕ := if wide j then 11 else 10
def cost (j : Fin 10) :=
  if wide j then tally 25395894168890321926 4759994275847520733 19094344095391768956
  else tally 436575042378766325 74541710921875076 298874091933667920

def tile (j : Fin 10) : Layout data (width j) (cost j) := by
  unfold width cost
  split
  · exact ⟨_,inferInstance,eleven,by simp,size_eleven⟩
  · exact ⟨_,inferInstance,ten,by simp,size_ten⟩
end

theorem walk_price : Price data (59982484692231/1000000000000) := by
  have ht : ∀ a, Walk.pass bookA 20 (w cost)
      (vec 140653619123199) 1 59982484692231 1000000000000 103 a := by decide +kernel
  have h := block_price tile (z := 291) (by decide +kernel)
    (by decide +kernel) (by decide) Marker.validA (by decide +kernel)
    (by decide) (by decide) (by decide) (by decide) ht
  push_cast at h
  exact h

theorem number : Price ordinary (719824846922310/10000000000000) := by
  have hi : Price idle 12 := by
    have hc : idle.toFinset.card = 12 := by decide +kernel
    simpa [hc] using Price.of_alone (alone_of (X := idle) (by decide +kernel))
  have hp := Price.add (L := ordinary) (separate (d := 10) (by decide +kernel))
    (separate (d := 10) (by decide +kernel)) hi walk_price
    (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel)
  convert hp using 1
  norm_num

end Growth.Nest
#print axioms Growth.Nest.walk_price
#print axioms Growth.Nest.number
