module

public import Masks
public import Seed

@[expose] public section

/- A five-letter parity block in ordinary P slots and a seven-letter
   parity block for the combined P,R slots. -/
namespace Growth.Marker
open Parity

def idle : List ℕ :=
  [63,111,187,189,215,221,231,243,250,543,567,605,606,619,622,627,633,679,
   683,694,700,715,717,726,730,741,748,760]

def active : List ℕ :=
  [318,335,343,350,365,377,378,407,411,429,437,438,459,473,476,486,490,492,
   497,783,795,814,821,825,828,851,853,869,870,882,903,909,922,924,937,938,
   946,963,966,980,993,1008]

def mixed := Y ++ R0
def data := active ++ D ++ X6
def combo := mixed ++ D ++ X8

theorem seedA : Seed active D X6 :=
  ⟨diagonal (d := 10) (by decide +kernel),alone_of (by decide +kernel),
    alone_of (by decide +kernel),separate (d := 10) (by decide +kernel),
    apart_of (by decide +kernel),separate (d := 10) (by decide +kernel),
    apart_of (by decide +kernel)⟩

theorem seedB : Seed mixed D X8 :=
  ⟨diagonal (d := 11) (by decide +kernel),alone_of (by decide +kernel),
    alone_of (by decide +kernel),separate (d := 11) (by decide +kernel),
    apart_of (by decide +kernel),separate (d := 11) (by decide +kernel),
    apart_of (by decide +kernel)⟩

noncomputable section

def pair {L} (u : Block L Unit) := join u u (nullBlock L)

def five := let u := single seedA; join u (pair u) (pair u)
def seven := let u := single seedB; join (pair u) (pair u) (join u u u)

theorem size_five : count five = tally 133658112 31258112 94113024 := by
  simp only [five,pair,count_join,count_single,count_null]
  funext t
  cases t <;> decide +kernel

theorem size_seven : count seven = tally 14858424563968 2707144290944 10856349281792 := by
  simp only [seven,pair,count_join,count_single,count_null]
  funext t
  cases t <;> decide +kernel

end
end Growth.Marker
#print axioms Growth.Marker.size_five
#print axioms Growth.Marker.size_seven
