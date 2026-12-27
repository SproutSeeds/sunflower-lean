module

public import Expand
public import Markers
public import Symbols
public import OuterTable

@[expose] public section

namespace Growth.Marker
open Parity

set_option maxRecDepth 3000
noncomputable section

theorem validA : Good bookA :=
  ⟨bookA_alone,by decide +kernel,by decide +kernel,by decide +kernel⟩

theorem validB : Good bookB :=
  ⟨bookB_alone,by decide +kernel,by decide +kernel,by decide +kernel⟩

def six {L} (u : Block L Unit) := join (pair u) (pair u) (pair u)

theorem size_A : count (six (single seedA)) =
    tally 5676156928 1580156928 4768920576 := by
  simp only [six,pair,count_join,count_single,count_null]
  funext t
  cases t <;> decide +kernel

theorem size_B : count (six (single seedB)) =
    tally 194703045440 30496555264 122210976768 := by
  simp only [six,pair,count_join,count_single,count_null]
  funext t
  cases t <;> decide +kernel

def wideA (j : Fin 10) := j.val = 0 ∨ j.val = 2
def shortB (j : Fin 10) := j.val = 0 ∨ j.val = 8
instance (j) : Decidable (wideA j) := by unfold wideA; infer_instance
instance (j) : Decidable (shortB j) := by unfold shortB; infer_instance

def unitA (j : Fin 10) : ℕ := if wideA j then 6 else 5
def unitB (j : Fin 10) : ℕ := if shortB j then 6 else 7

def costA (j : Fin 10) :=
  if wideA j then tally 5676156928 1580156928 4768920576
  else tally 133658112 31258112 94113024

def costB (j : Fin 10) :=
  if shortB j then tally 194703045440 30496555264 122210976768
  else tally 14858424563968 2707144290944 10856349281792

def tileA (j : Fin 10) : Layout data (unitA j) (costA j) := by
  unfold unitA costA
  split
  · exact ⟨_,inferInstance,six (single seedA),by simp,size_A⟩
  · exact ⟨_,inferInstance,five,by simp,size_five⟩

def tileB (j : Fin 10) : Layout combo (unitB j) (costB j) := by
  unfold unitB costB
  split
  · exact ⟨_,inferInstance,six (single seedB),by simp,size_B⟩
  · exact ⟨_,inferInstance,seven,by simp,size_seven⟩

end
end Growth.Marker

#print axioms Growth.Marker.tileA
#print axioms Growth.Marker.tileB
