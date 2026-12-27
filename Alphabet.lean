module

public import Masks
public import Search

@[expose] public section

/- Real hub modes. The mode b denotes the five P hubs at transition 1 to 0.
   For those same slots a marked R leaf switches to the paired R hub. -/
namespace Growth

inductive Mode
  | p | q | r | s | both
  deriving DecidableEq, Fintype

def mode (h : ℕ) : Mode :=
  if h ∈ P then .p else if h ∈ Q then .q else if h ∈ R then .r
  else if h ∈ S then .s else .both

def letters : Mode → List ℕ
  | .p => PL
  | .q => Qleaf
  | .r => RL
  | .s => Sleaf
  | .both => BL

def plain : Mode → List ℕ
  | .p => PL
  | .q => Qleaf
  | .r => [52,84,134,140,145,656,14,100,112,138,641,529]
  | .s => Sleaf
  | .both => Y ++ D ++ X8

def ban : Mode → Mode → Mode → Bool
  | .p, .p, .r => true
  | .p, .p, .s => true
  | .p, .q, .q => true
  | .p, .q, .s => true
  | .p, .s, .s => true
  | .q, .q, .r => true
  | .q, .q, .s => true
  | .r, .s, .s => true
  | .s, .s, .both => true
  | .p, .s, .both => true
  | .q, .s, .both => true
  | .q, .q, .both => true
  | .s, .both, .both => true
  | _, _, _ => false

private theorem ppr : apart (plain .p) (plain .p) (plain .r) :=
  separate (d := 10) (by decide +kernel)

private theorem pps : apart (plain .p) (plain .p) (plain .s) :=
  separate (d := 10) (by decide +kernel)

private theorem pqq : apart (plain .p) (plain .q) (plain .q) :=
  separate (d := 10) (by decide +kernel)

private theorem pqs : apart (plain .p) (plain .q) (plain .s) :=
  separate (d := 10) (by decide +kernel)

private theorem pss : apart (plain .p) (plain .s) (plain .s) :=
  separate (d := 10) (by decide +kernel)

private theorem qqr : apart (plain .q) (plain .q) (plain .r) :=
  separate (d := 10) (by decide +kernel)

private theorem qqs : apart (plain .q) (plain .q) (plain .s) :=
  separate (d := 10) (by decide +kernel)

private theorem rss : apart (plain .r) (plain .s) (plain .s) :=
  separate (d := 10) (by decide +kernel)

private theorem ssb : apart (plain .s) (plain .s) (plain .both) :=
  separate (d := 10) (by decide +kernel)

private theorem psb : apart (plain .p) (plain .s) (plain .both) :=
  separate (d := 10) (by decide +kernel)

private theorem qsb : apart (plain .q) (plain .s) (plain .both) :=
  separate (d := 10) (by decide +kernel)

private theorem qqb : apart (plain .q) (plain .q) (plain .both) :=
  separate (d := 10) (by decide +kernel)

private theorem sbb : apart (plain .s) (plain .both) (plain .both) :=
  separate (d := 10) (by decide +kernel)

private theorem banned {a b c : Mode} (h : ban a b c = true) :
    apart (plain a) (plain b) (plain c) := by
  cases a <;> cases b <;> cases c <;> try contradiction
  all_goals first
    | exact ppr
    | exact pps
    | exact pqq
    | exact pqs
    | exact pss
    | exact qqr
    | exact qqs
    | exact rss
    | exact ssb
    | exact psb
    | exact qsb
    | exact qqb
    | exact sbb

def blocked (a b c : Mode) : Bool :=
  ban a b c || ban b c a || ban c a b || ban b a c || ban a c b || ban c b a

theorem ban_apart {a b c : Mode} (h : blocked a b c = true) :
    apart (plain a) (plain b) (plain c) := by
  simp only [blocked,Bool.or_eq_true] at h
  rcases h with ((((h|h)|h)|h)|h)|h
  · exact banned h
  · exact (banned h).cycle.cycle
  · exact (banned h).cycle
  · exact (banned h).flip
  · exact (banned h).cycle.cycle.flip
  · exact (banned h).cycle.flip

end Growth
#print axioms Growth.ban_apart
