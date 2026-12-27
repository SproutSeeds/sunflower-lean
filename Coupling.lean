module

public import Alphabet
public import Walk

@[expose] public section

/- A token records the nominal hub and whether an R leaf was selected.
   The latter bit chooses the actual 7-bit hub at the mixed transition. -/
namespace Growth
open Walk

abbrev Token := ℕ × Bool

def tokens : List Token :=
  ((P ++ Q ++ S ++ B).map (fun a => (a,false))) ++
  ((R ++ B).map (fun a => (a,true)))

def face (t : Token) : ℕ :=
  if t.2 then match t.1 with
    | 113 => 125
    | 101 => 123
    | 89 => 119
    | 75 => 111
    | 71 => 95
    | h => h
  else t.1

def kind (t : Token) : Mode := if t.2 then .r else mode t.1
def token (a x : ℕ) : Token := (a,x.testBit 10)
def send (a x : ℕ) : ℕ := face (token a x)

theorem encodes : ∀ a ∈ hubs, ∀ x ∈ Growth.letters (mode a),
    token a x ∈ tokens ∧ x % 1024 ∈ plain (kind (token a x)) ∧ x < 2^11 := by
  decide +kernel

theorem preserves : ∀ t ∈ tokens, face t < 2^7 ∧
    enter 5 (face t) = enter 5 t.1 ∧ out (face t) = out t.1 := by
  decide +kernel

def agree (a b c : Token) : Prop :=
  enter 5 a.1 = enter 5 b.1 ∧ enter 5 b.1 = enter 5 c.1 ∧
  out a.1 = out b.1 ∧ out b.1 = out c.1 ∧
  mode a.1 = mode b.1 ∧ mode b.1 = mode c.1 ∧ hit a.2 b.2 c.2 ∧
  (a.2 = b.2 → b.2 = c.2 → a.1 = b.1 ∧ b.1 = c.1)

instance (a b c : Token) : Decidable (agree a b c) := by unfold agree; infer_instance

private def checkHubs : Bool :=
  tokens.all fun a => tokens.all fun b => tokens.all fun c =>
    ((face a ||| face b) &&& face c != face a &&& face b) ||
      blocked (kind a) (kind b) (kind c) || decide (agree a b c)

private theorem checked : checkHubs = true := by decide +kernel

theorem coupling {a b c x y z : ℕ} (ha : a ∈ hubs) (hb : b ∈ hubs) (hc : c ∈ hubs)
    (hx : x ∈ Growth.letters (mode a)) (hy : y ∈ Growth.letters (mode b))
    (hz : z ∈ Growth.letters (mode c)) (hf : sf (send a x) (send b y) (send c z))
    (hg : sf (x%1024) (y%1024) (z%1024)) :
    agree (token a x) (token b y) (token c z) := by
  have h := checked
  simp only [checkHubs,List.all_eq_true,Bool.or_eq_true,bne_iff_ne,decide_eq_true_eq] at h
  obtain ⟨ht,h₁,_⟩ := encodes a ha x hx
  obtain ⟨hu,h₂,_⟩ := encodes b hb y hy
  obtain ⟨hv,h₃,_⟩ := encodes c hc z hz
  rcases h _ ht _ hu _ hv with (he|he)|he
  · exact False.elim (he (sf_iff.mp hf))
  · exact False.elim (ban_apart he _ h₁ _ h₂ _ h₃ hg)
  · exact he

end Growth
#print axioms Growth.encodes
#print axioms Growth.preserves
#print axioms Growth.coupling
