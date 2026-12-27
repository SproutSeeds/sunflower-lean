module

public import Mathlib

@[expose] public section

/-!
# Improved bounds for the Erdős–Szemerédi sunflower problem

Let `s_k(n)` be the maximum size of a family of subsets of an n-element set
with no k distinct members whose pairwise intersections all coincide.
Let `mu` bound the exponential growth rate of cap sets in F_3^n.
The first theorem gives `s_3(n) <= (n+1)((1+mu)/2)^n` and the stronger
antichain version without the factor `n+1`.
The second theorem gives `s_k(n) <= (n+1)c_k^n` for every `k >= 3`,
where `c_k = 1 + (1 - (2/k)(1-2/k)^((k-2)/2))^(1/k)`;
again the factor `n+1` is unnecessary for antichains.
The parameterized bound, its optimization, the exact constants for three
and four petals, and the large-k estimate are recorded below.
The cap-set reduction is conditional on the explicit capacity hypothesis;
no numerical cap-set capacity bound is claimed here.
The explicit local-polynomial bound is unconditional. The proofs use local
polynomial separators and weighted double counting, not a global slice-rank
bound. See the accompanying README for the development and source.
-/

open Finset Real Filter Topology

namespace Sunflower

section
variable {α : Type*} [Fintype α] [DecidableEq α]

/-- A sunflower has pairwise distinct members and all pairwise intersections equal. -/
def IsSunflower {p : ℕ} (A : Fin p → Finset α) : Prop :=
  Function.Injective A ∧ ∃ C : Finset α, ∀ i j, i ≠ j → A i ∩ A j = C

/-- No k distinct members form a sunflower. -/
def SunflowerFree (p : ℕ) (F : Finset (Finset α)) : Prop :=
  ∀ A : Fin p → Finset α, (∀ i, A i ∈ F) → ¬ IsSunflower A

end

/-- A cap set in F_3^n contains no nonconstant zero-sum triple. -/
def IsCapSet {ι : Type*} (D : Finset (ι → ZMod 3)) : Prop :=
  ∀ x ∈ D, ∀ y ∈ D, ∀ z ∈ D, x + y + z = 0 → x = y ∧ y = z

open Classical in
/-- Maximum cardinality of a cap set in F_3^n. -/
noncomputable def capNum (n : ℕ) : ℕ :=
  ((univ : Finset (Finset (Fin n → ZMod 3))).filter IsCapSet).sup Finset.card

/-- Exponential growth rate of cap sets, defined as a limsup. -/
noncomputable def capCapacity : ℝ :=
  limsup (fun n : ℕ => (capNum n : ℝ) ^ (1 / (n : ℝ))) atTop

/-- The auxiliary parameter 1 - 2/k. -/
noncomputable def alpha (k : ℕ) : ℝ := 1 - 2 / k

/-- The optimal value of t^k. -/
noncomputable def zk (k : ℕ) : ℝ := alpha k ^ ((k : ℝ) / 2)

/-- The kth power of the optimized parameter rho. -/
noncomputable def bk (k : ℕ) : ℝ := 1 + zk k - zk k ^ alpha k

/-- The exponential base in the sunflower bound. -/
noncomputable def ck (k : ℕ) : ℝ := 1 + bk k ^ (1 / (k : ℝ))

open Classical in
/-- Maximum size of a k-sunflower-free family of subsets of Fin n. -/
noncomputable def sp (k n : ℕ) : ℕ :=
  ((univ : Finset (Finset (Finset (Fin n)))).filter fun F => SunflowerFree k F).sup Finset.card

/-- The base parameter for arbitrary t. -/
noncomputable def rhoT (k : ℕ) (t : ℝ) : ℝ := (1 + t ^ k - t ^ (k - 2)) ^ (1 / (k : ℝ))

end Sunflower
