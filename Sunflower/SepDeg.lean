module

public import Sunflower.Definitions
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.Order.Antichain
public import Mathlib.Basic.Real.Basic

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.style.longLine false

/-!
# Sunflowers, intervals and separator degrees

This file contains the combinatorial and linear-algebraic part of the paper
"Improved bounds for the Erdős–Szemerédi sunflower problem":

* the definitions of sunflowers and of the intervals `F[S,H]`;
* multilinear monomials on the Boolean lattice and the separator degree `e_U(u)` (`sepDeg`);
* Lemma 4 (lower bound for the degree of an isolating polynomial on a product, and the
  dimension bound), in the form needed later;
* the counting bound for separating polynomials (stated for "triangular" families);
* a majorization lemma which turns the dimension bound into the weighted inequality
  `∑_{u ∈ U} g(e_U(u)) ≤ ∑_{J ⊆ H \ S} g(|J|)` for nonincreasing `g ≥ 0`.

Sets are `Finset α` for a finite type `α`; polynomials restricted to the Boolean lattice are
represented by linear combinations of the multilinear monomials `X ↦ [J ⊆ X]`.
-/

open Finset

namespace Sunflower

variable {α : Type*} [Fintype α] [DecidableEq α]

/-! ## Sunflowers and intervals -/

/-- The interval `F[S,H] = {X ∈ F : S ⊆ X ⊆ H}`. -/
def interval (F : Finset (Finset α)) (S H : Finset α) : Finset (Finset α) :=
  F.filter fun X => S ⊆ X ∧ X ⊆ H

lemma mem_interval {F : Finset (Finset α)} {S H X : Finset α} :
    X ∈ interval F S H ↔ X ∈ F ∧ S ⊆ X ∧ X ⊆ H := mem_filter

/-! ## Monomials and separator degrees -/

/-- The multilinear monomial `x^J`, evaluated at the characteristic vector of `X`. -/
def mono (J X : Finset α) : ℚ := if J ⊆ X then 1 else 0

lemma mono_mul_mono (J K X : Finset α) : mono J X * mono K X = mono (J ∪ K) X := by
  unfold mono
  by_cases hJ : J ⊆ X <;> by_cases hK : K ⊆ X <;> simp [hJ, hK, union_subset_iff]

/-- Restriction of a function on sets to the members of `U`. -/
def res (U : Finset (Finset α)) (f : Finset α → ℚ) : U → ℚ := fun X => f X.1

/-- The point mass at `u`, as a function on the members of `U`. -/
def pt (U : Finset (Finset α)) (u : Finset α) : U → ℚ := fun X => if X.1 = u then 1 else 0

/-- Restrictions to `U` of the polynomials of degree at most `d`. -/
def lowDeg (U : Finset (Finset α)) (d : ℕ) : Submodule ℚ (U → ℚ) :=
  Submodule.span ℚ ((fun J => res U (mono J)) '' {J | J.card ≤ d})

/-- Restrictions to `U` of the polynomials of degree less than `e`. -/
def lowDegLT (U : Finset (Finset α)) (e : ℕ) : Submodule ℚ (U → ℚ) :=
  Submodule.span ℚ ((fun J => res U (mono J)) '' {J | J.card < e})

lemma lowDeg_mono (U : Finset (Finset α)) {d d' : ℕ} (h : d ≤ d') :
    lowDeg U d ≤ lowDeg U d' :=
  Submodule.span_mono (Set.image_mono fun J (hJ : J.card ≤ d) => show J.card ≤ d' from hJ.trans h)

lemma res_eq_sum (U : Finset (Finset α)) (f : Finset α → ℚ) :
    res U f = ∑ Y ∈ U, f Y • pt U Y := by
  funext X
  simp only [res, pt, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_ite_eq, if_pos X.2]

lemma res_mono_self (U : Finset (Finset α)) (u : Finset α) :
    res U (mono u) = pt U u + ∑ v ∈ U.filter (u ⊂ ·), pt U v := by
  funext X
  simp only [res, mono, pt, Pi.add_apply, Finset.sum_apply]
  rw [Finset.sum_ite_eq]
  simp only [mem_filter, X.2, true_and]
  by_cases h1 : X.1 = u
  · simp [h1]
  · by_cases h2 : u ⊆ X.1
    · have h3 : u ⊂ X.1 := ssubset_of_subset_of_ne h2 (Ne.symm h1)
      simp [h1, h2, h3]
    · have h3 : ¬ u ⊂ X.1 := fun h => h2 h.subset
      simp [h1, h2, h3]

/-- Every point mass is the restriction of a polynomial (of degree at most `|α|`). -/
lemma pt_mem_lowDeg (U : Finset (Finset α)) (u : Finset α) :
    pt U u ∈ lowDeg U (Fintype.card α) := by
  suffices h : ∀ k, ∀ u : Finset α, Fintype.card α - u.card = k →
      pt U u ∈ lowDeg U (Fintype.card α) from h _ u rfl
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro u hk
    have e : pt U u = res U (mono u) - ∑ v ∈ U.filter (u ⊂ ·), pt U v := by
      rw [res_mono_self]; abel
    rw [e]
    refine Submodule.sub_mem _ (Submodule.subset_span ⟨u, card_le_univ u, rfl⟩)
      (Submodule.sum_mem _ fun v hv => ?_)
    have h1 := card_lt_card (mem_filter.1 hv).2
    have h2 := card_le_univ v
    exact ih _ (by omega) v rfl

open Classical in
/-- The separator degree `e_U(u)`: the least degree of a polynomial which is one at `u` and
zero on `U \ {u}`. (For `u ∉ U` the value is a junk value `0`.) -/
noncomputable def sepDeg (U : Finset (Finset α)) (u : Finset α) : ℕ :=
  @Nat.find (fun d => pt U u ∈ lowDeg U d) (Classical.decPred _) ⟨_, pt_mem_lowDeg U u⟩

lemma pt_mem_lowDeg_sepDeg (U : Finset (Finset α)) (u : Finset α) :
    pt U u ∈ lowDeg U (sepDeg U u) :=
  @Nat.find_spec (fun d => pt U u ∈ lowDeg U d) (Classical.decPred _) ⟨_, pt_mem_lowDeg U u⟩

lemma sepDeg_le_iff (U : Finset (Finset α)) (u : Finset α) (d : ℕ) :
    sepDeg U u ≤ d ↔ pt U u ∈ lowDeg U d := by
  constructor
  · intro h
    exact lowDeg_mono U h (pt_mem_lowDeg_sepDeg U u)
  · intro h
    exact @Nat.find_min' (fun d => pt U u ∈ lowDeg U d) (Classical.decPred _)
      ⟨_, pt_mem_lowDeg U u⟩ d h

lemma pt_not_mem_lowDegLT {U : Finset (Finset α)} {u : Finset α} (hu : u ∈ U) :
    pt U u ∉ lowDegLT U (sepDeg U u) := by
  intro h
  rcases he : sepDeg U u with _ | d
  · rw [he] at h
    have h0 : lowDegLT U 0 = ⊥ := by simp [lowDegLT]
    rw [h0, Submodule.mem_bot] at h
    have := congrFun h ⟨u, hu⟩
    simp [pt] at this
  · rw [he] at h
    have h1 : lowDegLT U (d + 1) = lowDeg U d := by
      unfold lowDegLT lowDeg
      congr 2
      ext J
      simp [Nat.lt_succ_iff]
    rw [h1, ← sepDeg_le_iff] at h
    omega

/-- A linear functional separating the point mass at `u` from all restrictions of monomials of
degree less than `e_U(u)`. -/
lemma exists_dual {U : Finset (Finset α)} {u : Finset α} (hu : u ∈ U) :
    ∃ ℓ : Module.Dual ℚ (U → ℚ), ℓ (pt U u) ≠ 0 ∧
      ∀ J : Finset α, J.card < sepDeg U u → ℓ (res U (mono J)) = 0 := by
  set N := lowDegLT U (sepDeg U u)
  have hq : N.mkQ (pt U u) ≠ 0 := by
    rw [Ne, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    exact pt_not_mem_lowDegLT hu
  obtain ⟨φ, hφ⟩ : ∃ φ : Module.Dual ℚ ((U → ℚ) ⧸ N), φ (N.mkQ (pt U u)) ≠ 0 := by
    by_contra h
    push_neg at h
    exact hq ((Module.forall_dual_apply_eq_zero_iff ℚ _).1 h)
  refine ⟨φ ∘ₗ N.mkQ, hφ, fun J hJ => ?_⟩
  have : res U (mono J) ∈ N := Submodule.subset_span ⟨J, hJ, rfl⟩
  simp [(Submodule.Quotient.mk_eq_zero N).2 this]

/-! ## Polynomials on products of Boolean cubes -/

/-- Functions of `p` set-valued slots given by polynomials of total degree at most `D`
in the characteristic vectors of the slots. -/
def polyLE (p D : ℕ) : Submodule ℚ ((Fin p → Finset α) → ℚ) :=
  Submodule.span ℚ
    {P | ∃ J : Fin p → Finset α, ∑ i, (J i).card ≤ D ∧ P = fun X => ∏ i, mono (J i) (X i)}

lemma polyLE_mono {p D D' : ℕ} (h : D ≤ D') : polyLE (α := α) p D ≤ polyLE p D' :=
  Submodule.span_mono fun _ ⟨J, hJ, hP⟩ => ⟨J, hJ.trans h, hP⟩

lemma const_mem_polyLE (p D : ℕ) (r : ℚ) : (fun _ => r) ∈ polyLE (α := α) p D := by
  have : (fun _ : Fin p → Finset α => r) = r • fun X => ∏ i, mono (∅ : Finset α) (X i) := by
    funext X; simp [mono]
  rw [this]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨fun _ => ∅, by simp, rfl⟩)

lemma var_mem_polyLE (p : ℕ) (i : Fin p) (j : α) :
    (fun X : Fin p → Finset α => mono {j} (X i)) ∈ polyLE p 1 := by
  refine Submodule.subset_span ⟨Function.update (fun _ => ∅) i {j}, ?_, ?_⟩
  · rw [Finset.sum_eq_single i]
    · simp
    · intro k _ hk; simp [Function.update_of_ne hk]
    · simp
  · funext X
    rw [Finset.prod_eq_single i]
    · simp
    · intro k _ hk; simp [Function.update_of_ne hk, mono]
    · simp

lemma mul_mem_polyLE {p D E : ℕ} {P Q : (Fin p → Finset α) → ℚ} (hP : P ∈ polyLE p D)
    (hQ : Q ∈ polyLE p E) : P * Q ∈ polyLE p (D + E) := by
  have h := Submodule.mul_mem_mul hP hQ
  rw [polyLE, polyLE, Submodule.span_mul_span] at h
  refine Submodule.span_mono ?_ h
  rintro _ ⟨P, ⟨J, hJ, rfl⟩, Q, ⟨K, hK, rfl⟩, rfl⟩
  refine ⟨fun i => J i ∪ K i, ?_, ?_⟩
  · calc ∑ i, (J i ∪ K i).card ≤ ∑ i, ((J i).card + (K i).card) :=
          sum_le_sum fun i _ => card_union_le _ _
      _ = ∑ i, (J i).card + ∑ i, (K i).card := sum_add_distrib
      _ ≤ D + E := add_le_add hJ hK
  · funext X
    simp only [Pi.mul_apply, ← prod_mul_distrib, mono_mul_mono]

lemma prod_mem_polyLE {p : ℕ} {ι : Type*} (s : Finset ι) (P : ι → (Fin p → Finset α) → ℚ)
    (D : ι → ℕ) (h : ∀ j ∈ s, P j ∈ polyLE p (D j)) :
    ∏ j ∈ s, P j ∈ polyLE p (∑ j ∈ s, D j) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [prod_empty, sum_empty]
    exact const_mem_polyLE (α := α) p 0 1
  | insert a s ha ih =>
    rw [prod_insert ha, sum_insert ha]
    exact mul_mem_polyLE (h a (mem_insert_self _ _)) (ih fun j hj => h j (mem_insert_of_mem hj))

/-- **Lemma 4, inequality (5).** If a polynomial of total degree at most `D` is nonzero at
`(u_1, …, u_p)` and vanishes at every other point of `U_1 × ⋯ × U_p`, then
`∑ e_{U_i}(u_i) ≤ D`. -/
theorem sum_sepDeg_le {p D : ℕ} (U : Fin p → Finset (Finset α)) (u : Fin p → Finset α)
    (hu : ∀ i, u i ∈ U i) (P : (Fin p → Finset α) → ℚ) (hP : P ∈ polyLE p D)
    (hPu : P u ≠ 0) (hP0 : ∀ X : Fin p → Finset α, (∀ i, X i ∈ U i) → X ≠ u → P X = 0) :
    ∑ i, sepDeg (U i) (u i) ≤ D := by
  by_contra hlt
  push_neg at hlt
  choose ℓ hℓu hℓ0 using fun i => exists_dual (hu i)
  set c : Fin p → Finset α → ℚ := fun i Y => ℓ i (pt (U i) Y) with hc
  have key : ∀ i (f : Finset α → ℚ), ℓ i (res (U i) f) = ∑ Y ∈ U i, f Y * c i Y := by
    intro i f
    rw [res_eq_sum, map_sum]
    simp [hc]
  set w : (Fin p → Finset α) → ℚ := fun X => ∏ i, c i (X i) with hw
  let L : ((Fin p → Finset α) → ℚ) →ₗ[ℚ] ℚ :=
    { toFun := fun Q => ∑ X ∈ Fintype.piFinset U, Q X * w X
      map_add' := fun Q R => by simp [add_mul, Finset.sum_add_distrib]
      map_smul' := fun r Q => by simp [Finset.mul_sum, mul_assoc] }
  have hL : polyLE p D ≤ LinearMap.ker L := by
    rw [polyLE, Submodule.span_le]
    rintro Q ⟨J, hJ, rfl⟩
    simp only [SetLike.mem_coe, LinearMap.mem_ker]
    show ∑ X ∈ Fintype.piFinset U, (∏ i, mono (J i) (X i)) * w X = 0
    have : ∑ X ∈ Fintype.piFinset U, (∏ i, mono (J i) (X i)) * w X =
        ∏ i, ℓ i (res (U i) (mono (J i))) := by
      simp_rw [key, hw, ← Finset.prod_mul_distrib]
      rw [Finset.prod_univ_sum]
    rw [this]
    obtain ⟨i, -, hi⟩ := Finset.exists_lt_of_sum_lt (lt_of_le_of_lt hJ hlt)
    exact Finset.prod_eq_zero (Finset.mem_univ i) (hℓ0 i _ hi)
  have h1 : L P = 0 := hL hP
  have h2 : L P = P u * w u := by
    show ∑ X ∈ Fintype.piFinset U, P X * w X = P u * w u
    apply Finset.sum_eq_single u
    · intro X hX hne
      rw [hP0 X (Fintype.mem_piFinset.1 hX) hne, zero_mul]
    · intro h
      exact absurd (Fintype.mem_piFinset.2 hu) h
  have h3 : w u ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ => hℓu i
  rw [h1] at h2
  exact mul_ne_zero hPu h3 h2.symm

/-! ## Counting separating polynomials -/

/-- Restrictions of low-degree polynomials to a subfamily of the interval `[S,H]` only need
monomials indexed by subsets of `H \ S`. -/
lemma lowDeg_le_span {U : Finset (Finset α)} {S H : Finset α}
    (hU : ∀ X ∈ U, S ⊆ X ∧ X ⊆ H) (d : ℕ) :
    lowDeg U d ≤ Submodule.span ℚ
      ((((H \ S).powerset.filter (·.card ≤ d)).image fun J => res U (mono J) : Finset _) :
        Set (U → ℚ)) := by
  rw [lowDeg, Submodule.span_le]
  rintro _ ⟨J, hJ, rfl⟩
  show res U (mono J) ∈ _
  by_cases hJH : J ⊆ H
  · have : res U (mono J) = res U (mono (J \ S)) := by
      funext X
      obtain ⟨hSX, -⟩ := hU X.1 X.2
      simp only [res, mono]
      split_ifs with h1 h2 h2
      · rfl
      · exact absurd (sdiff_subset.trans h1) h2
      · refine absurd (fun a ha => ?_) h1
        by_cases has : a ∈ S
        · exact hSX has
        · exact h2 (mem_sdiff.2 ⟨ha, has⟩)
      · rfl
    rw [this]
    apply Submodule.subset_span
    simp only [coe_image, Set.mem_image, mem_coe, mem_filter, mem_powerset]
    exact ⟨J \ S, ⟨sdiff_subset_sdiff hJH le_rfl, (card_le_card sdiff_subset).trans hJ⟩, rfl⟩
  · have : res U (mono J) = 0 := by
      funext X
      simp only [res, mono, Pi.zero_apply]
      rw [if_neg]
      intro h
      exact hJH (h.trans (hU X.1 X.2).2)
    rw [this]
    exact Submodule.zero_mem _

/-- Polynomials which are "triangular" with respect to a linear preorder `κ` are linearly
independent: if for each `u ∈ T ⊆ U` there is a polynomial of degree at most `d` which is one at
`u` and zero at every other `v ∈ U` with `κ u ≤ κ v`, then `|T| ≤ dim (lowDeg U d)`. -/
theorem card_le_finrank_of_triangular {β : Type*} [LinearOrder β] (κ : Finset α → β)
    {U : Finset (Finset α)} (d : ℕ) {T : Finset (Finset α)} (hT : T ⊆ U)
    (hf : ∀ u ∈ T, ∃ f ∈ lowDeg U d, ∀ v (hv : v ∈ U),
      (v = u → f ⟨v, hv⟩ = 1) ∧ (v ≠ u → κ u ≤ κ v → f ⟨v, hv⟩ = 0)) :
    T.card ≤ Module.finrank ℚ (lowDeg U d) := by
  classical
  choose f hfW hf using hf
  let g : T → (U → ℚ) := fun u => f u.1 u.2
  have hli : LinearIndependent ℚ g := by
    rw [linearIndependent_iff']
    intro s c hsum i hi
    by_contra hne
    set s' := s.filter (fun j => c j ≠ 0) with hs'def
    have hs' : s'.Nonempty := ⟨i, mem_filter.2 ⟨hi, hne⟩⟩
    obtain ⟨j, hj, hjmax⟩ := s'.exists_max_image (fun j => κ j.1) hs'
    have hjU : j.1 ∈ U := hT j.2
    have hev := congrFun hsum ⟨j.1, hjU⟩
    rw [Finset.sum_apply, Finset.sum_eq_single j] at hev
    · simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply, g] at hev
      rw [(hf j.1 j.2 j.1 hjU).1 rfl, mul_one] at hev
      exact (mem_filter.1 hj).2 hev
    · intro k hk hkj
      by_cases hck : c k = 0
      · simp [hck]
      · have hk' : k ∈ s' := mem_filter.2 ⟨hk, hck⟩
        have hle := hjmax k hk'
        have hne' : j.1 ≠ k.1 := fun h => hkj (Subtype.ext h.symm)
        simp only [Pi.smul_apply, smul_eq_mul, g]
        rw [(hf k.1 k.2 j.1 hjU).2 hne' hle, mul_zero]
    · intro hj'
      exact absurd (mem_filter.1 hj).1 hj'
  have hspan : Submodule.span ℚ (Set.range g) ≤ lowDeg U d := by
    rw [Submodule.span_le]
    rintro _ ⟨u, rfl⟩
    exact hfW u.1 u.2
  have h1 : T.card = Module.finrank ℚ (Submodule.span ℚ (Set.range g)) := by
    rw [finrank_span_eq_card hli, Fintype.card_coe]
  rw [h1]
  exact Submodule.finrank_mono hspan

/-- **Dimension bound (triangular form).** Let `U` lie in the interval `[S,H]`, and suppose that
for each `u ∈ T ⊆ U` there is a polynomial of degree at most `d` which is one at `u` and zero at
every other `v ∈ U` with `κ u ≤ κ v`. Then `|T|` is at most the number of monomials of degree at
most `d` in the variables `H \ S`. -/
theorem card_le_of_triangular {β : Type*} [LinearOrder β] (κ : Finset α → β)
    {U : Finset (Finset α)} {S H : Finset α} (hU : ∀ X ∈ U, S ⊆ X ∧ X ⊆ H) (d : ℕ)
    {T : Finset (Finset α)} (hT : T ⊆ U)
    (hf : ∀ u ∈ T, ∃ f ∈ lowDeg U d, ∀ v (hv : v ∈ U),
      (v = u → f ⟨v, hv⟩ = 1) ∧ (v ≠ u → κ u ≤ κ v → f ⟨v, hv⟩ = 0)) :
    T.card ≤ ((H \ S).powerset.filter (·.card ≤ d)).card := by
  calc T.card ≤ Module.finrank ℚ (lowDeg U d) := card_le_finrank_of_triangular κ d hT hf
    _ ≤ Module.finrank ℚ (Submodule.span ℚ
          ((((H \ S).powerset.filter (·.card ≤ d)).image fun J => res U (mono J) : Finset _) :
            Set (U → ℚ))) := Submodule.finrank_mono (lowDeg_le_span hU d)
    _ ≤ (((H \ S).powerset.filter (·.card ≤ d)).image fun J => res U (mono J)).card :=
          finrank_span_finset_le_card _
    _ ≤ _ := card_image_le

/-- **Dimension bound (proof of Lemma 4, inequality (6)).** -/
theorem card_sepDeg_le {U : Finset (Finset α)} {S H : Finset α}
    (hU : ∀ X ∈ U, S ⊆ X ∧ X ⊆ H) (d : ℕ) :
    (U.filter fun u => sepDeg U u ≤ d).card ≤ ((H \ S).powerset.filter (·.card ≤ d)).card := by
  apply card_le_of_triangular (fun _ => (0 : ℕ)) hU d (filter_subset _ _)
  intro u hu
  refine ⟨pt U u, (sepDeg_le_iff U u d).1 (mem_filter.1 hu).2, fun v hv => ⟨?_, ?_⟩⟩
  · intro h; simp [pt, h]
  · intro h _; simp [pt, h]

/-! ## A majorization lemma -/

lemma layer_cake (g : ℕ → ℝ) (N : ℕ) :
    ∀ v ≤ N, g v = g N + ∑ d ∈ range N, if v ≤ d then g d - g (d + 1) else 0 := by
  induction N with
  | zero => intro v hv; simp [Nat.le_zero.1 hv]
  | succ N ih =>
    intro v hv
    rw [sum_range_succ]
    rcases Nat.lt_or_ge v (N + 1) with h | h
    · have := ih v (by omega)
      rw [if_pos (by omega)]
      linarith
    · have hv' : v = N + 1 := by omega
      subst hv'
      rw [if_neg (by omega), Finset.sum_eq_zero (fun d hd => if_neg (by simp at hd; omega))]
      ring

lemma sum_layer {ι : Type*} (s : Finset ι) (e : ι → ℕ) (g : ℕ → ℝ) (N : ℕ)
    (hN : ∀ i ∈ s, e i ≤ N) :
    ∑ i ∈ s, g (e i) =
      s.card * g N + ∑ d ∈ range N, ((s.filter (e · ≤ d)).card : ℝ) * (g d - g (d + 1)) := by
  rw [Finset.sum_congr rfl fun i hi => layer_cake g N (e i) (hN i hi), Finset.sum_add_distrib,
    Finset.sum_const, nsmul_eq_mul, Finset.sum_comm]
  congr 1
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]

/-- If `#{i : e i ≤ d} ≤ #{k : f k ≤ d}` for every `d`, then `∑ g(e i) ≤ ∑ g(f k)` for every
nonincreasing nonnegative `g` (summation by parts). -/
theorem sum_le_of_card_filter_le {ι κ : Type*} (s : Finset ι) (t : Finset κ) (e : ι → ℕ)
    (f : κ → ℕ) (g : ℕ → ℝ) (hg : Antitone g) (hg0 : ∀ n, 0 ≤ g n)
    (h : ∀ d, (s.filter (e · ≤ d)).card ≤ (t.filter (f · ≤ d)).card) :
    ∑ i ∈ s, g (e i) ≤ ∑ k ∈ t, g (f k) := by
  set N := max (s.sup e) (t.sup f)
  have hs : ∀ i ∈ s, e i ≤ N := fun i hi => (le_sup hi).trans (le_max_left _ _)
  have ht : ∀ k ∈ t, f k ≤ N := fun k hk => (le_sup hk).trans (le_max_right _ _)
  rw [sum_layer s e g N hs, sum_layer t f g N ht]
  have hcard : s.card ≤ t.card := by
    have := h N
    rwa [filter_true_of_mem hs, filter_true_of_mem ht] at this
  gcongr with d hd
  · exact hg0 N
  · exact sub_nonneg.2 (hg (Nat.le_succ d))
  · exact h d

/-- **Lemma 4, inequality (6)**, in the generalized form
`∑_{u ∈ U} g(e_U(u)) ≤ ∑_{J ⊆ H \ S} g(|J|)` for nonincreasing `g ≥ 0`. -/
theorem sum_sepDeg_le_sum {U : Finset (Finset α)} {S H : Finset α}
    (hU : ∀ X ∈ U, S ⊆ X ∧ X ⊆ H) (g : ℕ → ℝ) (hg : Antitone g) (hg0 : ∀ n, 0 ≤ g n) :
    ∑ u ∈ U, g (sepDeg U u) ≤ ∑ J ∈ (H \ S).powerset, g J.card :=
  sum_le_of_card_filter_le _ _ _ _ g hg hg0 (card_sepDeg_le hU)

end Sunflower
