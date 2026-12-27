module

public import Sunflower.Main
public import Mathlib.Topology.Algebra.Order.LiminfLimsup

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.style.longLine false

/-!
# A reduction to cap sets (Section 2, Theorem 1)

* `IsCapSet`, `capNum n` (`= a(n)`, the largest size of a cap set in `𝔽₃ⁿ`) and
  `capCapacity = limsup a(n)^{1/n}`;
* `capNum_le_pow`: if `μ` bounds the capacity then `a(n) ≤ μⁿ` for every `n`
  ("taking Cartesian powers");
* `lift_card_le` (**Lemma 3**, in a relative form on a ground set `W`):
  `∑_{A ∈ F} 2^{|W| - |A|} ≤ a(|W|)` for a `3`-sunflower-free antichain `F ⊆ 2^W`;
* `cap_antichain_bound` (**Theorem 1**, antichains): `|F| ≤ ((1 + μ)/2)ⁿ`, and `cap_bound`
  (**Theorem 1**, all families): `|F| ≤ (n+1) ((1 + μ)/2)ⁿ`; for `[n]` this is `sp_three_le_cap`
  in `Corollaries.lean`.
-/

open Finset Filter

namespace Sunflower

/-! ## Cap sets and the cap-set capacity -/

lemma card_le_capNum {n : ℕ} {D : Finset (Fin n → ZMod 3)} (hD : IsCapSet D) :
    D.card ≤ capNum n := by
  classical
  unfold capNum
  convert le_sup (f := Finset.card) (mem_filter.2 ⟨mem_univ D, hD⟩)

lemma isCapSet_singleton {ι : Type*} (x : ι → ZMod 3) : IsCapSet ({x} : Finset (ι → ZMod 3)) := by
  intro a ha b hb c hc _
  rw [mem_singleton] at ha hb hc
  exact ⟨ha.trans hb.symm, hb.trans hc.symm⟩

lemma one_le_capNum (n : ℕ) : 1 ≤ capNum n := by
  have := card_le_capNum (isCapSet_singleton (0 : Fin n → ZMod 3))
  simpa using this

lemma capNum_le (n : ℕ) : capNum n ≤ 3 ^ n := by
  classical
  unfold capNum
  refine Finset.sup_le fun D _ => ?_
  calc D.card ≤ (univ : Finset (Fin n → ZMod 3)).card := card_le_univ D
    _ = 3 ^ n := by simp [Fintype.card_fun, ZMod.card]

/-- Reindexing the coordinates preserves cap sets. -/
lemma card_le_capNum_of_card {ι : Type*} [Fintype ι] {D : Finset (ι → ZMod 3)}
    (hD : IsCapSet D) : D.card ≤ capNum (Fintype.card ι) := by
  classical
  set e : Fin (Fintype.card ι) ≃ ι := (Fintype.equivFin ι).symm
  let emb : (ι → ZMod 3) ↪ (Fin (Fintype.card ι) → ZMod 3) :=
    ⟨fun x => x ∘ e, e.surjective.injective_comp_right⟩
  have hcap : IsCapSet (D.map emb) := by
    intro x hx y hy z hz hxyz
    obtain ⟨x', hx', rfl⟩ := mem_map.1 hx
    obtain ⟨y', hy', rfl⟩ := mem_map.1 hy
    obtain ⟨z', hz', rfl⟩ := mem_map.1 hz
    have h0 : x' + y' + z' = 0 := by
      funext i
      have := congrFun hxyz (e.symm i)
      simpa [emb] using this
    obtain ⟨h1, h2⟩ := hD x' hx' y' hy' z' hz' h0
    exact ⟨by rw [h1], by rw [h2]⟩
  have := card_le_capNum hcap
  rwa [card_map] at this

/-- Cartesian powers: `a(n)^m ≤ a(mn)`. -/
lemma pow_capNum_le (m n : ℕ) : capNum n ^ m ≤ capNum (m * n) := by
  classical
  have hne : ((univ : Finset (Finset (Fin n → ZMod 3))).filter IsCapSet).Nonempty :=
    ⟨{0}, mem_filter.2 ⟨mem_univ _, isCapSet_singleton _⟩⟩
  obtain ⟨D, hD, hDeq⟩ := exists_mem_eq_sup _ hne Finset.card
  have hDcap : IsCapSet D := (mem_filter.1 hD).2
  have hcard : D.card = capNum n := by unfold capNum; rw [hDeq]
  let emb : (Fin m → Fin n → ZMod 3) ↪ (Fin m × Fin n → ZMod 3) :=
    (Equiv.curry (Fin m) (Fin n) (ZMod 3)).symm.toEmbedding
  set P := (Fintype.piFinset fun _ : Fin m => D).map emb with hP
  have hcap : IsCapSet P := by
    intro x hx y hy z hz hxyz
    obtain ⟨a, ha, rfl⟩ := mem_map.1 hx
    obtain ⟨b, hb, rfl⟩ := mem_map.1 hy
    obtain ⟨c, hc, rfl⟩ := mem_map.1 hz
    rw [Fintype.mem_piFinset] at ha hb hc
    have hi : ∀ i, a i + b i + c i = 0 := by
      intro i
      funext j
      have := congrFun hxyz (i, j)
      simpa [emb] using this
    have hab : a = b := funext fun i => (hDcap _ (ha i) _ (hb i) _ (hc i) (hi i)).1
    have hbc : b = c := funext fun i => (hDcap _ (ha i) _ (hb i) _ (hc i) (hi i)).2
    exact ⟨by rw [hab], by rw [hbc]⟩
  have h1 := card_le_capNum_of_card hcap
  rw [hP, card_map, Fintype.card_piFinset, prod_const, card_univ, Fintype.card_fin,
    hcard] at h1
  simpa [Fintype.card_prod, Fintype.card_fin] using h1

/-- The hypothesis `capCapacity ≤ μ` is satisfiable: the capacity is at most `3`. -/
theorem capCapacity_le_three : capCapacity ≤ 3 := by
  refine limsup_le_of_le
    (isCoboundedUnder_le_of_le atTop fun n => Real.rpow_nonneg (Nat.cast_nonneg _) _)
    (Eventually.of_forall fun N => ?_)
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp
  · calc (capNum N : ℝ) ^ (1 / (N : ℝ)) ≤ ((3 : ℝ) ^ N) ^ (1 / (N : ℝ)) :=
          Real.rpow_le_rpow (by positivity) (by exact_mod_cast capNum_le N) (by positivity)
      _ = 3 := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
          have : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
          field_simp
          simp

/-- If `μ` is an upper bound on the cap-set capacity, then `a(n) ≤ μⁿ` for every `n ≥ 0`. -/
theorem capNum_le_pow {μ : ℝ} (hμ : capCapacity ≤ μ) (n : ℕ) : (capNum n : ℝ) ≤ μ ^ n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have := capNum_le 0
    simp only [pow_zero] at this ⊢
    exact_mod_cast this
  by_contra hlt
  push_neg at hlt
  set a : ℝ := (capNum n : ℝ) with ha
  have ha1 : (1 : ℝ) ≤ a := by rw [ha]; exact_mod_cast one_le_capNum n
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  -- `μ < a^{1/n}`
  have hlt' : μ < a ^ (1 / (n : ℝ)) := by
    rcases lt_or_ge μ 0 with hμ0 | hμ0
    · exact lt_of_lt_of_le hμ0 (Real.rpow_nonneg (by linarith) _)
    · have h1 : (μ ^ n) ^ (1 / (n : ℝ)) = μ := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hμ0]
        field_simp
        simp
      rw [← h1]
      exact Real.rpow_lt_rpow (pow_nonneg hμ0 n) hlt (by positivity)
  -- the sequence `a(N)^{1/N}` is bounded by `3`
  have hbdd : IsBoundedUnder (· ≤ ·) atTop
      (fun N : ℕ => (capNum N : ℝ) ^ (1 / (N : ℝ))) := by
    refine isBoundedUnder_of ⟨3, fun N => ?_⟩
    rcases Nat.eq_zero_or_pos N with rfl | hN
    · simp
    · have hNR : (0 : ℝ) < N := by exact_mod_cast hN
      calc (capNum N : ℝ) ^ (1 / (N : ℝ)) ≤ ((3 : ℝ) ^ N) ^ (1 / (N : ℝ)) :=
            Real.rpow_le_rpow (by positivity) (by exact_mod_cast capNum_le N) (by positivity)
        _ = 3 := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
            field_simp
            simp
  have hev := eventually_lt_of_limsup_lt (lt_of_le_of_lt hμ hlt') hbdd
  obtain ⟨N0, hN0⟩ := eventually_atTop.1 hev
  set m := N0 + 1
  have hmn : N0 ≤ m * n := by
    calc N0 ≤ m := Nat.le_succ N0
      _ ≤ m * n := Nat.le_mul_of_pos_right m hn
  have hcontra := hN0 (m * n) hmn
  have hmR : (0 : ℝ) < m := by positivity
  have hge : a ^ (1 / (n : ℝ)) ≤ (capNum (m * n) : ℝ) ^ (1 / ((m * n : ℕ) : ℝ)) := by
    calc a ^ (1 / (n : ℝ)) = (a ^ m) ^ (1 / ((m * n : ℕ) : ℝ)) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
          congr 1
          push_cast
          field_simp
      _ ≤ _ := Real.rpow_le_rpow (by positivity)
            (by rw [ha]; exact_mod_cast pow_capNum_le m n) (by positivity)
  linarith

/-! ## The lifting lemma -/

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- The coordinates of `x : W → 𝔽₃` carrying the symbol `2`, as a subset of `α`. -/
def twos (W : Finset α) (x : W → ZMod 3) : Finset α :=
  (univ.filter fun w : W => x w = 2).map (Function.Embedding.subtype _)

lemma mem_twos_iff {W : Finset α} {x : W → ZMod 3} {a : α} :
    a ∈ twos W x ↔ ∃ h : a ∈ W, x ⟨a, h⟩ = 2 := by
  simp [twos]

lemma mem_twos {W : Finset α} {x : W → ZMod 3} {w : W} : w.1 ∈ twos W x ↔ x w = 2 := by
  rw [mem_twos_iff]
  exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨w.2, h⟩⟩

lemma zmod3_two : ∀ a b c : ZMod 3, a + b + c = 0 → a = 2 → b = 2 → c = 2 := by decide

lemma zmod3_not_two : ∀ a b c : ZMod 3, a + b + c = 0 → a ≠ 2 → b ≠ 2 → c ≠ 2 → a = b ∧ b = c := by
  decide

lemma zmod3_mem01 : ∀ a : ZMod 3, a ∈ ({0, 1} : Finset (ZMod 3)) ↔ a ≠ 2 := by decide

/-- The number of `x : W → 𝔽₃` whose `2`-coordinates are exactly `A ⊆ W` is `2^{|W| - |A|}`. -/
lemma card_twos_eq {W A : Finset α} (hAW : A ⊆ W) :
    (univ.filter fun x : W → ZMod 3 => twos W x = A).card = 2 ^ (W.card - A.card) := by
  set t : W → Finset (ZMod 3) := fun w => if w.1 ∈ A then {2} else {0, 1} with ht
  have hfil : (univ.filter fun x : W → ZMod 3 => twos W x = A) = Fintype.piFinset t := by
    ext x
    simp only [mem_filter, mem_univ, true_and, Fintype.mem_piFinset]
    constructor
    · intro h w
      by_cases hw : w.1 ∈ A
      · rw [← h, mem_twos] at hw
        simp [ht, ← h, mem_twos, hw]
      · have hx : x w ≠ 2 := fun h2 => hw (h ▸ mem_twos.2 h2)
        simp only [ht, hw, if_false]
        exact (zmod3_mem01 _).2 hx
    · intro h
      ext a
      rw [mem_twos_iff]
      constructor
      · rintro ⟨haW, h2⟩
        by_contra haA
        have := h ⟨a, haW⟩
        simp only [ht, haA, if_false] at this
        exact (zmod3_mem01 _).1 this h2
      · intro haA
        refine ⟨hAW haA, ?_⟩
        have := h ⟨a, hAW haA⟩
        simpa [ht, haA] using this
  rw [hfil, Fintype.card_piFinset]
  have hc : ∀ w : W, (t w).card = if w.1 ∈ A then 1 else 2 := by
    intro w
    by_cases hw : w.1 ∈ A
    · simp [ht, hw]
    · simp only [ht, hw, if_false]
      decide
  rw [Finset.prod_congr rfl fun w _ => hc w,
    Finset.prod_coe_sort W (fun a => if a ∈ A then 1 else 2), prod_ite, prod_const_one,
    prod_const, one_mul, ← sdiff_eq_filter, card_sdiff_of_subset hAW]

/-- Three members of a `3`-sunflower-free antichain such that no point lies in exactly two of
them are equal. -/
lemma eq_of_no_two {F : Finset (Finset α)} (hF : SunflowerFree 3 F)
    (hanti : IsAntichain (· ⊆ ·) (F : Set (Finset α))) {X Y Z : Finset α} (hX : X ∈ F)
    (hY : Y ∈ F) (hZ : Z ∈ F) (hXY : ∀ a, a ∈ X → a ∈ Y → a ∈ Z)
    (hXZ : ∀ a, a ∈ X → a ∈ Z → a ∈ Y) (hYZ : ∀ a, a ∈ Y → a ∈ Z → a ∈ X) :
    X = Y ∧ Y = Z := by
  have e1 : X ∩ Y = X ∩ (Y ∩ Z) := by
    ext a; simp only [mem_inter]; have := hXY a; tauto
  have e2 : X ∩ Z = X ∩ (Y ∩ Z) := by
    ext a; simp only [mem_inter]; have := hXZ a; tauto
  have e3 : Y ∩ Z = X ∩ (Y ∩ Z) := by
    ext a; simp only [mem_inter]; have := hYZ a; tauto
  have e1' : Y ∩ X = X ∩ (Y ∩ Z) := by rw [inter_comm]; exact e1
  have e2' : Z ∩ X = X ∩ (Y ∩ Z) := by rw [inter_comm]; exact e2
  have e3' : Z ∩ Y = X ∩ (Y ∩ Z) := by rw [inter_comm]; exact e3
  have hVF : ∀ i, (![X, Y, Z] : Fin 3 → Finset α) i ∈ F := by
    intro i; fin_cases i
    · exact hX
    · exact hY
    · exact hZ
  have hinter : ∀ i j : Fin 3, i ≠ j →
      (![X, Y, Z] : Fin 3 → Finset α) i ∩ (![X, Y, Z] : Fin 3 → Finset α) j = X ∩ (Y ∩ Z) := by
    intro i j hij
    fin_cases i <;> fin_cases j
    all_goals first
      | exact absurd rfl hij
      | exact e1 | exact e2 | exact e3 | exact e1' | exact e2' | exact e3'
  obtain ⟨i, j, hij, hVij⟩ :=
    exists_ne_of_not_injective fun hinj => hF _ hVF ⟨hinj, _, hinter⟩
  have hVi : (![X, Y, Z] : Fin 3 → Finset α) i = X ∩ (Y ∩ Z) := by
    rw [← hinter i j hij, ← hVij, inter_self]
  have hsub : ∀ k, (![X, Y, Z] : Fin 3 → Finset α) i ⊆ (![X, Y, Z] : Fin 3 → Finset α) k := by
    intro k
    rw [hVi]
    fin_cases k
    · exact inter_subset_left
    · exact inter_subset_right.trans inter_subset_left
    · exact inter_subset_right.trans inter_subset_right
  have hall : ∀ k, (![X, Y, Z] : Fin 3 → Finset α) k = (![X, Y, Z] : Fin 3 → Finset α) i :=
    fun k => (hanti.eq (hVF i) (hVF k) (hsub k)).symm
  exact ⟨(hall 0).trans (hall 1).symm, (hall 1).trans (hall 2).symm⟩

/-- **Lemma 3 (lifting), relative form.** If `F` is a `3`-sunflower-free antichain of subsets of
`W`, then `∑_{A ∈ F} 2^{|W| - |A|} ≤ a(|W|)`. The cap set is
`D = {x ∈ 𝔽₃^W : the 2-coordinates of x form a member of F}`. -/
theorem lift_card_le {W : Finset α} {F : Finset (Finset α)} (hFW : ∀ A ∈ F, A ⊆ W)
    (hF : SunflowerFree 3 F) (hanti : IsAntichain (· ⊆ ·) (F : Set (Finset α))) :
    ∑ A ∈ F, 2 ^ (W.card - A.card) ≤ capNum W.card := by
  set D := (univ : Finset (W → ZMod 3)).filter fun x => twos W x ∈ F with hD
  have hcard : D.card = ∑ A ∈ F, 2 ^ (W.card - A.card) := by
    rw [card_eq_sum_card_fiberwise (s := D) (f := twos W) (t := F)
      (fun x hx => mem_coe.2 (mem_filter.1 (mem_coe.1 hx)).2)]
    refine Finset.sum_congr rfl fun A hA => ?_
    rw [← card_twos_eq (hFW A hA)]
    congr 1
    ext x
    simp only [mem_filter, mem_univ, true_and]
    constructor
    · exact fun h => h.2
    · intro h; exact ⟨mem_filter.2 ⟨mem_univ _, by rw [h]; exact hA⟩, h⟩
  have hcap : IsCapSet D := by
    intro x hx y hy z hz hxyz
    have hxF := (mem_filter.1 hx).2
    have hyF := (mem_filter.1 hy).2
    have hzF := (mem_filter.1 hz).2
    have hw : ∀ w, x w + y w + z w = 0 := fun w => by simpa using congrFun hxyz w
    -- no coordinate lies in exactly two of the sets of `2`-coordinates
    have hXY : ∀ a, a ∈ twos W x → a ∈ twos W y → a ∈ twos W z := by
      intro a ha hb
      obtain ⟨haW, h1⟩ := mem_twos_iff.1 ha
      obtain ⟨_, h2⟩ := mem_twos_iff.1 hb
      exact mem_twos_iff.2 ⟨haW, zmod3_two _ _ _ (hw _) h1 h2⟩
    have hXZ : ∀ a, a ∈ twos W x → a ∈ twos W z → a ∈ twos W y := by
      intro a ha hc
      obtain ⟨haW, h1⟩ := mem_twos_iff.1 ha
      obtain ⟨_, h3⟩ := mem_twos_iff.1 hc
      refine mem_twos_iff.2 ⟨haW, zmod3_two (x ⟨a, haW⟩) (z ⟨a, haW⟩) _ ?_ h1 h3⟩
      rw [add_right_comm]
      exact hw _
    have hYZ : ∀ a, a ∈ twos W y → a ∈ twos W z → a ∈ twos W x := by
      intro a hb hc
      obtain ⟨haW, h2⟩ := mem_twos_iff.1 hb
      obtain ⟨_, h3⟩ := mem_twos_iff.1 hc
      refine mem_twos_iff.2 ⟨haW, zmod3_two (y ⟨a, haW⟩) (z ⟨a, haW⟩) _ ?_ h2 h3⟩
      rw [add_comm, ← add_assoc]
      exact hw _
    obtain ⟨hXYeq, hYZeq⟩ := eq_of_no_two hF hanti hxF hyF hzF hXY hXZ hYZ
    -- coordinatewise equality
    have hpt : ∀ w, x w = y w ∧ y w = z w := by
      intro w
      by_cases h2 : x w = 2
      · have hwX : w.1 ∈ twos W x := mem_twos.2 h2
        have hy2 : y w = 2 := mem_twos.1 (hXYeq ▸ hwX)
        have hz2 : z w = 2 := mem_twos.1 (hYZeq ▸ hXYeq ▸ hwX)
        exact ⟨h2.trans hy2.symm, hy2.trans hz2.symm⟩
      · have hy2 : y w ≠ 2 := fun h => h2 (mem_twos.1 (hXYeq ▸ (mem_twos.2 h : w.1 ∈ twos W y)))
        have hz2 : z w ≠ 2 := fun h =>
          h2 (mem_twos.1 (hXYeq ▸ hYZeq ▸ (mem_twos.2 h : w.1 ∈ twos W z)))
        exact zmod3_not_two _ _ _ (hw w) h2 hy2 hz2
    exact ⟨funext fun w => (hpt w).1, funext fun w => (hpt w).2⟩
  have := card_le_capNum_of_card hcap
  rwa [Fintype.card_coe, hcard] at this

/-- **Lemma 3 (lifting).** If `F ⊆ 2^{[n]}` is a `3`-sunflower-free antichain and `μ` bounds the
cap-set capacity, then `∑_{A ∈ F} 2^{n - |A|} ≤ μⁿ`. -/
theorem lift_le {μ : ℝ} (hμ : capCapacity ≤ μ) {F : Finset (Finset α)} (hF : SunflowerFree 3 F)
    (hanti : IsAntichain (· ⊆ ·) (F : Set (Finset α))) :
    (∑ A ∈ F, 2 ^ (Fintype.card α - A.card) : ℝ) ≤ μ ^ Fintype.card α := by
  have h := lift_card_le (W := univ) (fun A _ => subset_univ A) hF hanti
  rw [card_univ] at h
  calc (∑ A ∈ F, 2 ^ (Fintype.card α - A.card) : ℝ)
      = ((∑ A ∈ F, 2 ^ (Fintype.card α - A.card) : ℕ) : ℝ) := by push_cast; rfl
    _ ≤ capNum (Fintype.card α) := by exact_mod_cast h
    _ ≤ μ ^ Fintype.card α := capNum_le_pow hμ _

/-! ## Theorem 1 -/

/-- Removing a common subset `S` preserves sunflower-freeness. -/
lemma sunflowerFree_image_sdiff {p : ℕ} {F : Finset (Finset α)} (hF : SunflowerFree p F)
    (S : Finset α) : SunflowerFree p ((F.filter (S ⊆ ·)).image (· \ S)) := by
  intro V hV ⟨hinj, C, hC⟩
  have hmem : ∀ i, V i ∪ S ∈ F ∧ Disjoint (V i) S := by
    intro i
    obtain ⟨A, hA, hAV⟩ := mem_image.1 (hV i)
    obtain ⟨hAF, hSA⟩ := mem_filter.1 hA
    rw [← hAV, sdiff_union_of_subset hSA]
    exact ⟨hAF, sdiff_disjoint⟩
  refine hF (fun i => V i ∪ S) (fun i => (hmem i).1) ⟨?_, C ∪ S, ?_⟩
  · intro i j hij
    apply hinj
    have h1 : V i = (V i ∪ S) \ S := by
      rw [union_sdiff_right, sdiff_eq_self_of_disjoint (hmem i).2]
    have h2 : V j = (V j ∪ S) \ S := by
      rw [union_sdiff_right, sdiff_eq_self_of_disjoint (hmem j).2]
    rw [h1, h2]
    exact congrArg (· \ S) hij
  · intro i j hij
    rw [← hC i j hij]
    ext a
    simp only [mem_inter, mem_union]
    tauto

lemma antichain_image_sdiff {F : Finset (Finset α)}
    (hanti : IsAntichain (· ⊆ ·) (F : Set (Finset α))) (S : Finset α) :
    IsAntichain (· ⊆ ·) (((F.filter (S ⊆ ·)).image (· \ S) : Finset (Finset α)) :
      Set (Finset α)) := by
  intro B1 hB1 B2 hB2 hne hsub
  obtain ⟨A1, hA1, rfl⟩ := mem_image.1 (mem_coe.1 hB1)
  obtain ⟨A2, hA2, rfl⟩ := mem_image.1 (mem_coe.1 hB2)
  obtain ⟨hA1F, hSA1⟩ := mem_filter.1 hA1
  obtain ⟨hA2F, hSA2⟩ := mem_filter.1 hA2
  have h : A1 ⊆ A2 := by
    intro a ha
    by_cases haS : a ∈ S
    · exact hSA2 haS
    · exact (mem_sdiff.1 (hsub (mem_sdiff.2 ⟨ha, haS⟩))).1
  exact hne (by rw [hanti.eq hA1F hA2F h])

/-- **Theorem 1.** Let `μ` be an upper bound on the cap-set capacity of `𝔽₃`. Every
`3`-sunflower-free antichain `F ⊆ 2^{[n]}` satisfies `|F| ≤ ((1 + μ)/2)ⁿ`. -/
theorem cap_antichain_bound {μ : ℝ} (hμ : capCapacity ≤ μ) {F : Finset (Finset α)}
    (hF : SunflowerFree 3 F) (hanti : IsAntichain (· ⊆ ·) (F : Set (Finset α))) :
    (F.card : ℝ) ≤ ((1 + μ) / 2) ^ Fintype.card α := by
  -- the inequality for each `S`
  have hS : ∀ S : Finset α, (∑ A ∈ F.filter (S ⊆ ·), (2 : ℝ) ^ (Fintype.card α - A.card)) ≤ μ ^ (Fintype.card α - S.card) := by
    intro S
    set G := (F.filter (S ⊆ ·)).image (· \ S) with hG
    have hGW : ∀ B ∈ G, B ⊆ univ \ S := by
      intro B hB
      obtain ⟨A, -, rfl⟩ := mem_image.1 hB
      exact sdiff_subset_sdiff (subset_univ A) le_rfl
    have hlift := lift_card_le hGW (sunflowerFree_image_sdiff hF S) (antichain_image_sdiff hanti S)
    have hinj : Set.InjOn (· \ S) (F.filter (S ⊆ ·) : Set (Finset α)) := by
      intro A1 hA1 A2 hA2 h
      have h1 := (mem_filter.1 (mem_coe.1 hA1)).2
      have h2 := (mem_filter.1 (mem_coe.1 hA2)).2
      simp only at h
      rw [← sdiff_union_of_subset h1, ← sdiff_union_of_subset h2, h]
    rw [hG, sum_image hinj, card_univ_diff] at hlift
    have hexp : ∀ A ∈ F.filter (S ⊆ ·), Fintype.card α - S.card - (A \ S).card = Fintype.card α - A.card := by
      intro A hA
      have hSA := (mem_filter.1 hA).2
      rw [card_sdiff_of_subset hSA]
      have := card_le_card hSA
      have := card_le_univ A
      omega
    rw [Finset.sum_congr rfl fun A hA => by rw [hexp A hA]] at hlift
    calc (∑ A ∈ F.filter (S ⊆ ·), (2 : ℝ) ^ (Fintype.card α - A.card))
        = ((∑ A ∈ F.filter (S ⊆ ·), 2 ^ (Fintype.card α - A.card) : ℕ) : ℝ) := by push_cast; rfl
      _ ≤ capNum (Fintype.card α - S.card) := by exact_mod_cast hlift
      _ ≤ μ ^ (Fintype.card α - S.card) := capNum_le_pow hμ _
  -- summing over `S`
  have hsum : (2 : ℝ) ^ Fintype.card α * F.card ≤ (1 + μ) ^ Fintype.card α := by
    calc (2 : ℝ) ^ Fintype.card α * F.card = ∑ A ∈ F, ∑ _S ∈ A.powerset, (2 : ℝ) ^ (Fintype.card α - A.card) := by
          rw [mul_comm, ← nsmul_eq_mul, ← sum_const]
          refine Finset.sum_congr rfl fun A _ => ?_
          rw [sum_const, card_powerset, nsmul_eq_mul]
          push_cast
          rw [← pow_add, Nat.add_sub_cancel' (card_le_univ A)]
      _ = ∑ S : Finset α, ∑ A ∈ F.filter (S ⊆ ·), (2 : ℝ) ^ (Fintype.card α - A.card) :=
          Finset.sum_comm' (fun A S => by simp [and_comm])
      _ ≤ ∑ S : Finset α, μ ^ (Fintype.card α - S.card) := Finset.sum_le_sum fun S _ => hS S
      _ = (1 + μ) ^ Fintype.card α := by
          have h := Finset.sum_pow_mul_eq_add_pow (1 : ℝ) μ (univ : Finset α)
          rw [powerset_univ, card_univ] at h
          rw [← h]
          simp
  rw [div_pow, le_div_iff₀ (by positivity)]
  linarith

/-- **Theorem 1, second part.** `s₃(n) ≤ (n+1) ((1 + μ)/2)ⁿ`, for every finite ground set of size
`n` and every family. -/
theorem cap_bound {μ : ℝ} (hμ : capCapacity ≤ μ) {F : Finset (Finset α)}
    (hF : SunflowerFree 3 F) :
    (F.card : ℝ) ≤ (Fintype.card α + 1) * ((1 + μ) / 2) ^ Fintype.card α :=
  card_le_succ_mul_of fun j =>
    cap_antichain_bound hμ (layer_sunflowerFree hF j) (layer_antichain F j)

end Sunflower
