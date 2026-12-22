module

public import Tails

@[expose] public section

/- Leave some points aside and give them to each of three slots in turn.
   The resulting three partitions share six events. -/
open Finset Sunflower
noncomputable section
namespace Windows
variable {α : Type*} [DecidableEq α]

private lemma thirds (V : Finset α) {k : ℕ} (h : k+k+k = V.card)
    (z : Finset α → ℕ)
    (hz : ∀ R ⊆ V, ∀ T ⊆ V \ R, 2 ≤ z R + z T + z ((V \ R) \ T)) :
    2 * V.card.choose k ≤ 3 * ∑ R ∈ powersetCard k V, z R := by
  have hc := coupling V h (fun R => 2-z R) z z (by
    intro R hr T ht
    have := hz R hr T ht
    omega)
  rw [← add_mul] at hc
  have hl := Nat.le_of_mul_le_mul_right hc (Nat.choose_pos (by omega))
  have hu : 2 * V.card.choose k ≤
      (∑ R ∈ powersetCard k V, (2-z R)) + ∑ R ∈ powersetCard k V, z R := by
    rw [← sum_add_distrib]
    calc
      _ = ∑ _R ∈ powersetCard k V, 2 := by simp [card_powersetCard, mul_comm]
      _ ≤ _ := sum_le_sum fun R _ => by omega
  omega

private lemma augment (V : Finset α) (e k : ℕ) (hn : e+k+k+k = V.card)
    (g : Finset α → ℕ) :
    (∑ E ∈ powersetCard e V, ∑ R ∈ powersetCard k (V \ E), g (E ∪ R)) =
    (∑ B ∈ powersetCard (e+k) V, g B) * (e+k).choose e := by
  calc
    _ = ∑ E ∈ powersetCard e V, ∑ T ∈ powersetCard (k+k) (V \ E), g (V \ T) := by
      refine sum_congr rfl fun E he => ?_
      obtain ⟨hE, hc⟩ := mem_powersetCard.mp he
      have hs : k+(k+k) = (V \ E).card := by rw [card_sdiff_of_subset hE]; omega
      rw [← Windows.complement _ hs (fun T => g (V \ T))]
      refine sum_congr rfl fun R hr => ?_
      have hR := (mem_powersetCard.mp hr).1.trans (sdiff_subset : V \ E ⊆ V)
      have hswap : V \ ((V \ E) \ R) = E ∪ R := by
        ext x
        have h1 : x ∈ E → x ∈ V := fun h => hE h
        have h2 : x ∈ R → x ∈ V := fun h => hR h
        simp only [mem_sdiff, mem_union]
        tauto
      rw [hswap]
    _ = _ := by
      rw [second V e (k+k) (fun T => g (V \ T)),
          Windows.complement V (show k+k+(e+k) = V.card by omega) g,
          show V.card-(k+k) = e+k by omega]

lemma grouped (V : Finset α) {e k : ℕ} (hn : e+k+k+k = V.card)
    (f g : Finset α → ℕ)
    (h : ∀ E ⊆ V, ∀ R ⊆ V \ E, ∀ T ⊆ (V \ E) \ R,
      let U := ((V \ E) \ R) \ T
      2 ≤ (f R + g (E ∪ R)) + (f T + g (E ∪ T)) + (f U + g (E ∪ U))) :
    2 * (V.card.choose k * (V.card-k).choose e) ≤
      3 * ((∑ R ∈ powersetCard k V, f R) * (V.card-k).choose e +
        (∑ B ∈ powersetCard (e+k) V, g B) * (e+k).choose e) := by
  rw [← second V e k f, ← augment V e k hn g, ← sum_add_distrib, mul_sum,
      pairs V.card k e]
  calc
    _ = ∑ _E ∈ powersetCard e V, 2 * (V.card-e).choose k := by
      simp [card_powersetCard, mul_left_comm]
    _ ≤ _ := by
      refine sum_le_sum fun E hE => ?_
      obtain ⟨hs, hc⟩ := mem_powersetCard.mp hE
      have he : (V \ E).card = V.card-e := by rw [card_sdiff_of_subset hs, hc]
      rw [← he, ← sum_add_distrib]
      exact thirds _ (by omega) (fun R => f R + g (E ∪ R)) (h E hs)

variable [Fintype α]

private lemma rotated {F : Finset (Finset α)} {j m u v : ℕ}
    (hu : ∀ A ∈ F, A.card = j) (hf : SunflowerFree 3 F)
    {A S E R T U : Finset α} (ha : A ∈ F) (hs : S ⊆ A) (hc : S.card = j-m)
    (hcut : m ≤ 2*u+v+2) (he : E ⊆ univ \ A)
    (hr : R ⊆ (univ \ A) \ E) (ht : T ⊆ (univ \ A) \ E) (hw : U ⊆ (univ \ A) \ E)
    (hrt : Disjoint R T) (hrw : Disjoint R U) (htw : Disjoint T U) :
    1 ≤ (if sepDeg (interval F S (A ∪ R)) A ≤ u then 1 else 0) +
        (if sepDeg (interval F S (A ∪ T)) A ≤ u then 1 else 0) +
        (if sepDeg (interval F S (A ∪ (E ∪ U))) A ≤ v then 1 else 0) := by
  obtain ⟨hr', hre⟩ := subset_sdiff.mp hr
  obtain ⟨ht', hte⟩ := subset_sdiff.mp ht
  have hT := subset_sdiff.mpr ⟨ht', hrt.symm⟩
  have hU : E ∪ U ⊆ ((univ \ A) \ R) \ T :=
    subset_sdiff.mpr ⟨subset_sdiff.mpr ⟨union_subset he (hw.trans sdiff_subset),
      disjoint_union_left.mpr ⟨hre.symm, hrw.symm⟩⟩,
      disjoint_union_left.mpr ⟨hte.symm, htw.symm⟩⟩
  have hb := budget hu hf ha hs hr' hT hU
  rw [hu A ha, hc] at hb
  split_ifs <;> omega

theorem three_count {F : Finset (Finset α)} {j m u v k e : ℕ}
    (hu : ∀ A ∈ F, A.card = j) (hf : SunflowerFree 3 F)
    (hn : e+k+k+k = Fintype.card α-j) (hcut : m ≤ 2*u+v+2) (hm : m ≤ j) :
    2 * (total F j m k * (Fintype.card α-j-k).choose e) ≤
      3 * (low F j m k u * (Fintype.card α-j-k).choose e +
        low F j m (e+k) v * (e+k).choose e) := by
  rw [← total_count k hu hm]
  unfold low count
  simp only [sum_mul, ← sum_add_distrib, mul_sum]
  refine sum_le_sum fun A ha => sum_le_sum fun S hS => ?_
  simp only [← mul_sum, ← sum_mul]
  let V := univ \ A
  have hc : V.card = Fintype.card α - j := by
    unfold V
    rw [card_sdiff_of_subset (subset_univ A), card_univ, hu A ha]
  simp only [one_mul, sum_const, smul_eq_mul, card_powersetCard, ← hc]
  change 2 * (V.card.choose k * (V.card-k).choose e) ≤ _
  apply grouped V (hn.trans hc.symm)
  intro E he R hr T ht
  obtain ⟨hs, hsc⟩ := mem_powersetCard.mp hS
  obtain ⟨ht', htr⟩ := subset_sdiff.mp ht
  let U := ((V \ E) \ R) \ T
  have hw : U ⊆ V \ E := sdiff_subset.trans sdiff_subset
  have hwr : Disjoint U R := sdiff_disjoint.mono_left sdiff_subset
  have hwt : Disjoint U T := sdiff_disjoint
  have h1 := rotated hu hf ha hs hsc hcut he hr ht' hw htr.symm hwr.symm hwt.symm
  have h2 := rotated hu hf ha hs hsc hcut he ht' hw hr hwt.symm htr hwr
  have h3 := rotated hu hf ha hs hsc hcut he hw hr ht' hwr hwt htr.symm
  dsimp only [U, V] at h1 h2 h3 ⊢
  omega

/-- A coupling of three different partitions gives a bound with two costs. -/
theorem three_bound {F : Finset (Finset α)} {j m u v k e : ℕ}
    (hu : ∀ A ∈ F, A.card = j) (hf : SunflowerFree 3 F)
    (hn : e+k+k+k = Fintype.card α-j) (hcut : m ≤ 2*u+v+2) (hm : m ≤ j)
    (ha : u ≤ m) (hb : v ≤ m) :
    (F.card : ℚ) ≤ 3/2 * (Fintype.card α).choose j *
      (ratio m k u + ratio m (e+k) v) := by
  by_cases he : F.Nonempty
  · let N := Fintype.card α - j
    have nh : e+k+k+k = N := hn
    have ht : 0 < total F j m k := pos_total he hm (by omega)
    have hs : 0 < (N-k).choose e := Nat.choose_pos (by omega)
    have hg : total F j m (e+k) * (e+k).choose e = total F j m k * (N-k).choose e := by
      unfold total
      rw [mul_assoc, mul_assoc _ ((Fintype.card α-j).choose k)]
      rw [Nat.choose_symm_add, Nat.choose_mul (by omega : k ≤ e+k), Nat.add_sub_cancel]
    have hp : (2 : ℚ)/3 ≤
        (low F j m k u : ℚ) / total F j m k +
        (low F j m (e+k) v : ℚ) / total F j m (e+k) := by
      rw [scale (a := low F j m k u) hs,
          scale (a := low F j m (e+k) v) (Nat.choose_pos (show e ≤ e+k by omega)), hg,
          ← add_div, div_le_div_iff₀ (by norm_num)
            (show (0:ℚ) < ((total F j m k * (N-k).choose e : ℕ) : ℚ) by
              exact_mod_cast Nat.mul_pos ht hs), mul_comm _ (3:ℚ)]
      exact_mod_cast three_count hu hf hn hcut hm
    have h := hp.trans (add_le_add (lower_tail hu he hm (by omega) ha)
      (lower_tail hu he hm (by omega) hb))
    have hF : 0 < (F.card : ℚ) := by exact_mod_cast card_pos.mpr he
    rw [← mul_add, div_mul_eq_mul_div, le_div_iff₀ hF] at h
    linarith only [h]
  · rw [not_nonempty_iff_eq_empty.mp he, card_empty, Nat.cast_zero]
    unfold ratio
    positivity

#print axioms Windows.three_bound
end Windows
