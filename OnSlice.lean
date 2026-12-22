module

public import Sunflower

@[expose] public section

/- A homogeneous dimension estimate on a single layer. The uniformity
   assumption is essential here. The ground set of variables is H \ S. -/
open Finset Sunflower
noncomputable section
namespace Windows
variable {α : Type*} [DecidableEq α]

/-- Choosing a set of size k containing J amounts to choosing k − |J|
    further elements. This also transports arbitrary summands. -/
lemma above {M : Type*} [AddCommMonoid M] {J T : Finset α} {k : ℕ}
    (hJ : J ⊆ T) (hk : J.card ≤ k) (f : Finset α → M) :
    ∑ K ∈ powersetCard k T with J ⊆ K, f K =
    ∑ R ∈ powersetCard (k - J.card) (T \ J), f (J ∪ R) := by
  refine sum_nbij' (fun K => K \ J) (fun R => J ∪ R) ?_ ?_ ?_ ?_ ?_
  · intro K hK
    obtain ⟨h, hj⟩ := mem_filter.mp hK
    obtain ⟨hsub, hcard⟩ := mem_powersetCard.mp h
    exact mem_powersetCard.mpr ⟨sdiff_subset_sdiff hsub le_rfl,
      by rw [card_sdiff_of_subset hj, hcard]⟩
  · intro R hR
    obtain ⟨hs, hc⟩ := mem_powersetCard.mp hR
    have hdis : Disjoint J R := disjoint_sdiff.mono_right hs
    exact mem_filter.mpr ⟨mem_powersetCard.mpr ⟨union_subset hJ (hs.trans sdiff_subset),
      by rw [card_union_of_disjoint hdis, hc, Nat.add_sub_of_le hk]⟩, subset_union_left⟩
  · intro K hK
    exact union_sdiff_of_subset (mem_filter.mp hK).2
  · intro R hR
    exact union_sdiff_cancel_left (disjoint_sdiff.mono_right (mem_powersetCard.mp hR).1)
  · intro K hK
    rw [union_sdiff_of_subset (mem_filter.mp hK).2]

lemma nAbove {J T : Finset α} {k : ℕ} (hJ : J ⊆ T) (hk : J.card ≤ k) :
    ((powersetCard k T).filter (J ⊆ ·)).card =
      (T.card - J.card).choose (k - J.card) := by
  simpa [card_powersetCard, card_sdiff_of_subset hJ] using above hJ hk (fun _ => (1 : ℕ))

private lemma extendEval {D B J : Finset α} {d m : ℕ} (hB : B ⊆ D)
    (hm : B.card = m) (hj : J.card ≤ d) :
    ∑ K ∈ powersetCard d D with J ⊆ K, mono K B =
      ((m - J.card).choose (d - J.card) : ℚ) * mono J B := by
  by_cases h : J ⊆ B
  · have he : (((powersetCard d D).filter (J ⊆ ·)).filter (· ⊆ B)) =
        (powersetCard d B).filter (J ⊆ ·) := by
      ext K
      simp only [mem_filter, mem_powersetCard]
      exact ⟨fun ⟨⟨⟨_, hc⟩, hjk⟩, hkb⟩ => ⟨⟨hkb, hc⟩, hjk⟩,
        fun ⟨⟨hkb, hc⟩, hjk⟩ => ⟨⟨⟨hkb.trans hB, hc⟩, hjk⟩, hkb⟩⟩
    simp [mono, h, sum_boole, he, nAbove h hj, hm]
  · rw [show mono J B = 0 by simp [mono, h], mul_zero]
    apply sum_eq_zero
    intro K hK
    have hn : ¬ K ⊆ B := fun hK' => h ((mem_filter.mp hK).2.trans hK')
    simp [mono, hn]

private lemma outside {S K X : Finset α} (hk : Disjoint K S) :
    mono K X = mono K (X \ S) := by
  have h : K ⊆ X ↔ K ⊆ X \ S :=
    ⟨fun h a ha => mem_sdiff.mpr ⟨h ha, disjoint_left.mp hk ha⟩, fun h => h.trans sdiff_subset⟩
  simp only [mono, h]

variable [Fintype α]

/-- On a layer, monomials of degree exactly d suffice when d ≤ m. -/
lemma span_on_slice {U : Finset (Finset α)} {S H : Finset α} {d m : ℕ}
    (hU : ∀ X ∈ U, S ⊆ X ∧ X ⊆ H) (hc : ∀ X ∈ U, (X \ S).card = m)
    (hd : d ≤ m) :
    lowDeg U d ≤ Submodule.span ℚ
      (((powersetCard d (H \ S)).image fun J => res U (mono J) : Finset _) : Set (U → ℚ)) := by
  refine (lowDeg_le_span hU d).trans (Submodule.span_le.mpr ?_)
  intro y hy
  obtain ⟨J, hJ, rfl⟩ := mem_image.mp hy
  obtain ⟨hJD, hj⟩ := mem_filter.mp hJ
  have hjS : Disjoint J S := sdiff_disjoint.mono_left (mem_powerset.mp hJD)
  let c : ℚ := (m - J.card).choose (d - J.card)
  have hp : c ≠ 0 := by
    unfold c
    exact_mod_cast (Nat.choose_pos (Nat.sub_le_sub_right hd J.card)).ne'
  have he : c • res U (mono J) =
      ∑ K ∈ powersetCard d (H \ S) with J ⊆ K, res U (mono K) := by
    funext X
    simp only [Pi.smul_apply, smul_eq_mul, res, Finset.sum_apply]
    rw [outside hjS, ← extendEval (sdiff_subset_sdiff (hU X.1 X.2).2 (le_refl S))
      (hc X.1 X.2) hj]
    refine sum_congr rfl fun K hK => ?_
    exact (outside (sdiff_disjoint.mono_left
      (mem_powersetCard.mp (mem_filter.mp hK).1).1)).symm
  apply (Submodule.smul_mem_iff _ hp).mp
  rw [he]
  apply Submodule.sum_mem
  intro K hK
  exact Submodule.subset_span (show res U (mono K) ∈
    (powersetCard d (H \ S)).image (fun J => res U (mono J)) from
    mem_image_of_mem _ (mem_filter.mp hK).1)

/-- Homogeneous version of Della Fiore's dimension estimate, valid even
    when the family has sunflowers. -/
theorem slice_bound {U : Finset (Finset α)} {S H : Finset α} {d m : ℕ}
    (hU : ∀ X ∈ U, S ⊆ X ∧ X ⊆ H) (hc : ∀ X ∈ U, (X \ S).card = m)
    (hd : d ≤ m) :
    (U.filter fun A => sepDeg U A ≤ d).card ≤ (H \ S).card.choose d := by
  classical
  let K := (powersetCard d (H \ S)).image fun J => res U (mono J)
  calc
    _ ≤ Module.finrank ℚ (lowDeg U d) := by
      apply card_le_finrank_of_triangular (fun _ => (0 : ℕ)) d (filter_subset _ _)
      intro A hA
      refine ⟨pt U A, (sepDeg_le_iff U A d).mp (mem_filter.mp hA).2, fun B hB => ⟨?_, ?_⟩⟩
      · intro h
        simp [pt, h]
      · intro h _
        simp [pt, h]
    _ ≤ Module.finrank ℚ (Submodule.span ℚ (K : Set (U → ℚ))) :=
        Submodule.finrank_mono (span_on_slice hU hc hd)
    _ ≤ K.card := finrank_span_finset_le_card _
    _ ≤ (powersetCard d (H \ S)).card := card_image_le
    _ = _ := card_powersetCard _ _

#print axioms Windows.slice_bound
end Windows
