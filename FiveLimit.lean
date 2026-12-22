module

public import FiveBound

@[expose] public section

open Finset Sunflower Transfer
noncomputable section
namespace Five

/- On a one point ground set the two possible upper endpoints have
   probabilities 2/3 and 1/3. Compute the actual separator degrees first. -/
private def pointChain : Finset (Finset (Fin 1)) := {∅, {0}}

private lemma degreeZeroConstant {V : Finset (Finset (Fin 1))} {f : V → ℚ}
    (hf : f ∈ lowDeg V 0) (X Y : V) : f X = f Y := by
  unfold lowDeg at hf
  induction hf using Submodule.span_induction with
  | mem g hg =>
    obtain ⟨J, hJ, rfl⟩ := hg
    have he : J = ∅ := card_eq_zero.mp (Nat.eq_zero_of_le_zero hJ)
    simp [res, mono, he]
  | zero => rfl
  | add x y _ _ hx hy => simp only [Pi.add_apply, hx, hy]
  | smul a x _ hx => simp only [Pi.smul_apply, hx]

private lemma singletonDegree : sepDeg ({∅} : Finset (Finset (Fin 1))) ∅ = 0 := by
  apply Nat.eq_zero_of_le_zero
  rw [sepDeg_le_iff]
  refine Submodule.subset_span ⟨∅, by simp, ?_⟩
  funext X
  have he : X.val = ∅ := mem_singleton.mp X.property
  simp [res, mono, pt, he]

private lemma chainDegree : sepDeg pointChain ∅ = 1 := by
  have hu := (sepDeg_le_iff pointChain ∅ _).mpr (pt_mem_lowDeg pointChain ∅)
  rw [Fintype.card_fin] at hu
  have hn : sepDeg pointChain ∅ ≠ 0 := by
    intro h
    have hm := pt_mem_lowDeg_sepDeg pointChain ∅
    rw [h] at hm
    have bad := degreeZeroConstant hm ⟨∅, by simp [pointChain]⟩
      ⟨{0}, by simp [pointChain]⟩
    simp [pt] at bad
  omega

private lemma chainMean :
    av (univ \ (∅ : Finset (Fin 1))) 3 (fun R =>
      value (scale (∅ : Finset (Fin 1)) ∅) (entry pointChain ∅ ∅ (∅ ∪ R))) =
      (2*q+T)/(3*ρ^2) := by
  have hu0 : up pointChain ∅ ∅ ∅ = 0 := by
    rw [up, show asc pointChain ∅ ∅ ∅ = {∅} by decide, singletonDegree]
  have hu1 : up pointChain ∅ ∅ {0} = 1 := by
    rw [up, show asc pointChain ∅ ∅ {0} = pointChain by decide, chainDegree]
  have hd (H : Finset (Fin 1)) : dn pointChain ∅ ∅ H = 0 := by
    have he : Oriented.tailOf (fun X => OrderDual.toDual X.card)
        (interval pointChain ∅ H) ∅ = {∅} := by
      ext X
      rw [Oriented.tailOf, mem_filter, mem_singleton]
      constructor
      · intro h
        exact card_eq_zero.mp (Nat.eq_zero_of_le_zero h.2)
      · rintro rfl
        exact ⟨mem_interval.mpr ⟨by simp [pointChain], by simp, by simp⟩, le_rfl⟩
    rw [dn, he, singletonDegree]
  rw [sdiff_empty, show (univ : Finset (Fin 1)) = insert 0 ∅ by decide,
    av_insert (by simp) 3 (by norm_num), av_empty, av_empty]
  have hp := ρpos
  have hb := βpos
  simp [value, entry, scale, hu0, hu1, hd, T]
  field_simp
  ring

private lemma chainMeanLt : (2*q+T)/(3*ρ^2) < 1/1.24993 := by
  have hl : (0.850449:ℝ) < ρ := by linarith only [base_eq, ck_three_bounds.1]
  have hq : q ≤ 0.6151 := by unfold q; linarith only [zlo]
  have hT : T ≤ 0.505724 := by
    unfold T β
    rw [div_le_iff₀ (by norm_num)]
    linarith only [zhi]
  rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
  linarith only [hq, hT, pow_le_pow_left₀ (by norm_num) hl.le 2]

/-- The uncorrected local mean on a legal one point example is below
    1/1.24993. This limits a uniform lower estimate for this particular
    score before the sum over A and S. -/
theorem local_limit :
    let F : Finset (Finset (Fin 1)) := {∅, {0}}
    let A : Finset (Fin 1) := ∅
    let μ := av (univ \ A) 3 (fun R => value (scale A A) (entry F A A (A ∪ R)))
    SunflowerFree 3 F ∧ A ∈ F ∧ μ = (2*q+T)/(3*ρ^2) ∧ μ < 1/1.24993 := by
  refine ⟨?_, by simp, chainMean, chainMean.trans_lt chainMeanLt⟩
  intro X _ h
  have hc := Fintype.card_le_of_injective X h.1
  norm_num at hc

end Five

#print axioms Five.local_limit
