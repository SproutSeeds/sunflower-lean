import DirectShort
import DirectProducts
import DirectRelayA
import DirectRelayB
import DirectRelayC
import DirectRelayD
import DirectRelayE
import DirectRelayF
import DirectRelayG
import DirectRelayH
import DirectRelayI
import DirectRelayJ
import DirectLayers
import DirectTiles
import DirectNested
import LogRefinement

/-!
Direct logarithm comparison on all 1,263 rows from Naslund's December 28 sunflower
certificate, followed by the direct logarithmic comparison. No new geometry.
-/
namespace Shannon.Flower.Wide.Direct
open Tensor Target Tangent
open Certificate (samples)
open Refinement (W R D squareLower squarings ref3)
set_option maxRecDepth 16384
set_option maxHeartbeats 32000000

def aggregate : Bill :=
  ((((DirectShort.result.plus DirectProducts.result).plus (DirectRelayA.result.plus DirectRelayB.result)).plus ((DirectRelayC.result.plus DirectRelayD.result).plus (DirectRelayE.result.plus DirectRelayF.result))).plus (((DirectRelayG.result.plus DirectRelayH.result).plus (DirectRelayI.result.plus DirectRelayJ.result)).plus ((DirectLayers.result.plus DirectTiles.result).plus DirectNested.result)))

theorem checked : Checked samples aggregate :=
  ((((DirectShort.verified.plus DirectProducts.verified).plus (DirectRelayA.verified.plus DirectRelayB.verified)).plus ((DirectRelayC.verified.plus DirectRelayD.verified).plus (DirectRelayE.verified.plus DirectRelayF.verified))).plus (((DirectRelayG.verified.plus DirectRelayH.verified).plus (DirectRelayI.verified.plus DirectRelayJ.verified)).plus ((DirectLayers.verified.plus DirectTiles.verified).plus DirectNested.verified)))

def T : ℕ := 2250890084750482737385610528084435
def lastBill : Bill :=
  ⟨T, 0, times W ⟨scale * radix^3, 0, scale⟩⟩

theorem exactCheck : (aggregate.plus lastBill).wins = true := by decide +kernel
/-- Cancellation of the log terms gives the lower bound before exponentiating. -/
theorem logLower (M : Panel samples) :
    -(T : ℝ) / ((W:ℝ) * scale) < M.delta 3 := by
  by_contra! h
  have hp : (0:ℝ) < (W:ℝ) * scale := by norm_num [W,scale]
  have small := (le_div_iff₀ hp).mp h
  have hpulse := meaning_direct (x := M.delta) (i := 3) (by decide +kernel)
  have hlast : lastBill.Sound M.delta := by
    refine ⟨_,hpulse.times W,?_⟩
    change (T:ℝ) + (W:ℝ) * ((scale:ℝ) * M.delta 3) ≤ ((0:ℕ):ℝ)
    push_cast
    linarith only [small]
  exact Bill.Sound.no_win M.bounded ((checked M).plus hlast) exactCheck

def N : ℕ := 15860586704673303540600560969
def E : ℕ := 10^28

theorem endpoint : (N:ℝ) / E ≤
    Real.exp (-(T:ℝ) / ((W:ℝ)*scale)) * ((R:ℝ) / scale) := by
  have v := squareLower (D-T) D 64 (by decide +kernel)
  rw [show (2:ℝ)^64 * ((↑(D-T):ℝ)/D - 1) =
    -(T:ℝ) / ((W:ℝ)*scale) by rw [Nat.cast_sub (by decide +kernel : T ≤ D)]; norm_num [D,W,scale,T]] at v
  refine le_trans ?_ (mul_le_mul_of_nonneg_right v (by norm_num [R,scale]))
  rw [div_mul_div_comm,div_le_div_iff₀ (by norm_num [E]) (by norm_num [D,scale])]
  exact_mod_cast (show N * (D*scale) ≤ squarings (D-T) D 64 * R * E by decide +kernel)

/-- A strict capacity bound at unchanged weights with direct log comparisons. -/
theorem improved : 1.5860586704673303540600560969 < capacity S2 := by
  by_contra! h
  obtain ⟨V⟩ := global_exists (Binary.sun 1)
  obtain ⟨g⟩ := geometry V
  have eq : S V 1 1 = capacity S2 := by
    rw [congrFun (section_one V) 1,Binary.exact_sunflower]
  have upper : S V 1 1 ≤ 2 := by rw [eq]; exact h.trans (by norm_num)
  let M := Panel.make samples g upper
  have hlog := logLower M
  change -(T:ℝ) / ((W:ℝ)*scale) <
    Real.log (S V 1 1) - Real.log ((samples.ref 3:ℝ) / scale) at hlog
  rw [ref3,lt_sub_iff_add_lt] at hlog
  have hh := Real.exp_lt_exp.mpr hlog
  have pos : 0 < S V 1 1 := lt_of_lt_of_le (by norm_num : (0:ℝ) < 1) M.lowerS
  rw [Real.exp_add,Real.exp_log (by norm_num [R,scale] : (0:ℝ)<R/(scale:ℝ)),
    Real.exp_log pos,eq] at hh
  exact (not_lt.mpr h) (lt_of_eq_of_lt (by norm_num [N,E]) (lt_of_le_of_lt endpoint hh))

open Filter

/-- The bound applies to ordinary families of subsets in every sufficiently large dimension. -/
theorem ordinary :
    ∀ᶠ n : ℕ in atTop, ∃ (ι : Type) (f : Fintype ι) (F : ι → Set (Fin n)),
      SunflowerFree F ∧ (1.5860586704673303540600560969:ℝ)^n < (@Fintype.card ι f : ℝ) :=
  eventually_sunflower_free (by norm_num) improved

theorem strict_gain : (1.5860584602998442079668492840:ℝ) < 1.5860586704673303540600560969 := by norm_num

end Shannon.Flower.Wide.Direct
