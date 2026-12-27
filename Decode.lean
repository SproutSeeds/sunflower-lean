module

public import Decorate
public import Recover

@[expose] public section

open Finset Sunflower
namespace Growth

/-- Put any family of synchronized Boolean words on a large enough ground set. -/
theorem support {I T : Type} [Fintype I] (A : Finset T) (f : T → I → Bool)
    (hu : ∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ A, (∀ i, hit (f a i) (f b i) (f c i)) → a = b ∧ b = c)
    {n : ℕ} (hn : Fintype.card I ≤ n) :
    A.card ≤ sp 3 n := by
  classical
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card I ≤ Fintype.card (Fin n) by simpa)
  let row := fun a => (univ.filter fun i => f a i = true).map e
  have hm (a i) : e i ∈ row a ↔ f a i = true := by simp [row]
  have agree : ∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ A, row a ∩ row b = row a ∩ row c →
      row a ∩ row b = row b ∩ row c → a = b ∧ b = c := by
    intro a ha b hb c hc h g
    apply hu a ha b hb c hc
    intro i
    have h₁ := congrArg (fun s : Finset (Fin n) => e i ∈ s) h
    have h₂ := congrArg (fun s : Finset (Fin n) => e i ∈ s) g
    simp only [mem_inter,hm] at h₁ h₂
    constructor <;> apply Bool.eq_iff_iff.mpr <;> simp only [Bool.and_eq_true]
    · exact iff_of_eq h₁
    · exact iff_of_eq h₂
  have inj : Set.InjOn row ↑A := by
    intro a ha b hb h
    exact (agree a ha b hb b hb rfl (by rw [h])).1
  have good : SunflowerFree 3 (A.image row) := by
    rintro x hx ⟨hine,C,hc⟩
    obtain ⟨a,ha,h₁⟩ := mem_image.mp (hx 0)
    obtain ⟨b,hb,h₂⟩ := mem_image.mp (hx 1)
    obtain ⟨c,hd,h₃⟩ := mem_image.mp (hx 2)
    have he := (agree a ha b hb c hd
      (by rw [h₁,h₂,h₃,hc 0 1 (by decide),hc 0 2 (by decide)])
      (by rw [h₁,h₂,h₃,hc 0 1 (by decide),hc 1 2 (by decide)])).1
    exact hine.ne (show (0 : Fin 3) ≠ 1 by decide) (by rw [←h₁,←h₂,he])
  simpa only [card_image_iff.mpr inj] using card_le_sp good

abbrev Places (k : ℕ) := (Fin k × Fin 5) ⊕ (Fin k × Fin 10) ⊕ Unit
abbrev Msg (k : ℕ) := Σ _ : Fin k → ℕ, Fin k → ℕ

def transmit {k : ℕ} (x : Msg k) : Places k → Bool
  | .inl (i,j) => Walk.inside 5 (send (x.1 i) (x.2 i)) j
  | .inr (.inl (i,j)) => (x.2 i).testBit j
  | .inr (.inr _) => Walk.terminal k false x.1

theorem valid {k : ℕ} (F : (Fin k → Mode) → Finset (Fin k → ℕ))
    (hm : ∀ a, ∀ x ∈ F a, ∀ i, x i ∈ letters (a i))
    (hs : ∀ a, strong (F a))
    {n : ℕ} (hn : 15*k+1 ≤ n) :
    ((Walk.paths hubs 5 k false).sigma (fun a => F (roles a))).card ≤ sp 3 n := by
  refine support _ transmit ?_ ?_
  · rintro ⟨a,x⟩ hx ⟨b,y⟩ hy ⟨c,z⟩ hz h
    simp only [mem_sigma] at hx hy hz
    obtain ⟨h₁,h₂,hf,hu⟩ := recover_all hx.1 hy.1 hz.1 (hm _ x hx.2) (hm _ y hy.2)
      (hm _ z hz.2) (fun i j => h (.inl (i,j))) (fun i j => h (.inr (.inl (i,j))))
      (h (.inr (.inr ())))
    have he := hs (roles c) x (by rw [← h₂,← h₁]; exact hx.2) y
      (by rw [← h₂]; exact hy.2) z hz.2 hf
    obtain ⟨rfl,rfl⟩ := hu he.1 he.2
    rw [he.1,he.2]
    exact ⟨rfl,rfl⟩
  · simp only [Places,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin,Fintype.card_unit]
    omega

/-- Quantitative assembly for arbitrary valid letter prices. -/
theorem build {p : Mode → ℝ} (hs : ∀ m, Price (letters m) (p m)) (hp : ∀ m, 0 ≤ p m) :
    ∃ c : ℝ, 0 < c ∧ ∀ k n : ℕ, 15*k+1 ≤ n →
    c * (∑ a ∈ Walk.paths hubs 5 k false, Walk.val (fun j => p (mode j)) a) ≤ sp 3 n := by
  obtain ⟨c,hc,h⟩ := arbitrary hs hp
  refine ⟨c,hc,fun k n hn => ?_⟩
  have he := fun a : Fin k → Mode => h (Fin k) a
  unfold Pack at he
  choose F hm hu hb using he
  have hl := valid F hm hu hn
  refine le_trans ?_ (Nat.cast_le.mpr hl)
  rw [card_sigma,Nat.cast_sum, mul_sum]
  exact sum_le_sum fun a _ => hb (roles a)

end Growth
#print axioms Growth.support
#print axioms Growth.valid
#print axioms Growth.build
