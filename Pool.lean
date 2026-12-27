module

public import Wiring

@[expose] public section

-- XorDepth
section
/- A finite binary flag. Read the functionals in decreasing priority.
   A small value of height corresponds to a long prefix of zeroes. -/
open Finset
open scoped symmDiff
namespace Tower
noncomputable section

abbrev Bit := ZMod 2
abbrev Row (I : Type) := I → Bit
abbrev Deck (I : Type) := Equiv.Perm (Row I)

lemma dbl (b : Bit) : b+b = 0 := (show ∀ x : ZMod 2, x+x = 0 by decide) b

variable {I : Type} [DecidableEq I] {A B : Finset I}

def test (A : Finset I) (x : Row I) : Bit := ∑ i ∈ A, x i

lemma test_add (A B : Finset I) (x : Row I) :
    test (A ∆ B) x = test A x + test B x := by
  have ha : test (A \ B) x + test (A ∩ B) x = test A x := by
    simpa [test,sdiff_inter_self_left] using sum_sdiff (f := x) (inter_subset_left (s₁ := A) (s₂ := B))
  have hb : test (B \ A) x + test (A ∩ B) x = test B x := by
    simpa [test,inter_comm B A,sdiff_inter_self_right] using sum_sdiff (f := x) (inter_subset_right (s₁ := A) (s₂ := B))
  have hd : Disjoint (A \ B) (B \ A) := by
    exact disjoint_left.mpr fun _ h k => (mem_sdiff.mp h).2 (mem_sdiff.mp k).1
  rw [symmDiff_def,show test (A \ B ∪ B \ A) x = _ from sum_union hd,←ha,←hb]
  change test (A \ B) x + test (B \ A) x = _
  rw [add_add_add_comm,dbl,add_zero]

variable [Fintype I]

def priority (d : Deck I) (x : Row I) : ℕ :=
  ((Fintype.equivFin (Row I)) (d x)).val + 1

def ht (d : Deck I) (A : Finset I) : ℕ :=
  univ.sup fun x => if test A x = 0 then 0 else priority d x

lemma lower (d : Deck I) {x : Row I} (h : test A x ≠ 0) : priority d x ≤ ht d A := by
  simpa [ht,h] using le_sup (f := fun y => if test A y = 0 then 0 else priority d y)
    (mem_univ x)

lemma upper (d : Deck I) (A : Finset I) {v : ℕ}
    (h : ∀ x, test A x ≠ 0 → priority d x ≤ v) : ht d A ≤ v := by
  unfold ht
  refine Finset.sup_le_iff.mpr fun x _ => ?_
  split_ifs with hx
  · exact Nat.zero_le _
  exact h x hx

lemma positive (d : Deck I) (ha : A.Nonempty) : 0 < ht d A := by
  obtain ⟨i,hi⟩ := ha
  let x : Row I := fun j => if i = j then 1 else 0
  have he : test A x ≠ 0 := by simp [test,x,hi]
  exact lt_of_lt_of_le (Nat.succ_pos _) (lower d he)

lemma at_height (d : Deck I) (ha : A.Nonempty) :
    ∃ x, test A x ≠ 0 ∧ priority d x = ht d A := by
  obtain ⟨x,_,h⟩ := exists_mem_eq_sup _ univ_nonempty
    (fun y => if test A y = 0 then 0 else priority d y)
  by_cases hx : test A x = 0
  · exact False.elim ((positive d ha).ne' (h.trans (ite_eq_left hx)))
  exact ⟨x,hx,((h.trans (ite_eq_right hx))).symm⟩

theorem ultrametric (d : Deck I) (A B : Finset I) :
    ht d (A ∆ B) ≤ max (ht d A) (ht d B) := by
  apply upper
  intro x hx
  rw [test_add] at hx
  by_cases ha : test A x = 0
  · exact le_max_of_le_right (lower d (by simpa [ha] using hx))
  exact le_max_of_le_left (lower d ha)

theorem drop (d : Deck I) (ha : A.Nonempty) (hb : B.Nonempty) (he : ht d A = ht d B) :
    ht d (A ∆ B) < ht d A := by
  obtain ⟨x,hx,hx'⟩ := at_height d ha
  obtain ⟨y,hy,hy'⟩ := at_height d hb
  have hin : Function.Injective (priority d) := by
    intro a b h
    exact d.injective ((Fintype.equivFin (Row I)).injective (Fin.ext (Nat.succ.inj h)))
  have hxy : y = x := hin (hy'.trans (he.symm.trans hx'.symm))
  subst y
  unfold ht
  refine (Finset.sup_lt_iff (show (⊥ : ℕ) < ht d A from positive d ha)).mpr ?_
  intro z _
  split_ifs with hz
  · exact positive d ha
  have hv := (lower d hz).trans (ultrametric d A B)
  rw [←he,max_self] at hv
  refine lt_of_le_of_ne hv fun h => hz ?_
  have hzx := hin (h.trans hx'.symm)
  subst z
  rw [test_add]
  exact (show ∀ a b : ZMod 2, a ≠ 0 → b ≠ 0 → a+b = 0 by decide) _ _ hx hy

end
end Tower
end

-- XorTwist
section
/- Elementary shear of the row functionals and its dual shear of the
   subsets. Both are involutions. -/
open Finset
open scoped symmDiff
namespace Tower
noncomputable section
variable {I : Type} [DecidableEq I] {A B C : Finset I} {i : I}

def shear (i : I) (C : Finset I) (x : Row I) : Row I :=
  Function.update x i (x i + test C x)

def twist (i : I) (C A : Finset I) : Finset I :=
  if i ∈ A then A ∆ C else A

lemma tested (i : I) (C A : Finset I) (x : Row I) :
    test A (shear i C x) = test (twist i C A) x := by
  by_cases h : i ∈ A
  · rw [twist,ite_eq_left h,test_add]
    have he : test A x = x i + ∑ j ∈ A \ {i}, x j := by
      simpa [test] using sum_update_of_mem h x (x i)
    rw [he]
    unfold shear
    change (∑ j ∈ A, Function.update x i (x i + test C x) j) = _
    rw [sum_update_of_mem h,add_right_comm]
  rw [twist,ite_eq_right h]
  exact sum_congr rfl fun j hj => Function.update_of_ne (ne_of_mem_of_not_mem hj h) _ _

lemma invol (hi : i ∉ C) : Function.Involutive (shear i C) := by
  intro x
  have he : test C (shear i C x) = test C x := by
    rw [tested,twist,ite_eq_right hi]
  change Function.update (shear i C x) i (shear i C x i + test C (shear i C x)) = _
  rw [he]
  simp [shear,add_assoc,dbl]

lemma in_sub (h : A ⊆ B) (hc : C ⊆ B) (i : I) : twist i C A ⊆ B := by
  unfold twist
  split
  · intro j hj
    exact (mem_symmDiff.mp hj).elim (fun e => h e.1) (fun e => hc e.1)
  exact h

lemma inhabited (ha : A.Nonempty) (hi : i ∉ C) : (twist i C A).Nonempty := by
  unfold twist
  split_ifs with h
  · exact ⟨i,mem_symmDiff.mpr (.inl ⟨h,hi⟩)⟩
  exact ha

lemma unshear (hi : i ∉ C) (A : Finset I) : twist i C (twist i C A) = A := by
  by_cases h : i ∈ A
  · have he : i ∈ A ∆ C := mem_symmDiff.mpr (.inl ⟨h,hi⟩)
    rw [twist,twist,ite_eq_left h,ite_eq_left he]
    ext j
    simp only [mem_symmDiff]
    tauto
  simp [twist,h]

lemma to_part (ha : A ⊆ B) (hi : i ∈ A) : twist i (B \ A) B = A := by
  rw [twist,ite_eq_left (ha hi)]
  ext j
  have := @ha j
  simp only [mem_symmDiff,mem_sdiff]
  tauto

variable [Fintype I]
def shift (hi : i ∉ C) : Equiv.Perm (Deck I) :=
  Equiv.mulRight (invol hi).toPerm

theorem reindex (hi : i ∉ C) (d : Deck I) (A : Finset I) :
    ht (shift hi d) A = ht d (twist i C A) := by
  let g := fun x => if test A x = 0 then 0 else priority (shift hi d) x
  calc
    ht (shift hi d) A = (univ.image (shear i C)).sup g := by
      rw [image_univ_of_surjective (invol hi).surjective]
      rfl
    _ = ht d (twist i C A) := by
      rw [sup_image]
      apply Finset.sup_congr rfl
      intro x _
      have e : priority (shift hi d) (shear i C x) = priority d x := by
        change ((Fintype.equivFin (Row I)) (d (shear i C (shear i C x)))).val + 1 = _
        rw [invol hi x]; rfl
      simp only [g,Function.comp_apply,e,tested]

end
end Tower
end

-- XorLottery
section
open Finset Growth.Erase
open scoped symmDiff
namespace Tower
noncomputable section

variable {I : Type} [DecidableEq I] [Fintype I] {A B C : Finset I} {d : Deck I}

def wins (d : Deck I) (B A : Finset I) : Prop :=
  ∀ C : Finset I, C ⊆ B → C.Nonempty → ht d A ≤ ht d C

theorem strict_win (h : wins d B A) (ha : A ⊆ B) (h₀ : A.Nonempty)
    (hc : C ⊆ B) (h₁ : C.Nonempty) (hne : C ≠ A) : ht d A < ht d C := by
  refine lt_of_le_of_ne (h _ hc h₁) fun he => ?_
  have hd : A ∆ C ⊆ B := by
    intro i hi
    exact (mem_symmDiff.mp hi).elim (fun e => ha e.1) (fun e => hc e.1)
  exact (drop d h₀ h₁ he).not_ge
    (h _ hd (ne_empty_iff_nonempty.mp (mt symmDiff_eq_empty.mp (Ne.symm hne))))

def options (B : Finset I) := B.powerset.erase ∅

omit [Fintype I] in
lemma member : A ∈ options B ↔ A ⊆ B ∧ A.Nonempty := by
  rw [options,mem_erase,mem_powerset,ne_empty_iff_nonempty,and_comm]

lemma lottery (d : Deck I) (hb : B.Nonempty) :
    ∑ A ∈ options B, flag (wins d B A) = 1 := by
  have he : (options B).Nonempty := ⟨B,member.mpr ⟨Subset.rfl,hb⟩⟩
  obtain ⟨A,ha,h⟩ := exists_min_image _ (ht d) he
  have hw : wins d B A := fun C hc h₀ => h C (member.mpr ⟨hc,h₀⟩)
  rw [sum_eq_single_of_mem A ha,on_flag hw]
  intro C hc hne
  apply off_flag
  intro hw'
  obtain ⟨ha,h₀⟩ := member.mp ha
  exact (strict_win hw ha h₀ (member.mp hc).1 (member.mp hc).2 hne).not_ge (hw' _ ha h₀)

lemma equal_chance (h : A ⊆ B) (ha : A.Nonempty) :
    avg (fun d => flag (wins d B A)) = avg (fun d => flag (wins d B B)) := by
  obtain ⟨i,hi⟩ := ha
  have hv : i ∉ B \ A := fun he => (mem_sdiff.mp he).2 hi
  have ht' (d : Deck I) : wins d B A ↔ wins (shift hv d) B B := by
    have l : B \ A ⊆ B := sdiff_subset
    constructor
    · intro hw C hc h₀
      rw [reindex,reindex,to_part h hi]
      exact hw _ (in_sub hc l i) (inhabited h₀ hv)
    intro hw C hc h₀
    have e := hw _ (in_sub hc l i) (inhabited h₀ hv)
    rwa [reindex,reindex,to_part h hi,unshear hv] at e
  unfold avg
  congr 1
  exact Fintype.sum_equiv (shift hv) _ _ fun d => congrArg flag (propext (ht' d))

/-- Probability of winning among all nonempty subcollections. -/
theorem probability (hb : B.Nonempty) :
    avg (fun d => flag (wins d B B)) = 1/((2:ℝ)^B.card - 1) := by
  have he := avg_sum (options B) (fun d A => flag (wins d B A))
  have ha : (options B).Nonempty := ⟨B,member.mpr ⟨Subset.rfl,hb⟩⟩
  have hp : 0 < ((options B).card : ℝ) := by exact_mod_cast ha.card_pos
  have hc : ((options B).card : ℝ) = 2^B.card - 1 := by
    have ht' : 1 ≤ (2:ℕ)^B.card := Nat.one_le_pow _ _ (by decide)
    simp only [options,card_erase_of_mem (show (∅ : Finset I) ∈ B.powerset from
      mem_powerset.mpr (empty_subset B)),card_powerset,Nat.cast_sub ht',Nat.cast_one,Nat.cast_pow,
      Nat.cast_ofNat]
  simp only [lottery _ hb,avg_const] at he
  rw [←hc,eq_div_iff hp.ne',mul_comm,←nsmul_eq_mul,←sum_const,he]
  exact sum_congr rfl fun A ha' =>
    (equal_chance (member.mp ha').1 (member.mp ha').2).symm

end
end Tower
end

-- XorExtract
section
/- For any list of nonempty finite supports with a common marker, simultaneous
   selection across all sizes. -/
open Finset Growth.Erase
open scoped symmDiff
namespace Tower
noncomputable section
variable {I J : Type} [DecidableEq I] [Fintype I]
variable {A B C : Finset I} {d : Deck I}

lemma guarded (ha : wins d A A) (h : ht d B ≤ ht d A) (h' : ht d C ≤ ht d A)
    (hne : B ≠ C) (hab : A ∪ B = A ∪ C) (h₀ : (A ∩ B ∩ C).Nonempty) : False := by
  have hd : B ∆ C ⊆ A := by
    intro i hi
    rw [mem_symmDiff] at hi
    by_contra he
    have H : i ∈ A ∪ B ↔ i ∈ A ∪ C := by rw [hab]
    simp only [mem_union,he,false_or] at H
    exact hi.elim (fun z => z.2 (H.mp z.1)) (fun z => z.2 (H.mpr z.1))
  obtain ⟨i,hh⟩ := h₀
  obtain ⟨h₁,h₂⟩ := mem_inter.mp hh
  obtain ⟨hi,hb⟩ := mem_inter.mp h₁
  have hs : B ∆ C ≠ A := by
    intro e
    have g : i ∈ B ∆ C := e.symm ▸ hi
    simp [mem_symmDiff,hb,h₂] at g
  exact (strict_win ha Subset.rfl ⟨_,hi⟩ hd
    (ne_empty_iff_nonempty.mp (mt symmDiff_eq_empty.mp hne)) hs).not_ge
    ((ultrametric d B C).trans (max_le h h'))

theorem disjoint_triple (ha : wins d A A) (hb : wins d B B) (hc : wins d C C)
    {i : I} (ia : i ∈ A) (ib : i ∈ B) (ic : i ∈ C)
    (h₁ : A ∪ B = A ∪ C) (h₂ : A ∪ B = B ∪ C) :
    A = B ∨ A = C ∨ B = C := by
  by_contra! he
  have h₃ : C ∪ A = C ∪ B := by rw [union_comm C A,union_comm C B,←h₁,h₂]
  rcases le_total (ht d A) (ht d B) with h|h
  · rcases le_total (ht d B) (ht d C) with g|g
    · exact guarded hc (h.trans g) g he.1 h₃ ⟨i,by simp [ia,ib,ic]⟩
    exact guarded hb h g he.2.1 ((union_comm B A).trans h₂) ⟨i,by simp [ia,ib,ic]⟩
  rcases le_total (ht d A) (ht d C) with g|g
  · exact guarded hc g (h.trans g) he.1 h₃ ⟨i,by simp [ia,ib,ic]⟩
  exact guarded ha h g he.2.2 h₁ ⟨i,by simp [ia,ib,ic]⟩

theorem extract (X : Finset J) (S : J → Finset I) (w : J → ℝ)
    (h : ∀ a ∈ X, (S a).Nonempty) :
    ∃ Y ⊆ X, (∃ d : Deck I, ∀ a ∈ Y, wins d (S a) (S a)) ∧
      (∑ a ∈ X, w a/(2^(S a).card - 1)) ≤ ∑ a ∈ Y, w a := by
  classical
  let payoff := fun (d : Deck I) a => w a * flag (wins d (S a) (S a))
  obtain ⟨d,hd⟩ := up (fun d => ∑ a ∈ X, payoff d a)
  rw [avg_sum X payoff] at hd
  refine ⟨X.filter (fun a => wins d (S a) (S a)),filter_subset _ _,⟨d,fun _ ha =>
    (mem_filter.mp ha).2⟩,?_⟩
  refine le_trans (le_trans (le_of_eq ?_) hd) (le_of_eq ?_)
  · exact sum_congr rfl fun a ha => by
      unfold payoff
      rw [avg_mul,probability (h a ha),←mul_div_assoc,mul_one]
  rw [sum_filter]
  exact sum_congr rfl fun a _ => by by_cases k : wins d (S a) (S a) <;> simp [payoff,k]

end
end Tower
end

-- XorMark
section
/- A marker is shared by every member. The ground type need not be finite. -/
open Finset
namespace Tower
noncomputable section
variable {I J : Type} [DecidableEq I]

def mark (D S : Finset I) : Finset (Option ↥D) :=
  insert none ((S.subtype (· ∈ D)).image some)

lemma count_mark {D S : Finset I} (h : S ⊆ D) : (mark D S).card = S.card + 1 := by
  have he : S.filter (· ∈ D) = S := filter_eq_self.mpr fun _ ha => h ha
  rw [mark,card_insert_of_notMem (by simp),card_image_of_injective _ (Option.some_injective _),
    card_subtype,he]

lemma lift_mark {A B D : Finset I} (ha : A ⊆ D) (hb : B ⊆ D)
    (he : mark D A = mark D B) : A = B := by
  ext x
  by_cases hd : x ∈ D
  · have e : some (⟨x,hd⟩ : ↥D) ∈ mark D A ↔ some (⟨x,hd⟩ : ↥D) ∈ mark D B := by rw [he]
    simpa [mark] using e
  exact iff_of_false (fun h => hd (ha h)) (fun h => hd (hb h))

lemma union_mark (D A B : Finset I) : mark D (A ∪ B) = mark D A ∪ mark D B := by
  ext x
  cases x <;> simp [mark]

theorem mixed (X : Finset J) (S : J → Finset I) (w : J → ℝ) :
    ∃ Y ⊆ X, (∀ a ∈ Y, ∀ b ∈ Y, ∀ c ∈ Y,
      S a ∪ S b = S a ∪ S c → S a ∪ S b = S b ∪ S c →
      S a = S b ∨ S a = S c ∨ S b = S c) ∧
      (∑ a ∈ X, w a/(2^((S a).card + 1) - 1)) ≤ ∑ a ∈ Y, w a := by
  let D := X.biUnion S
  have hh (a) (ha : a ∈ X) : S a ⊆ D := fun _ hx => mem_biUnion.mpr ⟨a,ha,hx⟩
  obtain ⟨Y,hy,⟨d,he⟩,hv⟩ := extract X (fun a => mark D (S a)) w
    (fun _ _ => ⟨none,by simp [mark]⟩)
  refine ⟨Y,hy,?_,le_trans (le_of_eq ?_) hv⟩
  · intro a ha b hb c hc h₁ h₂
    have h (a : J) : none ∈ mark D (S a) := by simp [mark]
    rcases disjoint_triple (he a ha) (he b hb) (he c hc) (h a) (h b) (h c)
      (by rw [←union_mark,←union_mark,h₁]) (by rw [←union_mark,←union_mark,h₂]) with e|e|e
    · exact .inl (lift_mark (hh a (hy ha)) (hh b (hy hb)) e)
    · exact .inr (.inl (lift_mark (hh a (hy ha)) (hh c (hy hc)) e))
    exact .inr (.inr (lift_mark (hh b (hy hb)) (hh c (hy hc)) e))
  exact sum_congr rfl fun a ha => by rw [count_mark (hh a ha)]

end
end Tower
end

-- RankChoice
section
open Growth Finset
namespace Relay
noncomputable section
open scoped Classical
variable {I : Type} [Fintype I]
set_option maxHeartbeats 1800000

def support (x : I → Bool) := univ.filter fun i => x i = true
def cash (x : I → Bool) : ℝ := ∏ i, if x i then 4 else 70
def half (x : I → Bool) : ℝ := ∏ i, if x i then 2 else 70
def price : ℝ := 719999999999999/10000000000000
def factor : ℝ := 1 / 1440000000000000

lemma summation (I : Type) [Fintype I] :
    ∑ x : I → Bool, half x = 72^Fintype.card I := by
  unfold half
  rw [←Fintype.prod_sum (fun (_ : I) (s : Bool) => if s then (2:ℝ) else 70)]
  norm_num

lemma discount (x : I → Bool) :
    half x / 2 ≤ cash x / (2^((support x).card+1)-1) := by
  have h : cash x = half x * 2^(support x).card := by
    have hu : (2:ℝ)^(support x).card =
        ∏ i, if x i then (2:ℝ) else 1 := by
      rw [←prod_filter]
      simp [support]
    rw [hu,half,←prod_mul_distrib,cash]
    apply prod_congr rfl
    intro i _
    cases x i <;> norm_num
  rw [h,pow_succ]
  have hp : (1:ℝ) ≤ 2^(support x).card := one_le_pow₀ (by norm_num)
  have hn : 0 ≤ half x := prod_nonneg fun i _ => by split <;> norm_num
  rw [div_le_div_iff₀ (by norm_num) (by linarith)]
  linarith

lemma absorb (n : ℕ) : ((n:ℝ)+1) * (factor * price^n) ≤ 72^n/2 := by
  have hz : 0 ≤ price := by norm_num [price]
  let e : ℝ := 1/719999999999999
  have h : ((n:ℝ)+1)*factor*2 ≤ (1+e)^n := by
    refine le_trans ?_ (one_add_mul_le_pow (show -2 ≤ e by norm_num [e]) n)
    unfold factor e
    linarith only [Nat.cast_nonneg (α:=ℝ) n]
  have eq : (1+e)*price = 72 := by norm_num [e,price]
  have h' := mul_le_mul_of_nonneg_right h (pow_nonneg hz n)
  rw [←mul_pow,eq] at h'
  linarith only [h']

theorem layer (I : Type) [Fintype I] :
    ∃ A : Finset (I → Bool), factor * price^(Fintype.card I) ≤ ∑ x ∈ A, cash x ∧
    ∀ x ∈ A, ∀ y ∈ A, ∀ z ∈ A,
      support x ∪ support y = support x ∪ support z →
      support x ∪ support y = support y ∪ support z → x = y ∧ y = z := by
  obtain ⟨B,_,he,hb⟩ := Tower.mixed (univ : Finset (I → Bool)) support cash
  let n := Fintype.card I
  let s := range (n+1)
  let f := fun x : I → Bool => (support x).card
  have hs : ∀ x ∈ B, f x ∈ s := fun _ _ => mem_range.mpr (Nat.lt_succ_of_le (card_le_univ _))
  have e : (∑ _ ∈ s, factor * price^n) ≤
      ∑ i ∈ s, ∑ x ∈ B with f x = i, cash x := by
    rw [sum_fiberwise_of_maps_to hs,sum_const,nsmul_eq_mul]
    simp only [s,card_range,Nat.cast_add,Nat.cast_one]
    refine (absorb n).trans (le_trans ?_ hb)
    rw [show (72:ℝ)^n = ∑ x : I → Bool, half x from (summation I).symm,sum_div]
    exact sum_le_sum fun x _ => discount x
  obtain ⟨i,_,hi⟩ := exists_le_of_sum_le (show s.Nonempty from ⟨0,mem_range.mpr (Nat.succ_pos _)⟩) e
  refine ⟨_,hi,?_⟩
  intro x hx y hy z hz h₁ h₂
  obtain ⟨hx,hx'⟩ := mem_filter.mp hx
  obtain ⟨hy,hy'⟩ := mem_filter.mp hy
  obtain ⟨hz,hz'⟩ := mem_filter.mp hz
  have inj : Function.Injective (support (I:=I)) := by
    intro u v huv
    funext j
    have t : j ∈ support u ↔ j ∈ support v := by rw [huv]
    simp only [support,mem_filter,mem_univ,true_and] at t
    exact Bool.eq_iff_iff.mpr t
  rcases he x hx y hy z hz h₁ h₂ with hh|hh|hh
  · rw [←hh,union_self] at h₁
    have s' : support z ⊆ support x := by simpa only [←h₁] using (subset_union_right (s₁:=support x) (s₂:=support z))
    exact ⟨inj hh,inj (hh.symm.trans
      (eq_of_subset_of_card_le s' (le_of_eq (hx'.trans hz'.symm))).symm)⟩
  · rw [←hh,union_self] at h₁
    have s' : support y ⊆ support x := by simpa only [h₁] using (subset_union_right (s₁:=support x) (s₂:=support y))
    have t := eq_of_subset_of_card_le s' (le_of_eq (hx'.trans hy'.symm))
    exact ⟨inj t.symm,inj (t.trans hh)⟩
  rw [←hh,union_self] at h₂
  have s' : support x ⊆ support y := by simpa only [h₂] using (subset_union_left (s₁:=support x) (s₂:=support y))
  exact ⟨inj (eq_of_subset_of_card_le s' (le_of_eq (hy'.trans hx'.symm))),inj hh⟩

end
end Relay
end

-- RankPool
section
open Growth Growth.Nest Finset
namespace Relay
noncomputable section
set_option maxRecDepth 4500
set_option maxHeartbeats 8000000

def token (b : Bool) := if b then outgoing else Y
lemma fits : ∀ b, ∀ v ∈ token b, v ∈ ordinary := by decide +kernel
lemma solo : ∀ b, Alone (token b) := by
  intro b
  cases b <;> apply diagonal (d:=10) <;> decide +kernel
lemma avoid : apart Y Y outgoing := separate (d:=10) (by decide +kernel)
lemma decode {a b c : Bool}
    (h : ∃ x ∈ token a, ∃ y ∈ token b, ∃ z ∈ token c, sf x y z) :
    ((a = true ∨ b = true) ↔ (a = true ∨ c = true)) ∧
    ((a = true ∨ b = true) ↔ (b = true ∨ c = true)) := by
  obtain ⟨x,hx,y,hy,z,hz,h⟩ := h
  cases a <;> cases b <;> cases c <;> simp
  · exact avoid _ hx _ hy _ hz h
  · exact avoid.cycle _ hx _ hy _ hz h
  exact avoid.cycle.cycle _ hx _ hy _ hz h

theorem improved : Price ordinary price := by
  refine ⟨factor,by norm_num [factor],?_⟩
  intro I _
  obtain ⟨B,hb,he⟩ := layer I
  refine Pack.lower (Pack.outer B (fun t i => token (t i)) cash
    (fun _ _ _ => fits _) ?_ ?_) hb
  · intro x hx y hy z hz h
    apply he x hx y hy z hz
    · ext i
      simp only [support,mem_union,mem_filter,mem_univ,true_and]
      exact (decode (h i)).1
    ext i
    simp only [support,mem_union,mem_filter,mem_univ,true_and]
    exact (decode (h i)).2
  intro t _
  have eq : ∀ b, (token b).toFinset.card = (if b then 4 else 70) := by decide +kernel
  refine Pack.lower (Pack.direct (fun i => solo (t i))) (le_of_eq ?_)
  unfold cash
  apply prod_congr rfl
  intro i _
  rw [eq]
  split <;> norm_num

end
end Relay
end

-- RelayPrice
section
open Finset
namespace Growth.Repriced
open Four (Quad fits slab tile cells secondary primary inside labels pool subset_pool fits_of maps)
open Parity Tag

def scale : ℕ := 10000000000000

def token : Tag → ℕ
  | even => 719999999999999
  | odd => 4*scale
  | mark => 129086502531940

def cost (x : Quad) : ℕ :=
  token x.1 * token x.2.1 * token x.2.2.1 * token x.2.2.2

def bill : Tag → ℕ
  | even => 273717759999998493184000000003119999999999997120000000000001
  | odd => 59903999999999750912000000000345599999999999840000000000000
  | mark => 194750323154221938030000000000000000000000000000000000000000

def unit (a : Tag) : ℕ :=
  if a = mark then 16225657022254685421166320910462980760607665600000000000000
  else 96957388397749859423188908449965653690937980541826994936120

noncomputable def price (a : Tag) := (token a : ℝ)/scale
noncomputable def value (x : Quad) := (cost x : ℝ)/scale^4
noncomputable def row (a : Tag) := (bill a : ℝ)/scale^4
noncomputable def pay (a : Tag) := (unit a : ℝ)/scale^4

theorem quad_expand (x : Quad) : value x = ∏ j, price (cells x j) := by
  rw [Fin.prod_univ_four]
  simp [cells,price,value,cost]
  ring

lemma row_pos (a : Tag) : 0 < row a := by cases a <;> norm_num [row,bill,scale]
lemma value_pos (x : Quad) : 0 < value x := by
  have ht (a) : 0 < (token a : ℝ) := by cases a <;> norm_num [token,scale]
  rw [quad_expand]
  exact prod_pos fun _ _ => div_pos (ht _) (by norm_num [scale])

theorem normal (a : Tag) (ha : a ≠ mark) :
    ∑ x ∈ (slab a).toFinset, value x = row a := by
  have hn : ∀ t, t ≠ mark → ∑ x ∈ (slab t).toFinset, cost x = bill t := by
    decide +kernel
  simp only [value,row,←sum_div,←Nat.cast_sum,hn a ha]

theorem subrow (a : Tag) :
    ∑ x ∈ (tile a).toFinset, value x = pay a := by
  have hn : ∀ t, ∑ x ∈ (tile t).toFinset, cost x = unit t := by
    decide +kernel
  simp only [value,pay,←sum_div,←Nat.cast_sum,hn]

end Growth.Repriced
end

-- RelayQuota
section
open Finset
namespace Growth.Repriced
open Four (Quad fits slab tile cells secondary primary inside labels pool subset_pool fits_of maps)
open Parity Tag
noncomputable section

def meal := pay mark * pay even ^ 232

private lemma meal_pos : 0 < meal := by norm_num [meal,pay,unit,scale]

private lemma charge (x : Erase.Word (Fin 233)) :
    (∏ i, pay (Erase.symbol x i)) = meal := by
  have h (i) (hi : i ≠ x.1) : pay (Erase.symbol x i) = pay even := by
    rw [Erase.symbol,ite_eq_right hi]
    split
    · rfl
    rfl
  rw [←mul_prod_erase _ _ (mem_univ x.1)]
  rw [prod_congr rfl (fun i hi => h i (mem_erase.mp hi).1)]
  rw [prod_const,card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin]
  simp [meal,Erase.symbol]

private lemma certificate :
    row mark ^ 233 ≤ 55871388/400000000 * (233*2^232) * meal := by
  have h : bill mark ^ 233 * 400000000 ≤
      55871388 * (233 * 2^232) * (unit mark * unit even^232) := by decide +kernel
  have h' : (bill mark : ℝ)^233 * 400000000 ≤
      55871388 * (233*2^232) * ((unit mark:ℝ) * unit even^232) := by exact_mod_cast h
  have hs : (0:ℝ) < scale := by norm_num [scale]
  unfold row meal pay
  rw [div_pow,div_pow,←mul_div_mul_comm,←pow_succ']
  rw [show 232+1 = 233 by decide]
  field_simp
  linarith only [h']

def marked (_ : Fin 233) (x : Quad) := x ∈ slab mark

theorem coupon : scored fits value marked (row mark ^ 233) := by
  obtain ⟨B,_,strong,hB⟩ := Erase.density (Fin 233)
  rw [Fintype.card_fin] at hB
  let D (x : Erase.Word (Fin 233)) (i : Fin 233) (p : Quad) :=
    p ∈ tile (Erase.symbol x i)
  have available (x) (_ : x ∈ B) : scored fits value (D x) meal := by
    rw [←charge x]
    have hs := scored.direct (L := D x) (R := fits) (w := value)
      (fun i => (tile (Erase.symbol x i)).toFinset)
      (fun _ _ h => List.mem_toFinset.mp h)
      (fun _ a ha b hb c hc hf =>
        (secondary _ _ _ a (List.mem_toFinset.mp ha) b (List.mem_toFinset.mp hb)
          c (List.mem_toFinset.mp hc) hf).2 rfl rfl)
    simpa only [subrow] using hs
  have decode (x) (hx : x ∈ B) (y) (hy : y ∈ B) (z) (hz : z ∈ B)
      (h : ∀ i, ∃ a b c, D x i a ∧ D y i b ∧ D z i c ∧ fits a b c) :
      x = y ∧ y = z := by
    refine strong x hx y hy z hz fun i => ?_
    obtain ⟨a,b,c,ha,hb,hc,hf⟩ := h i
    exact (secondary _ _ _ a ha b hb c hc hf).1
  refine scored.lower (scored.outer B D (fun _ => meal)
    (fun _ _ _ p hp => inside _ p hp) decode available) ?_
  rw [sum_const,nsmul_eq_mul]
  exact certificate.trans (mul_le_mul_of_nonneg_right (by push_cast at hB; exact hB) meal_pos.le)

end
end Growth.Repriced
end

-- RelayGroups
section
open Finset
namespace Growth.Repriced
open Four (Quad fits slab tile cells secondary primary inside labels pool subset_pool fits_of maps)
open Parity Tag
noncomputable section

set_option maxRecDepth 4000

def loss := 1 / row mark ^ 233

lemma loss_pos : 0 < loss := by
  unfold loss
  exact one_div_pos.mpr (pow_pos (row_pos mark) 233)

variable (I : Type) [Fintype I]

private lemma fixed (x : Quad) (hx : 1 ≤ value x) (hl : x ∈ slab mark) :
    scored fits value (fun _ : I => (· ∈ slab mark)) 1 := by
  refine ⟨Unit,inferInstance,fun _ _ => x,fun _ _ => hl,?_,?_⟩
  · intros
    exact ⟨Subsingleton.elim _ _,Subsingleton.elim _ _⟩
  simpa using one_le_pow₀ (n := Fintype.card I) hx

private lemma spare : scored fits value (fun _ : I => (· ∈ slab mark)) 1 :=
  fixed I (mark,even,even,even) (by norm_num [value,cost,token,scale]) (by decide +kernel)

theorem stocked : scored fits value (fun _ : I => (· ∈ slab mark))
    (loss * row mark ^ Fintype.card I) := by
  let k := Fintype.card I / 233
  let m := Fintype.card I % 233
  have e : Fintype.card I = Fintype.card ((Fin k × Fin 233) ⊕ Fin m) := by
    simp only [Fintype.card_sum,Fintype.card_prod,Fintype.card_fin]
    rw [Nat.mul_comm]
    exact (Nat.div_add_mod _ _).symm
  have h := scored.power (J := Fin k) coupon (pow_nonneg (row_pos _).le _)
  have ht := h.pair (spare (Fin m)) (pow_nonneg (pow_nonneg (row_pos _).le _) _) zero_le_one
  have hr := ht.reindex (Fintype.equivOfCardEq e)
  have eq : (fun i : I => Sum.elim (fun p : Fin k × Fin 233 => marked p.2)
      (fun _ : Fin m => (· ∈ slab mark)) (Fintype.equivOfCardEq e i)) =
      (fun _ : I => (· ∈ slab mark)) := by
    funext i
    cases Fintype.equivOfCardEq e i <;> rfl
  rw [eq,Fintype.card_fin,mul_one,←pow_mul] at hr
  refine scored.lower hr ?_
  rw [loss,one_div,←div_eq_inv_mul,div_le_iff₀ (pow_pos (row_pos mark) _),←pow_add]
  exact pow_le_pow_right₀ (by norm_num [row,bill,scale])
    (by unfold k; omega)

variable {I}

def allowed (f : I → Tag) (i : I) (x : Quad) := x ∈ slab (f i)

theorem groups (f : I → Tag) :
    scored fits value (allowed f) (loss * ∏ i, row (f i)) := by
  classical
  let P (i : I) := f i = mark
  rw [←Fintype.prod_subtype_mul_prod_subtype P,←mul_assoc]
  refine scored.split P ?_ ?_ (mul_nonneg loss_pos.le (prod_nonneg fun _ _ => (row_pos _).le))
    (prod_nonneg fun _ _ => (row_pos _).le)
  · have h (i : {i // P i}) : f i = mark := i.2
    unfold allowed
    simp only [h,prod_const,card_univ]
    exact stocked _
  have g := scored.direct (w := value) (R := fits)
    (L := fun i : {i // ¬P i} => allowed f i)
    (fun i => (slab (f i)).toFinset) (fun _ _ h => List.mem_toFinset.mp h)
    (fun i a ha b hb c hc h => (primary _ _ _ a (List.mem_toFinset.mp ha)
      b (List.mem_toFinset.mp hb) c (List.mem_toFinset.mp hc) h).2 i.2 rfl rfl)
  have he (i : {i // ¬P i}) := normal (f i) i.2
  simpa only [he] using g

end
end Growth.Repriced
end

-- RelaySlots
section
open Finset
namespace Growth.Repriced
open Four (Quad fits slab tile cells secondary primary inside labels pool subset_pool fits_of maps)
open Parity Tag

set_option maxRecDepth 3200
theorem fees : uniformCost labels price := by
  refine bundle (fun a => by unfold price scale; positivity) ?_
  intro a
  cases a with
  | even => exact Relay.improved
  | odd =>
    have hc : Nest.stars.toFinset.card = 4 := by decide +kernel
    rw [show price odd = 4 by norm_num [price,token,scale]]
    simpa only [hc,labels,Nat.cast_ofNat] using
      Price.of_alone (alone_of (X := Nest.stars) (by decide +kernel))
  | mark => exact NestArcs.number

theorem realize {I : Type} [Fintype I] {L : I → Quad → Prop}
    {p c : ℝ} (hc : 0 < c)
    (h : ∀ (J : Type) [Fintype J] (g : J → Tag),
      Pack (fun i => labels (g i)) (c * ∏ i, price (g i)))
    (hs : scored fits value L p) :
    UnitPack (I × Fin 4) pool (c*p) := by
  classical
  obtain ⟨T,iT,f,_,ht,hw⟩ := hs
  let g (a : T) (i : I × Fin 4) := cells (f a i.1) i.2
  have hz (a : T) : (∏ j, value (f a j)) = ∏ i, price (g a i) := by
    rw [Fintype.prod_prod_type]
    exact prod_congr rfl fun j _ => quad_expand _
  refine Pack.lower (Pack.outer (D := fun _ : I × Fin 4 => pool) univ
    (fun a i => labels (g a i)) (fun a => c * ∏ i, price (g a i))
    (fun _ _ _ => subset_pool _) ?_ (fun a _ => h _ (g a))) ?_
  · intro a _ b _ d _ hf
    refine ht _ _ _ fun i => fits_of fun j => ?_
    obtain ⟨x,hx,y,hy,z,hz,h⟩ := hf (i,j)
    exact maps hx hy hz h
  rw [←mul_sum]
  exact mul_le_mul_of_nonneg_left (hw.trans (le_of_eq (sum_congr rfl fun a _ => hz a))) hc.le

end Growth.Repriced
end

-- RelayWalk
section
open Finset
namespace Growth.Repriced
open Four (Quad fits slab tile cells secondary primary inside labels pool subset_pool fits_of maps)
open Parity Walk

set_option maxRecDepth 3000

def weight (x : ℕ) : ℕ := ∏ j, bill (symbol x j)
def witness (a : Bool) : ℕ := if a then 139333708603909679 else 100000000000000000

theorem rows : ∀ a, pass bookA 20 weight witness (scale^40)
    786753307739904 scale 40 a := by
  decide +kernel

lemma covers {k : ℕ} (x : Fin k → ℕ) :
    val (fun j => (weight j:ℝ)/((scale^40 : ℕ):ℝ)) x ≤ ∏ i, row (showTags x i) := by
  have hc : 1 ≤ row (color (terminal k false x)) := by
    cases terminal k false x <;> norm_num [color,row,bill,scale]
  have h (n : ℕ) : (weight n:ℝ) / ((scale^40:ℕ):ℝ) = ∏ j, row (symbol n j) := by
    simp only [weight,row,Nat.cast_prod,Nat.cast_pow,prod_div_distrib,prod_const,
      card_univ,Fintype.card_fin,←pow_mul]
  rw [Fintype.prod_sum_type,Fintype.prod_prod_type]
  simp only [showTags,Fintype.prod_unique,Walk.val,h]
  exact le_mul_of_one_le_right (prod_nonneg fun _ _ => prod_nonneg fun _ _ =>
    (row_pos _).le) hc

theorem scores (k : ℕ) :
    scored fits value (fun _ : slots k => fun _ => True)
      (loss * ∑ x ∈ paths bookA 20 k false, ∏ i, row (showTags x i)) := by
  rw [mul_sum]
  refine scored.outer _ (fun x => allowed (showTags x)) _ (by intros; trivial)
    ?_ (fun x _ => groups (showTags x))
  intro x hx y hy z hz h
  refine recover Marker.validA hx hy hz fun i => ?_
  obtain ⟨a,b,c,ha,hb,hc,hf⟩ := h i
  exact (primary _ _ _ a ha b hb c hc hf).1

theorem ordinary : Price pool (786753307739904 / 10000000000000) := by
  obtain ⟨c,hc,h⟩ := fees
  have hw : 0 < witness true := by decide
  have hv : ∀ a, witness a ≤ witness true := by decide +kernel
  obtain ⟨r,hr,hs⟩ := cert (by decide) (by decide) hw hv Marker.validA.nodup rows
  have hl := loss_pos
  refine price_block (m := 40) (e := 4) (z := 291) (by decide +kernel)
    (by decide) (by norm_num) (show 0 < c * (loss * ((witness false:ℝ)/witness true)) from
      mul_pos hc (mul_pos hl (by norm_num [witness]))) ?_
  intro k
  refine ⟨slots k × Fin 4,inferInstance,?_,Pack.lower (realize hc h (scores k)) ?_⟩
  · simp only [slots,Fintype.card_prod,Fintype.card_sum,Fintype.card_fin,Fintype.card_unit]
    omega
  simp only [scale,Nat.cast_ofNat] at hr
  rw [pow_mul,mul_assoc c,mul_assoc loss]
  refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ hl.le) hc.le
  exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hr.le k)
    (by positivity)).trans ((hs k false).trans (sum_le_sum fun x _ => covers x))

end Growth.Repriced
end
