import D7.ZeroPath

/-!
# Precisely the information provided by branching rows

A centre with at least two zero children must branch. A centre with one
zero child may still branch, because its positive children also count.
The observation consists of the multiset of the weights that are visible.
-/

noncomputable section
namespace D7.Zero

def Visible (W : Weights) (a b : ℕ) (M N : Weights) : Prop :=
  W = {a,b} ∨ (W = {b} ∧ M.card = 1) ∨ (W = {a} ∧ N.card = 1) ∨
  (W = 0 ∧ M.card = 1 ∧ N.card = 1)

def rowWeights (a b m n : ℕ) : Weights :=
  (if 2 ≤ m then {a} else 0) + (if 2 ≤ n then {b} else 0)

/-- Applying the branching threshold to the full child counts. -/
lemma rows_visible {a b m n : ℕ} {M N : Weights}
    (hm : M ≠ 0) (hn : N ≠ 0) (hM : M.card ≤ m) (hN : N.card ≤ n) :
    Visible (rowWeights a b m n) a b M N := by
  have cm : M.card ≠ 0 := mt Multiset.card_eq_zero.mp hm
  have cn : N.card ≠ 0 := mt Multiset.card_eq_zero.mp hn
  rw [rowWeights]
  split_ifs
  · exact .inl (Multiset.singleton_add _ _)
  · exact .inr (.inr (.inl ⟨add_zero _,by omega⟩))
  · exact .inr (.inl ⟨zero_add _,by omega⟩)
  · exact .inr (.inr (.inr ⟨zero_add _,by omega,by omega⟩))

def SameDouble (a b : ℕ) (M N : Weights) (c d : ℕ) (U V : Weights) : Prop :=
  (a=c ∧ b=d ∧ M=U ∧ N=V) ∨ (a=d ∧ b=c ∧ M=V ∧ N=U)

lemma left_exchange {a b c d : ℕ} {M N U V : Weights}
    (h : SameDouble b a N M c d U V) : SameDouble a b M N c d U V := by
  rcases h with ⟨e,f,g,k⟩|⟨e,f,g,k⟩
  · exact .inr ⟨f,e,k,g⟩
  · exact .inl ⟨f,e,k,g⟩

lemma right_exchange {a b c d : ℕ} {M N U V : Weights}
    (h : SameDouble a b M N d c V U) : SameDouble a b M N c d U V := by
  exact Or.symm h

def bothWeights (a b : ℕ) (M N : Weights) : Weights := ({a,b} : Weights) + (M+N)

lemma both_swap (a b : ℕ) (M N : Weights) :
    bothWeights a b M N = bothWeights b a N M := by
  rw [bothWeights, bothWeights, add_comm M N]
  congr 1
  exact Multiset.cons_swap a b 0

lemma both_card (a b : ℕ) (M N : Weights) :
    (bothWeights a b M N).card = 2 + (M.card + N.card) := by
  simp [bothWeights]
  omega

lemma both_path (a b p q : ℕ) : bothWeights a b {p} {q} = pathWeights p a b q := by
  simp only [bothWeights, pathWeights, Multiset.insert_eq_cons, Multiset.cons_add,
    Multiset.singleton_add]
  rw [Multiset.cons_swap b p, Multiset.cons_swap a p]

lemma two_by_two {a b c d : ℕ} {M N U V : Weights}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (hM : Positive M) (hN : Positive N) (hU : Positive U) (hV : Positive V)
    (cm : M.card = 1) (cn : N.card = 1) (cu : U.card = 1) (cv : V.card = 1)
    (pool : bothWeights a b M N = bothWeights c d U V)
    (h : double a b M N = double c d U V) : SameDouble a b M N c d U V := by
  obtain ⟨p,rfl⟩ := Multiset.card_eq_one.mp cm
  obtain ⟨q,rfl⟩ := Multiset.card_eq_one.mp cn
  obtain ⟨r,rfl⟩ := Multiset.card_eq_one.mp cu
  obtain ⟨s,rfl⟩ := Multiset.card_eq_one.mp cv
  rw [both_path, both_path] at pool
  have eq := path_recover (hM p (by simp)) ha hb (hN q (by simp))
    (hU r (by simp)) hc hd (hV s (by simp)) pool h
  rcases eq with ⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩
  · exact .inl ⟨rfl,rfl,rfl,rfl⟩
  · exact .inr ⟨rfl,rfl,rfl,rfl⟩

lemma short_both (a b p : ℕ) (N : Weights) :
    bothWeights a b {p} N = b ::ₘ a ::ₘ p ::ₘ N := by
  rw [bothWeights, Multiset.singleton_add]
  change (a ::ₘ ({b} : Weights)) + _ = _
  rw [Multiset.cons_add, Multiset.singleton_add, Multiset.cons_swap a b]

lemma one_visible {a b c : ℕ} {M N U V : Weights}
    (hn : Positive N) (cm : M.card = 1) (cu : U.card = 1) (big : 2 < M.card + N.card)
    (pool : bothWeights a b M N = bothWeights c b U V)
    (h : double a b M N = double c b U V) : SameDouble a b M N c b U V := by
  obtain ⟨p,rfl⟩ := Multiset.card_eq_one.mp cm
  obtain ⟨q,rfl⟩ := Multiset.card_eq_one.mp cu
  rw [Multiset.card_singleton] at big
  rw [short_both, short_both, Multiset.cons_inj_right] at pool
  obtain ⟨rfl,rfl,rfl⟩ := one_short_recover hn (by omega) pool h
  exact .inl ⟨rfl,rfl,rfl,rfl⟩

lemma visible_card {W M N : Weights} {a b : ℕ}
    (hw : Visible W a b M N) (big : 2 < M.card + N.card) :
    (W.card = 2 ∧ W = {a,b}) ∨
    (W.card = 1 ∧ ((W = {b} ∧ M.card = 1) ∨ (W = {a} ∧ N.card = 1))) := by
  rcases hw with rfl|⟨rfl,h⟩|⟨rfl,h⟩|⟨_,_,_⟩
  · exact .inl ⟨by simp,rfl⟩
  · exact .inr ⟨by simp,.inl ⟨rfl,h⟩⟩
  · exact .inr ⟨by simp,.inr ⟨rfl,h⟩⟩
  · omega

structure StarSide (a : ℕ) (M : Weights) : Prop where
  pos : 0 < a
  leaves : Positive M
  nonempty : M ≠ 0

/-- Both, one or neither of the two centre weights may appear in the
branching rows. Equality of those rows is used only through their weights. -/
theorem double_visible {W M N U V : Weights} {a b c d : ℕ}
    (am : StarSide a M) (bn : StarSide b N) (cu : StarSide c U) (dv : StarSide d V)
    (left : Visible W a b M N) (right : Visible W c d U V)
    (pool : bothWeights a b M N = bothWeights c d U V)
    (h : double a b M N = double c d U V) : SameDouble a b M N c d U V := by
  have size := congrArg Multiset.card pool
  rw [both_card, both_card] at size
  by_cases big : 2 < M.card + N.card
  · rcases visible_card left big with ⟨hw,hw'⟩|⟨hw,hw'⟩ <;>
      rcases visible_card right (by omega) with ⟨ht,ht'⟩|⟨ht,ht'⟩
    · exact double_known_heads am.leaves pool (hw'.symm.trans ht') h
    · omega
    · omega
    rcases hw' with ⟨w,m⟩|⟨w,n⟩ <;> rcases ht' with ⟨t,u⟩|⟨t,v⟩
    · have e := Multiset.singleton_inj.mp (w.symm.trans t)
      subst d
      exact one_visible bn.leaves m u big pool h
    · have e := Multiset.singleton_inj.mp (w.symm.trans t)
      subst c
      rw [both_swap b d] at pool
      rw [double_swap b d] at h
      exact right_exchange (one_visible bn.leaves m v big pool h)
    · have e := Multiset.singleton_inj.mp (w.symm.trans t)
      subst d
      rw [both_swap a b] at pool
      rw [double_swap a b] at h
      exact left_exchange (one_visible am.leaves n u (by omega) pool h)
    · have e := Multiset.singleton_inj.mp (w.symm.trans t)
      subst c
      rw [both_swap a b, both_swap a d] at pool
      rw [double_swap a b, double_swap a d] at h
      exact left_exchange (right_exchange (one_visible am.leaves n v (by omega) pool h))
  have hm : M.card ≠ 0 := mt Multiset.card_eq_zero.mp am.nonempty
  have hn : N.card ≠ 0 := mt Multiset.card_eq_zero.mp bn.nonempty
  have hu : U.card ≠ 0 := mt Multiset.card_eq_zero.mp cu.nonempty
  have hv : V.card ≠ 0 := mt Multiset.card_eq_zero.mp dv.nonempty
  exact two_by_two am.pos bn.pos cu.pos dv.pos am.leaves bn.leaves cu.leaves dv.leaves
    (by omega) (by omega) (by omega) (by omega) pool h

end D7.Zero
