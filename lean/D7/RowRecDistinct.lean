import D7.RowRecDifferent

/-!
# Distinct-profile projections

This file treats scalar entry arrays abstractly, so the implications
also hold for every linear combination of direction evaluations.
-/

noncomputable section
open Polynomial
namespace D7.RowRec

structure Sizes (L M : Multiset ℕ) (h : ℕ) : Prop where
  left : ∀ p ∈ L, 0<p
  right : ∀ p ∈ M, 0<p
  distinct : L≠M
  ordered : L.card≤M.card
  lower : 2≤h
  upper : h<L.card

structure Relation (L M : Multiset ℕ) (h : ℕ) (f g : ℕ → ℚ) : Prop where
  left : supported L h f
  right : supported M h g
  cross : Cross L M h f g

variable {L M : Multiset ℕ} {h : ℕ} {f g : ℕ → ℚ}

lemma Sizes.pos (s : Sizes L M h) : 0<h := lt_of_lt_of_le (by decide : 0<2) s.lower

lemma Sizes.posL (s : Sizes L M h) : 0<L.card := s.pos.trans s.upper

lemma Sizes.posM (s : Sizes L M h) : 0<M.card := s.posL.trans_le s.ordered

lemma DifferentData.sizes {A B U V : Side} (e : DifferentData A B U V)
    (o : ChangeOrder A B U V h) : Sizes (profile A) (profile B) h :=
  ⟨e.positiveA,e.positiveB,e.distinct,by rw [profile_card,profile_card]; exact e.ordered,
    o.lower,by rw [profile_card]; exact o.upper⟩

lemma DifferentData.relation {A B U V : Side} (e : DifferentData A B U V)
    (o : ChangeOrder A B U V h) (z : ℕ → ℚ) :
    Relation (profile A) (profile B) h (entries z A U h) (entries z B V h) :=
  ⟨entries_support e.left (o.lowA z),entries_support e.right (o.lowB z),e.initial_cross o z⟩

lemma base_injective : Function.Injective base :=
  product_injective.comp (Multiset.map_injective Nat.cast_injective)

lemma unequal_monic {P Q : Poly} (hp : P.Monic) (hq : Q.Monic) (ha : eval 0 P≠0)
    (ne : P≠Q) : C (eval 0 P)*Q - C (eval 0 Q)*P ≠ 0 := by
  intro h
  have e := sub_eq_zero.mp h
  have he := congrArg leadingCoeff e
  rw [leadingCoeff_mul,leadingCoeff_mul,leadingCoeff_C,leadingCoeff_C,
    hp.leadingCoeff,hq.leadingCoeff,mul_one,mul_one] at he
  rw [←he] at e
  exact ne (mul_left_cancel₀ (C_eq_zero.not.mpr ha) e.symm)

lemma cross_clear {P Q U V : Poly} (h : U.divX*Q.divX + P.divX*V.divX = 0) :
    (U-C (eval 0 U))*(Q-C (eval 0 Q)) + (P-C (eval 0 P))*(V-C (eval 0 V))=0 := by
  rw [←undiv,←undiv,←undiv,←undiv]
  linear_combination X^2*h

lemma cross_split {P Q U V : Poly} (h : U.divX*Q.divX + P.divX*V.divX = 0)
    (cancel : U*Q+P*V=0) :
    (C (eval 0 P)*Q-C (eval 0 Q)*P)*(C (eval 0 P)*U-C (eval 0 U)*P)=0 := by
  have hz : C (eval 0 U)*C (eval 0 Q)+C (eval 0 P)*C (eval 0 V)=0 := by
    rw [←map_mul,←map_mul,←map_add,←eval_mul,←eval_mul,←eval_add,cancel,eval_zero,map_zero]
  linear_combination C (eval 0 P)*P*(cross_clear h-cancel-hz) +
    C (eval 0 P)^2*cancel + P^2*hz

lemma kernel_append (M : Multiset ℕ) {p : ℕ} (hk : h≤L.count p) :
    kernel (L+M) h p = kernel L h p * base M := by
  apply kernel_top (by rw [Multiset.count_add]; omega)
  rw [←mul_assoc,kernel_clear _ _ _ hk,base_add]

lemma column_append (M : Multiset ℕ) (hf : supported L h f) (hp : 0<h) :
    column (L+M) h f = column L h f * base M := by
  rw [column,column,Finset.sum_mul]
  have sub : L.toFinset ⊆ (L+M).toFinset := by
    rw [Multiset.toFinset_add]; exact Finset.subset_union_left
  rw [←Finset.sum_subset sub (f:=fun p => C (f p)*kernel (L+M) h p)
    (by
      intro p _ hn
      have hz := hf p (by rw [Multiset.count_eq_zero.mpr (by simpa using hn)]; exact hp)
      rw [hz,map_zero,zero_mul])]
  apply Finset.sum_congr rfl
  intro p _
  rcases lt_or_ge (L.count p) h with lt|ge
  · simp [hf p lt]
  · rw [kernel_append M ge,mul_assoc]

lemma column_add (L : Multiset ℕ) (h : ℕ) (f g : ℕ → ℚ) :
    column L h (f+g)=column L h f+column L h g := by
  simp only [column,Pi.add_apply,map_add,add_mul,Finset.sum_add_distrib]

lemma Relation.support (r : Relation L M h f g) : supported (L+M) h (f+g) := by
  intro p lt
  rw [Multiset.count_add] at lt
  rw [Pi.add_apply,r.left p (by omega),r.right p (by omega),zero_add]

lemma Relation.combined (r : Relation L M h f g) (hp : 0<h) :
    column (L+M) h (f+g) = column L h f * base M + base L * column M h g := by
  rw [column_add,column_append M r.left hp,add_comm L M,column_append L r.right hp,mul_comm (base L)]

lemma Relation.left_zero (s : Sizes L M h) (r : Relation L M h f g)
    (hz : (column L h f).divX=0) : f=0 ∧ g=0 := by
  have he := r.cross
  rw [Cross,hz,zero_mul,zero_add] at he
  have hv := (mul_eq_zero.mp he).resolve_left (base_trim_ne s.posL)
  exact ⟨funext (column_injective r.left (Or.inl ⟨s.lower,s.upper⟩) hz),
    funext (column_injective r.right (Or.inl ⟨s.lower,s.upper.trans_le s.ordered⟩) hv)⟩

theorem Relation.separate (s : Sizes L M h) (r : Relation L M h f g)
    (hz : f+g=0) : f=0 ∧ g=0 := by
  have hc := r.combined s.pos
  rw [hz,show column (L+M) h 0=0 by simp [column]] at hc
  have e := cross_split r.cross hc.symm
  have hp := base_at_zero s.left
  have ne := unequal_monic (base_monic L) (base_monic M) hp (base_injective.ne s.distinct)
  apply Relation.left_zero s r
  by_contra bad
  exact mul_ne_zero ne
    (no_constant_factor hp bad (column_strict s.posL s.pos r.left)) e

theorem Relation.combined_bound (s : Sizes L M h) (r : Relation L M h f g) :
    (column (L+M) h (f+g)).natDegree ≤ M.card := by
  let P := base L
  let Q := base M
  let U := column L h f
  let V := column M h g
  have hd : U.natDegree ≤ M.card :=
    (natDegree_column _ _ _ r.left).trans ((Nat.sub_le _ _).trans s.ordered)
  have he : V.natDegree ≤ M.card := (natDegree_column _ _ _ r.right).trans (Nat.sub_le _ _)
  have eq : column (L+M) h (f+g)=C (eval 0 Q)*U+C (eval 0 U)*Q+
      (C (eval 0 V)*P+C (eval 0 P)*V) - C (eval 0 U*eval 0 Q+eval 0 P*eval 0 V) := by
    rw [r.combined s.pos,map_add,map_mul,map_mul]
    change U*Q+P*V=_
    linear_combination cross_clear (show U.divX*Q.divX+P.divX*V.divX=0 from r.cross)
  rw [eq]
  apply sub_degree _ (by rw [natDegree_C]; exact Nat.zero_le _)
  exact natDegree_add_le_of_degree_le
    (natDegree_add_le_of_degree_le ((natDegree_C_mul_le _ _).trans hd)
      ((natDegree_C_mul_le _ _).trans (base_degree M).le))
    (natDegree_add_le_of_degree_le ((natDegree_C_mul_le _ _).trans ((base_degree L).le.trans s.ordered))
      ((natDegree_C_mul_le _ _).trans he))

theorem Relation.moments (s : Sizes L M h) (r : Relation L M h f g) :
    ∀ i, i<L.card-h → atInfinity (L+M) (f+g) i = 0 := by
  apply moments_at_infinity s.pos r.support
  rw [Multiset.card_add]
  have := r.combined_bound s
  have := s.upper
  omega

end D7.RowRec
