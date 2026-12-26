import D7.StateTwist

/-!
# Simultaneously switching all positive branches

At the first order of change, the coprime factors can be compared
one size at a time. Each size uses its own change of coordinate.
Consequently the entire product has the same first difference
whether its parent is selected or unselected.
-/

noncomputable section
namespace D7.State
open D7.Trunk Polynomial

def admissible (L : ℕ) (s : Multiset Tag) := ∀ j ∈ s, 0 < j.2.card ∧ j.2.card ∣ L

def atSize (d : ℕ) (s : Multiset Tag) := s.filter fun j => j.2.card=d
def withoutSize (d : ℕ) (s : Multiset Tag) := s.filter fun j => j.2.card≠d

lemma size_parts (d : ℕ) (s : Multiset Tag) : atSize d s + withoutSize d s = s :=
  Multiset.filter_add_not _ _

lemma size_types {s t : Multiset Tag} (h : s.map childType=t.map childType) (d : ℕ) :
    (atSize d s).map childType=(atSize d t).map childType ∧
    (withoutSize d s).map childType=(withoutSize d t).map childType := by
  have e := congrArg (Multiset.filter fun p : Kind => p.1=d) h
  have f := congrArg (Multiset.filter fun p : Kind => p.1≠d) h
  rw [Multiset.filter_map,Multiset.filter_map] at e f
  exact ⟨e,f⟩

lemma blocks_separate {s t : Multiset Tag}
    (h : ∀ p ∈ s, ∀ q ∈ t, 0 < p.2.card ∧ p.2.card ≠ q.2.card) :
    IsCoprime ((s.map childType).map block).prod ((t.map childType).map block).prod := by
  induction s using Multiset.induction_on with
  | empty => simp; exact isCoprime_one_left
  | cons p s ih =>
    rw [Multiset.map_cons,Multiset.map_cons,Multiset.prod_cons]
    refine IsCoprime.mul_left ?_ (ih fun i hi => h i (Multiset.mem_cons_of_mem hi))
    have hp := h p (Multiset.mem_cons_self _ _)
    clear h ih
    induction t using Multiset.induction_on with
    | empty => simp; exact isCoprime_one_right
    | cons q t ih =>
      obtain ⟨a,b⟩ := hp q (Multiset.mem_cons_self _ _)
      rw [Multiset.map_cons,Multiset.map_cons,Multiset.prod_cons]
      exact (block_coprime a (fun he => b (congrArg Prod.fst he))).mul_right
        (ih fun i hi => hp i (Multiset.mem_cons_of_mem hi))

lemma toggled_zero (L : ℕ) (s : Multiset Tag) :
    (X:Bi) ∣ responseProd L true s - responseProd L false s := by
  rw [X_dvd_iff,coeff_zero_eq_eval_zero,eval_sub,response_base,response_base,sub_self]

lemma switch_combine {p q u v p' q' u' v' : Bi} {n : ℕ}
    (ha : X^n ∣ p-q) (hb : X^n ∣ u-v)
    (hx : X ∣ u'-u) (hy : X ∣ q'-q)
    (h : X^(n+1) ∣ (p'-q')-(p-q)) (k : X^(n+1) ∣ (u'-v')-(u-v)) :
    X^(n+1) ∣ (p'*u'-q'*v')-(p*u-q*v) := by
  have h₁ : X^(n+1) ∣ (p-q)*(u'-u) := by rw [pow_succ]; exact mul_dvd_mul ha hx
  have h₂ : X^(n+1) ∣ (u-v)*(q'-q) := by rw [pow_succ]; exact mul_dvd_mul hb hy
  refine (dvd_add (dvd_add h₁ h₂)
    (dvd_add (dvd_mul_of_dvd_left h u') (dvd_mul_of_dvd_left k q'))).trans (dvd_of_eq ?_)
  ring

lemma admissible_sub {L : ℕ} {s t : Multiset Tag} (h : admissible L s) (k : t ≤ s) :
    admissible L t := fun _ e => h _ (Multiset.mem_of_le k e)

theorem switch_order {L : ℕ} {s t : Multiset Tag}
    (hs : admissible L s) (ht : admissible L t) (he : s.map childType=t.map childType)
    {n : ℕ} (h : X^n ∣ responseProd L false s - responseProd L false t) :
    X^(n+1) ∣ (responseProd L true s-responseProd L true t) -
      (responseProd L false s-responseProd L false t) := by
  induction s using Multiset.strongInductionOn generalizing t with
  | _ s ih =>
    by_cases hz : s=0
    · subst s
      have ht0 : t=0 := Multiset.map_eq_zero.mp (by rw [←he,Multiset.map_zero])
      simp [ht0]
    obtain ⟨j,hj⟩ := Multiset.exists_mem_of_ne_zero hz
    let d := j.2.card
    obtain ⟨k,hk⟩ := (hs j hj).2
    have e := size_types he d
    have lo (l : Multiset Tag) : atSize d l ≤ l := (Multiset.le_add_right _ (withoutSize d l)).trans_eq
      (size_parts _ _)
    have hi (l : Multiset Tag) : withoutSize d l ≤ l :=
      (Multiset.le_add_left _ (atSize d l)).trans_eq (size_parts _ _)
    have hlt : withoutSize d s < s := by
      apply lt_of_le_of_ne (hi s)
      intro ho
      have hm : j ∈ withoutSize d s := ho.symm ▸ hj
      exact (Multiset.mem_filter.mp hm).2 rfl
    have hc : IsCoprime (eval 0 (responseProd L false (atSize d s)))
        (eval 0 (responseProd L false (withoutSize d s))) := by
      rw [response_base,response_base]
      apply blocks_separate
      intro p hp q hq
      exact ⟨(admissible_sub hs (lo s) p hp).1,fun eq =>
        (Multiset.mem_filter.mp hq).2 (eq.symm.trans (Multiset.mem_filter.mp hp).2)⟩
    have base : eval 0 (responseProd L false (atSize d s)) =
        eval 0 (responseProd L false (atSize d t)) := by rw [response_base,response_base,e.1]
    have lf (l : Multiset Tag) (b : Bool) :
        responseProd L b l =
          responseProd L b (atSize d l)*responseProd L b (withoutSize d l) := by
      rw [←response_append,size_parts]
    rw [lf s,lf t] at h
    obtain ⟨a,b⟩ := coprime_lift
      (bounded_resp _ _ (fun i hi => (admissible_sub hs (lo s) i hi).1))
      (bounded_resp _ _ (fun i hi => (admissible_sub ht (lo t) i hi).1)) base hc h
    have g (l : Multiset Tag) : twist k (responseProd L false (atSize d l)) =
        responseProd L true (atSize d l) := by
      apply twist_group
      intro i hi
      rw [(Multiset.mem_filter.mp hi).2,mul_comm]
      exact hk.symm
    have z := twist_step k a
    rw [_root_.map_sub,g,g] at z
    rw [lf s true,lf t true,lf s false,lf t false]
    exact switch_combine a b (toggled_zero _ _) (toggled_zero _ _) z
      (ih _ hlt (admissible_sub hs (hi s)) (admissible_sub ht (hi t)) e.2 b)

end D7.State

