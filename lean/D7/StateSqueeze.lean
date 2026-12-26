import D7.StateRivalLeading

/-!
# The second computation of the terminal gap

In the rival identity set y = 2 and b = 0. After clearing yb-a,
the coefficient of a^(q+1) is the difference of the two sums of
terminal labels, corrected by the number of singleton zero children.
It gives the opposite sign to the forced-zero variation.
-/

noncomputable section
namespace D7.State
open D7.Trunk Polynomial

def terminalPolynomial (c : Row) : ℚ[X] :=
  ((c.map Nat.cast).map fun a : ℚ => X-C a).prod

lemma terminal_eval (c : Row) (a : ℚ) : eval a (terminalPolynomial c) = residue a c := by
  simp [terminalPolynomial,eval_multiset_prod,Multiset.map_map,residue]

lemma terminal_degree (c : Row) : (terminalPolynomial c).natDegree = c.card := by
  rw [terminalPolynomial,natDegree_multiset_prod_X_sub_C_eq_card,Multiset.card_map]

lemma terminal_top (c : Row) : (terminalPolynomial c).coeff c.card = 1 := by
  have hm : (terminalPolynomial c).Monic := monic_multisetProd_X_sub_C _
  rw [←terminal_degree,hm.coeff_natDegree]

lemma terminal_second {c : Row} (h : 0 < c.card) :
    (terminalPolynomial c).coeff (c.card-1) = -(c.sum:ℚ) := by
  have he := multiset_prod_X_sub_C_coeff_card_pred (c.map (Nat.cast : ℕ → ℚ))
    (by rw [Multiset.card_map]; omega)
  rw [Multiset.card_map,←Nat.cast_multiset_sum] at he
  exact he

def correctionPoly (p q : Row) (c l r m : ℚ) : ℚ[X] :=
  X*terminalPolynomial q - X*(X*terminalPolynomial p) +
    C c*(X*terminalPolynomial p) - C l*terminalPolynomial p -
    C (c*r+m)*X + C (l*r)

lemma correction_coeff {p q : Row} (hp : 0 < p.card) (hq : q.card=p.card+1)
    (c l r m : ℚ) :
    (correctionPoly p q c l r m).coeff (p.card+1) = -(q.sum:ℚ) + p.sum + c := by
  have h1 := terminal_second (c:=q) (by omega)
  rw [hq,Nat.add_sub_cancel] at h1
  have h2 : (X*terminalPolynomial p).coeff p.card = -(p.sum:ℚ) := by
    rw [←terminal_second hp]
    exact (show (X*terminalPolynomial p).coeff p.card =
        (terminalPolynomial p).coeff (p.card-1) from by
      have e := coeff_X_mul (terminalPolynomial p) (p.card-1)
      rwa [Nat.sub_add_cancel hp] at e)
  have h3 := coeff_eq_zero_of_natDegree_lt (p:=terminalPolynomial p)
    (n:=p.card+1) (by rw [terminal_degree]; omega)
  have hn : p.card+1 ≠ 1 := by omega
  simp only [correctionPoly,coeff_add,coeff_sub,coeff_X_mul,coeff_C_mul,h1,h2,h3,
    terminal_top,coeff_X,coeff_C,ite_eq_right hn.symm,ite_eq_right (Nat.succ_ne_zero _)]
  ring

variable {s t u w : Side} {j : Tag}

def resident (s : Side) : ℚ := Trunk.leaves s - ((singleRows s).card:ℚ)

lemma correction_zero (h : Alternative s t u w j) (ha : direct s=0) :
    correctionPoly (direct t) j.2 (resident s) (singleLabels s)
      (2^(direct t).card * residue 0 (direct t)) (2^(direct t).card * residue 0 j.2) = 0 := by
  apply eq_of_infinite_eval_eq
  apply (Set.Ioi_infinite (0:ℚ)).mono
  intro a ha'
  change 0 < a at ha'
  change eval a _ = eval a _
  have e := rival_identity a 0 2 h ha (by norm_num) (by norm_num) (by simp [ha'.ne'])
  rw [nextFactor,(first_effective h ha).2] at e
  unfold numerator correction at e
  simp only [correctionPoly,resident,eval_add,eval_sub,eval_mul,eval_X,eval_C,
    terminal_eval,eval_zero]
  linear_combination e

theorem replacement_impossible (h : Alternative s t u w j) (ha : direct s=0) : False := by
  obtain ⟨hp,_,hlt⟩ := replacement_gap h ha
  have hq := h.size
  rw [ha,Multiset.card_zero,zero_add] at hq
  have e := correction_coeff hp hq (resident s) (singleLabels s)
    (2^(direct t).card * residue 0 (direct t)) (2^(direct t).card * residue 0 j.2)
  rw [correction_zero h ha,coeff_zero] at e
  unfold resident at e
  unfold labelGap at hlt
  linarith [Nat.cast_nonneg (α:=ℚ) (singleRows s).card]

end D7.State

