import D7.ZeroStarSquare

/-!
# Removing terms that select the marked centre

They have an explicit factor X, so their second coefficient uses only
the already observed first coefficients. The factor remaining on the
side of the isolates is the ordinary unselected row product.
-/

noncomputable section
open Polynomial hiding degree
namespace D7.Zero
open D7.Trunk D7.State

variable {K : Type} [Field K] (y z a : K) {s t u v : Trunk.Side}

def starPoly (s : Trunk.Side) :=
  statePoly y z a s 0 + X*statePoly y z a s 1 + (1+X)*C a*statePoly y z a s 2

def litPoly (s t : Trunk.Side) :=
  (C y*(statePoly y z a s 0 + X*statePoly y z a s 1) +
    (1+X)*C a*statePoly y z a s 2) * ((C z)^leaves t * darkPart y z a (zeroRows t) 1)

lemma star_polynomial (ht : effective t=0) (hl : leaves t≠0) :
    scaledCore (n:=2) X X (C y) (C z) ((1+X)*C a) s t =
      C y*(starPoly y z a s * darkPart y z a (zeroRows t) 0) + X*litPoly y z a s t := by
  have k := upper_states X X (C y) (C z) ((1+X)*C a) s
  rw [core_join_three,no_third _ _ _ _ _ hl,(only_dark y z a ht).1,
    (only_dark y z a ht).2,starPoly,litPoly]
  unfold statePoly
  rw [k.1,k.2]
  ring

lemma star_poly_base (hy : y≠0) (hs : leaves s=0) :
    (starPoly y z a s).coeff 0=RowRec.starWeight y a s := by
  have l (p : ℕ) : mixBase y (mixLeft y 0) (mixRight y a 0) p=offFactor y a p :=
    mix_at_zero y a 0 p
  have d (p : ℕ) : mixBase y (mixLeft y 2) (mixRight y a 2) p=y*onFactor y p :=
    mix_at_zero y a 2 p
  have w : (widths s).card≤Trunk.degree s := by rw [active_count];omega
  rw [starPoly,coeff_add,coeff_add,zero_product_coeff,zero_product_coeff,zero_product_coeff,
    coeff_add,show (1:Polynomial K).coeff 0=1 by simp,coeff_X_zero,coeff_C_zero,add_zero,one_mul,zero_mul,add_zero,
    state_zero _ _ _ hy hs,state_zero _ _ _ hy hs,RowRec.starWeight,stateBase,stateBase,
    funext l,funext d,Multiset.prod_map_mul,Multiset.map_const',Multiset.prod_replicate,
    show brightBase y 0=1 from rfl,show brightBase y 2=y from rfl,one_pow,one_mul,
    ←mul_assoc (y^_),←pow_add,Nat.sub_add_cancel w]
  rfl

lemma bright_empty_labels (h : positive s=0) : brightLabels s=0 := by
  have k := tip_split s
  rw [bright_all,h,Multiset.map_zero,Multiset.sum_zero,add_zero] at k
  exact add_right_cancel (k.trans (zero_add _).symm)

lemma Spoked.star_coeff (e : Spoked s t u v) (hs : positive s=0)
    (h : AllRegular y a) (i : Fin 3) : firstJet (statePoly y z a s i)=firstJet (statePoly y z a u i) := by
  have hu := e.left_empty hs
  rw [state_formula y z a e.bare,state_formula y z a e.bare',map_mul,map_mul,
    dark_initial y z a h e.spokes e.close,brightPart,brightPart,bright_empty_labels hs,
    bright_empty_labels hu,neighbours_parts,neighbours_parts,hs,hu,e.tips]

lemma Spoked.star_first (e : Spoked s t u v) (hs : positive s=0)
    (h : AllRegular y a) : firstJet (starPoly y z a s)=firstJet (starPoly y z a u) := by
  simp only [starPoly,map_add,map_mul,e.star_coeff y z a hs h]

lemma Spoked.lit_first (e : Spoked s t u v) (hs : positive s=0) (ht : effective t=0)
    (h : AllRegular y a) : firstJet (litPoly y z a s t)=firstJet (litPoly y z a u v) := by
  have hc : leaves t=leaves v := congrArg Prod.snd (e.head ht)
  simp only [litPoly,map_add,map_mul,e.star_coeff y z a hs h,hc,dark_initial y z a h e.isolates e.away]

lemma first_coeff_eq {p q : Polynomial K} (e : firstJet p=firstJet q) :
    p.coeff 0=q.coeff 0 ∧ p.coeff 1=q.coeff 1 := by
  rw [←(firstJet_coeff p).1,←(firstJet_coeff p).2,←(firstJet_coeff q).1,←(firstJet_coeff q).2,e]
  exact ⟨rfl,rfl⟩

lemma Spoked.second_coeff (e : Spoked s t u v) (hs : positive s=0) (ht : effective t=0)
    (h : AllRegular y a) (ha : y+a=z*(1+a)) :
    (starPoly y z a s * darkPart y z a (zeroRows t) 0).coeff 2 =
    (starPoly y z a u * darkPart y z a (zeroRows v) 0).coeff 2 := by
  have hk : C y*(1+X)+(1+X)*C a=C z*(1+X+(1+X)*C a) := by
    have hh := congrArg (C : K →+* Polynomial K) ha
    rw [map_add,map_mul,map_add,map_one] at hh
    linear_combination (1+X)*hh
  have k := e.trees.core X X (C y) (C z) ((1+X)*C a) hk
  rw [star_polynomial y z a ht e.lit,star_polynomial y z a (e.right_empty ht) e.lit'] at k
  have r := congrArg (fun p : Polynomial K => p.coeff 2) k
  rw [coeff_add,coeff_add,coeff_C_mul,coeff_C_mul,coeff_X_mul,coeff_X_mul,
    (first_coeff_eq (e.lit_first y z a hs ht h)).2] at r
  exact mul_left_cancel₀ h.1 (add_right_cancel r)

theorem Spoked.second_balance (e : Spoked s t u v) (hs : positive s=0) (ht : effective t=0)
    (h : AllRegular y a) (ha : y+a=z*(1+a)) :
    RowRec.starWeight y a s*(rowSecond y z a t-rowSecond y z a v) +
      2*((starPoly y z a s).coeff 2-(starPoly y z a u).coeff 2)=0 := by
  have hz : (darkPart y z a (zeroRows t) 0).coeff 0≠0 := by
    rw [dark_zero _ _ _ h.1]
    apply Multiset.prod_ne_zero
    intro e
    obtain ⟨p,hp,hp'⟩ := Multiset.mem_map.mp e
    exact mix_base_ne y a h _ _ (widths_positive t p hp) hp'
  have r := e.second_coeff y z a hs ht h ha
  obtain ⟨l,o⟩ := first_coeff_eq (e.star_first y z a hs h)
  obtain ⟨b,c⟩ := first_coeff_eq (dark_initial y z a h e.isolates e.away 0)
  rw [two_product_coeff,two_product_coeff,←l,←o,←b,←c,star_poly_base _ _ _ h.1 e.bare] at r
  apply mul_left_cancel₀ hz
  linear_combination 2*r - RowRec.starWeight y a s*dark_log_change y z a h e.isolates e.away

end D7.Zero
