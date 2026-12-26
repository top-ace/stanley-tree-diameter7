import D7.SinglePolynomial

/-! # Rational functions regular at a point in the algebraic closure -/
noncomputable section
open Polynomial hiding degree
namespace D7.Single
open Trunk D7.Zero

abbrev Point := AlgebraicClosure LabelField

def RegularAt (a : Point) (f : JointField) : Prop :=
  ∃ p q : RecordPoly, poleEval a q≠0 ∧ f*embedY LabelField q=embedY LabelField p

variable {a : Point} {f g : JointField}

lemma reg_poly (a : Point) (p : RecordPoly) : RegularAt a (embedY LabelField p) :=
  ⟨p,1,by simp,by simp⟩

lemma reg_const (a : Point) (c : LabelField) : RegularAt a (constY c) := reg_poly a (C c)

lemma reg_zero (a : Point) : RegularAt a 0 := by simpa using reg_poly a 0

lemma RegularAt.mul (e : RegularAt a f) (h : RegularAt a g) : RegularAt a (f*g) := by
  obtain ⟨p,q,k,d⟩ := e
  obtain ⟨r,s,l,b⟩ := h
  exact ⟨p*r,q*s,by rw [map_mul];exact mul_ne_zero k l,
    by rw [map_mul,map_mul,mul_mul_mul_comm,d,b]⟩

lemma RegularAt.add (e : RegularAt a f) (h : RegularAt a g) : RegularAt a (f+g) := by
  obtain ⟨p,q,k,d⟩ := e
  obtain ⟨r,s,l,b⟩ := h
  exact ⟨p*s+r*q,q*s,by rw [map_mul];exact mul_ne_zero k l,
    by rw [map_add,map_mul,map_mul,map_mul,←d,←b];ring⟩

lemma RegularAt.sub (e : RegularAt a f) (h : RegularAt a g) : RegularAt a (f-g) := by
  simpa [sub_eq_add_neg] using e.add ((reg_poly a (-1)).mul h)

lemma reg_list {α : Type} {l : Multiset α} (b : α → JointField)
    (h : ∀ i∈l, RegularAt a (b i)) : RegularAt a (l.map b).sum := by
  induction l using Multiset.induction_on with
  | empty => simpa using reg_zero a
  | cons i l ih =>
    rw [Multiset.map_cons,Multiset.sum_cons]
    exact (h i (Multiset.mem_cons_self ..)).add (ih (fun j hj => h j (Multiset.mem_cons_of_mem hj)))

lemma share_fraction {k : Kind} (h : 0<k.1) :
    typeShare formalY labelZ k * embedY LabelField (typePole formalZ k)=
    embedY LabelField (typePower formalZ k) := by
  have he : edgeWeight formalY labelZ k=embedY LabelField (typePower formalZ k) :=
    edge_weight_form _ _
  rw [typeShare,Zero.response,he]
  have hn := embedY_ne (type_den_ne formalZ h)
  rw [typePole,map_sub,map_one] at hn ⊢
  exact div_mul_cancel₀ _ hn

lemma reg_share {k : Kind} (h : 0<k.1) (r : poleEval a (typePower formalZ k)≠1) :
    RegularAt a (typeShare formalY labelZ k) :=
  ⟨_,_,by rw [typePole,map_sub,map_one];exact sub_ne_zero.mpr r,share_fraction h⟩

lemma reg_max {S : Finset Kind} {k : Kind} (hk : k∈S) (hp : ∀ j∈S, 0<j.1)
    (ha : poleEval a (typePower formalZ k)=1)
    (hu : ∀ j∈S, poleEval a (typePower formalZ j)=1 → j=k)
    (c : Kind → LabelField)
    (h : RegularAt a (∑ j∈S, typeShare formalY labelZ j*constY (c j))) : c k=0 := by
  by_contra hn
  obtain ⟨p,q,hq,e⟩ := h
  have f : (∑ j∈S, typedTerm formalZ S c j) * q=p*typedBase formalZ S := by
    apply embedY_inj LabelField
    rw [map_mul,map_mul,map_sum,←e,mul_right_comm _ (embedY LabelField q)]
    apply congrArg (· * embedY LabelField q)
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl (fun i hi => (typed_clear formalZ c hi (hp i hi)).symm)
  have g := congrArg (poleEval a) f
  have hz : poleEval a (typedBase formalZ S)=0 := by
    rw [typedBase,map_prod,Finset.prod_eq_zero hk]
    rw [typePole,map_sub,map_one,ha,sub_self]
  rw [map_mul,map_mul,hz,mul_zero,map_sum,Finset.sum_eq_single_of_mem k hk] at g
  · exact (mul_ne_zero (term_chosen formalZ c ha hn hu) hq) g
  exact fun j _ he => term_else formalZ c hk he ha

end D7.Single
