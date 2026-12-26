import D7.SingleExchange

/-! # A monomial comparison in the width-one case -/
noncomputable section
open Polynomial hiding degree
namespace D7.Single
open Trunk D7.Zero RowRec

lemma product_constant (l : Multiset ℕ) (h : ∀ p∈l, 0<p) :
    eval 0 (l.map (offPoly formalZ)).prod=1 ∧ eval 0 (l.map (onPoly LabelField)).prod=1 := by
  induction l using Multiset.induction_on with
  | empty => simp
  | cons p l ih =>
    have hp := h p (Multiset.mem_cons_self ..)
    obtain ⟨a,b⟩ := ih (fun q hq => h q (Multiset.mem_cons_of_mem hq))
    rw [Multiset.map_cons,Multiset.map_cons,Multiset.prod_cons,Multiset.prod_cons,
      eval_mul,eval_mul,a,b,off_const formalZ hp,onPoly]
    simp [zero_pow hp.ne']

lemma weights_constant (s : Trunk.Side) (d : ℕ) :
    eval 0 (weightsAt s d)=1+eval 0 (tiltPoly formalZ)*0^d := by
  obtain ⟨a,b⟩ := product_constant (widths s) (widths_positive s)
  rw [weightsAt,thirdWeight,offProduct,onProduct,eval_add,eval_mul,eval_mul,a,b,
    eval_pow,eval_X,mul_one]

lemma weights_unit (s : Trunk.Side) (d : ℕ) : IsCoprime (X:RecordPoly) (weightsAt s d) := by
  rw [prime_X.coprime_iff_not_dvd,X_dvd_iff,coeff_zero_eq_eval_zero,weights_constant]
  cases d
  · simpa using tilt_constant formalZ_ne
  simp

lemma narrow_power {E : RecordPoly} {r : ℕ} (le : E.natDegree≤r) (dvd : X^r∣E) :
    ∃ a : LabelField, E=X^r*C a := by
  obtain ⟨p,rfl⟩ := dvd
  by_cases h : p=0
  · exact ⟨0,by rw [h,map_zero]⟩
  rw [natDegree_mul (pow_ne_zero _ X_ne_zero) h,natDegree_X_pow] at le
  exact ⟨p.coeff 0,congrArg (X^r*·) (eq_C_of_natDegree_eq_zero (show p.natDegree=0 by omega))⟩

variable {s t u v : Trunk.Side} {j : Kind}

lemma single_side {t : Trunk.Side} (e : band t={j}) :
    ∃ c : Trunk.Row, positive t={(j.2,c)} ∧ c.card=j.1 ∧ sideTable t=c.map (Prod.mk j) := by
  obtain ⟨⟨b,c⟩,h⟩ := Multiset.card_eq_one.mp (show (positive t).card=1 by
    simpa [band] using congrArg Multiset.card e)
  rw [band,h,Multiset.map_singleton] at e
  have k := Multiset.singleton_inj.mp e
  subst j
  exact ⟨c,h,rfl,by rw [sideTable,bright_edges,h];simp [Deck.edges]⟩

lemma edge_single (j : Kind) (c : Trunk.Row) :
    edgePoly (c.map (Prod.mk j))=X^j.1*C (formalZ^j.2*labelSum formalZ c) := by
  induction c using Multiset.induction_on with
  | empty => simp [edgePoly,neighbourPoly,labelSum]
  | cons i c ih =>
    simp only [edgePoly,neighbourPoly,Multiset.map_cons,Multiset.sum_cons,edgeIndex,
      labelSum,pow_add] at ih ⊢
    rw [ih,map_mul,map_mul,map_mul,map_add]
    ring

lemma single_poly (h : band t={j}) :
    ∃ a : LabelField, edgePoly (sideTable t)=X^j.1*C a := by
  obtain ⟨c,_,_,e⟩ := single_side h
  exact ⟨_,by rw [e];exact edge_single _ _⟩

end D7.Single
