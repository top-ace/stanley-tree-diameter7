import D7.StatePackets

/-!
# The polynomial carried by one zero child at highest y degree

Use Z = 1+D and reverse the x variable. The resulting polynomial is
T^p(T+1) + D ∏(T+(1+D)^i). Its constant has a simple zero at D=0.
Any proper monic factor not vanishing there would have to be a
linear lift of T+1.
-/

noncomputable section
namespace D7.State
open D7.Trunk Polynomial

def powers (c : Row) : Multiset Uni := c.map fun i => (1+X)^i

def crest (c : Row) : Bi :=
  X^c.card * (X+1) + C X * RowRec.product (powers c)

lemma crest_monic (c : Row) : (crest c).Monic ∧ (crest c).natDegree = c.card+1 := by
  have ht : (X+1 : Bi).Monic := by simpa using (monic_X_add_C (1:Uni))
  have hd : (X+1 : Bi).natDegree = 1 := by simp
  have h : (X^c.card * (X+1) : Bi).natDegree = c.card+1 := by
    rw [natDegree_mul (monic_X_pow _).ne_zero ht.ne_zero,natDegree_X_pow,hd]
  have lt : (C X * RowRec.product (powers c)).natDegree <
      (X^c.card * (X+1) : Bi).natDegree := by
    apply lt_of_le_of_lt (natDegree_C_mul_le _ _)
    rw [RowRec.product_degree,h,powers,Multiset.card_map]
    omega
  exact ⟨((monic_X_pow _).mul ht).add_of_left (degree_lt_degree lt),
    (natDegree_add_eq_left_of_natDegree_lt lt).trans h⟩

lemma powers_eval (c : Row) (q : Uni) :
    eval q (RowRec.product (powers c)) = (c.map fun i => q+(1+X)^i).prod := by
  simp [RowRec.product,powers,eval_multiset_prod,Multiset.map_map]

lemma crest_zero {c : Row} (hc : 0 < c.card) :
    (crest c).coeff 0 = X * (1+X)^c.sum := by
  rw [coeff_zero_eq_eval_zero,crest,eval_add,eval_mul,eval_X_pow,zero_pow hc.ne',
    zero_mul,zero_add,eval_mul,eval_C,powers_eval]
  simp only [zero_add,product_powers c (1+X : Uni) (fun i => i),Multiset.map_id']

def collapse (p : Bi) := p.map (evalRingHom 0)
lemma collapse_coeff (p : Bi) (i : ℕ) : (collapse p).coeff i = eval 0 (p.coeff i) :=
  coeff_map _ _

lemma collapse_crest (c : Row) : collapse (crest c) = X^c.card * (X+1) := by
  simp [collapse,crest]

lemma simple_constant {c : Row} (hc : 0 < c.card) {f g : Bi} (he : f*g = crest c) :
    eval 0 (f.coeff 0) ≠ 0 ∨ eval 0 (g.coeff 0) ≠ 0 := by
  have h := crest_zero hc
  rw [←he,coeff_zero_eq_eval_zero,eval_mul,←coeff_zero_eq_eval_zero,←coeff_zero_eq_eval_zero] at h
  have hh := congrArg (fun p : Uni => p.coeff 1) h
  change (f.coeff 0*g.coeff 0).coeff 1 = (X*(1+X)^c.sum : Uni).coeff 1 at hh
  rw [linear_product,coeff_X_mul _ 0,coeff_one_add_X_pow] at hh
  by_contra! hn
  simp [hn.1,hn.2] at hh

lemma candidate_linear {c : Row} {f : Bi} (hm : f.Monic) (hd : f ∣ crest c)
    (hu : eval 0 (f.coeff 0) ≠ 0) (hp : f.natDegree ≠ 0) :
    f = X + C (f.coeff 0) ∧ eval 0 (f.coeff 0) = 1 := by
  have h : collapse f ∣ collapse (crest c) := Polynomial.map_dvd _ hd
  have cop : IsCoprime (collapse f) X := by
    apply IsCoprime.symm
    rw [prime_X.coprime_iff_not_dvd,X_dvd_iff,collapse_coeff]
    exact hu
  rw [collapse_crest] at h
  have hdiv := cop.pow_right.dvd_of_dvd_mul_left h
  have hm' : (collapse f).Monic := hm.map _
  have h1 : (X+1 : Uni).Monic := by simpa using (monic_X_add_C (1:ℚ))
  have hd1 : (X+1 : Uni).natDegree = 1 := by simp
  have hn : (collapse f).natDegree = f.natDegree := hm.natDegree_map _
  have e := eq_of_monic_of_dvd_of_natDegree_le hm' h1 hdiv (by omega)
  have ec := congrArg (fun p : Uni => p.coeff 0) e
  have ed := congrArg Polynomial.natDegree e
  rw [hd1,hn] at ed
  refine ⟨hm.eq_X_add_C ed.symm,?_⟩
  change (X+1 : Uni).coeff 0 = (collapse f).coeff 0 at ec
  rw [collapse_coeff] at ec
  simpa using ec.symm

end D7.State

