import D7.RowRecAssign
import D7.Sextic

/-!
# The smaller profile and its normalized denominator

The distinguished size p is factored out of every coordinate. The spare
t may equal p; in that event the formula also covers a uniform profile.
-/

noncomputable section
open Polynomial
open scoped Classical
namespace D7.RowRec

variable {A B W V : Side} {h p m t : ℕ}

lemma Narrow.spare (e : Narrow A B W V h p) (len : A.card=m+1)
    (many : m≤(profile A).count p) :
    ∃ t : ℕ, 0<t ∧ base (profile A)=lin p^m*lin t := by
  have card : (profile A).card=m+1 := (profile_card A).trans len
  have le := Multiset.count_le_card p (profile A)
  have hc : (profile A).count p+(others (profile A) p).card=(profile A).card := by
    have h' := outside_card (profile A) {p}
    simpa [RowRec.outside,others] using h'
  rcases eq_or_lt_of_le many with eq|lt
  · obtain ⟨q,hq⟩ := Multiset.card_eq_one.mp
      (show (others (profile A) p).card=1 by omega)
    have hm : q∈others (profile A) p := by rw [hq]; simp
    refine ⟨q,e.data.positiveA _ (Multiset.mem_filter.mp hm).1,?_⟩
    rw [base_split _ p,hq,eq]
    simp [base,product,lin]
  · refine ⟨p,e.distinguished_pos,?_⟩
    rw [uniform_base (p:=p) (by omega),card,pow_succ]

lemma trim_nonzero {P : Poly} (hp : 0<P.natDegree) : P.divX≠0 := by
  intro hz
  have he := divX_mul_X_add P
  rw [hz,zero_mul,zero_add] at he
  rw [←he,natDegree_C] at hp
  exact lt_irrefl _ hp

theorem Narrow.forced (e : Narrow A B W V h p)
    (degree : (unusedPolynomial B V h).natDegree=A.card-1) :
    Forced (base (profile A)).divX (kernel (profile A) h p).divX
      (base (profile B)) (unusedPolynomial B V h) := by
  have pos := (e.data.sizes e.order).posL
  have low := e.order.lower
  have high := e.order.upper
  apply e.flow.full (trim_monic pos)
  · apply trim_nonzero
    rw [kernel_degree e.cost,profile_card]
    omega
  · apply natDegree_divX_le.trans_lt
    rw [kernel_degree e.cost,trim_degree pos,profile_card]
    omega
  · rw [degree,trim_degree pos,profile_card]

lemma smaller_kernel (e : Narrow A B W V h p)
    (eq : base (profile A)=lin p^m*lin t) (le : h≤m) :
    kernel (profile A) h p=lin p^(m-h)*lin t := by
  apply kernel_top e.cost
  rw [eq,←mul_assoc,←pow_add,Nat.add_sub_of_le le]

lemma scale_left (hp : 0<p) (t m : ℕ) :
    scale (p:ℚ) (m+1) (lin p^m*lin t) =
      Low.lin 1^m*Low.lin ((t:ℚ)/p) := by
  have ne : (p:ℚ)≠0 := Nat.cast_ne_zero.mpr hp.ne'
  rw [scale_mul,scale_lin_pow _ ne,scale_lin _ ne,div_self ne]

lemma Narrow.normalized (e : Narrow A B W V h p)
    (deg : (unusedPolynomial B V h).natDegree=A.card-1)
    (eq : base (profile A)=lin p^m*lin t) (le : h≤m) (n : ℕ) :
    Forced (Low.lin 1^m*Low.lin ((t:ℚ)/p)).divX
      (Low.lin 1^(m-h)*Low.lin ((t:ℚ)/p)).divX
      (scale (p:ℚ) n (base (profile B))) (scale (p:ℚ) m (unusedPolynomial B V h)) := by
  have ne : (p:ℚ)≠0 := Nat.cast_ne_zero.mpr e.distinguished_pos.ne'
  have f := (e.forced deg).normalized _ ne m (m-h) n
  rwa [scale_div _ ne,scale_div _ ne,smaller_kernel e eq le,eq,
    scale_left e.distinguished_pos,scale_left e.distinguished_pos] at f

lemma div_from_norm {D P : Poly} {a : ℚ} (h : X*D=P-C a) : P.divX=D := by
  have he := congrArg (eval 0) h
  rw [eval_mul,eval_X,zero_mul,eval_sub,eval_C] at he
  apply mul_right_cancel₀ (show (X:Poly)≠0 from X_ne_zero)
  rw [undiv,mul_comm D,h,sub_eq_zero.mp he.symm]

lemma div_lin (t : ℚ) : (Low.lin t).divX=1 :=
  div_from_norm (a:=t) (by simp [Low.lin])

lemma div_two (t : ℚ) :
    (Low.lin 1^2*Low.lin t).divX=Low.quad (1+2*t) (2+t) := by
  apply div_from_norm (a:=t)
  simp [Low.lin,Low.quad,map_ofNat]
  ring

lemma div_three (t : ℚ) : (Low.lin 1^3*Low.lin t).divX=Low.D₃ t :=
  div_from_norm (Low.normalization₃ t).1

lemma div_four (t : ℚ) : (Low.lin 1^4*Low.lin t).divX=Low.D₄ t :=
  div_from_norm (Low.normalization₄ t).1

lemma div_six (t : ℚ) : (Low.lin 1^6*Low.lin t).divX=Low.D₆ t :=
  div_from_norm (Low.normalization₆ t).1

lemma num_three (t : ℚ) : (Low.lin 1*Low.lin t).divX=Low.N₃ t :=
  div_from_norm (Low.normalization₃ t).2

lemma num_four (t : ℚ) : (Low.lin 1^2*Low.lin t).divX=Low.N₄ t :=
  div_from_norm (Low.normalization₄ t).2

end D7.RowRec
