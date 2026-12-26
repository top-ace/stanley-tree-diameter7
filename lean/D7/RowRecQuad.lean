import D7.RowRecFourth

/-!
# Length three at order two

The cancelled p² against p² group is kept as a separate case. The other
two possibilities have one moving size on B and at most one spare factor.
-/

noncomputable section
open Polynomial
open scoped Classical
namespace D7.RowRec

lemma eval_lin (x : ℚ) : eval 0 (Low.lin x)=x := by simp [Low.lin]

lemma div_uniform_three : (Low.lin 1^3).divX=Low.quad 3 3 := by
  have he := div_two 1
  rw [←pow_succ] at he
  norm_num at he
  exact he

variable {A B W V : Side} {p x t : ℕ}

lemma Narrow.equal_cube (e : Narrow A B W V 2 p) (m : A.card=3)
    (a : (profile A).count p=3) (pos : x≠p) (q : base (profile B)=lin x^3) : False := by
  have hL : (profile A).count p=(profile A).card := by rw [profile_card,a,m]
  have hp : (p:ℚ)≠0 := Nat.cast_ne_zero.mpr e.distinguished_pos.ne'
  have h := e.flow
  rw [uniform_kernel hL (by omega),uniform_base hL,profile_card,m,show 3-2=1 by rfl,
    pow_one,show (lin p).divX=1 from div_lin (p:ℚ)] at h
  have hd := scale_dvd h.unit (p:ℚ) hp 2 3
  rw [scale_div _ hp,show 2+1=3 by rfl,scale_lin_pow _ hp,div_self hp,
    div_uniform_three,q,scale_lin_pow _ hp,eval_pow,eval_lin] at hd
  have eq := Low.equal_triples _ hd
  exact pos (Nat.cast_injective ((div_eq_one_iff_eq hp).mp eq))

lemma Narrow.spare_cube (e : Narrow A B W V 2 p) (m : A.card=3)
    (a : (profile A).count p=3)
    (q : base (profile B)=lin x^3*lin t) (u : unusedPolynomial B V 2=lin x*lin t) : False := by
  have hp := e.distinguished_pos
  have pn : (p:ℚ)≠0 := Nat.cast_ne_zero.mpr hp.ne'
  have left := uniform_base (show (profile A).count p=(profile A).card by rw [profile_card,a,m])
  rw [profile_card,m,pow_succ] at left
  have deg : (unusedPolynomial B V 2).natDegree=A.card-1 := by
    rw [m,u,lin,lin,(monic_X_add_C _).natDegree_mul (monic_X_add_C _),
      natDegree_X_add_C,natDegree_X_add_C]
  have forced := e.normalized deg left (by decide) (3+1)
  rw [q,u,scale_mul,scale_lin_pow _ pn,scale_lin _ pn,div_self pn,
    show 2=1+1 by rfl,scale_mul,scale_lin _ pn,scale_lin _ pn] at forced
  obtain ⟨hq,c,hc,hu⟩ := forced
  rw [show 1+1=2 by rfl,←pow_succ,div_uniform_three,show 2-2=0 by rfl,pow_zero,
    one_mul,div_lin,mul_one] at hu
  rw [show 1+1=2 by rfl,←pow_succ,div_uniform_three,eval_mul,eval_pow,
    eval_lin,eval_lin] at hq
  exact Low.triple_and_spare _ _ _ hc hu hq

lemma Narrow.cancelled (e : Narrow A B W V 2 p) (m : A.card=3)
    (a : 2≤(profile A).count p) (b : (profile B).count p=2)
    (g : mark (movingSide B V 2) p=1) (w : unused B V 2 p=0) (xs : copies B V 2 p=[3,3]) :
    False := by
  have hp := e.distinguished_pos
  have pn : (p:ℚ)≠0 := Nat.cast_ne_zero.mpr hp.ne'
  obtain ⟨t,ht,left⟩ := e.spare (m:=2) m a
  obtain ⟨x,y,hxy,hs,hx,hy⟩ := copies_two (List.Perm.of_eq xs)
  have he := empty_base ((extra_card B V 2 p).trans w)
  have hu := e.residual_formula
  rw [g,b,hs,Finset.prod_pair hxy,hx,hy,he] at hu
  norm_num at hu
  have hq := larger_base B V 2 p
  rw [b,hs,Finset.prod_pair hxy,hx,hy,he,mul_one] at hq
  have eq : base (profile B)=unusedPolynomial B V 2^3*lin p^2 := by
    rw [hq,hu,mul_pow,mul_comm]
  have deg := e.unused_degree
  have total := copies_total B V 2 p
  rw [g,xs] at deg
  rw [b,w,xs] at total
  norm_num at deg total
  obtain ⟨hq',c,hc,hu'⟩ := e.normalized (by omega) left le_rfl (3*2+2)
  rw [div_two,show 2-2=0 by rfl,pow_zero,one_mul,div_lin,mul_one] at hu'
  rw [div_two,eq,scale_mul,scale_pow,scale_lin_pow _ pn,div_self pn] at hq'
  exact Low.cancelled_pair _ _ _ (div_pos (Nat.cast_pos.mpr ht) (Nat.cast_pos.mpr hp)) hc _ hu' hq'

end D7.RowRec
