import D7.RowRecThreeCase

/-!
# Cancelling the common factor for a uniform length-four side
-/

noncomputable section
open Polynomial
open scoped Classical
namespace D7.RowRec

def shortD (p : ℕ) := lin p^2 + C ((p:ℚ)^2)

lemma shortD_monic (p : ℕ) : (shortD p).Monic := by
  apply monic_of_natDegree_le_of_coeff_eq_one 2
  · rw [shortD,natDegree_add_C,natDegree_pow,lin,natDegree_X_add_C,mul_one]
  · have he := ((monic_X_add_C (p:ℚ)).pow 2).coeff_natDegree
    rw [natDegree_pow,natDegree_X_add_C,mul_one] at he
    rw [shortD,coeff_add,coeff_C,ite_eq_right (by decide : 2≠0),add_zero]
    exact he

lemma shortD_degree (p : ℕ) : (shortD p).natDegree=2 := by
  rw [shortD,natDegree_add_C,natDegree_pow,lin,natDegree_X_add_C,mul_one]

lemma uniform_reduction (p : ℕ) :
    (lin p^4).divX=(lin p^2).divX*shortD p := by
  apply mul_right_cancel₀ (show (X:Poly)≠0 from X_ne_zero)
  rw [undiv,mul_right_comm,undiv,shortD]
  simp only [eval_pow,lin,eval_add,eval_C,eval_X,zero_add,map_pow]
  ring

lemma scale_shortD {p : ℕ} (hp : (p:ℚ)≠0) : scale p 2 (shortD p)=Low.quad 2 2 := by
  rw [shortD,scale_unit _ hp,scale_lin_pow _ hp,div_self hp]
  simp [Low.lin,Low.quad,map_ofNat]
  ring

lemma uniform_square {Q U : Poly} {p : ℕ} (hp : (p:ℚ)≠0)
    (hq : Q=U^3) (e : Forced (shortD p) 1 Q U) : False := by
  obtain ⟨hd,c,_,he⟩ := e.normalized _ hp 2 0 (3*2)
  rw [scale_shortD hp,hq,scale_pow,eval_pow] at hd
  rw [scale_shortD hp,show scale (p:ℚ) 0 1=1 by simp [scale],mul_one] at he
  have hz := congrArg (eval 0) he
  simp only [Low.quad,eval_add,eval_mul,eval_X,zero_mul,eval_C,add_zero] at hz
  rw [hz] at hd
  exact Low.four_uniform _ _ he hd

variable {A B W V : Side} {p : ℕ}

theorem Narrow.uniform_four (e : Narrow A B W V 2 p) (m : A.card=4)
    (a : (profile A).count p=4) (g : mark (movingSide B V 2) p=0)
    (xs : copies B V 2 p=[3,3]) : False := by
  have len : (profile A).count p=(profile A).card := by rw [profile_card,a,m]
  have h := e.flow
  rw [uniform_kernel len (by omega),uniform_base len,profile_card,m,
    show 4-2=2 by rfl,uniform_reduction] at h
  have hn : (lin p^2).divX≠0 := trim_nonzero (by
    rw [natDegree_pow,lin,natDegree_X_add_C]; decide)
  have red : Flow (shortD p) 1 (base (profile B)) (unusedPolynomial B V 2) := by
    apply Flow.cancel (R:=(lin p^2).divX) _ hn
    rwa [mul_one]
  have low : (1:Poly).natDegree<(shortD p).natDegree := by rw [shortD_degree]; simp
  have limit := red.short (shortD_monic p) one_ne_zero low
  rw [shortD_degree] at limit
  have du := e.unused_degree
  have total := copies_total B V 2 p
  rw [g,xs] at du
  rw [xs] at total
  norm_num at du total
  have forced := red.full (shortD_monic p) one_ne_zero low (by rw [shortD_degree]; omega)
  apply uniform_square (Nat.cast_ne_zero.mpr e.distinguished_pos.ne') _ forced
  obtain ⟨x,y,hxy,hs,hx,hy⟩ := copies_two (List.Perm.of_eq xs)
  obtain ⟨hq,hu⟩ := extra_factors e g
  rw [hs,Finset.prod_pair hxy,hx,hy,(larger_empty g (by omega)).1,mul_one] at hq hu
  rw [hq,hu,mul_pow,show 3-2=1 by rfl,pow_one,pow_one]

end D7.RowRec
