import D7.RowRecUniformFour

/-!
# The cubic and quartic denominators of the remaining second-order cases

The factor occurring four times is named w. Other moving positions are
read in the order supplied by the permutation of the actual copy list.
-/

noncomputable section
open Polynomial
open scoped Classical
namespace D7.RowRec

variable {A B W V : Side} {p : ℕ}

theorem Narrow.cubic (e : Narrow A B W V 2 p) (m : A.card=4)
    (a : 3≤(profile A).count p) (g : mark (movingSide B V 2) p=0)
    (zero : (profile B).count p+unused B V 2 p=0)
    (perm : (copies B V 2 p).Perm [4,3]) : False := by
  have hp := e.distinguished_pos
  have pn : (p:ℚ)≠0 := Nat.cast_ne_zero.mpr hp.ne'
  obtain ⟨t,ht,left⟩ := e.spare (m:=3) m a
  obtain ⟨w,x,hwx,hs,hw,hx⟩ := copies_two perm
  have xp := (e.remaining_pos (q:=x) (by rw [hs]; simp)).1
  obtain ⟨hq,hu⟩ := extra_factors e g
  rw [hs,Finset.prod_pair hwx,hw,hx,(larger_empty g zero).1,mul_one] at hq hu
  rw [show 3-2=1 by rfl,pow_one,show 4-2=2 by rfl,mul_comm] at hu
  rw [mul_comm] at hq
  have du := e.unused_degree
  have total := copies_total B V 2 p
  rw [g,perm.length_eq] at du
  rw [perm.sum_eq] at total
  norm_num at du total
  obtain ⟨hd,c,hc,he⟩ := e.normalized (by omega) left (by decide) (3+4)
  rw [div_three,hq,scale_mul,scale_lin_pow _ pn,scale_lin_pow _ pn] at hd
  rw [hu,show 3=1+2 by rfl,scale_mul,scale_lin _ pn,scale_lin_pow _ pn,
    show 1+2=3 by rfl,div_three,show 3-2=1 by rfl,pow_one,num_three] at he
  exact Low.exclude_cubic _ _ _ _ _ (div_pos (Nat.cast_pos.mpr xp) (Nat.cast_pos.mpr hp))
    (div_pos (Nat.cast_pos.mpr ht) (Nat.cast_pos.mpr hp)) hc he hd

theorem Narrow.quartic (e : Narrow A B W V 2 p) (m : A.card=5)
    (a : 4≤(profile A).count p) (g : mark (movingSide B V 2) p=0)
    (zero : (profile B).count p+unused B V 2 p=0)
    (perm : (copies B V 2 p).Perm [4,3,3]) : False := by
  have hp := e.distinguished_pos
  have pn : (p:ℚ)≠0 := Nat.cast_ne_zero.mpr hp.ne'
  obtain ⟨t,ht,left⟩ := e.spare (m:=4) m a
  obtain ⟨w,x,y,hwx,hwy,hxy,hs,hw,hx,hy⟩ := copies_three perm
  obtain ⟨hq,hu⟩ := extra_factors e g
  rw [hs,Finset.prod_insert (by simp [hwx,hwy] : w∉({x,y}:Finset ℕ)),Finset.prod_pair hxy,
    hw,hx,hy,(larger_empty g zero).1,mul_one] at hq hu
  have relation : base (profile B)*lin w^2=(unusedPolynomial B V 2)^3 := by
    rw [hq,hu,show 3-2=1 by rfl,show 4-2=2 by rfl]
    ring
  have du := e.unused_degree
  have total := copies_total B V 2 p
  rw [g,perm.length_eq] at du
  rw [perm.sum_eq] at total
  norm_num at du total
  obtain ⟨hd,c,hc,he⟩ := e.normalized (by omega) left (by decide) 10
  rw [div_four] at hd
  rw [div_four,show 4-2=2 by rfl,num_four] at he
  apply Low.exclude_quartic ((t:ℚ)/p) ((w:ℚ)/p) c _
    (div_pos (Nat.cast_pos.mpr ht) (Nat.cast_pos.mpr hp)) hc _ _ he hd
  have h' := congrArg (scale (p:ℚ) (10+2)) relation
  rw [scale_mul,scale_lin_pow _ pn,show 10+2=3*4 by rfl,scale_pow] at h'
  exact h'

theorem Narrow.not_two (e : Narrow A B W V 2 p) : False := by
  have low := e.order.upper
  have high := e.second rfl
  have f := e.feasible
  rcases (show A.card=3 ∨ A.card=4 ∨ A.card=5 by omega) with m|m|m
  · exact e.second_three m
  · rw [m] at f
    obtain ⟨_,g,options⟩ := Profiles.second_four f
    rcases options with ⟨a,xs,_⟩|⟨a,b,w,perm⟩
    · exact e.uniform_four m a g xs
    · exact e.cubic m (by omega) g (by omega) perm
  · rw [m] at f
    obtain ⟨_,g,a,b,w,perm⟩ := Profiles.second_five f
    exact e.quartic m (by omega) g (by omega) perm

theorem DifferentData.separate (e : DifferentData A B W V) (data : Weak (A+B) (W+V)) :
    G labels A=G labels W ∧ G labels B=G labels V := by
  rcases e.second_only data with h|⟨p,bad⟩
  · exact h
  · exact False.elim bad.not_two

end D7.RowRec
