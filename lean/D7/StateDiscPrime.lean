import D7.StateSingularLock

/-!
# Separating the linear centre multiplier

A prime over a primitive root of order p cannot divide the centre
multiplier when p exceeds one. For a singleton the whole factor is
linear; substituting its root leaves a nonzero linear coefficient.
-/

noncomputable section
namespace D7.State
open D7.Trunk Polynomial

def lensPoint (ζ : Closure) : Bi →+* Closure :=
  eval₂RingHom ((algebraMap ℚ Closure).comp (evalRingHom 0)) ζ

lemma lens_value (ζ : Closure) (p : Uni) :
    lensPoint ζ (C p) = algebraMap ℚ Closure (eval 0 p) := eval₂_C _ _

lemma lens_zero (c : Row) : eval 0 (lens c)=1 := by
  simp [lens,eval_multiset_prod,Multiset.map_map,Multiset.map_const']

lemma lens_same {c d : Row} (hc : c.card=d.card) (e : lens c = lens d) : c=d := by
  apply terminal_injective
  apply eq_of_infinite_eval_eq
  apply (Set.Ioi_infinite (0:ℚ)).mono
  intro a ha
  change eval a _ = eval a _
  have h : a*(-a⁻¹)= -1 := by simp [(show 0 < a from ha).ne']
  rw [terminal_eval,terminal_eval,lens_eval _ h,lens_eval _ h,e,hc]

lemma disc_point (c : Row) (ζ : Closure) :
    lensPoint ζ (disc c) = 0 ↔ ζ^c.card=1 := by
  have e : lensPoint ζ X = ζ := eval₂_X _ _
  rw [disc,_root_.map_sub,lens_value,lens_zero,_root_.map_one,
    _root_.map_pow,e,sub_eq_zero,eq_comm]

lemma lock_point (s : Side) (ζ : Closure) :
    lensPoint ζ (lockTerm s) = ζ-1 := by
  have e : lensPoint ζ X = ζ := eval₂_X _ _
  rw [lockTerm,_root_.map_add,_root_.map_mul,_root_.map_sub,_root_.map_one,e,
    lens_value,lens_value]
  simp

lemma disc_nonzero (c : Row) (hc : 0<c.card) : disc c ≠ 0 := by
  intro he
  have h := (disc_point c 0).mp (by rw [he,map_zero])
  exact zero_ne_one ((zero_pow hc.ne').symm.trans h)

lemma lens_prime {q : Bi} (ζ : Closure) (h : q ≠ 0) (e : lensPoint ζ q=0) :
    ∃ f : Bi, Prime f ∧ f ∣ q ∧ lensPoint ζ f=0 := by
  induction q using UniqueFactorizationMonoid.induction_on_prime with
  | h₁ => exact (h rfl).elim
  | h₂ a ha => exact ((ha.map (lensPoint ζ)).ne_zero e).elim
  | h₃ a f ha hf ih =>
    rw [_root_.map_mul,mul_eq_zero] at e
    rcases e with i|i
    · exact ⟨f,hf,dvd_mul_right _ _,i⟩
    obtain ⟨p,hp,hd,ge⟩ := ih ha i
    exact ⟨p,hp,hd.trans (dvd_mul_left _ _),ge⟩

lemma disc_divisor {f : Bi} {c : Row} {ζ : Closure} (hc : 0<c.card)
    (hf : lensPoint ζ f=0) (hd : f ∣ disc c) : 0 < f.natDegree := by
  apply Nat.pos_of_ne_zero
  intro e
  have g := eq_C_of_natDegree_eq_zero e
  rw [g,lens_value,map_eq_zero_iff _ (algebraMap ℚ Closure).injective] at hf
  have a : atPair 0 0 f = 0 := by rw [g];exact (eval₂_C _ _).trans hf
  obtain ⟨w,hw⟩ := hd
  have k := congrArg (atPair 0 0) hw
  have b : atPair 0 0 X = 0 := eval₂_X _ _
  have l (p : Uni) : atPair 0 0 (C p) = eval 0 p := eval₂_C _ _
  rw [disc,_root_.map_sub,l,lens_zero,_root_.map_pow,b,zero_pow hc.ne',
    _root_.map_mul,a,zero_mul,sub_zero] at k
  exact one_ne_zero k

lemma singleton_lock {c : Row} (h : validRow c) (hc : c.card=1) (s : Side) :
    ¬ disc c ∣ lockTerm s := by
  intro e
  obtain ⟨i,rfl⟩ := Multiset.card_eq_one.mp hc
  have ne : (i:ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (h.2 i (by simp)).ne'
  have ex : eval (lens {i}) (lockTerm s) = 0 := by
    obtain ⟨w,hw⟩ := e
    rw [hw,eval_mul,disc,eval_sub,eval_C,eval_X_pow,hc,pow_one,sub_self,zero_mul]
  rw [lockTerm,eval_add,eval_mul,eval_sub,eval_X,eval_one,eval_C,eval_C,
    lens,Multiset.map_singleton,Multiset.prod_singleton,add_sub_cancel_left] at ex
  have a := congrArg (fun p : Uni => p.coeff 1) ex
  rw [coeff_add,mul_assoc X,coeff_X_mul _ 0,coeff_X_pow_mul',
    ite_eq_right (by decide : ¬2≤1),coeff_zero,add_zero,coeff_zero_eq_eval_zero] at a
  exact ne (by simpa using a)

lemma disc_prime_lock {c : Row} (h : validRow c) {f : Bi} {ζ : Closure}
    (hp : IsPrimitiveRoot ζ c.card) (hf : Prime f) (hd : f ∣ disc c)
    (he : lensPoint ζ f=0) (s : Side) : ¬f ∣ lockTerm s := by
  intro e
  have g : lensPoint ζ (lockTerm s)=0 := by
    obtain ⟨q,hq⟩ := e
    rw [hq,_root_.map_mul,he,zero_mul]
  rw [lock_point,sub_eq_zero] at g
  have n : c.card=1 := by
    have hn := h.1
    by_contra hh
    exact hp.pow_ne_one_of_pos_of_lt (show (1:ℕ) ≠ 0 from one_ne_zero) (by omega) (by rw [pow_one,g])
  have m := (prime_X_sub_C (lens c)).irreducible
  have hv : f ∣ X-C (lens c) := by
    rw [disc,n,pow_one] at hd
    exact (dvd_sub_comm (a:=f)).mp hd
  have gg := hf.irreducible.dvd_symm m hv
  apply singleton_lock h n s
  rw [disc,n,pow_one]
  obtain ⟨w,hw⟩ := gg.trans e
  exact ⟨-w,by rw [hw];ring⟩

end D7.State
