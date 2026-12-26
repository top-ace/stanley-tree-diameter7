import D7.StateBareShift

/-!
# Nonvanishing of the corrected bare factor

At a moving root b the correction would express b as a rational
function of a with a simple pole at the resident label. The equation
b^p = A(a) forbids this: clear denominators and evaluate at that
label.
-/

noncomputable section
namespace D7.State
open D7.Trunk Polynomial

variable {K : Type} [Field K] {r : Arc K} {s t u w : Side} {z : K}

lemma Arc.bare_right (r : Arc K) (b : effective s=0) :
    eval 0 (rightState r.x arcV r.y arcZ r.g s) = r.zeroCost s := by
  simp only [rightState,ordinaryTerm,(bare_parts b).1,(bare_parts b).2,
    terminalProd,Multiset.map_zero,Multiset.prod_zero,one_mul,pow_zero,b]
  rw [eval_mul,r.dark_prod]
  simp [Arc.zeroCost,arcZ]

lemma Arc.low_switch (h : r.Ready z) (b : effective s=0) :
    Starts 3 (r.zeroCost s*r.offset s)
      (leftState r.x arcV r.y arcZ r.g s + r.x*rightState r.x arcV r.y arcZ r.g s) := by
  have e : Starts 3 r.a (1+r.x) := by
    refine ⟨C r.a,?_,eval_C⟩
    unfold Arc.x
    ring
  have k := (r.bare_change h.distinct h.away b).add (e.scale (r.bare_right b))
  convert k using 1 <;> ring

lemma Arc.high_switch (h : r.Ready z) (b : effective s=0) :
    Starts 1 (r.zeroCost s)
      (leftState r.x arcV r.y arcZ r.g s + arcV*rightState r.x arcV r.y arcZ r.g s) := by
  have e : Starts 1 (1:K) (1+arcV) := ⟨1,by simp [arcV],eval_one⟩
  have k := ((r.bare_change h.distinct h.away b).lower (n:=1) (by decide)).add
    (e.scale (r.bare_right b))
  rw [mul_one,zero_add] at k
  convert k using 1
  ring

lemma Arc.offset_eval {f : Uni →+* K} (h : f X=r.a) (s : Side) :
    r.offset s = f (X-C (resident s)) + (singleLabels s:K)/(r.b-r.a) := by
  rw [Arc.offset,resident,_root_.map_sub,_root_.map_sub,h,_root_.map_sub,
    _root_.map_natCast,_root_.map_natCast,_root_.map_natCast,_root_.map_natCast]
  ring

lemma Arc.Focus.offset (h : r.Focus) (s : Side) : r.offset s ≠ 0 := by
  obtain ⟨c,hc,e⟩ := h.target
  obtain ⟨f,hf,ha⟩ := h.gen
  obtain ⟨i,p⟩ := And.intro (h.gen.distinct hc e) hc.1.ne'
  let P : Uni := X-C (resident s)
  have hn : f P ≠ 0 := fun g => X_sub_C_ne_zero (resident s) (hf (g.trans (map_zero _).symm))
  intro eq
  rw [Arc.offset_eval ha] at eq
  have g : r.b * f P = f X * f P - (singleLabels s:K) := by
    change f P + _ = _ at eq
    have j := sub_ne_zero.mpr i
    field_simp at eq
    rw [ha]
    linear_combination eq
  have k : terminalPolynomial c * P^c.card =
      (X*P-C (singleLabels s:ℚ))^c.card := by
    apply hf
    rw [_root_.map_mul,_root_.map_pow,_root_.map_pow,_root_.map_sub f (X*P),_root_.map_mul,
      _root_.map_natCast,_root_.map_natCast,Arc.lift_row ha,show r.A c = _ from e,←mul_pow,g]
  have t := congrArg (eval (resident s)) k
  simp [P,p] at t
  have e0 : singleLabels s = 0 := by simpa using (eq_zero_of_pow_eq_zero t.symm)
  rw [e0,Nat.cast_zero,zero_div,add_zero] at eq
  exact hn eq

lemma lock_invariants (h : lockTerm s = lockTerm u) :
    resident s = resident u ∧ singleLabels s=singleLabels u := by
  have g := congrArg (eval 1) h
  have f : singleLabels s=singleLabels u := by
    simp [lockTerm] at g
    exact g
  have q := congrArg (eval 0) h
  simp only [lockTerm,eval_add,eval_mul,eval_sub,eval_X,eval_one,eval_C,f,add_left_inj] at q
  exact ⟨by simpa using q,f⟩

lemma Arc.Generic.offset_eq (h : r.Generic) (g : lockTerm s = lockTerm u) :
    r.offset s = r.offset u := by
  obtain ⟨f,_,a⟩ := h
  obtain ⟨i,j⟩ := lock_invariants g
  rw [Arc.offset_eval a,Arc.offset_eval a,i,j]

end D7.State
