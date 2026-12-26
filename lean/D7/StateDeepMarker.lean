import D7.StateDeepPairs

/-!
# The marker comparison for smaller widths

At a width with no smaller child, compare the next-to-leading
coefficients of the monic marker products. Their multiplier is
strictly smaller than λ^(d+1). This forces equality of the sums of
losses before any of the individual losses are known.
-/

noncomputable section
namespace D7.State
open D7.Trunk Polynomial
open RowRec (group)

variable {l w : ℚ} {p : ℕ} {A B : Multiset Row} {s t u v : Side}

lemma lowHead_at (hp : 0<p) (l w : ℚ) (d : Row) :
    eval 0 (lowHead p l w d) = l^d.card := by simp [lowHead,selector,hp.ne']

lemma Singular.zero_profile (m : Singular s t u v) :
    (zeroRows s+zeroRows t).map Multiset.card = (zeroRows u+zeroRows v).map Multiset.card := by
  rw [Multiset.map_add,Multiset.map_add]
  exact packet_weights m.compare m.lit

lemma deep_multiplier (a : rich l s) (b : rich l t) (hs : Trunk.leaves s≠0) :
    0 < (l-Trunk.leaves s)*residue l (direct t) ∧
      (l-Trunk.leaves s)*residue l (direct t) < l^((direct t).card+1) := by
  have h : 0<residue l (direct t) :=
    rational_prod_pos _ _ (fun i hi => sub_pos.mpr (b.2.2.1 i hi))
  have k : residue l (direct t) ≤ l^(direct t).card := by
    by_cases d : direct t=0
    · simp [residue,d]
    exact (b.direct d).2.le
  exact ⟨mul_pos (sub_pos.mpr a.hi) h,by
    rw [pow_succ']
    exact (mul_lt_mul_of_pos_right (sub_lt_self _
      (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hs))) h).trans_le
        (mul_le_mul_of_nonneg_left k a.1.le)⟩

lemma Singular.deep_value (m : Singular s t u v) (h : positive t=0)
    (d : direct t=direct v) (g : Trunk.leaves s=Trunk.leaves u)
    (hp : 0<p) (a : State.above (p+2) s) (b : State.above (p+2) u)
    (k : Multiset.Rel (pairedAt p) (zeroRows s+zeroRows t) (zeroRows u+zeroRows v))
    (hl : 0<l) (hw : w ≠ 0) :
    (l-Trunk.leaves s)*residue l (direct t)*
      (w*(allRight p l w (zeroRows s+zeroRows t)-allRight p l w (zeroRows u+zeroRows v))) =
      l^((direct t).card+1)*
        (sumLoss p l (zeroRows s+zeroRows t)-sumLoss p l (zeroRows u+zeroRows v))*
          eval 0 (allLeft p l w (zeroRows s+zeroRows t)) := by
  obtain ⟨i,j⟩ := paired_first l w hp k
  have e := congrArg (fun f : Uni => f.coeff 1) (filter_eq p l w m.compare m.lit hp hl)
  rw [deep_roof l w hp hw a m.es h,deep_roof l w hp hw b m.eu (m.quiet h),←d,←g,
    eval_mul,eval_mul,linear_product,linear_product,lowHead_at hp,←i] at e
  rw [pow_succ]
  linear_combination w*e - l^(direct t).card*j

lemma mark_high_all (a : ∀ c ∈ A, p≤c.card) (l w : ℚ) :
    eval 0 (allLeft p l w A)=w^A.card ∧
    allRight p l w A=eval w (RowRec.product (A.map (atLoss p l))) := by
  have g : A.map (eval 0 ∘ markLeft p l w) = A.map (fun _ => w) :=
    Multiset.map_congr rfl fun c hc => (left_zero _ _ _ c).trans (ite_eq_left (a c hc))
  rw [allLeft,eval_multiset_prod,Multiset.map_map,g,Multiset.map_const',Multiset.prod_replicate]
  refine ⟨rfl,?_⟩
  rw [allRight,RowRec.product,eval_multiset_prod,Multiset.map_map,Multiset.map_map]
  apply congrArg Multiset.prod
  apply Multiset.map_congr rfl
  intro c hc
  simp only [Function.comp_apply,eval_add,eval_X,eval_C,piece,ite_eq_right (a c hc).not_gt,
    atLoss]
  split <;> simp

lemma mark_low_some (a : ¬∀ c ∈ A, p≤c.card) (l w : ℚ) :
    eval 0 (allLeft p l w A) = 0 := by
  push Not at a
  obtain ⟨c,hc,g⟩ := a
  rw [allLeft,eval_multiset_prod,Multiset.map_map]
  exact Multiset.prod_eq_zero (Multiset.mem_map.mpr
    ⟨c,hc,(left_zero p l w _).trans (ite_eq_right g.not_ge)⟩)

lemma marker_second (l : ℚ) (p : ℕ) (A : Multiset Row) (a : 0<A.card) :
    (X*RowRec.product (A.map (atLoss p l))).coeff A.card = sumLoss p l A := by
  let m := A.map (atLoss p l)
  have e : m.card=A.card := Multiset.card_map _ _
  have k := RowRec.product_coeff m (A.card-1) (by omega)
  rw [show m.card-(A.card-1)=1 by omega] at k
  have i := coeff_X_mul (RowRec.product m) (A.card-1)
  rw [Nat.sub_add_cancel a,k] at i
  rw [i]
  simp [m,sumLoss,Multiset.esymm,Multiset.powersetCard_one,Multiset.map_map]

lemma marker_equal {x y : ℚ} (xy : x < y) (ha : 0<A.card)
    (a : ∀ c ∈ A, p≤c.card) (b : ∀ c ∈ B, p≤c.card)
    (n : A.card=B.card)
    (e : ∀ w : ℚ, w≠0 → x*(w*(allRight p l w A-allRight p l w B)) =
      y*(sumLoss p l A-sumLoss p l B)*eval 0 (allLeft p l w A)) :
    sumLoss p l A=sumLoss p l B := by
  have g : C x*(X*RowRec.product (A.map (atLoss p l))-X*RowRec.product (B.map (atLoss p l))) =
      C (y*(sumLoss p l A-sumLoss p l B))*X^A.card := by
    apply eq_of_infinite_eval_eq
    apply (Set.Ioi_infinite (0:ℚ)).mono
    intro w hw
    have k := e w (show 0<w from hw).ne'
    rw [(mark_high_all a _ _).1,(mark_high_all a _ _).2,(mark_high_all b _ _).2,mul_sub w] at k
    change eval w _ = eval w _
    rw [eval_mul,eval_mul,eval_C,eval_C,eval_X_pow,eval_sub,eval_mul,eval_mul,eval_X]
    exact k
  have i := congrArg (fun f : Uni => f.coeff A.card) g
  rw [coeff_C_mul,coeff_sub,marker_second _ _ A ha,
    coeff_C_mul_X_pow,ite_eq_left rfl,n,marker_second _ _ B (ha.trans_eq n)] at i
  exact sub_eq_zero.mp ((mul_eq_zero.mp (show (x-y)*(sumLoss p l A-sumLoss p l B)=0 by
    linear_combination i)).resolve_left (sub_ne_zero.mpr xy.ne))

end D7.State
