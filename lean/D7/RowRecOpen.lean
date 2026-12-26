import D7.RowRecMachine

/-! # Marking one row of the open side -/

noncomputable section
open PowerSeries
open scoped Classical
namespace D7.RowRec

variable {R : Type} [CommRing R]

def replaceOne (f g : Row → R) (W : Side) :=
  (W.map fun c => g c*((W.erase c).map f).prod).sum

lemma erase_add (W : Side) (a c : Row) (hc : c∈W) :
    (a ::ₘ W).erase c=a ::ₘ W.erase c := by
  by_cases he : a=c
  · subst a
    rw [Multiset.erase_cons_head,Multiset.cons_erase hc]
  exact Multiset.erase_cons_tail W he

lemma replace_cons (f g : Row → R) (a : Row) (W : Side) :
    replaceOne f g (a ::ₘ W) = g a*(W.map f).prod + f a*replaceOne f g W := by
  rw [replaceOne,Multiset.map_cons,Multiset.sum_cons,Multiset.erase_cons_head,replaceOne,
    ←Multiset.sum_map_mul_left]
  congr 1
  apply congrArg Multiset.sum
  apply Multiset.map_congr rfl
  intro c hc
  rw [erase_add W a c hc,Multiset.map_cons,Multiset.prod_cons,mul_left_comm]

lemma replace_empty (f g : Row → R) : replaceOne f g 0=0 := by simp [replaceOne]

def headFactor (x : ℕ → R) (c : Row) : Polynomial R :=
  Polynomial.X + Polynomial.C (form x c)

lemma head_prod (x : ℕ → R) (W : Side) : (W.map (headFactor x)).prod=full x W := by
  rw [full,product,Multiset.map_map]
  rfl

def valid (W : Side) := ∀ c∈W, ∀ i∈c, 0 < i

lemma valid_tail {W : Side} {c : Row} (h : valid (c ::ₘ W)) : valid W :=
  fun d hd => h d (Multiset.mem_cons.mpr (Or.inr hd))

lemma valid_rows (s : Trunk.Side) : valid (Trunk.zeroRows s) := by
  intro c hc
  obtain ⟨b,_,rfl⟩ := Multiset.mem_map.mp hc
  exact Trunk.row_pos b

variable (M : Machine.Model R)

def bumpRow (c : Row) : Polynomial R :=
  Polynomial.C (Hub.psi M.y (twoPick (Machine.terminal M) c)) +
    Hub.edgeVar M.u * form (Machine.terminal M) c

def armProduct (W : Side) := (W.map fun c => Machine.factor M (0,c)).prod

lemma arm_start (W : Side) (hw : valid W) : constantCoeff (armProduct M W)=full (coord M) W := by
  rw [armProduct,map_multiset_prod,Multiset.map_map,←head_prod]
  apply congrArg Multiset.prod
  exact Multiset.map_congr rfl (fun c hc => factor_head M c (hw _ hc))

lemma arm_first (W : Side) (hw : valid W) :
    coeff 1 (armProduct M W) = replaceOne (headFactor (coord M)) (bumpRow M) W := by
  induction W using Multiset.induction_on with
  | empty => simp [armProduct,replace_empty]
  | cons c W ih =>
    have hc := hw c (Multiset.mem_cons.mpr (Or.inl rfl))
    have h := valid_tail hw
    rw [armProduct,Multiset.map_cons,Multiset.prod_cons,←armProduct,first_mul,arm_start M W h,
      factor_head M c hc,factor_next M c hc,ih h,replace_cons,head_prod,add_comm]
    rfl

lemma attach_start (i : ℕ) (hi : 0 < i) (c : Row) :
    constantCoeff (Machine.attach M i c) = Machine.terminal M i := by
  have h := congrArg constantCoeff (Machine.attach_eq M i c)
  rw [map_mul,Machine.scalar_unit M i c,one_mul,Machine.meet,map_mul,constantCoeff_C,
    Machine.openRow,FD.chain_const,Machine.index,max_eq_left hi] at h
  exact h

lemma bound_linear (A : Deck.Bag) (ha : ∀ a∈A, 0<a.1) :
    coeff 1 (Machine.bound M A)= form (Machine.terminal M) (A.map Prod.fst) := by
  induction A using Multiset.induction_on with
  | empty => simp [Machine.bound,FD.openPool,FD.pool,form]
  | cons a A ih =>
    have h : Machine.bound M (a ::ₘ A)=(1+X*Machine.attach M a.1 a.2)*Machine.bound M A :=
      FD.pool_cons (fun i => FD.join (Machine.attach M i)) a A
    rw [h,first_mul,map_add,constantCoeff_one,map_mul,constantCoeff_X,zero_mul,add_zero,
      one_mul,map_add,coeff_one,ite_eq_right one_ne_zero,zero_add,first_X,attach_start M a.1
      (ha a (Multiset.mem_cons.mpr (Or.inl rfl))),Machine.bound_unit,mul_one,ih
      (fun b hb => ha b (Multiset.mem_cons.mpr (Or.inr hb)))]
    simp [form,add_comm]

def buds (s : Trunk.Side) := (Deck.bright s).map Prod.fst

lemma buds_pos (s : Trunk.Side) : ∀ i∈buds s, 0 < i := by
  intro i hi
  obtain ⟨a,ha,rfl⟩ := Multiset.mem_map.mp hi
  exact (Machine.bright_valid s a ha).1

lemma bare_half (s : Trunk.Side) (hs : Trunk.leaves s=0) :
    Machine.half M s=armProduct M (Trunk.zeroRows s)*Machine.bound M (Deck.bright s) := by
  simp [Machine.half,Machine.core,Machine.site,hs,Hub.rate,armProduct]

lemma half_start (s : Trunk.Side) (hs : Trunk.leaves s=0) :
    constantCoeff (Machine.half M s)=full (coord M) (Trunk.zeroRows s) := by
  rw [bare_half M s hs,map_mul,arm_start M _ (valid_rows s),Machine.bound_unit,mul_one]

lemma half_first (s : Trunk.Side) (hs : Trunk.leaves s=0) :
    coeff 1 (Machine.half M s)=
      full (coord M) (Trunk.zeroRows s)*form (Machine.terminal M) (buds s) +
      replaceOne (headFactor (coord M)) (bumpRow M) (Trunk.zeroRows s) := by
  rw [bare_half M s hs,first_mul,arm_start M _ (valid_rows s),Machine.bound_unit,
    bound_linear M _ (fun a ha => (Machine.bright_valid s a ha).1),
    arm_first M _ (valid_rows s),mul_one]
  rfl

end D7.RowRec
