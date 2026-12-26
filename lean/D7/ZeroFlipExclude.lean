import D7.ZeroFlipOrder

/-!
# The corrected factor cannot conceal an ordinary zero row

The order argument at T = -1 forces the candidate size to be the
entire number of terminal labels. At T = 0 the upper bound is the
number of labels strictly below zero children. Equality would force
a nonzero quotient at the origin, impossible with two zero children.
The only case left is the single child with no direct terminals,
whose correction already vanishes.
-/

noncomputable section
open Polynomial
namespace D7.Zero
open D7.Trunk D7.State

lemma ordinary_crests (L : Multiset Row) :
    collapse (crests L) = X^(rowTotal L) * (X+1)^L.card := by
  induction L using Multiset.induction_on with
  | empty => simp [crests,rowTotal,collapse]
  | cons c L ih =>
    rw [crests,Multiset.map_cons,Multiset.prod_cons,←crests,collapse_mul,collapse_crest,
      ih,rowTotal,rowTotal,Multiset.map_cons,Multiset.sum_cons,pow_add,
      Multiset.card_cons,pow_succ]
    ring

lemma ordinary_labels (a : Row) :
    eval 0 (collapse (RowRec.product (powers a))) = 1 := by
  rw [collapse_at_zero,powers_eval]
  simp [eval_multiset_prod,eval_pow,Multiset.map_map,Multiset.map_const']

lemma ordinary_extra (r m p : ℕ) (hr : 0 < r) :
    ∃ f : Uni, collapse (extraCode r m p) = X^(m+1) * f := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hr.ne'
  rw [extraCode]
  have h : m+k.succ+p=m+1+(k+p) := by omega
  rw [h,pow_add]
  split_ifs
  · refine ⟨(0:Uni)^(k.succ-1)*X^(k+p)*(X+1)*(-1)^k.succ+(X+1)^k.succ,?_⟩
    simp [collapse]
    ring
  refine ⟨(0:Uni)^(k.succ-1)*X^(k+p)*(X+1)*(-1)^k.succ,?_⟩
  simp [collapse]
  ring

lemma passive_ordinary {L : Multiset Row} (hL : 0 < L.card) (a : Row) :
    vanishOrder (rowTotal L) (collapse (passiveCode L a)) := by
  obtain ⟨f,hf⟩ := ordinary_extra _ (rowTotal L) a.card hL
  have e : collapse (passiveCode L a) =
      collapse (crests L) * collapse (RowRec.product (powers a)) +
      collapse (extraCode L.card (rowTotal L) a.card) := by
    simp [collapse,passiveCode,rowPack]
  rw [e,hf,ordinary_crests,pow_succ,mul_assoc,mul_assoc,←mul_add]
  refine ⟨_,rfl,?_⟩
  rw [eval_add,eval_mul,eval_pow,eval_add,eval_X,eval_one,zero_add,one_pow,
    ordinary_labels,eval_mul,eval_X,zero_mul,mul_one,add_zero]
  exact one_ne_zero

lemma crest_origin {c : Row} (hc : validRow c) :
    vanishOrder 1 (eval 0 (crest c)) := by
  rw [←coeff_zero_eq_eval_zero,crest_zero hc.1]
  exact ⟨(1+X)^c.sum,by rw [pow_one],by simp [eval_pow]⟩

lemma crest_origins {L : Multiset Row} (h : ∀ c ∈ L, validRow c) :
    vanishOrder L.card (eval 0 (crests L)) := by
  induction L using Multiset.induction_on with
  | empty =>
    apply order_zero
    simp [crests]
  | cons c L ih =>
    rw [crests,Multiset.map_cons,Multiset.prod_cons,←crests,eval_mul,Multiset.card_cons,add_comm]
    exact order_mul (crest_origin (h c (Multiset.mem_cons_self ..)))
      (ih (fun d hd => h d (Multiset.mem_cons_of_mem hd)))

lemma passive_origin {L : Multiset Row} (h : ∀ c ∈ L, validRow c)
    (hL : 0 < L.card) (a : Row) :
    vanishOrder L.card (eval 0 (passiveCode L a)) := by
  have e : eval 0 (extraCode L.card (rowTotal L) a.card) = 0 := by
    unfold extraCode
    split_ifs <;> simp [zero_pow (by omega : rowTotal L+L.card+a.card ≠ 0)]
  have he := ordinary_labels a
  rw [collapse_at_zero] at he
  rw [passiveCode,rowPack,eval_add,e,add_zero,eval_mul]
  simpa using order_mul (crest_origins h) (order_zero (he ▸ one_ne_zero))

theorem crest_not_passive {c : Row} (hc : validRow c) {L : Multiset Row}
    (h : ∀ b ∈ L, validRow b) (hL : 0 < L.card)
    {a : Row} (ha : ∀ i ∈ a, 0 < i) (nt : 1 < L.card ∨ a ≠ 0) :
    ¬ crest c ∣ passiveCode L a := by
  intro hd
  have k := slope_dvd_size hc h hL ha hd
  obtain ⟨q,hq⟩ := hd
  obtain ⟨f,hf,hf0⟩ := passive_ordinary hL a
  rw [hq,collapse_mul,collapse_crest,mul_assoc] at hf
  have le := exact_order hf0 hf.symm
  have eq : c.card = rowTotal L := by omega
  have many := nt.resolve_right (fun h => h (Multiset.card_eq_zero.mp (by omega)))
  rw [eq] at hf
  have e := mul_left_cancel₀ (pow_ne_zero _ X_ne_zero) hf
  have hn : eval 0 (eval 0 q) ≠ 0 := by
    rw [←collapse_at_zero]
    rw [←e,eval_mul] at hf0
    exact right_ne_zero_of_mul hf0
  have o := passive_origin h hL a
  rw [hq,eval_mul] at o
  have u := order_unique o (order_mul (crest_origin hc) (order_zero hn))
  omega

end D7.Zero
