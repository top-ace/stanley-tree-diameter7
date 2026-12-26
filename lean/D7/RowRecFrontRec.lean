import D7.RowRecFront

/-!
# A common convolution argument for one or two marked factors

Every nonsingleton first block has strictly larger exponent. The
singleton choices are counted by positions in the antidiagonal.
-/

noncomputable section
namespace D7.RowRec
open Pole (atVec basis expo)
open scoped Classical

variable {h d : ℕ} {L A B : Row} {u : Pole.Vector} {p : Pole.Laurent} {q : ℚ}

lemma split_front (eq : A+B=L) :
    firstShift h d L+u=expo h A A+(firstShift h d B+u) := by
  subst L
  rw [firstShift,firstShift,rootFront,rootFront,Pole.exp_add]
  abel

lemma block_front (eq : A+B=L) (ne : A≠0) (v : Pole.valid A)
    (first : Front p (firstShift h d B+u) q) :
    Front (Pole.block h A*p) (firstShift h d L+u) (if A.card=1 then q else 0) := by
  rw [split_front eq]
  by_cases a : A.card=1
  · obtain ⟨i,rfl⟩ := Multiset.card_eq_one.mp a
    rw [ite_eq_left a,Pole.block,Pole.term,Multiset.sum_singleton]
    exact first.shift _
  have lt := earlier_block (h:=h) v (by have := Multiset.card_pos.mpr ne;omega)
  rw [ite_eq_right a,Pole.block,Pole.term]
  apply (first.shift (expo h A {A.sum})).earlier
  simpa only [toLex_add,add_lt_add_iff_right] using lt

lemma parts_front (L : Row) (F : Row × Row → Pole.Laurent) (v : Pole.Vector) (a : ℚ)
    (e : ∀ p∈Pole.only L, Front (F p) v (if p.1.card=1 then a else 0)) :
    Front (((Pole.only L).map F).sum) v (L.card*a) := by
  constructor
  · rw [map_multiset_sum,Multiset.map_map]
    exact Pole.restricted_sum L _ a fun p hp => (e p hp).1
  intro w lt
  rw [map_multiset_sum,Multiset.map_map]
  apply Multiset.sum_eq_zero
  intro c hc
  obtain ⟨p,hp,rfl⟩ := Multiset.mem_map.mp hc
  exact (e p hp).2 w lt

lemma mark_recursion (f g : Row → Pole.Laurent)
    (rest : ∀ T, f T=g T-((Pole.only T).map fun p => Pole.block h p.1*f p.2).sum)
    (empty : Front (g 0) (firstShift h d 0+u) q)
    (later : ∀ T, Pole.valid T → T≠0 → Front (g T) (firstShift h d T+u) 0)
    (v : Pole.valid L) :
    Front (f L) (firstShift h d L+u) (singletonFactor L.card*q) := by
  induction L using Multiset.strongInductionOn with
  | _ L ih =>
    rw [rest]
    by_cases ne : L=0
    · subst L
      have k : Pole.only 0=0 := by
        apply Multiset.eq_zero_of_forall_notMem
        rintro ⟨a,b⟩ hm
        simp [Pole.only] at hm
        exact hm.2 hm.1.1
      simpa [k,singletonFactor] using empty
    have parts (p : Row × Row) (hp : p∈Pole.only L) :
        Front (Pole.block h p.1*f p.2) (firstShift h d L+u)
          (if p.1.card=1 then singletonFactor (L.card-1)*q else 0) := by
      obtain ⟨hm,nz⟩ := Multiset.mem_filter.mp hp
      have eq := Multiset.mem_antidiagonal.mp hm
      obtain ⟨x,y⟩ := Pole.valid_parts v eq
      have lt : p.2<L := by
        rw [←eq]
        exact lt_add_of_pos_left _ (bot_lt_iff_ne_bot.mpr nz)
      have e := block_front eq nz x (ih p.2 lt y)
      split
      next a =>
        have size := FD.split_size hm
        rwa [ite_eq_left a,show p.2.card=L.card-1 by omega] at e
      next a => rwa [ite_eq_right a] at e
    have target := (later L v ne).sub (parts_front L _ _ _ parts)
    obtain ⟨j,hj⟩ := Nat.exists_eq_succ_of_ne_zero (Multiset.card_pos.mpr ne).ne'
    rw [hj,singletonFactor]
    rw [hj] at target
    convert target using 1
    rw [Nat.succ_sub_one,Nat.cast_succ]
    ring

lemma shift_front (hp : 0<h) (hd : 0<d) (v : Pole.valid L) :
    Front (Symbol.R d h L) (firstShift h d L) (singletonFactor L.card) := by
  have e : Front (Pole.full h d 0) (firstShift h d 0+0) 1 := by
    rw [Pole.top_unit,add_zero,firstShift,rootFront,Pole.topExp,Multiset.sum_zero,Nat.add_zero,
      show Pole.denom 0=expo h 0 0 by funext i;simp [Pole.denom,expo]]
    exact unit_front _
  have later (T : Row) (a : Pole.valid T) (b : T≠0) :
      Front (Pole.full h d T) (firstShift h d T+0) 0 := by
    rw [Pole.top_unit,add_zero]
    exact (unit_front _).earlier (earlier_raw hd a b)
  simpa only [add_zero,mul_one] using mark_recursion _ _ (Arc.R_rest d h hp) e later v

end D7.RowRec
