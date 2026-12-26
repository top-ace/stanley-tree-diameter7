import D7.ZeroPathTotals

/-!
# Two products suffice for the two end rows

The direct-terminal sum determines the product of the two padded
centre records: their missing constants are already zero. Cancelling
that product reveals the product of the two deleted-constant end
records. Along with the product of the full end records it determines
the unordered pair, with no equal-size hypothesis.
-/

noncomputable section
open Polynomial
namespace D7.Zero
open D7.Trunk
open D7.RowRec (monicRow monicRow_monic monicRow_add monicRow_injective N)

lemma positive_constant {c : Row} (h : Positive c) : (monicRow c).coeff 0 ≠ 0 := by
  rw [coeff_zero_eq_eval_zero,RowRec.monicRow,eval_multiset_prod]
  apply Multiset.prod_ne_zero
  intro hz
  obtain ⟨f,hf,he⟩ := Multiset.mem_map.mp hz
  obtain ⟨u,hu,rfl⟩ := Multiset.mem_map.mp hf
  obtain ⟨i,hi,rfl⟩ := Multiset.mem_map.mp hu
  have hn : (i:ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (h i hi).ne'
  simp [RowRec.reciprocal,hn] at he

lemma scaled_monic {p q : R} {a b : ℚ} (hp : p.Monic) (hq : q.Monic) (ha : a≠0)
    (h : C a * p = C b * q) : p = q := by
  have k := congrArg leadingCoeff h
  rw [leadingCoeff_mul,leadingCoeff_mul,hp.leadingCoeff,hq.leadingCoeff,mul_one,mul_one,
    leadingCoeff_C,leadingCoeff_C] at k
  rw [← k] at h
  exact mul_left_cancel₀ (C_ne_zero.mpr ha) h

lemma two_product_pair {p q r s : R} (hp : p.Monic) (hq : q.Monic)
    (hr : r.Monic) (hs : s.Monic) (ha : p.coeff 0 ≠ 0) (hb : q.coeff 0 ≠ 0)
    (full : p*q = r*s)
    (trim : (p-C (p.coeff 0))*(q-C (q.coeff 0)) = (r-C (r.coeff 0))*(s-C (s.coeff 0))) :
    (p=r ∧ q=s) ∨ (p=s ∧ q=r) := by
  have k := congrArg (fun f : R => C (f.coeff 0) : R → R) full
  simp only [zero_product_coeff,map_mul] at k
  have sum : C (q.coeff 0)*p + C (p.coeff 0)*q = C (s.coeff 0)*r + C (r.coeff 0)*s := by
    linear_combination full - trim + k
  have prod : C (q.coeff 0)*p * (C (p.coeff 0)*q) =
      C (s.coeff 0)*r * (C (r.coeff 0)*s) := by
    linear_combination (p*q)*k + C (r.coeff 0)*C (s.coeff 0)*full
  rcases D7.Edges.pair_eq sum prod with ⟨l,t⟩|⟨l,t⟩
  · exact .inl ⟨scaled_monic hp hr hb l,scaled_monic hq hs ha t⟩
  exact .inr ⟨scaled_monic hp hs hb l,scaled_monic hq hr ha t⟩

variable {s t u v : Trunk.Side} {l r L D : Row}

lemma central_record (s : Trunk.Side) (hs : Alive s) :
    N (State.centralRow s) = monicRow (State.centralRow s) := by
  have hz : 0 ∈ State.centralRow s := Multiset.mem_add.mpr
    (.inl (Multiset.mem_replicate.mpr ⟨mt Multiset.card_eq_zero.mp hs,rfl⟩))
  have e : eval 0 (monicRow (State.centralRow s)) = 0 := by
    simpa [RowRec.reciprocal] using RowRec.row_root hz
  rw [N, coeff_zero_eq_eval_zero, e, map_zero,sub_zero]

lemma centre_records_product (m : PurePath s t u v l r L D) :
    N (State.centralRow s) * N (State.centralRow t) =
    N (State.centralRow u) * N (State.centralRow v) := by
  rw [central_record s m.toMatch.left,central_record t m.toMatch.right,
    central_record u m.toMatch.left',central_record v m.toMatch.right',← monicRow_add,← monicRow_add]
  apply congrArg monicRow
  rw [State.centralRow,State.centralRow,State.centralRow,State.centralRow,
    Pure.side_count m.a m.c m.leftW,Pure.side_count m.b m.d m.rightW,
    add_add_add_comm,add_add_add_comm (b:=direct u),(path_totals m).2]

lemma end_records_product (m : PurePath s t u v l r L D) : N l * N r = N L * N D := by
  have e := congrArg Multiset.prod (State.monic_rows m.toMatch)
  rw [Pure.split_full m.a m.b,Pure.split_full m.c m.d,Pure.joint,Pure.joint,
    m.lrow,m.rrow,m.Lrow,m.Rrow] at e
  simp only [Multiset.map_add,Multiset.prod_add,Multiset.map_singleton,Multiset.prod_singleton] at e
  rw [← centre_records_product m,central_record s m.toMatch.left,central_record t m.toMatch.right] at e
  exact mul_left_cancel₀ (mul_ne_zero (monicRow_monic _).ne_zero (monicRow_monic _).ne_zero) e

lemma end_positive {c : Row} (e : zeroRows s = {c}) : Positive c := by
  have h : c ∈ zeroRows s := by rw [e];simp
  obtain ⟨b,_,rfl⟩ := Multiset.mem_map.mp h
  exact row_pos b

theorem pure_end_rows (m : PurePath s t u v l r L D) :
    (l=L ∧ r=D) ∨ (l=D ∧ r=L) := by
  have e := congrArg monicRow (path_totals m).1
  rw [monicRow_add,monicRow_add] at e
  simpa only [monicRow_injective.eq_iff] using
    two_product_pair (monicRow_monic _) (monicRow_monic _) (monicRow_monic _) (monicRow_monic _)
      (positive_constant (end_positive m.lrow)) (positive_constant (end_positive m.rrow)) e
      (end_records_product m)

theorem short_short (m : Pure.Aligned s t u v) (hs : (zeroRows s).card = 1)
    (ht : (zeroRows t).card = 1) : allChildren s t = allChildren u v := by
  obtain ⟨l,r,L,D,w⟩ := pure_path m hs ht
  apply Pure.apply_joint m
  rw [Pure.joint,Pure.joint,w.lrow,w.rrow,w.Lrow,w.Rrow]
  rcases pure_end_rows w with ⟨a,b⟩|⟨a,b⟩
  · rw [a,b]
  rw [a,b,add_comm]

end D7.Zero
