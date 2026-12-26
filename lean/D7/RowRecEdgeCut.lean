import D7.RowRecScoreShift

/-!
# Removing the width-zero part of the shifted score

At Y=0 every term with positive width vanishes. The constant remainder
is therefore known separately. The ordinary edge-table injectivity
theorem applies to the remaining equality of positive-width costs.
-/

noncomputable section
namespace D7.RowRec
open D7.Zero (varY constY formalY formalZ labelZ LabelField TypedTable
  typeShare tableCost ValidTable table_cost_injective)

def clip (T : TypedTable) := T.filter fun e => 0<e.1.1

lemma clip_cost (T : TypedTable) : ∃ c : LabelField, tableCost formalY labelZ T =
    tableCost formalY labelZ (clip T)+constY c := by
  induction T using Multiset.induction_on with
  | empty => exact ⟨0,by simp [tableCost,clip,constY]⟩
  | cons e T ih =>
    obtain ⟨c,u⟩ := ih
    obtain ⟨⟨p,h⟩,i⟩ := e
    have add (e : Trunk.Kind × ℕ) (T : TypedTable) :
        tableCost formalY labelZ (e ::ₘ T)=
        typeShare formalY labelZ e.1*D7.Zero.response (labelZ^e.2)+tableCost formalY labelZ T := by
      simp [tableCost]
    rcases eq_zero_or_pos p with rfl|hp
    · refine ⟨D7.Zero.response (formalZ^h)*D7.Zero.response (formalZ^i)+c,?_⟩
      rw [add,u]
      have he (l : ℕ) : D7.Zero.response (labelZ^l) =
          constY (D7.Zero.response (formalZ^l)) := D7.Zero.terminal_const formalZ l
      simp only [typeShare,D7.Zero.edgeWeight,pow_zero,one_mul,he,clip,Multiset.filter_cons,
        lt_self_iff_false,ite_false,zero_add]
      simp only [constY,map_add,map_mul]
      ring
    refine ⟨c,?_⟩
    have he : clip (((p,h),i) ::ₘ T)=((p,h),i) ::ₘ clip T := by simp [clip,hp]
    rw [he,add,add,u,add_assoc]

lemma table_zero {T : TypedTable} (valid : ValidTable T) :
    AtValue (0:LabelField) (tableCost formalY labelZ T) 0 := by
  have h : AtValue (0:LabelField) (tableCost formalY labelZ T) (T.map (fun _ => (0:LabelField))).sum := by
    unfold tableCost
    apply at_sum
    intro e he
    have hp := (valid e he).1
    have v := ((at_var (0:LabelField)).pow e.1.1).mul ((at_literal 0 formalZ).pow e.1.2)
    rw [zero_pow hp.ne',zero_mul] at v
    have g := v.div (v.sub (at_one 0)) (by simp)
    have k := g.mul (at_literal 0 (D7.Zero.response (formalZ^e.2)))
    rw [zero_div,zero_mul] at k
    rw [show D7.Zero.response (labelZ^e.2) = constY (D7.Zero.response (formalZ^e.2))
      from D7.Zero.terminal_const _ _]
    exact k
  simpa [Multiset.map_const'] using h

def shortened (T : TypedTable) := clip (lowerTable T)

variable {T U : TypedTable}

lemma short_valid (q : ValidTable T) : ValidTable (shortened T) := by
  intro e he
  obtain ⟨h,k⟩ := Multiset.mem_filter.mp he
  obtain ⟨a,ha,rfl⟩ := Multiset.mem_map.mp h
  exact ⟨k,(q a ha).2⟩

lemma cross_valid (q : ValidTable T) (r : ValidTable U) :
    ValidTable (shortened T+U) := by
  intro e he
  exact (Multiset.mem_add.mp he).elim (short_valid q e) (r e)

lemma shifted_relation (q : ValidTable T) (r : ValidTable U) (eq : shiftedCost T=shiftedCost U) :
    shortened T+U=shortened U+T := by
  obtain ⟨c,hc⟩ := clip_cost (lowerTable T)
  obtain ⟨d,hd⟩ := clip_cost (lowerTable U)
  have k : tableCost formalY labelZ (shortened T+U) -
      tableCost formalY labelZ (shortened U+T) = constY (d-c) := by
    rw [shiftedCost,shiftedCost,hc,hd] at eq
    rw [D7.Zero.table_add,D7.Zero.table_add,D7.Zero.const_diff,shortened,shortened]
    linear_combination eq
  have v := (table_zero (cross_valid q r)).sub (table_zero (cross_valid r q))
  rw [k,sub_self] at v
  have e := (at_literal _ _).unique v
  rw [e,show constY (0:LabelField)=0 by simp [constY],sub_eq_zero] at k
  exact table_cost_injective (cross_valid q r) (cross_valid r q) k

end D7.RowRec
