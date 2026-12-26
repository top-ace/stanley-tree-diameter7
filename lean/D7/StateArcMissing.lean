import D7.StateArcConstant

/-!
# The missing label at a singleton centre

When one positive child fills a side, constancy forces its centre
share to be a monic linear polynomial. Its unique root must be a
terminal label. Thus the normalized row at that child, multiplied by
the centre's effective degree, differs from the direct terminal row
by exactly one label.
-/

noncomputable section
namespace D7.State
open D7.Trunk Polynomial

variable {K L : Type} [Field K] [Field L] {x : Arc K} {y : Arc L}
  {p : Tag} {s t u w : Side} (f : Fresh K y)

lemma Fresh.linear [CharZero L] (m : Split p s t u w) (hx : x.Generic)
    (a : x.hit p.2) (k : Cross (f.lift x) y p.2) :
    f.up (x.a-x.cost s) = y.a-y.cost s := by
  have h := f.constancy m hx a k 0
  obtain ⟨j,hj⟩ := Multiset.card_eq_one.mp m.singleton
  simp only [map_zero,push_zero,leafColumn,hj,Multiset.map_singleton,Arc.A,
    Multiset.map_singleton,Multiset.prod_singleton,_root_.map_sub,_root_.map_natCast] at h
  rw [_root_.map_sub]
  linear_combination h

lemma Fresh.linear_form [CharZero L] (m : Split p s t u w) (hx : x.Generic)
    (a : x.hit p.2) (k : Cross (f.lift x) y p.2) :
    rootForm (p.2.card • ((x.a-x.cost s) ::ₘ ((direct s).map (Nat.cast : ℕ → K)))) =
      axes K (effective s • p.2) := by
  rw [rootForm_mul,rootForm_cons,←axes,axes_nsmul]
  apply f.inj
  have hn := y.A_nonzero k.other.away (direct s)
  rw [_root_.map_pow,_root_.map_mul,_root_.map_sub,f.axis,f.constant,
    f.linear m hx a k,sub_sub_cancel,f.read,_root_.map_pow,f.read,
    show y.A p.2 = y.b ^ p.2.card from k.right,Arc.cost,div_mul_cancel₀ _ hn,
    ←pow_mul,←pow_mul,mul_comm]

def Missing (c : Row) (s : Side) (i : ℕ) :=
  c.card • (i ::ₘ direct s) = effective s • c

lemma Fresh.missing [CharZero K] [CharZero L] (m : Split p s t u w) (hx : x.Generic)
    (a : x.hit p.2) (k : Cross (f.lift x) y p.2) :
    ∃ i : ℕ, x.a-x.cost s = i ∧ Missing p.2 s i := by
  have h := rootForm_inj (f.linear_form m hx a k)
  have hm : x.a-x.cost s ∈ (effective s • p.2).map (Nat.cast : ℕ → K) := by
    rw [←h]
    exact Multiset.mem_nsmul.mpr ⟨m.change.valid.1.ne',Multiset.mem_cons_self _ _⟩
  obtain ⟨i,_,he⟩ := Multiset.mem_map.mp hm
  refine ⟨i,he.symm,Multiset.map_injective (Nat.cast_injective (R:=K)) ?_⟩
  rw [Multiset.map_nsmul,Multiset.map_cons,he]
  exact h

lemma Missing.same_head {c : Row} {i : ℕ} (h : Missing c s i) (e : SameHead t s) :
    Missing c t i := by
  unfold Missing
  rw [e.1,e.2]
  exact h

theorem Split.indices (m : Split p s t u w) :
    ∃ i j : ℕ, Missing p.2 s i ∧ Missing p.2 t j ∧ i ≠ j := by
  obtain ⟨x,h,a⟩ := moving_root m.change.valid
  obtain ⟨y,⟨g⟩,b⟩ := fresh_root MovingField m.change.valid
  have k := g.cross h a b m.change.valid
  obtain ⟨i,hi,ei⟩ := g.missing m h a k
  obtain ⟨j,hj,ej⟩ := g.missing m.inverse h a k
  refine ⟨i,j,ei,ej.same_head m.exchange.2,?_⟩
  intro e
  rw [e] at hi
  exact m.cost_ne h a (sub_right_injective (hi.trans hj.symm))

end D7.State
