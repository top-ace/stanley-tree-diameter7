import D7.StateArcGeneric

/-!
# Completely filled sides

At a fixed moving root, only a side all of whose positive children
are hit has a selected contribution. A monic degree comparison at
z = 0 detects the change from no filled side to one filled side.
-/

noncomputable section
namespace D7.State
open D7.Trunk Polynomial
open scoped Classical

variable {K : Type} [Field K] {c : Row} {r : Arc K}

lemma degree_loss {l k d : Row} {n : ℕ} (hc : validRow c)
    (hu : l.card = k.card) (hv : l.card = d.card+n) :
    (terminalPolynomial l-terminalPolynomial k)^c.card ≠
      terminalPolynomial (c.card • d + n • c) := by
  intro e
  have hn : terminalPolynomial l-terminalPolynomial k ≠ 0 := by
    intro h
    rw [h,zero_pow hc.1.ne'] at e
    exact (monic_terminals _).ne_zero e.symm
  have eq : (terminalPolynomial l).degree = (terminalPolynomial k).degree := by
    rw [degree_eq_natDegree (monic_terminals _).ne_zero,
      degree_eq_natDegree (monic_terminals _).ne_zero,terminal_degree,terminal_degree,hu]
  have h := natDegree_lt_natDegree hn (degree_sub_lt_left eq (monic_terminals _).ne_zero
    ((monic_terminals _).leadingCoeff.trans (monic_terminals _).leadingCoeff.symm))
  rw [terminal_degree,hv] at h
  have k := congrArg Polynomial.natDegree e
  rw [natDegree_pow,terminal_degree,Multiset.card_add,Multiset.card_nsmul,
    Multiset.card_nsmul,mul_comm n,←Nat.mul_add] at k
  exact (Nat.mul_lt_mul_of_pos_left h hc.1).ne k

lemma Arc.A_add (r : Arc K) (l m : Row) : r.A (l+m) = r.A l*r.A m := by
  simp [Arc.A]

lemma Arc.Generic.loss (h : r.Generic) (hc : validRow c) (e : r.hit c)
    {l k d : Row} {n : ℕ} (hu : l.card = k.card) (hv : l.card = d.card+n) :
    r.A l-r.A k ≠ r.A d * r.b^n := by
  intro eq
  obtain ⟨f,hf,he⟩ := h
  apply degree_loss hc hu hv
  apply hf
  rw [_root_.map_pow,_root_.map_sub,Arc.lift_row he,Arc.lift_row he,Arc.lift_row he,
    eq,r.A_add,r.row_pow,r.row_pow,mul_pow,show r.A c = r.b^c.card from e,
    ←pow_mul,←pow_mul,mul_comm n]

def Arc.whole (r : Arc K) (s : Side) : Prop := ∀ p ∈ positive s, r.hit p.2
def Arc.group (r : Arc K) (s : Side) :=
  (positive s).filter fun p => r.hit p.2
def Arc.profile (r : Arc K) (s : Side) := direct s + (r.group s).map Prod.fst

lemma Arc.whole_rows (r : Arc K) (s : Side) :
    r.whole s ↔ ∀ c ∈ unpadded s, r.hit c := by
  unfold Arc.whole unpadded
  simp
  exact ⟨fun h b a => h a b,fun h a b => h b a⟩

lemma Arc.flags_eq (r : Arc K) (l : Multiset Tag) :
    (l.map r.flag).prod = if ∀ p ∈ l, r.hit p.2 then r.b^l.card else 0 := by
  induction l using Multiset.induction_on with
  | empty => simp
  | cons p l ih =>
    rw [Multiset.map_cons,Multiset.prod_cons,ih]
    by_cases a : r.hit p.2 <;> simp [Arc.flag,a,pow_succ,mul_comm]

lemma Arc.back_eq (r : Arc K) (s : Side) :
    r.back s = if r.whole s then r.b^effective s else 0 := by
  rw [Arc.back,Arc.flags,r.flags_eq,Arc.whole,effective,pow_add]
  split <;> simp

lemma Arc.profile_all {s : Side} (h : r.whole s) : (r.profile s).card = effective s := by
  have k : r.group s = positive s := Multiset.filter_eq_self.mpr h
  rw [Arc.profile,k,Multiset.card_add,Multiset.card_map,effective]

lemma Arc.line_zero (r : Arc K) (l : Multiset Tag) :
    (l.map (r.lin 0)).prod = r.A ((l.filter fun p => r.hit p.2).map Prod.fst) := by
  induction l using Multiset.induction_on with
  | empty => simp [Arc.A]
  | cons p l ih =>
    rw [Multiset.map_cons,Multiset.prod_cons,ih]
    by_cases h : r.hit p.2 <;> simp [Arc.A,Arc.lin,h]

lemma Arc.front_zero (r : Arc K) (s : Side) : r.front 0 s = r.A (r.profile s) := by
  rw [Arc.profile,r.A_add,Arc.front,Arc.lines,r.line_zero]
  rfl

lemma Arc.profile_count (r : Arc K) (s : Side) :
    (r.profile s).card = (direct s).card + ((unpadded s).filter r.hit).card := by
  rw [Arc.profile,Multiset.card_add,Multiset.card_map,unpadded,Multiset.filter_map,
    Multiset.card_map]
  rfl

lemma Arc.profile_pair (r : Arc K) {s t u w : Side}
    (d : directPair s t = directPair u w)
    (p : unpadded s + unpadded t = unpadded u + unpadded w) :
    (r.profile s+r.profile t).card = (r.profile u+r.profile w).card := by
  have e := congrArg (fun l => (l.map Multiset.card).sum) d
  have f := congrArg (fun l => (l.filter r.hit).card) p
  simp only [directPair,Multiset.map_add,Multiset.map_singleton,Multiset.sum_add,
    Multiset.sum_singleton,Multiset.filter_add,Multiset.card_add] at e f
  rw [Multiset.card_add,Multiset.card_add,r.profile_count,r.profile_count,
    r.profile_count,r.profile_count]
  omega

end D7.State
