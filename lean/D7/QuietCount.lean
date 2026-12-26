import D7.QuietTerminal

/-! # Aligning the two centres, even at a common pole -/
noncomputable section
namespace D7.Quiet
open Trunk D7.Zero Single

variable {s t u v : Side}

lemma rational_diff (b k : Kind) (hb : 0<b.1) (h : b.2≠k.2) :
    rationalResidue b b ≠ rationalResidue b k := by
  rw [rationalResidue,main_scalar,ite_eq_left rfl,rationalResidue]
  split
  next eq =>
    intro r
    have d : b.1=k.1 := Nat.cast_injective (inv_injective r)
    apply scalar_ne_one b k _ eq
    rw [←d,mul_comm b.2]
    exact fun he => h (Nat.eq_of_mul_eq_mul_left hb he.symm)
  exact inv_ne_zero (Nat.cast_ne_zero.mpr hb.ne')

lemma separate_counts {K : Type} [Field K] {a b l m n p : K} (ne : a≠b)
    (h : l+m=n+p) (e : a*l+b*m=a*n+b*p) : l=n ∧ m=p := by
  have f : l=n := by
    apply mul_left_cancel₀ (sub_ne_zero.mpr ne)
    linear_combination e-b*h
  rw [f] at h
  exact ⟨f,add_left_cancel h⟩

lemma Paired.count (e : Paired s t u v) (h : State.bothLit s t) :
    (widths s).card=(widths u).card ∧ (widths t).card=(widths v).card := by
  let b := centreType s
  have hd : 0<b.1 := centre_positive e.trees.left
  have hh : 0<b.2 := e.lit
  have w := e.reading b hd hh
  have k (x y : Side) :=
    ((residue_zero b b).mul (reading_zero hd hh x)).add
      ((residue_zero b (centreType t)).mul (reading_zero hd hh y))
  have f := k s t
  rw [w] at f
  have q := congrArg Multiset.card (State.packet_weights e.trees h)
  rw [Multiset.card_add,Multiset.card_add] at q
  have m := separate_counts (rational_diff b (centreType t) hd e.distinct)
    (by exact_mod_cast q) (f.unique (k u v))
  exact ⟨Nat.cast_injective m.1,Nat.cast_injective m.2⟩

lemma Paired.length (e : Paired s t u v) (h : State.bothLit s t) :
    (direct s).card=(direct u).card ∧ (direct t).card=(direct v).card := by
  obtain ⟨a,b⟩ := e.count h
  have l : degree s=degree u := congrArg Prod.fst e.first
  have r : degree t=degree v := congrArg Prod.fst e.second
  rw [degree_eq,degree_eq,State.quiet_count e.noS,State.quiet_count e.noU] at l
  rw [degree_eq,degree_eq,State.quiet_count e.noT,State.quiet_count e.noV] at r
  rw [zero_widths,zero_widths] at a b
  omega

end D7.Quiet
